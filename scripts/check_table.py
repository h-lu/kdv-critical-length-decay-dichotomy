#!/usr/bin/env python3
"""Compare Table 1 and the printed 14 pi estimates with frozen log entries.

The checks read text and compare exact decimals. They neither import the
mathematical programs nor solve any boundary problem. Use check_document.py
separately for the PDF.
"""
from ast import literal_eval
from csv import DictReader
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "evidence"
TEX = ROOT / "manuscript"


def require(value, message):
    if not value:
        raise ValueError(message)


def load_log(name):
    data = (LOG / (name + ".txt")).read_text()
    require(data.rstrip().endswith("PASS"), "Incomplete log " + name)
    return data


def log_blocks(log):
    result = {}
    for section in re.split(r"(?m)(?=^N=\d+, k>=l pairs=)", log)[1:]:
        n = int(re.match(r"N=(\d+),", section)[1])
        result[n] = section
    return result


def positive_pairs(block):
    nums = literal_eval(re.search(r"signed numerators=(\[.*\])", block)[1])
    return sorted(2 * p for p in nums if p > 0)


def get_table():
    src = (TEX / "verification.tex").read_text()
    body = src.split(r"\midrule")[1].split(r"\bottomrule")[0]
    result = {}
    for row in body.strip().splitlines():
        entries = [field.strip().strip("$") for field in row.strip().rstrip("\\").split("&")]
        require(len(entries) == 8, "Unexpected row " + row)
        for start in (0, 4):
            n, count, method, threshold = entries[start:start+4]
            require(int(n) not in result, "Duplicate table entry " + n)
            result[int(n)] = (int(count), method, Decimal(threshold))
    return result


def get_endpoints(block, n):
    if n == 11419:
        # The archived diagonal entries are the two deltas.
        entries = re.findall(r"(?m)^ ([ad]) = \[([\d.]+), ([\d.]+)\]", block)
        require([e[0] for e in entries] == ["a", "d"], "Diagonal labels")
        return [(Decimal(lo), Decimal(hi)) for _, lo, hi in entries]
    if n == 93:
        rows = re.findall(r"N=93:.*?\|Gamma\|\^2 \[([\d.]+), ([\d.]+)\]", block)
    elif n == 447811:
        rows = re.findall(r"doubled numerator (\d+) \|Gamma\|\^2 \[([\d.]+), ([\d.]+)\]", block)
        require(len({r[0] for r in rows}) == len(rows) == 12, "Twelve distinct doubles")
        require("N=447811: 12 planes" in block, "Plane count at 447811")
        rows = [r[1:] for r in rows]
    else:
        data = {int(t): (low, high) for t, low, high in
                re.findall(r"\|Gamma\|\^2 for numerator (\d+) = \[([\d.]+), ([\d.]+)\]", block)}
        rows = [data[t] for t in positive_pairs(block)]
    return [(Decimal(lo), Decimal(hi)) for lo, hi in rows]


def check_mixed(block):
    for label, lo, hi in [(r"b\[1\]", "0.01931262", "0.01931263"),
                          (r"C\[1,1\]", "0.00001225302", "0.00001225303")]:
        record = re.search(label + r" = \[([\d.]+), ([\d.]+)\]", block)
        require(Decimal(lo) < Decimal(record[1]) <= Decimal(record[2]) < Decimal(hi),
                "Mixed coefficient " + label)
        require(lo in (TEX / "actions.tex").read_text() and
                hi in (TEX / "actions.tex").read_text(), "Printed bounds " + label)
    for kind, value in (("pure", "285.678992823588"), ("mixed", "259.684662933446")):
        record = re.search(kind + r" norm coefficient = \[([\d.]+), ([\d.]+)\]", block)
        require(value in (TEX / "verification.tex").read_text(), kind + " estimate")
        require(all(abs(Decimal(t) - Decimal(value)) < Decimal("1e-12")
                    for t in record.groups()), kind + " enclosure")
        print("N=147", kind, "limit in", record[1], "to", record[2])


def index_records():
    """Bind each printed quantity to a frequency key and an exact source line."""
    indexed = {}
    source = (TEX / "verification.tex").read_text()
    coarse = re.findall(r"([\d.]+)<\\delta_\{p\((\d+),(\d+)\)\}<([\d.]+)", source)
    require([(int(k), int(l)) for _, k, l, _ in coarse] == [(70, 53), (77, 45)],
            "Expected the two printed normalized responses at N=11419")
    labels = {(70, 53): "a", (77, 45): "d"}
    with (LOG / "doubles.tsv").open(newline="") as f:
        for row in DictReader(f, delimiter="\t"):
            n, k, l, p, t = (int(row[x]) for x in ("N", "k", "l", "P", "2P"))
            require(k > l > 0 and k*k+k*l+l*l == n, (n, k, l))
            require(p == (2*k+l)*(k-l)*(k+2*l) and t == 2*p, (n, k, l, p, t))
            require(row["quantity"] == ("delta" if n == 11419 else "|Gamma|^2"), n)
            filename = row["record"]
            require(filename in ("coefficients.txt", "uniform-gap.txt", "cycles.txt",
                                 "projections.txt"), filename)
            lines = (LOG / filename).read_text().splitlines()
            line_no = int(row["line"])
            require(1 <= line_no <= len(lines), (filename, line_no))
            line = lines[line_no-1].strip()
            lo, hi = row["lo"], row["hi"]
            require(line.endswith(f"[{lo}, {hi}]"), (filename, line_no))
            if n == 11419:
                symbol = labels[k, l]
                require(line.startswith(symbol + " = "), (k, l, symbol))
                a, _, _, b = next(x for x in coarse if x[1:3] == (str(k), str(l)))
                require(Decimal(a) < Decimal(lo) <= Decimal(hi) < Decimal(b), (k, l))
                print(f"N={n} ({k},{l}) P={p} 2P={t} {filename}:{line_no} "
                      f"{symbol} = delta, inside ({a}, {b}).")
            elif n == 93:
                require(line.startswith("N=93:") and (k, l, t) == (7, 4, 1620), line)
            elif n == 447811:
                require(line.startswith(f"doubled numerator {t} |Gamma|^2 "), line)
            else:
                require(line.startswith(f"|Gamma|^2 for numerator {t} = "), line)
            entries = indexed.setdefault(n, {})
            require(t not in entries, (n, t))
            entries[t] = (filename, Decimal(lo), Decimal(hi))
    require(sum(map(len, indexed.values())) == 33, "Index must have 33 distinct rows")
    return indexed


def main():
    original = (LOG / "REUSED.sha256").read_text().splitlines()
    require(len(original) == 10, "Expected five programs and five logs")
    for line in original:
        digest, name = line.split("  ", 1)
        require(sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    print("All five programs and all five records match the original SHA-256 subset.")
    logs = {"coefficients": log_blocks(load_log("coefficients")),
            "uniform-gap": log_blocks(load_log("uniform-gap")),
            "cycles": log_blocks(load_log("cycles"))}
    proj = load_log("projections")
    load_log("arithmetic")
    table = get_table()
    intro = (TEX / "introduction.tex").read_text().split(r"\label{cor:independent}")[1]
    integers = re.search(r"\\\[\s*N=(.*?)\\\]", intro.split(r"\end{corollary}")[0], re.S)[1]
    intro_ns = [int(x) for x in re.findall(r"\d+", integers)]
    indexed = index_records()
    require(sorted(table) == intro_ns == sorted(indexed) and len(table) == 12,
            "Table, index and corollary")
    total = 0
    print("N  method  count  quantity  table-bound  smallest-saved-lower-endpoint  record")
    for n, (count, method, threshold) in sorted(table.items()):
        if n in (93, 447811):
            log, block = "projections", proj
        else:
            log = ("cycles" if n in (40719, 714717675) else
                   "uniform-gap" if n == 11419 else "coefficients")
            block = logs[log][n]
            require(len(positive_pairs(block)) == count, f"Frequency list at {n}")
        require(method == ("M" if log in ("coefficients", "uniform-gap") else "R"),
                f"Method at {n}")
        data = get_endpoints(block, n)
        require(sorted(indexed[n].values()) == sorted((log + ".txt", lo, hi)
                                                     for lo, hi in data), n)
        if log != "projections":
            require(sorted(indexed[n]) == positive_pairs(block), (n, "doubled numerators"))
        require(len(data) == count and all(0 < threshold < lo <= hi for lo, hi in data),
                f"Bound or multiplicity at {n}")
        total += count
        print(n, method, count, "delta" if n == 11419 else "|Gamma|^2",
              threshold, min(lo for lo, _ in data), log + ".txt")
    require(total == 33, total)
    print(f"{total} positive doubles counted by length at {len(table)} lengths.")
    check_mixed(logs["coefficients"][147])
    print("PASS (comparison against the recorded intervals only)")


if __name__ == "__main__":
    main()
