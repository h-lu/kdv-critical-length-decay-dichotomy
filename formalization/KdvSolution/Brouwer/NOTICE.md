# Sources for the fixed point theorem

Scarf.lean, Ghost.lean, Color.lean, Grid.lean and Simplex.lean originate in
[OpenAI Math, revision 231fff3d](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Geometry/Convex/GeneralMahler/Brouwer)
under the [Apache License 2.0](LICENSE). The Lean 4.36 port adapted the modules,
imports and section headers. This version updates sibling imports and retains
the change notices. The proofs from `namespace OAI` are unchanged.

SectionFixedPoint.lean is an author-developed compact-section fixed-point lemma
originally developed for periodic fronts, reused here with module/import
adaptation. The original Lean development included in this KdV publication is
licensed Apache-2.0; the five upstream OpenAI modules retain their original
Apache-2.0 license and attribution.
