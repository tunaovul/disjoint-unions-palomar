module

public import DisjointUnions.Main
public import DisjointUnions.Compare
public import DisjointUnions.Stars.Corollaries

/-!
# Two bounds for the disjoint unions theorem

`tw h x` is a tower of `h` twos with `x` on top.

* `DisjointUnions.disjoint_unions`: for `t, r ≥ 1` and `n ≥ tw (2 * (t + r - 2)) 12`, every
  colouring `Finset (Fin n) → Fin r` has `t` pairwise disjoint nonempty sets all of whose nonempty
  unions have one colour.
* `DisjointUnions.new_lt_taylor`: for `t ≥ 3` and `r ≥ 2` the number `tw (2 * (t + r - 2)) 12` is
  smaller than the bound of A. D. Taylor, J. Combin. Theory Ser. A 30 (1981), Theorem 3.1.

* `DUStar.disjoint_unions_stars`: the same conclusion for `t, r ≥ 2` and
  `n ≥ T_{2(t-2)}(6 · r · r!)`, a tower whose height does not depend on `r`.
* `DUStar.star_lt_taylor`: this is smaller than Taylor's bound for `t, r ≥ 2`.
* `DUStar.subspace`: the corollary for monochromatic subspaces of `𝔽₂ⁿ`.

The proofs in words are in `PROOF_SHORT.md` and `PROOF_STARS.md`.
-/
