module

public import DisjointUnions

/-!
# Two upper bounds for the disjoint unions theorem: proofs

The proof development is in `DisjointUnions/`. Each theorem below has the same statement as in
`Challenge.lean` and is proved by a theorem of the development:

* `star_bound` by `DUStar.disjoint_unions_stars` (`DisjointUnions/Stars/Corollaries.lean`),
* `star_bound_lt_taylor` by `DUStar.star_lt_taylor` (same file),
* `short_bound` by `DisjointUnions.disjoint_unions` (`DisjointUnions/Main.lean`),
* `short_bound_lt_taylor` by `DisjointUnions.new_lt_taylor` (`DisjointUnions/Compare.lean`),
* `subspace_bound` by `DUStar.subspace` (`DisjointUnions/Stars/Corollaries.lean`).

The development states the short bound with `DisjointUnions.tw h x`, defined as
`(fun y => 2 ^ y)^[h] x`, and Taylor's bound with `DisjointUnions.taylor r t`, defined as
`(fun y => r ^ (3 ^ y))^[r * (t - 1)] 1`. The statements below write these out, and the
definitions unfold to them.

Comparator checks that each theorem has the same type here as in `Challenge.lean` and that the
proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace DisjointUnionsBounds

/-- The star bound. See `Challenge.lean`. -/
theorem star_bound (t r n : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) ≤ n)
    (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c :=
  DUStar.disjoint_unions_stars t r n ht hr hn χ

/-- The star bound is below Taylor's bound. See `Challenge.lean`. -/
theorem star_bound_lt_taylor (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) <
      (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1 :=
  DUStar.star_lt_taylor t r ht hr

/-- The short bound. See `Challenge.lean`. -/
theorem short_bound (t r n : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 ≤ n) (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c :=
  DisjointUnions.disjoint_unions t r n ht hr hn χ

/-- The short bound is below Taylor's bound. See `Challenge.lean`. -/
theorem short_bound_lt_taylor (t r : ℕ) (ht : 3 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 < (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1 :=
  DisjointUnions.new_lt_taylor t r ht hr

/-- Monochromatic subspaces of `𝔽₂ⁿ`. See `Challenge.lean`. -/
theorem subspace_bound (t k n : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * k * k.factorial) ≤ n)
    (χ : (Fin n → ZMod 2) → Fin k) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W = t ∧
      ∃ c, ∀ w ∈ W, w ≠ 0 → χ w = c :=
  DUStar.subspace t k n ht hk hn χ

end DisjointUnionsBounds
