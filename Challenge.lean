module

public import Mathlib

/-!
# Two upper bounds for the disjoint unions theorem: statements

The disjoint unions theorem of R. L. Graham and B. L. Rothschild (1971): for all `t, r ≥ 1`
there is an `n` such that for every colouring of the subsets of an `n`-element set with `r`
colours there are `t` pairwise disjoint nonempty sets all of whose nonempty unions have the same
colour. Write `T_h(x)` for a tower of `h` twos with `x` on top: `T_0(x) = x` and
`T_{h+1}(x) = 2 ^ T_h(x)`. In Lean this is `(fun y => 2 ^ y)^[h] x`.

* `DisjointUnionsBounds.star_bound`: for `t, r ≥ 2` every `n ≥ T_{2(t-2)}(6 · r · r!)` works.
  The height of the tower does not depend on the number of colours.
* `DisjointUnionsBounds.star_bound_lt_taylor`: for `t, r ≥ 2` this is smaller than the bound of
  A. D. Taylor, *Bounds for the disjoint unions theorem*, J. Combin. Theory Ser. A 30 (1981),
  339–344, Theorem 3.1.
* `DisjointUnionsBounds.short_bound`: for `t, r ≥ 1` every `n ≥ T_{2(t+r-2)}(12)` works.
* `DisjointUnionsBounds.short_bound_lt_taylor`: for `t ≥ 3` and `r ≥ 2` this is also smaller
  than Taylor's bound.
* `DisjointUnionsBounds.subspace_bound`: for `t, k ≥ 2` and `n ≥ T_{2(t-2)}(6 · k · k!)`, every
  colouring of `𝔽₂ⁿ` with `k` colours has a `t`-dimensional subspace whose nonzero vectors all
  have the same colour.

## Conventions

* Only Mathlib notions are used. `f^[h]` is `Nat.iterate`, so `(fun y => 2 ^ y)^[h] x` is `x`
  for `h = 0` and `2 ^ ((fun y => 2 ^ y)^[h - 1] x)` otherwise. All numbers are natural numbers.
* Taylor's bound for `t` sets and `r` colours (Theorem 3.1) is the stack
  `r^(3^(r^(3^(… ^ (r^3)))))` with `2 r (t - 1)` entries, alternately `r` and `3`. It is written
  `(fun y => r ^ 3 ^ y)^[r * (t - 1)] 1`, where `r ^ 3 ^ y` is `r ^ (3 ^ y)`; for example
  `t = r = 2` gives `2 ^ 3 ^ 2 ^ 3`.
* The ground set is `Fin n`, and a colouring is any map `χ : Finset (Fin n) → Fin r`. It also
  gives a colour to the empty set, which plays no role, because the unions in the conclusion are
  unions of nonempty sets. `T.biUnion D` is the union of the sets `D i` with `i ∈ T`.
* The bounds are stated for every `n` at least as large as the tower, not only for the tower.
* `t - 2`, `t + r - 2` and `t - 1` are natural subtraction, harmless under the hypotheses.
* In `subspace_bound`, `𝔽₂ⁿ` is `Fin n → ZMod 2`, the subspace is a `Submodule (ZMod 2)` of it,
  and its dimension is `Module.finrank`.
-/

@[expose] public section

namespace DisjointUnionsBounds

/-- **The star bound.** For `t, r ≥ 2` and `n ≥ T_{2(t-2)}(6 · r · r!)`, every colouring of the
subsets of `Fin n` with `r` colours has `t` pairwise disjoint nonempty sets all of whose nonempty
unions have the same colour. -/
theorem star_bound (t r n : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) ≤ n)
    (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c := by
  sorry

/-- For `t, r ≥ 2` the star bound `T_{2(t-2)}(6 · r · r!)` is smaller than Taylor's bound, the
stack `r^(3^(r^(3^(… ^ (r^3)))))` with `2 r (t - 1)` entries. -/
theorem star_bound_lt_taylor (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) <
      (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1 := by
  sorry

/-- **The short bound.** For `t, r ≥ 1` and `n ≥ T_{2(t+r-2)}(12)`, every colouring of the
subsets of `Fin n` with `r` colours has `t` pairwise disjoint nonempty sets all of whose nonempty
unions have the same colour. -/
theorem short_bound (t r n : ℕ) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 ≤ n) (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ T : Finset (Fin t), T.Nonempty → χ (T.biUnion D) = c := by
  sorry

/-- For `t ≥ 3` and `r ≥ 2` the short bound `T_{2(t+r-2)}(12)` is smaller than Taylor's bound. -/
theorem short_bound_lt_taylor (t r : ℕ) (ht : 3 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t + r - 2)] 12 < (fun y => r ^ 3 ^ y)^[r * (t - 1)] 1 := by
  sorry

/-- **Monochromatic subspaces of `𝔽₂ⁿ`.** For `t, k ≥ 2` and `n ≥ T_{2(t-2)}(6 · k · k!)`, every
colouring of `𝔽₂ⁿ` with `k` colours has a `t`-dimensional subspace whose nonzero vectors all have
the same colour. -/
theorem subspace_bound (t k n : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * k * k.factorial) ≤ n)
    (χ : (Fin n → ZMod 2) → Fin k) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W = t ∧
      ∃ c, ∀ w ∈ W, w ≠ 0 → χ w = c := by
  sorry

end DisjointUnionsBounds
