module

public import DisjointUnions.Stars.TwoScale
public import DisjointUnions.Stars.Pigeon
public import DisjointUnions.Stars.Tower

/-!
# The disjoint unions theorem with a tower whose height does not depend on the number of colours

Main results (write-up: `PROOF_STARS.md`).

* `DUStar.stars` (Theorem 1, with `Nreq m r = 4^(r+1) · r · (3·r·2^m)^r + 2` in place of
  `(8·r·2^m)^r`): if `n ≥ 2 ^ Nreq m r`, every `r`-colouring of the subsets of `Fin n` has a
  system of `m` nonempty pairwise disjoint sets such that every colour occurring on its nonempty
  unions has a star over the system.
* `DUStar.disjoint_unions_tower` (Theorem 2): for `t ≥ 2`, `r ≥ 2` and
  `n = T_{2(t-2)}(6·r·r!)`, every `r`-colouring of the subsets of `Fin n` has `t` nonempty
  pairwise disjoint sets all of whose nonempty unions have one colour.
-/

@[expose] public section

open Finset

namespace DUStar

theorem star_abstract' : StarAbstractStatement := star_abstract two_scale

/-- Theorem 1 (stars). -/
theorem stars (m r n : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hn : 2 ^ (4 ^ (r + 1) * (r * (3 * 2 ^ m * r) ^ r) + 2) ≤ n)
    (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin m → Finset (Fin n), (∀ i, (D i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∀ J : Finset (Fin m), J.Nonempty → ∃ x : Finset (Fin n), x.Nonempty ∧
        (∀ j, Disjoint x (D j)) ∧ χ x = χ (J.biUnion D) ∧
        ∀ J' : Finset (Fin m), J'.Nonempty → χ (x ∪ J'.biUnion D) = χ (J.biUnion D) :=
  star_thm star_abstract' m r n hm hr hn χ

/-- Theorem 2: `U(t, r) ≤ T_{2(t-2)}(6 r r!)`, where `T_0(x) = x`, `T_{h+1}(x) = 2 ^ T_h(x)`. -/
theorem disjoint_unions_tower (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (χ : Finset (Fin ((fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial))) → Fin r) :
    ∃ D : Fin t → Finset (Fin ((fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial))),
      (∀ i, (D i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c : Fin r, ∀ J : Finset (Fin t), J.Nonempty → χ (J.biUnion D) = c :=
  tower star_abstract' t r ht hr χ

end DUStar
