module

public import DisjointUnions.Stars.Main
public import DisjointUnions.Compare

/-!
# The star bound: every larger `n`, the comparison with Taylor, and subspaces of `𝔽₂ⁿ`

* `DUStar.disjoint_unions_stars`: the bound `T_{2(t-2)}(6·r·r!)` for every `n` that is at least as
  large.
* `DUStar.star_lt_taylor`: it is smaller than Taylor's bound for `t, r ≥ 2`.
* `DUStar.subspace`: for `n ≥ T_{2(t-2)}(6·k·k!)`, every `k`-colouring of `𝔽₂ⁿ` has a
  `t`-dimensional subspace whose nonzero vectors all have one colour.
-/

@[expose] public section

open Finset

namespace DUStar

theorem disjoint_unions_stars (t r n : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) ≤ n)
    (χ : Finset (Fin n) → Fin r) :
    ∃ D : Fin t → Finset (Fin n), (∀ i, (D i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ c, ∀ J : Finset (Fin t), J.Nonempty → χ (J.biUnion D) = c := by
  obtain ⟨D, h1, h2, c, h3⟩ :=
    disjoint_unions_tower t r ht hr (fun S => χ (S.map (Fin.castLEEmb hn)))
  refine ⟨fun i => (D i).map (Fin.castLEEmb hn), fun i => (h1 i).map, fun i j hij => ?_, c,
    fun J hJ => ?_⟩
  · exact (Finset.disjoint_map _).mpr (h2 i j hij)
  · rw [← h3 J hJ]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, y, hy, rfl⟩; exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩; exact ⟨i, hi, y, hy, rfl⟩

lemma add_four_le_three_pow (x : ℕ) (hx : 2 ≤ x) : x + 4 ≤ 3 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

/-- The star bound is below Taylor's bound for all `t, r ≥ 2`. -/
theorem star_lt_taylor (t r : ℕ) (ht : 2 ≤ t) (hr : 2 ≤ r) :
    (fun y => 2 ^ y)^[2 * (t - 2)] (6 * r * r.factorial) < DisjointUnions.taylor r t := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 2 := ⟨t - 2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 2 := ⟨r - 2, by omega⟩
  have e2 : (c + 2) * (a + 2 - 1) = a + (((c + 1) * a + c + 1) + 1) := by
    rw [show a + 2 - 1 = a + 1 by omega]; ring
  have h := DisjointUnions.tw_two_mul a (6 * (c + 2) * (c + 2).factorial)
  rw [DisjointUnions.tw] at h
  rw [show a + 2 - 2 = a by omega, h, DisjointUnions.taylor, e2, Function.iterate_add_apply]
  apply DisjointUnions.iter_lt (c + 2) 3 (by omega) (by norm_num)
  rw [Function.iterate_succ_apply']
  set x := (fun y => (c + 2) ^ 3 ^ y)^[(c + 1) * a + c + 1] 1 with hx
  have hxr : c + 2 ≤ x := by
    rw [hx, Function.iterate_succ_apply']
    exact Nat.le_self_pow (by positivity) _
  calc 6 * (c + 2) * (c + 2).factorial
      < (c + 2) ^ 3 * (c + 2) * (c + 2) ^ (c + 2) := by
        have h1 : 6 < (c + 2) ^ 3 := lt_of_lt_of_le (by norm_num : 6 < 2 ^ 3)
          (Nat.pow_le_pow_left (by omega) 3)
        have h2 := Nat.factorial_le_pow (c + 2)
        have h3 : 0 < (c + 2).factorial := Nat.factorial_pos _
        calc 6 * (c + 2) * (c + 2).factorial
            < (c + 2) ^ 3 * (c + 2) * (c + 2).factorial :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by omega)) h3
          _ ≤ _ := Nat.mul_le_mul_left _ h2
    _ = (c + 2) ^ (c + 2 + 4) := by ring
    _ ≤ (c + 2) ^ 3 ^ x := Nat.pow_le_pow_right (by omega)
        ((add_four_le_three_pow _ (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hxr))

/-- the indicator vector of a set -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 := fun x => if x ∈ S then 1 else 0

lemma sum_indVec {t n : ℕ} (D : Fin t → Finset (Fin n)) (hD : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (a : Fin t → ZMod 2) :
    ∑ i, a i • indVec (D i) = indVec ((univ.filter fun i => a i ≠ 0).biUnion D) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, indVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := h
    have huniq : ∀ j, x ∈ D j → j = i := fun j hj => by
      by_contra hne
      exact Finset.disjoint_left.mp (hD j i hne) hj hi
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (huniq j h)) (by simp), ite_eq_left hi]
    by_cases ha : a i = 0
    · rw [ite_eq_right, ha]
      rintro ⟨j, hj, hxj⟩
      exact hj (huniq j hxj ▸ ha)
    · rw [ite_eq_left ⟨i, ha, hi⟩]
      exact (Fin.exists_fin_two.mp ⟨a i, rfl⟩).elim (fun h => absurd h ha) id
  · push Not at h
    rw [ite_eq_right (fun ⟨j, _, hj⟩ => h j hj), Finset.sum_eq_zero fun j _ => ite_eq_right (h j)]

/-- **Monochromatic subspaces of `𝔽₂ⁿ`.** -/
theorem subspace (t k n : ℕ) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : (fun y => 2 ^ y)^[2 * (t - 2)] (6 * k * k.factorial) ≤ n)
    (χ : (Fin n → ZMod 2) → Fin k) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) W = t ∧
      ∃ c, ∀ w ∈ W, w ≠ 0 → χ w = c := by
  obtain ⟨D, h1, h2, c, h3⟩ := disjoint_unions_stars t k n ht hk hn (fun S => χ (indVec S))
  have hli : LinearIndependent (ZMod 2) fun i => indVec (D i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    by_contra hi
    obtain ⟨x, hx⟩ := h1 i
    have := congrFun ((sum_indVec D h2 a).symm.trans ha) x
    simp only [indVec, Pi.zero_apply] at this
    rw [ite_eq_left (Finset.mem_biUnion.mpr ⟨i, by simpa using hi, hx⟩)] at this
    exact one_ne_zero this
  refine ⟨Submodule.span (ZMod 2) (Set.range fun i => indVec (D i)), ?_, c, fun w hw hw0 => ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
    rw [sum_indVec D h2 a] at hw0 ⊢
    refine h3 _ (Finset.nonempty_iff_ne_empty.mpr fun he => hw0 ?_)
    rw [he]; funext x; simp [indVec]

end DUStar
