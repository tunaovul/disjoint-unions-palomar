module

public import DisjointUnions.Stars.Defs

/-!
# Disjoint unions, stars: the base case `t = 2` (Schur's argument) and monotonicity in `n`
-/

@[expose] public section

open Finset

namespace DUStar

/-- `schur r = ⌊e r!⌋`: `schur 0 = 1`, `schur (r+1) = (r+1) * schur r + 1` -/
def schur : ℕ → ℕ
  | 0 => 1
  | r + 1 => (r + 1) * schur r + 1

theorem schur_le (r : ℕ) (hr : 1 ≤ r) : schur r + 1 ≤ 3 * r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => simp [schur]
  | succ r hr ih =>
    have hf : 1 ≤ r.factorial := Nat.factorial_pos r
    simp only [schur, Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (r + 1) ih]

theorem hasU_mono {t r n n' : ℕ} (h : n ≤ n') (H : HasU t r n) : HasU t r n' := by
  intro χ
  obtain ⟨E, hne, hdis, c, hc⟩ := H (fun s => χ (s.map (Fin.castLEEmb h)))
  refine ⟨fun i => (E i).map (Fin.castLEEmb h), fun i => (hne i).map, ?_, c, ?_⟩
  · intro i j hij
    exact (Finset.disjoint_map _).mpr (hdis i j hij)
  · intro J hJ
    have : J.biUnion (fun i => (E i).map (Fin.castLEEmb h))
        = (J.biUnion E).map (Fin.castLEEmb h) := by
      ext x; simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨i, hi, y, hy, rfl⟩; exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
      · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩; exact ⟨i, hi, y, hy, rfl⟩
    rw [this]; exact hc J hJ

/-- Schur's triangle lemma: among `schur k + 1` vertices whose edges use `k` colours there is a
one-coloured triangle. -/
lemma exists_triangle {C : Type*} [DecidableEq C] (c : ℕ → ℕ → C) :
    ∀ (k : ℕ) (A : Finset C), A.card = k → ∀ V : Finset ℕ, schur k + 1 ≤ V.card →
      (∀ i ∈ V, ∀ j ∈ V, i < j → c i j ∈ A) →
      ∃ i j l, i ∈ V ∧ j ∈ V ∧ l ∈ V ∧ i < j ∧ j < l ∧ c i j = c j l ∧ c i l = c j l := by
  intro k
  induction k with
  | zero =>
    intro A hA V hV hcol
    simp only [schur] at hV
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    rw [Finset.card_eq_zero] at hA
    subst hA
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (hcol a ha b hb h) (Finset.notMem_empty _)
    · exact absurd (hcol b hb a ha h) (Finset.notMem_empty _)
  | succ k ih =>
    intro A hA V hV hcol
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    set v := V.min' hVne with hv
    have hvV : v ∈ V := Finset.min'_mem V hVne
    have hlt : ∀ w ∈ V.erase v, v < w := by
      intro w hw
      rw [Finset.mem_erase] at hw
      exact lt_of_le_of_ne (Finset.min'_le V w hw.2) (Ne.symm hw.1)
    have hcard : A.card * schur k < (V.erase v).card := by
      rw [Finset.card_erase_of_mem hvV, hA]
      simp only [schur] at hV
      omega
    obtain ⟨a, haA, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun w => c v w) (fun w hw => hcol v hvV w (Finset.mem_of_mem_erase hw) (hlt w hw))
      hcard
    set W := (V.erase v).filter (fun w => c v w = a) with hW
    have hWV : ∀ w ∈ W, w ∈ V := fun w hw =>
      Finset.mem_of_mem_erase (Finset.mem_filter.mp hw).1
    have hWa : ∀ w ∈ W, c v w = a := fun w hw => (Finset.mem_filter.mp hw).2
    have hWlt : ∀ w ∈ W, v < w := fun w hw => hlt w (Finset.mem_filter.mp hw).1
    by_cases hex : ∃ i ∈ W, ∃ j ∈ W, i < j ∧ c i j = a
    · obtain ⟨i, hi, j, hj, hij, hca⟩ := hex
      exact ⟨v, i, j, hvV, hWV i hi, hWV j hj, hWlt i hi, hij,
        by rw [hWa i hi, hca], by rw [hWa j hj, hca]⟩
    · push Not at hex
      obtain ⟨i, j, l, hi, hj, hl, h1, h2, h3, h4⟩ :=
        ih (A.erase a) (by rw [Finset.card_erase_of_mem haA, hA]; rfl) W (by omega)
          (fun i hi j hj hij => Finset.mem_erase.mpr
            ⟨hex i hi j hj hij, hcol i (hWV i hi) j (hWV j hj) hij⟩)
      exact ⟨i, j, l, hWV i hi, hWV j hj, hWV l hl, h1, h2, h3, h4⟩

lemma nonempty_cases : ∀ J : Finset (Fin 2), J.Nonempty → J = {0} ∨ J = {1} ∨ J = {0, 1} := by
  decide

theorem hasU_two (r : ℕ) : HasU 2 r (schur r) := by
  intro χ
  let I : ℕ → ℕ → Finset (Fin (schur r)) := fun i j => univ.filter fun x => i ≤ x.val ∧ x.val < j
  obtain ⟨i, j, l, hi, hj, hl, hij, hjl, h1, h2⟩ :=
    exists_triangle (fun i j => χ (I i j)) r univ (by simp) (range (schur r + 1)) (by simp)
      (fun _ _ _ _ _ => mem_univ _)
  simp only [mem_range] at hi hj hl
  have hU : I i j ∪ I j l = I i l := by
    ext x; simp only [I, mem_union, mem_filter, mem_univ, true_and]; omega
  refine ⟨![I i j, I j l], ?_, ?_, χ (I j l), ?_⟩
  · intro a
    fin_cases a
    · exact ⟨⟨i, by omega⟩, by simp [I, hij]⟩
    · exact ⟨⟨j, by omega⟩, by simp [I, hjl]⟩
  · have hd : Disjoint (I i j) (I j l) := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [I, mem_filter, mem_univ, true_and] at hx hx'; omega
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hd
    · exact hd.symm
    · exact absurd rfl hab
  · intro J hJ
    rcases nonempty_cases J hJ with rfl | rfl | rfl
    · simpa using h1
    · simp
    · have : ({0, 1} : Finset (Fin 2)).biUnion ![I i j, I j l] = I i l := by
        rw [← hU]; ext x; simp
      rw [this]; exact h2

end DUStar
