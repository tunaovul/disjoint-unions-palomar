module

public import DisjointUnions.Stars.Stmt

/-!
# The pigeonhole step: the two-scale lemma implies the abstract star theorem
-/

@[expose] public section

open Finset

namespace DUStar

open Classical in
lemma pg_mu_true (n : ℕ) (p : ℝ) : mu n p (fun _ => True) = 1 := by
  simp [mu, sum_pw_one (sum_bern p)]

open Classical in
lemma pg_mu_union {n : ℕ} {p : ℝ} {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin n) → Prop)
    (H : Finset (Fin n) → Prop) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h : ∀ A, H A → A = ∅ ∨ ∃ c ∈ s, F c A) :
    mu n p H ≤ mu n p (fun A => A = ∅) + ∑ c ∈ s, mu n p (F c) := by
  unfold mu
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pw_nonneg (bern_nonneg hp0 hp1) z)
  have hs : (0 : ℝ) ≤ ∑ c ∈ s, if F c (supp z) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg (by intros; split_ifs <;> norm_num)
  by_cases hH : H (supp z)
  · rw [ite_eq_left hH]
    rcases h _ hH with h0 | ⟨c, hc, hF⟩
    · rw [ite_eq_left h0]; linarith
    · have h1 : (1 : ℝ) ≤ ∑ c ∈ s, if F c (supp z) then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if F c (supp z) then (1 : ℝ) else 0 := (ite_eq_left hF).symm
          _ ≤ _ := Finset.single_le_sum (f := fun c => if F c (supp z) then (1 : ℝ) else 0)
            (by intros; split_ifs <;> norm_num) hc
      split_ifs <;> linarith
  · rw [ite_eq_right hH]
    split_ifs <;> linarith

lemma pg_mu_empty (n : ℕ) (p : ℝ) : mu n p (fun A => A = ∅) = (1 - p) ^ n := by
  unfold mu
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [supp, pw, bern]
  · intro z _ hz
    have : supp z ≠ ∅ := by
      intro h
      apply hz
      funext i
      by_contra hi
      have hm : i ∈ supp z := by simpa [supp] using hi
      rw [h] at hm
      simp at hm
    simp [this]
  · simp

lemma pg_mu_empty_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mu n p (fun A => A = ∅) ≤ 1 / (1 + n * p) := by
  rw [pg_mu_empty, le_div_iff₀ (by positivity)]
  calc (1 - p) ^ n * (1 + n * p) ≤ (1 - p) ^ n * (1 + p) ^ n :=
        mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n)
          (pow_nonneg (by linarith) n)
    _ = ((1 - p) * (1 + p)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- the nonempty sets of colour `c` -/
def pg_F {n r : ℕ} (χ : Finset (Fin n) → Fin r) (c : Fin r) (A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ χ A = c

theorem star_abstract (h2 : TwoScaleStatement) : StarAbstractStatement := by
  classical
  intro n m r τ ε L hr hτ hτm hε hεm hε4 hrτ hnε h1 hA hB hCc hDd hE χ
  obtain ⟨C, hCmem⟩ : ∃ C : ℕ → Finset (Fin r), ∀ k c, c ∈ C k ↔
      ∃ p, ε (k + 1) ≤ p ∧ p ≤ 1 / 4 ∧ τ k ≤ mu n p (pg_F χ c) :=
    ⟨fun k => univ.filter fun c => ∃ p, ε (k + 1) ≤ p ∧ p ≤ 1 / 4 ∧ τ k ≤ mu n p (pg_F χ c),
      by simp⟩
  have hεtop : ∀ d j, 1 ≤ j → j + d = r + 1 → ε j ≤ ε (r + 1) := by
    intro d
    induction d with
    | zero => intro j _ h; rw [show j = r + 1 by omega]
    | succ d ih =>
      intro j hj h
      exact (hεm j hj (by omega)).trans (ih (j + 1) (by omega) (by omega))
  have hnest : ∀ k, k < r → C (k + 1) ⊆ C k := by
    intro k hk c hc
    rw [hCmem] at hc ⊢
    obtain ⟨p, a, b, c'⟩ := hc
    exact ⟨p, (hεm (k + 1) (by omega) (by omega)).trans a, b, (hτm k hk).trans c'⟩
  have hne : (C r).Nonempty := by
    have hp0 := (hε (r + 1)).le
    have hp1 : ε (r + 1) ≤ 1 := by linarith
    have hu := pg_mu_union (n := n) (p := ε (r + 1)) univ (pg_F χ) (fun _ => True) hp0 hp1
      (by
        intro A _
        rcases A.eq_empty_or_nonempty with h | h
        · exact Or.inl h
        · exact Or.inr ⟨χ A, mem_univ _, h, rfl⟩)
    rw [pg_mu_true] at hu
    have he := pg_mu_empty_le n hp0 hp1
    have hhalf : 1 / (1 + (n : ℝ) * ε (r + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum : ∑ _c : Fin r, τ r ≤ ∑ c : Fin r, mu n (ε (r + 1)) (pg_F χ c) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le
      (⟨⟨0, hr⟩, mem_univ _⟩ : (univ : Finset (Fin r)).Nonempty) hsum
    exact ⟨c, (hCmem r c).2 ⟨_, le_rfl, hε4, hc⟩⟩
  have hpig : ∃ j, j < r ∧ C (j + 1) = C j := by
    by_contra hno
    push Not at hno
    have hcard : ∀ j, j ≤ r → (C j).card + j ≤ (C 0).card := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have := ih (by omega)
        have hlt := Finset.card_lt_card
          (lt_of_le_of_ne (hnest j (by omega)) (hno j (by omega)))
        omega
    have h1 := hcard r le_rfl
    have h2 := hne.card_pos
    have h3 : (C 0).card ≤ r := by simpa using Finset.card_le_univ (C 0)
    omega
  obtain ⟨j, hj, hEq⟩ := hpig
  have hk1 : 1 ≤ j + 1 := by omega
  have hkr : j + 1 ≤ r := by omega
  have hτk := hτ (j + 1) hkr
  have hτj := hτ j (by omega)
  have hεj2 : ε (j + 1 + 1) ≤ 1 / 4 :=
    (hεtop (r - (j + 1)) (j + 1 + 1) (by omega) (by omega)).trans hε4
  have hw : ∀ c, ∃ P, ε (j + 1 + 1) ≤ P ∧ P ≤ 1 / 4 ∧
      τ (j + 1) ≤ mu n P (if c ∈ C (j + 1) then pg_F χ c else fun _ => True) := by
    intro c
    by_cases hc : c ∈ C (j + 1)
    · obtain ⟨p, a, b, d⟩ := (hCmem _ _).1 hc
      exact ⟨p, a, b, by rw [ite_eq_left hc]; exact d⟩
    · exact ⟨ε (j + 1 + 1), le_rfl, hεj2, by rw [ite_eq_right hc, pg_mu_true]; exact hτk.2⟩
  choose P hP1 hP2 hP3 using hw
  have h1' := h1 (j + 1) hk1 hkr
  have hE' := hE (j + 1) hk1 hkr
  simp only [Nat.add_sub_cancel] at h1' hE'
  obtain ⟨D, x, hD, hxD, hH, hG⟩ := h2 n m (L (j + 1)) r (ε (j + 1)) (ε (j + 1 + 1)) (τ (j + 1))
    (hε _) hτk.1 hτk.2 (hε _) (hA _ hk1 hkr) (hB _ hk1 hkr) (hCc _ hk1 hkr) (hDd _ hk1 hkr)
    P (fun c => ⟨hP1 c, hP2 c⟩)
    (fun c => if c ∈ C (j + 1) then pg_F χ c else fun _ => True) hP3
    (fun A => ¬ ∃ c ∈ C (j + 1), pg_F χ c A)
    (by rintro ⟨c, _, h, _⟩; simp at h)
    (by
      intro b hb1 hb2
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      have hbm : (b : ℝ) ≤ m * L (j + 1) := by exact_mod_cast hb2
      have hεp := hε (j + 1)
      have hp_lo : ε (j + 1) ≤ b * ε (j + 1) := by nlinarith
      have hp_hi : b * ε (j + 1) ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right hbm hεp.le).trans (hA _ hk1 hkr)
      have hp0 : 0 ≤ b * ε (j + 1) := by linarith
      have hp1 : b * ε (j + 1) ≤ 1 := by linarith
      have hu := pg_mu_union (n := n) (p := b * ε (j + 1)) (univ.filter (· ∉ C (j + 1)))
        (pg_F χ) (fun A => ¬ ∃ c ∈ C (j + 1), pg_F χ c A) hp0 hp1
        (by
          intro A hA'
          rcases A.eq_empty_or_nonempty with h | h
          · exact Or.inl h
          · refine Or.inr ⟨χ A, ?_, h, rfl⟩
            rw [mem_filter]
            exact ⟨mem_univ _, fun hc => hA' ⟨χ A, hc, h, rfl⟩⟩)
      have hsmall : ∀ c ∈ univ.filter (· ∉ C (j + 1)),
          mu n (b * ε (j + 1)) (pg_F χ c) ≤ τ j := by
        intro c hc
        rw [mem_filter] at hc
        by_contra hlt
        push Not at hlt
        apply hc.2
        rw [hEq]
        exact (hCmem j c).2 ⟨_, hp_lo, hp_hi, hlt.le⟩
      have hsum : ∑ c ∈ univ.filter (· ∉ C (j + 1)), mu n (b * ε (j + 1)) (pg_F χ c)
          ≤ r * τ j := by
        calc _ ≤ ∑ _c ∈ univ.filter (· ∉ C (j + 1)), τ j := Finset.sum_le_sum hsmall
          _ = ((univ.filter (· ∉ C (j + 1))).card : ℝ) * τ j := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ r * τ j := by
            apply mul_le_mul_of_nonneg_right _ hτj.1.le
            have : (univ.filter (· ∉ C (j + 1))).card ≤ r := by
              simpa using Finset.card_le_univ (univ.filter (· ∉ C (j + 1)))
            exact_mod_cast this
      have hemp : mu n (b * ε (j + 1)) (fun A => A = ∅) ≤ τ j := by
        refine (pg_mu_empty_le n hp0 hp1).trans ?_
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ (n : ℝ) * (b * ε (j + 1) - ε (j + 1)) * τ j :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hp_lo)) hτj.1.le
        nlinarith
      calc _ ≤ ((r : ℝ) + 1) * τ j * 2 ^ (m + 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := hE')
  refine ⟨D, ?_, hD, ?_⟩
  · intro i
    have := hH {i} (singleton_nonempty i)
    rw [Finset.singleton_biUnion] at this
    obtain ⟨c, _, h, _⟩ := not_not.1 this
    exact h
  · intro J hJ
    obtain ⟨c, hc, hne', hχ⟩ := not_not.1 (hH J hJ)
    have hG' : ∀ J' : Finset (Fin m), pg_F χ c (x c ∪ J'.biUnion D) := by
      intro J'
      have := hG c J'
      rwa [ite_eq_left hc] at this
    have h0 := hG' ∅
    rw [Finset.biUnion_empty, Finset.union_empty] at h0
    exact ⟨x c, h0.1, hxD c, h0.2.trans hχ.symm, fun J' _ => (hG' J').2.trans hχ.symm⟩

end DUStar
