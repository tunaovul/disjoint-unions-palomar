module

public import DisjointUnions.Stars.Stmt

/-!
# Explicit sizes for the star theorem

`star_thm`: the abstract star theorem instantiated with
`K = 3 * 2^m * r`, `T = r * K^r`, `τ k = 2^(-r K^(r-k))`, `L k = 2^(r K^(r+1-k))`,
`ε k = 2^(4^k T) / n`; it needs `n ≥ 2^(4^(r+1) T + 2)`.
-/

@[expose] public section

open Finset

namespace DUStar

/-- exponent needed for the star theorem -/
def Nreq (m r : ℕ) : ℕ := 4 ^ (r + 1) * (r * (3 * 2 ^ m * r) ^ r) + 2

lemma sz_key (a b c : ℕ) (h : a + c ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b * (1 / 2) ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : (2 : ℝ) ^ c * (1 / 2) ^ c = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ a ≤ 2 ^ a * 2 ^ d :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    _ = 2 ^ (a + c + d) * (1 / 2) ^ c := by
        rw [pow_add, pow_add]; linear_combination (-(2 : ℝ) ^ a * 2 ^ d) * h1

lemma sz_key2 (a b c : ℕ) (h : a + c ≤ b) : (2 : ℝ) ^ a * (1 / 2) ^ b ≤ (1 / 2) ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ a * (1 / 2) ^ (a + c + d) = (1 / 2) ^ c * (1 / 2) ^ d := by
        rw [pow_add, pow_add]; linear_combination ((1 / 2 : ℝ) ^ c * (1 / 2) ^ d) * h1
    _ ≤ (1 / 2) ^ c * 1 := by
        gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = (1 / 2) ^ c := mul_one _

lemma sz_half (r : ℕ) (hr : 1 ≤ r) : (r : ℝ) * (1 / 2) ^ r ≤ 1 / 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h1 : ((1 + s : ℕ) : ℝ) ≤ 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s)
    exact_mod_cast (by omega : 1 + s ≤ 2 ^ s)
  have h2 : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1 h3
  rw [pow_add]; linarith

lemma sz_X (N : ℝ) (hN : 0 < N) (m a w : ℕ) :
    (m : ℝ) * ((2 ^ a : ℕ) : ℝ) * (2 ^ w / N) ≤ 2 ^ (m + a + w) / N := by
  have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [pow_add, pow_add, ← mul_div_assoc]; push_cast
  gcongr

theorem star_thm (hA : StarAbstractStatement) (m r n : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hn : 2 ^ Nreq m r ≤ n) (χ : Finset (Fin n) → Fin r) : StarSys χ m := by
  have hNreq : Nreq m r = 4 ^ (r + 1) * (r * (3 * 2 ^ m * r) ^ r) + 2 := rfl
  have h2m : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hKdef : ∃ K, K = 3 * 2 ^ m * r := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := hKdef
  rw [← hK] at hNreq
  obtain ⟨T, hT⟩ : ∃ T, T = r * K ^ r := ⟨_, rfl⟩
  rw [← hT] at hNreq
  obtain ⟨W, hW⟩ : ∃ W, W = 4 ^ (r + 1) * T := ⟨_, rfl⟩
  rw [← hW] at hNreq
  have hnR : (2 : ℝ) ^ (W + 2) ≤ (n : ℝ) := by rw [hNreq] at hn; exact_mod_cast hn
  have hN : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hqr1 : 2 * 2 ^ m ≤ 2 ^ m * r := Nat.mul_comm 2 _ ▸ Nat.mul_le_mul_left _ hr
  have hqr2 : 2 * r ≤ 2 ^ m * r := Nat.mul_le_mul_right _ (by omega)
  have hK1 : K = 3 * (2 ^ m * r) := by rw [hK]; ring
  have hKpos : 0 < K := by omega
  have hKT : r * K ≤ T := by
    rw [hT]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) K)
  have hrK : 2 * K ≤ r * K := Nat.mul_le_mul_right _ hr
  have hT1 : 4 * r + 2 + m ≤ T := by omega
  have hr2 : r ≤ 2 ^ (r - 1) := by
    have := Nat.lt_two_pow_self (n := r - 1); omega
  have h12 : (12 : ℝ) * (r : ℝ) ^ 2 ≤ 2 ^ (2 * r + 2) := by
    have h : 12 * r ^ 2 ≤ 2 ^ (2 * r + 2) := by
      have e : 2 * r + 2 = (r - 1) * 2 + 4 := by omega
      rw [e, pow_add, pow_mul]
      nlinarith [Nat.pow_le_pow_left hr2 2]
    exact_mod_cast h
  have hr1 : ((r : ℝ) + 1) ≤ 2 ^ r := by
    have := Nat.lt_two_pow_self (n := r)
    exact_mod_cast (by omega : r + 1 ≤ 2 ^ r)
  have hm4 : (4 : ℝ) * m ≤ 2 ^ (2 + m) := by
    have : 4 * m ≤ 2 ^ (2 + m) := by rw [pow_add]; omega
    exact_mod_cast this
  have hfacts : ∀ k, 1 ≤ k → k ≤ r → ∃ a l w, r * K ^ (r - k) = a ∧ r * K ^ (r - (k - 1)) = l ∧
      r * K ^ (r + 1 - k) = l ∧ 4 ^ k * T = w ∧ 4 ^ (k + 1) * T = 4 * w ∧ l = K * a ∧ l ≤ T ∧
      r ≤ a ∧ 4 * T ≤ w ∧ 4 * w ≤ W := by
    intro k hk1 hkr
    refine ⟨_, _, _, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show r + 1 - k = r - (k - 1) by omega]
    · rw [pow_succ]; ring
    · rw [show r - (k - 1) = r - k + 1 by omega, pow_succ]; ring
    · rw [hT]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hKpos (by omega))
    · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hKpos)
    · exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4)
    · rw [hW, ← Nat.mul_assoc, ← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the box exponent
  have hbox : ∀ a, r ≤ a → r + m + 2 + (r * (a + 1) + 1) * 2 ^ m ≤ K * a := by
    intro a ha
    have h1 : 2 ^ m * r * 2 ≤ 2 ^ m * r * a := Nat.mul_le_mul_left _ (by omega)
    have e1 : (r * (a + 1) + 1) * 2 ^ m = 2 ^ m * r * a + 2 ^ m * r + 2 ^ m := by ring
    have e2 : K * a = 3 * (2 ^ m * r * a) := by rw [hK1]; ring
    omega
  have hpowB : ∀ a : ℕ, (1 / 2 * ((1 / 2 : ℝ) ^ a / 2) ^ r) ^ 2 ^ m =
      (1 / 2) ^ ((r * (a + 1) + 1) * 2 ^ m) := by
    intro a
    have e : (1 / 2 : ℝ) ^ a / 2 = (1 / 2) ^ (a + 1) := by rw [pow_succ]; ring
    rw [e, ← pow_mul, ← pow_succ', ← pow_mul, Nat.mul_comm r]
  have he : ∀ w : ℕ, (n : ℝ) * (2 ^ w / n) = 2 ^ w := by intro w; field_simp
  refine hA n m r (fun k => (1 / 2 : ℝ) ^ (r * K ^ (r - k))) (fun k => 2 ^ (4 ^ k * T) / n)
    (fun k => 2 ^ (r * K ^ (r + 1 - k))) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ χ
  · intro k _
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · intro k hk
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hKpos (by omega)))
  · intro k; positivity
  · intro k _ _
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))) hN.le
  · rw [← hW, div_le_iff₀ hN]
    rw [pow_add] at hnR; linarith
  · rw [Nat.sub_self, pow_zero, mul_one]
    exact sz_half r (by omega)
  · rw [he]; exact one_le_pow₀ (by norm_num)
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [he, hl, hw]
    have h1 := sz_key 0 w l (by omega)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ l := by positivity
    rw [pow_zero] at h1
    linarith
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [hl', hw]
    refine (sz_X n hN m l w).trans ?_
    rw [div_le_iff₀ hN]
    have h1 : (2 : ℝ) ^ (m + l + w + 2) ≤ 2 ^ (W + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h1; linarith
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [hl', hw, hw', ha]
    have e : (1 / 2 : ℝ) ^ a / 2 = (1 / 2) ^ (a + 1) := by rw [pow_succ]; ring
    rw [e, ← pow_mul]
    have h2ra : 2 * r * a ≤ T := by
      have h1 : 2 * r * a ≤ K * a := Nat.mul_le_mul_right _ (by omega)
      omega
    have key := sz_key (2 * r + 2 + (m + l + w)) (4 * w) ((a + 1) * (2 * r)) (by
      have : (a + 1) * (2 * r) = 2 * r * a + 2 * r := by ring
      omega)
    have hX0 : (0 : ℝ) ≤ (m : ℝ) * ((2 ^ l : ℕ) : ℝ) * (2 ^ w / n) := by positivity
    calc 12 * (r : ℝ) ^ 2 * ((m : ℝ) * ((2 ^ l : ℕ) : ℝ) * (2 ^ w / n))
        ≤ (2 : ℝ) ^ (2 * r + 2) * ((2 : ℝ) ^ (m + l + w) / (n : ℝ)) :=
          mul_le_mul h12 (sz_X n hN m l w) hX0 (by positivity)
      _ = (2 : ℝ) ^ (2 * r + 2 + (m + l + w)) / (n : ℝ) := by
          rw [pow_add (2 : ℝ) (2 * r + 2)]; ring
      _ ≤ ((2 : ℝ) ^ (4 * w) * (1 / 2) ^ ((a + 1) * (2 * r))) / (n : ℝ) :=
          div_le_div_of_nonneg_right key hN.le
      _ = _ := by ring
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [hl', hw, hw', ha, ← pow_mul]
    have haT : a ≤ T := by
      have : a ≤ K * a := Nat.le_mul_of_pos_left _ hKpos
      omega
    have key := sz_key (4 + (m + l + w) * 2) (4 * w) (a * 2) (by omega)
    have hX0 : (0 : ℝ) ≤ (m : ℝ) * ((2 ^ l : ℕ) : ℝ) * (2 ^ w / n) := by positivity
    calc 16 * (n : ℝ) * ((m : ℝ) * ((2 ^ l : ℕ) : ℝ) * (2 ^ w / n)) ^ 2
        ≤ 16 * (n : ℝ) * ((2 : ℝ) ^ (m + l + w) / (n : ℝ)) ^ 2 := by
          gcongr; exact sz_X n hN m l w
      _ = (2 : ℝ) ^ (4 + (m + l + w) * 2) / (n : ℝ) := by
          rw [pow_add (2 : ℝ) 4, pow_mul]; field_simp; norm_num
      _ ≤ ((2 : ℝ) ^ (4 * w) * (1 / 2) ^ (a * 2)) / (n : ℝ) :=
          div_le_div_of_nonneg_right key hN.le
      _ = _ := by ring
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [hl', ha, hpowB]
    have key := sz_key (2 + m) l ((r * (a + 1) + 1) * 2 ^ m) (by
      have := hbox a hra; omega)
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ ((r * (a + 1) + 1) * 2 ^ m) := by positivity
    push_cast
    linarith
  · intro k hk1 hkr
    obtain ⟨a, l, w, ha, hl, hl', hw, hw', hla, hlT, hra, hTw, hwW⟩ := hfacts k hk1 hkr
    rw [hl, ha, hpowB]
    have key := sz_key2 (r + (m + 2)) l ((r * (a + 1) + 1) * 2 ^ m) (by
      have := hbox a hra; omega)
    calc ((r : ℝ) + 1) * (1 / 2) ^ l * 2 ^ (m + 2)
        ≤ 2 ^ r * (1 / 2) ^ l * 2 ^ (m + 2) := by gcongr
      _ = 2 ^ (r + (m + 2)) * (1 / 2) ^ l := by rw [pow_add]; ring
      _ ≤ _ := key

end DUStar
