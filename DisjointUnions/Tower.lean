module

public import DisjointUnions.Step

/-!
# The recursion and its tower bound

`G i j` is the bound for `U(i + 1, j + 1)` obtained from the base cases `U(1, r) = 1`,
`U(t, 1) = t` and `DU_step`.  `DU_G`: `DU (i+1) (j+1) (G i j)`.
`G_bound`: `4 * G i j + 4 * (j + 2) ≤ tw (2 (i + j)) 12`.
-/

@[expose] public section

open Finset

namespace DisjointUnions

def G : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i + 1, 0 => i + 2
  | i + 1, j + 1 =>
      ((j + 2) * (G (i + 1) j - 1) + 1) *
        bT (G i (j + 1)) ((j + 2) ^ ((j + 2) * 2 ^ (G (i + 1) j - 1)))

theorem DU_G : ∀ i j, DU (i + 1) (j + 1) (G i j) := by
  intro i
  induction i with
  | zero => intro j; rw [G]; exact DU_one_set _
  | succ i ihi =>
    intro j
    induction j with
    | zero => rw [G]; exact DU_one_colour (i + 2) 1 le_rfl
    | succ j ihj =>
      rw [G]
      exact DU_step (i + 2) (j + 2) _ _ (by omega) ihj (ihi (j + 1))

lemma bT_le : ∀ (m κ : ℕ), 3 ≤ κ → bT m κ ≤ 2 ^ m * κ ^ (4 ^ m) := by
  intro m
  induction m with
  | zero => intro κ h; simp only [bT, pow_zero, pow_one, one_mul]; omega
  | succ m ih =>
    intro κ h
    have ha : 3 * κ ≤ κ * κ := Nat.mul_le_mul_right κ h
    have hb : 3 * (κ * κ) ≤ κ * (κ * κ) := Nat.mul_le_mul_right _ h
    have h1 : (κ + 1) ^ 2 * κ ≤ κ ^ 4 := by
      have : (κ + 1) ^ 2 ≤ κ ^ 3 := by nlinarith
      calc (κ + 1) ^ 2 * κ ≤ κ ^ 3 * κ := Nat.mul_le_mul_right _ this
        _ = κ ^ 4 := by ring
    have h3 : 3 ≤ (κ + 1) ^ 2 * κ := by nlinarith
    have h2 := ih _ h3
    have h4 : ((κ + 1) ^ 2 * κ) ^ (4 ^ m) ≤ κ ^ (4 ^ (m + 1)) := by
      calc ((κ + 1) ^ 2 * κ) ^ (4 ^ m) ≤ (κ ^ 4) ^ (4 ^ m) := Nat.pow_le_pow_left h1 _
        _ = κ ^ (4 ^ (m + 1)) := by rw [← pow_mul, pow_succ, mul_comm]
    have h5 : κ + 1 ≤ κ ^ (4 ^ (m + 1)) := by
      calc κ + 1 ≤ κ ^ 2 := by nlinarith
        _ ≤ κ ^ (4 ^ (m + 1)) := Nat.pow_le_pow_right (by omega) (by
            calc 2 ≤ 4 ^ 1 := by norm_num
              _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    have h6 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    show (κ + 1) + bT m ((κ + 1) ^ 2 * κ) ≤ 2 ^ (m + 1) * κ ^ (4 ^ (m + 1))
    calc (κ + 1) + bT m ((κ + 1) ^ 2 * κ)
        ≤ κ ^ (4 ^ (m + 1)) + 2 ^ m * κ ^ (4 ^ (m + 1)) :=
          Nat.add_le_add h5 (le_trans h2 (Nat.mul_le_mul_left _ h4))
      _ ≤ 2 ^ m * κ ^ (4 ^ (m + 1)) + 2 ^ m * κ ^ (4 ^ (m + 1)) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = 2 ^ (m + 1) * κ ^ (4 ^ (m + 1)) := by ring

lemma step_arith (r L M T : ℕ) (hr : 2 ≤ r) (hx : L + 2 * M + 2 * r + 2 ≤ T) :
    4 * ((r * (L - 1) + 1) * bT M (r ^ (r * 2 ^ (L - 1)))) + 4 * (r + 1) ≤ 2 ^ (2 ^ T) := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = 2 * r + L + 2 * M := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = r ^ (r * 2 ^ (L - 1)) := ⟨_, rfl⟩
  rw [← hκ]
  have hr2 : r < 2 ^ r := Nat.lt_two_pow_self
  have hL2 : L < 2 ^ L := Nat.lt_two_pow_self
  have hκ3 : 3 ≤ κ := by
    have h1 : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
    have h2 : 2 * 1 ≤ r * 2 ^ (L - 1) := Nat.mul_le_mul hr h1
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
      _ ≤ r ^ (r * 2 ^ (L - 1)) := Nat.pow_le_pow_right (by omega) h2
      _ = κ := hκ.symm
  have hb := bT_le M κ hκ3
  have hpre : r * (L - 1) + 1 ≤ 2 ^ (r + L) := by
    have h1 : r * (L - 1) ≤ r * L := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (r + 1) * (L + 1) ≤ 2 ^ r * 2 ^ L := Nat.mul_le_mul hr2 hL2
    rw [pow_add]; nlinarith
  have hκpow : κ ^ (4 ^ M) ≤ 2 ^ (2 ^ x) := by
    have e1 : r * (r * 2 ^ (L - 1) * 4 ^ M) ≤ 2 ^ x := by
      have a1 : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have a2 : (4 : ℕ) ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
      calc r * (r * 2 ^ (L - 1) * 4 ^ M) ≤ 2 ^ r * (2 ^ r * 2 ^ L * 2 ^ (2 * M)) := by
            rw [a2]
            exact Nat.mul_le_mul hr2.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr2.le a1))
        _ = 2 ^ x := by rw [hxdef, pow_add, pow_add]; ring
    calc κ ^ (4 ^ M) = r ^ (r * 2 ^ (L - 1) * 4 ^ M) := by rw [hκ, ← pow_mul]
      _ ≤ (2 ^ r) ^ (r * 2 ^ (L - 1) * 4 ^ M) := Nat.pow_le_pow_left hr2.le _
      _ = 2 ^ (r * (r * 2 ^ (L - 1) * 4 ^ M)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 ^ x) := Nat.pow_le_pow_right (by norm_num) e1
  have hx2 : x < 2 ^ x := Nat.lt_two_pow_self
  have hG : (r * (L - 1) + 1) * bT M κ ≤ 2 ^ (2 ^ (x + 1)) := by
    calc (r * (L - 1) + 1) * bT M κ ≤ 2 ^ (r + L) * (2 ^ M * 2 ^ (2 ^ x)) :=
          Nat.mul_le_mul hpre (le_trans hb (Nat.mul_le_mul_left _ hκpow))
      _ = 2 ^ (r + L + M + 2 ^ x) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ 2 ^ (2 ^ (x + 1)) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have hr1 : r + 1 ≤ 2 ^ (2 ^ (x + 1)) := by
    have h1 : x + 1 < 2 ^ (x + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (x + 1) < 2 ^ (2 ^ (x + 1)) := Nat.lt_two_pow_self
    omega
  have h3 : 3 ≤ 2 ^ (x + 1) := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 4 * ((r * (L - 1) + 1) * bT M κ) + 4 * (r + 1) ≤ 8 * 2 ^ (2 ^ (x + 1)) := by omega
    _ = 2 ^ (2 ^ (x + 1) + 3) := by rw [pow_add]; ring
    _ ≤ 2 ^ (2 ^ (x + 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ 2 (x + 1)]; omega)
    _ ≤ 2 ^ (2 ^ T) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma tw_lin : ∀ s : ℕ, 4 * s + 12 ≤ tw (2 * s) 12 := by
  intro s
  induction s with
  | zero => simp [tw]
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, tw_add_two]
    have h1 : tw (2 * s) 12 < 2 ^ tw (2 * s) 12 := Nat.lt_two_pow_self
    have h2 : 2 ^ (tw (2 * s) 12 + 1) ≤ 2 ^ 2 ^ tw (2 * s) 12 :=
      Nat.pow_le_pow_right (by norm_num) h1
    rw [pow_succ] at h2
    omega

theorem G_bound : ∀ i j, 4 * G i j + 4 * (j + 2) ≤ tw (2 * (i + j)) 12 := by
  intro i
  induction i with
  | zero =>
    intro j
    have := tw_lin j
    rw [G, Nat.zero_add]
    omega
  | succ i ihi =>
    intro j
    induction j with
    | zero =>
      have := tw_lin (i + 1)
      rw [G, Nat.add_zero]
      omega
    | succ j ihj =>
      have hM := ihi (j + 1)
      rw [show i + (j + 1) = i + 1 + j by ring] at hM
      rw [G, show 2 * (i + 1 + (j + 1)) = 2 * (i + 1 + j) + 2 by ring, tw_add_two,
        show 4 * (j + 1 + 2) = 4 * (j + 2 + 1) by ring]
      exact step_arith (j + 2) (G (i + 1) j) (G i (j + 1)) _ (by omega) (by omega)

end DisjointUnions
