module

public import DisjointUnions.Main

/-!
# The new bound against Taylor's, machine-checked

`taylor r t = (y ↦ r^(3^y))^[r (t-1)] 1` is Taylor's Theorem 3.1 bound for `t` sets and `r`
colours (alternating stack `r, 3, r, 3, …` with `2 r (t - 1)` entries).
`new_lt_taylor`: `tw (2 (t + r - 2)) 12 < taylor r t` for all `t ≥ 3`, `r ≥ 2`.
-/

@[expose] public section

namespace DisjointUnions

/-- Taylor's Theorem 3.1 bound for `t` disjoint sets and `r` colours: the alternating stack
`r^(3^(r^(3^…^3)))` with `2 r (t - 1)` entries. -/
def taylor (r t : ℕ) : ℕ := (fun y => r ^ (3 ^ y))^[r * (t - 1)] 1

example : taylor 2 2 = 2 ^ (3 ^ (2 ^ 3)) := by
  simp only [taylor, Function.iterate_succ_apply', Function.iterate_zero, id, pow_one]

lemma tw_two_mul (m x : ℕ) : tw (2 * m) x = (fun y => 2 ^ (2 ^ y))^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, tw_add_two, ih, Function.iterate_succ_apply']

/-- Level by level, a `2,2` double exponential stays strictly below an `r,s` one. -/
lemma iter_lt (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (m : ℕ) {x y : ℕ} (hxy : x < y) :
    (fun y => 2 ^ (2 ^ y))^[m] x < (fun y => r ^ (s ^ y))^[m] y := by
  induction m with
  | zero => exact hxy
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : 2 ^ ((fun y => 2 ^ (2 ^ y))^[m] x) < s ^ ((fun y => r ^ (s ^ y))^[m] y) :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) ih) (Nat.pow_le_pow_left hs _)
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) h1) (Nat.pow_le_pow_left hr _)

lemma taylor_iter_ge (r : ℕ) (hr : 2 ≤ r) (e : ℕ) (he : 1 ≤ e) :
    8 ≤ (fun y => r ^ (3 ^ y))^[e] 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have h1 : 1 ≤ (fun y => r ^ (3 ^ y))^[e'] 1 := by
    induction e' with
    | zero => simp
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact Nat.one_le_pow _ _ (by omega)
  have h3 : 3 ^ 1 ≤ 3 ^ ((fun y => r ^ (3 ^ y))^[e'] 1) :=
    Nat.pow_le_pow_right (by norm_num) h1
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ r ^ 3 := Nat.pow_le_pow_left hr 3
    _ ≤ r ^ (3 ^ ((fun y => r ^ (3 ^ y))^[e'] 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-- **The new bound is below Taylor's for all `t ≥ 3`, `r ≥ 2`.** -/
theorem new_lt_taylor (t r : ℕ) (ht : 3 ≤ t) (hr : 2 ≤ r) :
    tw (2 * (t + r - 2)) 12 < taylor r t := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 3 := ⟨t - 3, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, r = c + 2 := ⟨r - 2, by omega⟩
  have e1 : a + 3 + (c + 2) - 2 = (a + c + 2) + 1 := by omega
  have e2 : (c + 2) * (a + 3 - 1) = (a + c + 2) + (((c + 1) * (a + 1)) + 1) := by
    rw [show a + 3 - 1 = a + 2 by omega]; ring
  rw [e1, tw_two_mul, taylor, e2,
    Function.iterate_succ_apply (fun y => 2 ^ 2 ^ y) (a + c + 2) 12,
    Function.iterate_add_apply (fun y => (c + 2) ^ 3 ^ y) (a + c + 2) ((c + 1) * (a + 1) + 1) 1,
    Function.iterate_succ_apply' (fun y => (c + 2) ^ 3 ^ y) ((c + 1) * (a + 1)) 1]
  apply iter_lt (c + 2) 3 (by omega) (by norm_num)
  have h8 := taylor_iter_ge (c + 2) (by omega) ((c + 1) * (a + 1))
    (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)))
  have h12 : 2 ^ 12 < 3 ^ ((fun y => (c + 2) ^ 3 ^ y)^[(c + 1) * (a + 1)] 1) :=
    lt_of_lt_of_le (by norm_num : 2 ^ 12 < 3 ^ 8) (Nat.pow_le_pow_right (by norm_num) h8)
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) h12) (Nat.pow_le_pow_left (by omega) _)

end DisjointUnions
