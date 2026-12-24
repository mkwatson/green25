module
public import Transfer.Cover
public import Mathlib.Tactic.GCongr

/-! Explicit budgets for one distance scale on the digit cube. -/
@[expose] public section
open Finset Real
namespace Transfer.Shell
noncomputable section
variable {t n d : ℕ}

/-- The base will be 2^n. There are between D and 16D digits. -/
structure Range (t n d : ℕ) : Prop where
  large : 4 ≤ t
  size : n = 2 ^ t
  low : 1024 * n ^ 2 * t ≤ d
  high : d ≤ 16384 * n ^ 2 * t

namespace Range

lemma pos (H : Range t n d) : 0 < n := by rw [H.size]; positivity

lemma small (H : Range t n d) : t < n := H.size ▸ Nat.lt_two_pow_self

lemma digits (H : Range t n d) : d ≤ 2 ^ (14 + 3 * t) := by
  apply H.high.trans
  calc
    _ ≤ 16384 * n ^ 2 * n := Nat.mul_le_mul_left _ H.small.le
    _ = 2 ^ (14 + 3 * t) := by
      rw [H.size, show 3 * t = t * 2 + t by omega, pow_add, pow_add, pow_mul]
      ring

lemma length (H : Range t n d) : log (((2 : ℝ) ^ n) ^ d + 1) ≤ 2 ^ (15 + 4 * t) := by
  have h : n * d + 1 ≤ 2 ^ (15 + 4 * t) := by
    have hd := Nat.mul_le_mul_left n H.digits
    have he : n * 2 ^ (14 + 3 * t) = 2 ^ (14 + 4 * t) := by
      rw [H.size, ← pow_add]; congr 1; omega
    rw [he] at hd
    rw [show 15 + 4 * t = 14 + 4 * t + 1 by omega, pow_succ]
    have : 0 < 2 ^ (14 + 4 * t) := by positivity
    omega
  rw [← pow_mul]
  have hs : (2 : ℝ) ^ (n * d) + 1 ≤ 2 ^ (n * d + 1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n * d)]
  calc
    _ ≤ log (2 ^ (n * d + 1)) := log_le_log (by positivity) hs
    _ ≤ ↑(n * d + 1 : ℕ) := by
      rw [log_pow]
      exact mul_le_of_le_one_right (by positivity)
          (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    _ ≤ _ := by exact_mod_cast h

lemma outer (H : Range t n d) : (1 + 1 / (n : ℝ)) ^ d ≤ 2 ^ (32768 * n * t) := by
  have hn := H.pos
  have hr : (d : ℝ) * (1 / n) ≤ ↑(16384 * n * t : ℕ) * (1 : ℝ) := by
    have hd : (d : ℝ) ≤ 16384 * (n : ℝ) ^ 2 * t := by exact_mod_cast H.high
    push_cast
    field_simp
    linarith
  calc
    _ ≤ exp (1 / (n : ℝ)) ^ d := pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp (1 / (n : ℝ))]) _
    _ ≤ exp 1 ^ (16384 * n * t) := by rw [← exp_nat_mul, ← exp_nat_mul]; exact exp_le_exp.mpr hr
    _ ≤ ((2 : ℝ) ^ 2) ^ (16384 * n * t) := pow_le_pow_left₀ (exp_pos _).le
      (by linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le (x := 1) (by simp))]) _
    _ = _ := by rw [← pow_mul]; congr 1; ring

lemma inner (H : Range t n d) : innerFactor (1 / (n : ℝ)) ^ d ≤ 1 / 2 ^ (32 * t) := by
  have hn := H.pos
  have hpos : 0 < 1 / (n : ℝ) := by positivity
  have hδ : 1 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤
      1 * n)
  let a := (1 / (n : ℝ)) ^ 2 / 32
  have h : innerFactor (1 / (n : ℝ)) ≤ exp (-a) := by
    change 1 - a ≤ exp (-a)
    linarith [add_one_le_exp (-a)]
  have hlow : ↑(32 * t : ℕ) * (1 : ℝ) ≤ (d : ℝ) * a := by
    have hd : 1024 * (n : ℝ) ^ 2 * t ≤ (d : ℝ) := by exact_mod_cast H.low
    unfold a
    push_cast
    field_simp
    linarith
  calc
    _ ≤ exp (-a) ^ d := pow_le_pow_left₀ (inner_pos hpos hδ).le h _
    _ = 1 / exp ((d : ℝ) * a) := by rw [← exp_nat_mul, mul_neg, exp_neg, one_div]
    _ ≤ 1 / 2 ^ (32 * t) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) (32 * t)).trans
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr hlow

lemma fees (H : Range t n d) :
    16 * (2 : ℝ) ^ (32768 * n * t) * log (((2 : ℝ) ^ n) ^ d + 1) ≤ 2 ^ (65536 * n * t) ∧
    40 * n * (8 * n) * (8 * (((2 : ℝ) ^ n) ^ d / 2 ^ (32 * t)) * log (((2 : ℝ) ^ n) ^ d + 1)) ≤
        ((2 : ℝ) ^ n) ^ d := by
  have ht := H.large
  have hn := H.pos
  constructor
  · apply (mul_le_mul_of_nonneg_left H.length (by positivity :
      (0 : ℝ) ≤ 16 * 2 ^ (32768 * n * t))).trans
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
    have h := Nat.le_mul_of_pos_left t hn
    apply pow_le_pow_right₀ (by norm_num)
    simp only [mul_assoc]
    omega
  · have h : 40 * (n : ℝ) * (8 * n) * (8 * 2 ^ (15 + 4 * t)) ≤ 2 ^ (32 * t) := by
      have he : (n : ℝ) = 2 ^ t := by exact_mod_cast H.size
      rw [he]
      calc
        (40 : ℝ) * 2 ^ t * (8 * 2 ^ t) * (8 * 2 ^ (15 + 4 * t)) ≤
            2 ^ 6 * 2 ^ t * (2 ^ 3 * 2 ^ t) * (2 ^ 3 * 2 ^ (15 + 4 * t)) := by gcongr <;> norm_num
        _ = 2 ^ (6 + t + (3 + t) + (3 + (15 + 4 * t))) := by simp only [pow_add]
        _ ≤ 2 ^ (32 * t) := pow_le_pow_right₀ (by norm_num)
            (by omega : 6 + t + (3 + t) + (3 + (15 + 4 * t)) ≤ 32 * t)
    calc
      _ ≤ 40 * (n : ℝ) * (8 * n) * (8 * (((2 : ℝ) ^ n) ^ d / 2 ^ (32 * t)) * 2 ^ (15 + 4 * t)) := by
        have := H.length
        gcongr
      _ = (40 * (n : ℝ) * (8 * n) * (8 * 2 ^ (15 + 4 * t))) * (((2 : ℝ) ^ n) ^ d / 2 ^ (32 *
          t)) := by ring
      _ ≤ 2 ^ (32 * t) * (((2 : ℝ) ^ n) ^ d / 2 ^ (32 * t)) := by gcongr
      _ = _ := mul_div_cancel₀ _ (by positivity)

end Range
end

end Transfer.Shell
