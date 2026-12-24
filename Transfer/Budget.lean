module
public import Transfer.Cover
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choose the width of a digit individually at each length. All bit counts are integers. -/
@[expose] public section
namespace Transfer.Tuned
open Real Shell
noncomputable section
variable {L t n d : ℕ}

/-- Parameter inequalities for the colouring construction. -/
structure Budget (L t n d : ℕ) : Prop where
  large : 40 ≤ t
  bits : L < 2 ^ (t + 1)
  width : 8 ≤ n
  low : 33 * t * n ^ 2 ≤ d
  short : n * d ≤ L
  long : L < n * (d + 1)

lemma room (ht : 40 ≤ t) : 33 * t * (22 * t) ^ 3 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h : 10 * (t + 1) ≤ 11 * t := by omega
    have h' := Nat.pow_le_pow_left h 4
    rw [pow_succ 2 t]
    linarith only [ih, h', show 0 ≤ t ^ 4 by positivity]

lemma chooseWidth (hL : 2 ^ 40 ≤ L) : ∃ n d, Budget L (Nat.log 2 L) n d ∧
    22 * Nat.log 2 L ≤ n ∧ 100 * d ≤ 3315 * Nat.log 2 L * n ^ 2 := by
  let t := Nat.log 2 L
  have ht : 40 ≤ t := Nat.le_log_of_pow_le (by decide) hL
  have hl : 2 ^ t ≤ L := Nat.pow_log_le_self _ (ne_of_gt ((pow_pos (by decide) _).trans_le hL))
  have hu : L < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) _
  let P := fun a : ℕ => 33 * t * a ^ 3 ≤ L
  have start : P (22 * t) := (room ht).trans hl
  have fits {a} (h : P a) : a ≤ L :=
    (show a ≤ a ^ 3 by
      by_cases ha : a = 0
      · simp [ha]
      simpa using Nat.pow_le_pow_right (show 0 < a by omega) (show 1 ≤ 3 by omega)).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 33 * t by omega)).trans h)
  let n := Nat.findGreatest P L
  have hn : 22 * t ≤ n := Nat.le_findGreatest (fits start) start
  have hp : 0 < n := by omega
  have hc : 33 * t * n ^ 3 ≤ L := Nat.findGreatest_spec (fits start) start
  have hx : L < 33 * t * (n + 1) ^ 3 := by
    by_contra! h
    exact Nat.findGreatest_is_greatest (show Nat.findGreatest P L < n + 1 from Nat.lt_succ_self _)
      (fits h) h
  have hbig : 100 * L ≤ n * (3315 * t * n ^ 2) := by
    have ha := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (show 880 * (n + 1) ≤ 881 * n by omega) 3)
    linarith only [ha, hx, show 0 ≤ t * n ^ 3 by positivity]
  refine ⟨n, L / n, ⟨ht, hu, by omega, ?_, Nat.mul_div_le _ _, ?_⟩, hn, ?_⟩
  · rw [Nat.le_div_iff_mul_le hp]
    linarith
  · rw [mul_add, mul_one]
    have h := Nat.mod_lt L hp
    have := Nat.mod_add_div L n
    omega
  · apply Nat.le_of_mul_le_mul_left _ hp
    change n * (100 * (L / n)) ≤ n * (3315 * t * n ^ 2)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ (Nat.mul_div_le L n)).trans hbig

/-- The number of bits charged for one band. -/
def fee (n d : ℕ) := 145 * d / (100 * n)

/-- Upper bound on the number of bands. -/
def bands (n t : ℕ) := n + t / 2 + 2

/-- Total bit budget including the initial and per-band charges. -/
def cost (t n d : ℕ) := n + (d + fee n d * bands n t)

namespace Budget
variable (H : Budget L t n d)
include H

lemma pos : 0 < n := by have := H.width; have := H.large; omega

lemma size : 2 ^ 10 * n ^ 3 ≤ 2 ^ (t + 1) := by
  have ht := H.large
  calc
    _ ≤ 33 * t * n ^ 3 := Nat.mul_le_mul_right _ (by norm_num; omega)
    _ = n * (33 * t * n ^ 2) := by ring
    _ ≤ n * d := Nat.mul_le_mul_left _ H.low
    _ ≤ _ := H.short.trans H.bits.le

lemma spare : 1000 * n ≤ d := by
  have ht := H.large
  have hn := H.pos
  apply le_trans _ H.low
  linarith only [Nat.mul_le_mul_right (n ^ 2) ht, (show n ≤ n ^ 2 by nlinarith)]

lemma fit (hwidth : 22 * t ≤ n) (high : 100 * d ≤ 3315 * t * n ^ 2) : cost t n d ≤ L ∧
    cost t n d ^ 3 ≤ 512 * L ^ 2 * t := by
  have hn := H.pos
  have ht := H.large
  have he : 1000 * bands n t ≤ 1025 * n := by unfold bands; omega
  have hfee : 100 * n * fee n d ≤ 145 * d := Nat.mul_div_le _ _
  have hk : 100 * cost t n d ≤ 249 * d := by
    have hf : 1000 * (fee n d * bands n t) ≤ 1487 * d := by
      linarith only [Nat.mul_le_mul_right (100 * fee n d) he,
        Nat.mul_le_mul_left 1025 hfee, show 0 ≤ d by omega]
    unfold cost
    linarith only [H.spare, hf, show 0 ≤ d by omega]
  constructor
  · have he' := Nat.mul_le_mul_right d (show 3 ≤ n by omega)
    have := H.short
    omega
  · have hd : 100 * d ^ 3 ≤ 3315 * L ^ 2 * t := by
      calc
        _ = d ^ 2 * (100 * d) := by ring
        _ ≤ d ^ 2 * (3315 * t * n ^ 2) := Nat.mul_le_mul_left _ high
        _ = 3315 * (n * d) ^ 2 * t := by ring
        _ ≤ _ := by have := H.short; gcongr
    linarith only [Nat.pow_le_pow_left hk 3, hd, show 0 ≤ L ^ 2 * t by positivity]

lemma length : log (((2 : ℝ) ^ n) ^ d + 1) ≤ 2 ^ (t + 1) := by
  have h : n * d + 1 ≤ 2 ^ (t + 1) := H.short.trans_lt H.bits
  rw [← pow_mul]
  have hs : (2 : ℝ) ^ (n * d) + 1 ≤ 2 ^ (n * d + 1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n * d)]
  calc
    _ ≤ log (2 ^ (n * d + 1)) := log_le_log (by positivity) hs
    _ ≤ ↑(n * d + 1 : ℕ) := by
      rw [log_pow]
      exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
    _ ≤ _ := by exact_mod_cast h

lemma outer : 16 * (1 + 1 / (n : ℝ)) ^ d * log (((2 : ℝ) ^ n) ^ d + 1) ≤ 2 ^ (fee n d) := by
  have hn := H.pos
  have ht := H.large
  have hp : 0 < (n : ℝ) := by positivity
  have hf : (145 : ℝ) * d ≤ 100 * n * ((fee n d : ℝ) + 1) := by
    exact_mod_cast (show 145 * d ≤ 100 * n * (fee n d + 1) by
      unfold fee
      rw [mul_add, mul_one]
      have := Nat.mod_add_div (145 * d) (100 * n)
      have := Nat.mod_lt (145 * d) (by positivity : 0 < 100 * n)
      omega)
  have hd : (264 : ℝ) * t * n ≤ d := by
    exact_mod_cast (show 264 * t * n ≤ d by
      apply le_trans _ H.low
      linarith only [Nat.mul_le_mul_left (t * n) (show 264 ≤ 33 * n by have := H.width; omega)])
  have he : d * (1 / (n : ℝ)) + ((4 : ℝ) + (t + 1)) * log 2 ≤ (fee n d : ℝ) * log 2 := by
    have htn : (40 : ℝ) * n ≤ t * n := by exact_mod_cast Nat.mul_le_mul_right n ht
    have h1 : d * (1 / (n : ℝ)) + (4 + (t + 1) : ℝ) ≤ (fee n d : ℝ) * (693 / 1000) := by
      field_simp
      linarith only [hd, hf, htn, hp]
    linarith only [h1, mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ 4 + (t + 1))
      (by linarith [log_two_lt_d9] : log 2 ≤ 1),
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 693 / 1000 ≤ log 2)
        (Nat.cast_nonneg (α := ℝ) (fee n d))]
  have ho : 1 + 1 / (n : ℝ) ≤ exp (1 / n) := by linarith [add_one_le_exp (1 / (n : ℝ))]
  apply (mul_le_mul_of_nonneg_left H.length (by positivity : (0 : ℝ) ≤
      16 * (1 + 1 / (n : ℝ)) ^ d)).trans
  calc
    _ ≤ 16 * exp (1 / (n : ℝ)) ^ d * 2 ^ (t + 1) := by gcongr
    _ = exp (d * (1 / (n : ℝ)) + ((4 : ℝ) + (t + 1)) * log 2) := by
      rw [exp_add, exp_nat_mul, add_mul, exp_add, show (4 : ℝ) = ↑(4 : ℕ) by norm_num,
        exp_nat_mul, ← Nat.cast_succ, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [pow_succ 2 t]
      ring
    _ ≤ _ := by
      apply (exp_le_exp.mpr he).trans_eq
      rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]

lemma inner : innerFactor (1 / (n : ℝ)) ^ d ≤ 1 / exp (33 * t / 32) := by
  have hn := H.pos
  have hp : 0 < 1 / (n : ℝ) := by positivity
  have hu : 1 / (n : ℝ) ≤ 1 := by
    rw [one_div_le (by positivity) (by norm_num)]
    simpa using (show 1 ≤ n from hn)
  let a := (1 / (n : ℝ)) ^ 2 / 32
  have h : innerFactor (1 / (n : ℝ)) ≤ exp (-a) := by
    change 1 - a ≤ exp (-a)
    linarith [add_one_le_exp (-a)]
  have hlow : 33 * (t : ℝ) / 32 ≤ d * a := by
    have hd : 33 * (t : ℝ) * n ^ 2 ≤ d := by exact_mod_cast H.low
    unfold a
    field_simp
    linarith
  calc
    _ ≤ exp (-a) ^ d := pow_le_pow_left₀ (inner_pos hp hu).le h _
    _ = 1 / exp ((d : ℝ) * a) := by rw [← exp_nat_mul, mul_neg, exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr hlow)

lemma allowance {J : ℕ} (hJ : 4 * J ≤ 5 * n) :
    21 * (2 : ℝ) ^ (t / 64) * J * 8 * 2 ^ (t + 1) ≤ exp (33 * t / 32) := by
  have ht := H.large
  have hb : (J : ℝ) ≤ 5 * n / 4 := by
    linarith [show 4 * (J : ℝ) ≤ 5 * n by exact_mod_cast hJ]
  have hc : (n : ℝ) ^ 3 ≤ 2 ^ (t - 9) := by
    have hs := H.size
    rw [show t + 1 = 10 + (t - 9) by omega, pow_add] at hs
    exact_mod_cast Nat.le_of_mul_le_mul_left hs (by positivity)
  let a := 8 + t / 64 + (t + 1)
  have he : (3 * (a : ℝ) + ↑(t - 9 : ℕ)) * log 2 ≤ 3 * (33 * t / 32) := by
    have h : 32 * 694 * (3 * a + (t - 9)) ≤ 99000 * t := by
      unfold a
      by_cases ht' : t < 64
      · rw [Nat.div_eq_of_lt ht']
        omega
      · have ht64 : 64 * (t / 64) ≤ t := Nat.mul_div_le _ _
        omega
    have hr : 32 * 694 * (3 * (a : ℝ) + ↑(t - 9 : ℕ)) ≤ 99000 * t := by exact_mod_cast h
    linarith only [hr, mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2 ≤ 694 / 1000)
      (by positivity : (0 : ℝ) ≤ 3 * a + ↑(t - 9 : ℕ))]
  calc
    _ ≤ 21 * (2 : ℝ) ^ (t / 64) * (5 * n / 4) * 8 * 2 ^ (t + 1) := by gcongr
    _ ≤ (2 : ℝ) ^ a * n := by
      unfold a
      rw [pow_add 2 (8 + t / 64), pow_add 2 8]
      linarith only [show 0 ≤ (2 : ℝ) ^ (t / 64) * n * 2 ^ (t + 1) by positivity]
    _ ≤ exp (33 * t / 32) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le (by decide : 3 ≠ (0 : ℕ))).mp
      rw [mul_pow]
      apply (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (2 ^ a) ^ 3)).trans
      rw [← pow_mul, ← pow_add, ← exp_nat_mul, ← log_le_iff_le_exp (by positivity), log_pow]
      push_cast
      linarith

end Budget
end

end Transfer.Tuned
