/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- Adapted for Mathlib 4.35.0 in this project. See SOURCES.md.

public import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

namespace Real

/-- `logb b (b ^ k) = k` for a natural-number exponent; the `ℕ`-power form of
`Real.logb_rpow`. -/
theorem logb_self_pow {b : ℝ} (b_pos : 0 < b) (b_ne_one : b ≠ 1) (k : ℕ) :
    logb b (b ^ k) = k := by
  rw [← rpow_natCast, logb_rpow b_pos b_ne_one]

/-- Taking logarithms of a bound by a multiple of a natural-number power of the base. -/
theorem logb_le_logb_add_of_le_mul_pow {b x a : ℝ} {k : ℕ} (hb : 1 < b) (hx : 0 < x)
    (h : x ≤ a * b ^ k) : logb b x ≤ logb b a + k := by
  have hb' := zero_lt_one.trans hb
  have ha := pos_of_mul_pos_left (hx.trans_le h) (pow_nonneg hb'.le k)
  simpa only [logb_mul ha.ne' (pow_pos hb' k).ne', logb_self_pow hb' hb.ne'] using
    logb_le_logb_of_le hb hx h

/-- `log₂ (2 ^ k) = k`. -/
theorem logb_two_pow (k : ℕ) : logb 2 ((2 : ℝ) ^ k) = k :=
  logb_self_pow two_pos one_lt_two.ne' k

end Real
