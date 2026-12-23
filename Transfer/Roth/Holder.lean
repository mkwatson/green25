/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- Adapted for Mathlib 4.35.0 in this project. See SOURCES.md.

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalities

public section

open Finset
open scoped BigOperators

namespace Finset

variable {ι : Type*}

/-- **Hölder's inequality** for averages over a finset: for `f`, `g` nonnegative on `s` and Hölder
conjugate exponents `p`, `q`,
`𝔼_s f g ≤ (𝔼_s f ^ p) ^ (1 / p) (𝔼_s g ^ q) ^ (1 / q)`. -/
theorem expect_mul_le_rpow_mul_rpow (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) {p q : ℝ} (hpq : p.HolderConjugate q) :
    𝔼 i ∈ s, f i * g i ≤ (𝔼 i ∈ s, f i ^ p) ^ (1 / p) * (𝔼 i ∈ s, g i ^ q) ^ (1 / q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [expect_empty]; positivity
  · have hN : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 hs
    simp only [expect_eq_sum_div_card]
    rw [Real.div_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) hN.le,
      Real.div_rpow (sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _) hN.le,
      div_mul_div_comm, ← Real.rpow_add hN, hpq.one_div_add_one_div, one_div_one, Real.rpow_one]
    exact div_le_div_of_nonneg_right (Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hf hg) hN.le

/-- **Log-convexity of moments** for averages over a finset: for `f` nonnegative on `s`,
`0 < θ < 1` and `p, q ≥ 0`, `𝔼_s f ^ (θ p + (1 - θ) q) ≤ (𝔼_s f ^ p) ^ θ (𝔼_s f ^ q) ^ (1 - θ)`.
This is Hölder's inequality with the exponents `1 / θ` and `1 / (1 - θ)`. -/
theorem expect_rpow_le_rpow_mul_rpow (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {θ p q : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    𝔼 i ∈ s, f i ^ (θ * p + (1 - θ) * q) ≤
      (𝔼 i ∈ s, f i ^ p) ^ θ * (𝔼 i ∈ s, f i ^ q) ^ (1 - θ) := by
  have hθ' : 0 < 1 - θ := by linarith
  have h := expect_mul_le_rpow_mul_rpow s (fun i hi => Real.rpow_nonneg (hf i hi) (θ * p))
    (fun i hi => Real.rpow_nonneg (hf i hi) ((1 - θ) * q)) (p := 1 / θ) (q := 1 / (1 - θ))
    ⟨by simp only [one_div, inv_inv, inv_one]; ring,
      by positivity, by positivity⟩
  have hpow {a b : ℝ} (hb : b ≠ 0) :
      𝔼 i ∈ s, (f i ^ (b * a)) ^ (1 / b) = 𝔼 i ∈ s, f i ^ a :=
    expect_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hf i hi), mul_comm b a, mul_assoc, mul_one_div_cancel hb, mul_one]
  rw [expect_congr rfl fun i hi =>
      (Real.rpow_add_of_nonneg (hf i hi) (by positivity) (by positivity)).symm,
    hpow hθ₀.ne', hpow hθ'.ne', one_div_one_div, one_div_one_div] at h
  exact h

end Finset
