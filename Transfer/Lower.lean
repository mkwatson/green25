module
public import Transfer.Property
public import Transfer.Roth.KelleyMekaRoth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Superpolylogarithmic lower bound with no quantitative Roth hypothesis. -/
@[expose] public section
open Asymptotics Filter Finset Real
namespace Green25
noncomputable section

/-- The subpower factor in the lower bound. -/
def gain (N : ℕ) : ℝ :=
  2 ^ ((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))

/-- At least half the interval length, for the explicit range of colour counts. -/
theorem half {N : ℕ} (P : Finpartition (Icc 1 N)) (hk : 8 * (#P.parts : ℝ) ≤ gain N) :
    N ≤ 2 * #(P.parts.biUnion Finset.restrictedSumset) := by
  have h := Cslib.Combinatorics.Additive.rothNumberNat_le_kelleyMeka N
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  change (rothNumberNat N : ℝ) ≤ 4 * (N : ℝ) * (gain N)⁻¹ at h
  have hg : 0 < gain N := by unfold gain; positivity
  have hcost : 2 * (#P.parts : ℝ) * rothNumberNat N ≤ N := by
    calc
      _ ≤ 2 * (#P.parts : ℝ) * (4 * (N : ℝ) * (gain N)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (8 * (#P.parts : ℝ)) * N / gain N := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ hg, mul_comm (N : ℝ)]
        exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hn : 2 * #P.parts * rothNumberNat N ≤ N := by exact_mod_cast hcost
  have := roth P
  rw [mul_assoc] at hn
  omega

theorem lower {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (hc : 8 * (k : ℝ) ≤ gain N) :
    Property25 k N := by
  refine ⟨hk, hkN, fun P hP => ?_⟩
  have := half P (by rwa [hP])
  omega

/-- A convenient lower envelope in natural logarithms. -/
lemma exp_le_gain {N : ℕ} (hN : 1 ≤ N) :
    exp ((1 / 16384 : ℝ) * (log N) ^ ((1 : ℝ) / 9)) ≤ gain N := by
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  have hlog : log N ≤ logb 2 N := by
    rw [Real.logb, le_div_iff₀ (log_pos one_lt_two)]
    exact mul_le_of_le_one_right hl (by linarith [Real.log_two_lt_d9])
  unfold gain
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc, exp_le_exp]
  exact mul_le_mul (by norm_num; linarith [Real.log_two_gt_d9])
    (Real.rpow_le_rpow hl hlog (by norm_num)) (by positivity)
    (mul_nonneg (log_pos one_lt_two).le (by positivity))

theorem powers (A : ℝ) : (fun N : ℕ => (log N) ^ A) =o[atTop] gain := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (isLittleO_rpow_exp_pos_mul_atTop (9 * A)
      (by norm_num : (0 : ℝ) < 1 / 16384)).comp_tendsto
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp ht)
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [hp.def hc, eventually_ge_atTop 1] with N hn hN
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  simp only [Function.comp_apply, ← Real.rpow_mul hl, show (1 : ℝ) / 9 * (9 * A) = A by ring] at hn
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by unfold gain; positivity : 0 ≤
      gain N)]
  exact exp_le_gain hN

theorem polylog (A : ℝ) (k : ℕ → ℕ)
    (hv : ∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N)
    (hk : (fun N => (k N : ℝ)) =O[atTop] fun N => (log N) ^ A) :
    ∀ᶠ N in atTop, Property25 (k N) N := by
  have hh := ((hk.trans_isLittleO (powers A)).const_mul_left 8).eventuallyLE
  filter_upwards [hv, hh] with N hv he
  apply lower hv.1 hv.2
  rwa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (k N : ℝ)),
    Real.norm_of_nonneg (by unfold gain; positivity : 0 ≤ gain N)] at he

-- The definitions and quantifiers here follow GreensOpenProblems/25.lean.
/-- The comparison function `log (log N)`. -/
def bestLower (N : ℕ) : ℝ := Real.log (Real.log N)

/-- Logarithmic lower comparison function. -/
def lowerBound : ℕ → ℝ := fun N => Real.log N

local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

theorem green_25.lower :
    (bestLower =o[atTop] lowerBound) ∧
    (∀ᶠ N in atTop, 1 ≤ lowerBound N ∧ lowerBound N ≤ N) ∧
    ∀ k : ℕ → ℕ,
      (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
      ((fun N => (k N : ℝ)) ≪ lowerBound) →
      ∀ᶠ N in atTop, Property25 (k N) N := by
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Real.isLittleO_log_id_atTop.comp_tendsto ht, ?_, ?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hl hN
    exact ⟨hl, (Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ))).trans (by linarith)⟩
  · rintro k ⟨hv, hk⟩
    apply polylog 1 k hv
    simp only [Real.rpow_one]
    exact hk

end

end Green25
