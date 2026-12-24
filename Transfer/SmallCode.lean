module
public import Transfer.Code

@[expose] public section
open Finset Real
namespace Transfer.Scale

variable {n d : ℕ}

/-- Cardinality bound for the short code. -/
def cost (n d : ℕ) := n ^ (12 * (d / n + 1))

lemma cost_aux (hn : 4 ≤ n) (d : ℕ) :
    (n + 4) ^ d ≤ n ^ d * n ^ (4 * (d / n + 1)) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have h₁ : (n : ℝ) + 4 ≤ n * exp (4 / n) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (4 / (n : ℝ))) hp.le
    rwa [mul_add, mul_div_cancel₀ _ hp.ne', mul_one, add_comm (4 : ℝ)] at h
  have h₂ : (d : ℝ) * (4 / n) ≤ (↑(4 * (d / n + 1) : ℕ) : ℝ) * 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hr := (Nat.div_lt_iff_lt_mul (show 0 < n by omega)).mp (Nat.lt_succ_self (d / n))
    have : (d : ℝ) < ((↑(d / n) : ℝ) + 1) * n := by exact_mod_cast hr
    push_cast
    linarith
  have h₃ : exp 1 ≤ (n : ℝ) := by
    linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le (x := 1) (by simp))]
  have h : ((n : ℝ) + 4) ^ d ≤ (n : ℝ) ^ d * (n : ℝ) ^ (4 * (d / n + 1)) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) h₁ d)
    rw [mul_pow, ← exp_nat_mul]
    have hh := exp_le_exp.mpr h₂
    conv_rhs at hh => rw [exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (hh.trans (pow_le_pow_left₀ (exp_pos _).le h₃ _))
        (by positivity)
  exact_mod_cast h

/-- One code can be used on the quotient words at all binary scales. -/
lemma smallBall (hn : 4 ≤ n) (x : Word 4 d) :
    #{y : Word 4 d | n * dist x y ≤ 8 * d} ≤ cost n d := by
  let w := fun (i : Fin d) (b : Fin 4) => if x i = b then n + 1 else 1
  have hw (i : Fin d) : ∑ b : Fin 4, w i b = n + 4 := by
    have e (b : Fin 4) : w i b = (if b = x i then n else 0) + 1 := by
      by_cases h : b = x i <;> simp [w, h, eq_comm]
    simp_rw [e, sum_add_distrib]
    simp
  let B := univ.filter fun y : Word 4 d => n * dist x y ≤ 8 * d
  have pos : 0 < n := by omega
  let t := d / n + 1
  have lower (y : Word 4 d) (hy : y ∈ B) :
      n ^ d ≤ n ^ (8 * t) * ∏ i, w i (y i) := by
    have hd := (mem_filter.mp hy).2
    have ht : dist x y ≤ 8 * t := by
      have hr : d < t * n := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
      exact Nat.le_of_mul_le_mul_left (by linarith) pos
    let u := #{i | x i = y i}
    have hc : dist x y + u = d := by
      simpa [u, dist, add_comm] using
        card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
    calc
      _ = n ^ dist x y * n ^ u := by rw [← pow_add, hc]
      _ ≤ n ^ (8 * t) * (n + 1) ^ u := Nat.mul_le_mul (Nat.pow_le_pow_right pos ht)
        (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by simp [w, prod_ite, u]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ d by positivity)
  calc
    _ = ∑ _y ∈ B, n ^ d := by simp [B]
    _ ≤ ∑ y ∈ B, n ^ (8 * t) * ∏ i, w i (y i) := sum_le_sum lower
    _ ≤ ∑ y : Word 4 d, n ^ (8 * t) * ∏ i, w i (y i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = n ^ (8 * t) * ∏ i, ∑ b, w i b := by rw [← mul_sum, Fintype.prod_sum w]
    _ = n ^ (8 * t) * (n + 4) ^ d := by simp [hw]
    _ ≤ n ^ (8 * t) * (n ^ d * n ^ (4 * t)) := Nat.mul_le_mul_left _ (cost_aux hn d)
    _ = _ := by
      change _ = n ^ (12 * t) * n ^ d
      rw [show 12 * t = 8 * t + 4 * t by omega, pow_add]
      ring

end Transfer.Scale
