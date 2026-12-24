module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair sign vectors differing in one position to remove two factors from a moment. -/
@[expose] public section
namespace Transfer.Signs
open Finset
open scoped BigOperators
noncomputable section

/-- Interpret a Boolean as a sign, with `true` giving minus one. -/
def signVal (b : Bool) : ℝ := if b then -1 else 1

private lemma diff (x y : ℝ) (n : ℕ) :
    |x ^ (n + 1) - y ^ (n + 1)| ≤ (n + 1 : ℝ) * |x - y| * max |x| |y| ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a := max |x| |y|
    have hx : |x| ≤ a := le_max_left ..
    have hy : |y| ≤ a := le_max_right ..
    have ha := (abs_nonneg x).trans hx
    rw [show x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
      x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_pow, Nat.cast_succ]
    exact (add_le_add (mul_le_mul hx ih (abs_nonneg _) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))).trans_eq
        (by dsimp [a]; ring)

private lemma odd_moment_pair_le (x y a : ℝ) (h : x - y = 2 * a) (q : ℕ) :
    a * x ^ (2 * q + 1) + (-a) * y ^ (2 * q + 1) ≤
      2 * (2 * (q : ℝ) + 1) * a ^ 2 * (x ^ (2 * q) + y ^ (2 * q)) := by
  have he : Even (2 * q) := ⟨q, by omega⟩
  have hu : max |x| |y| ^ (2 * q) ≤ x ^ (2 * q) + y ^ (2 * q) := by
    rcases le_total |x| |y| with hi | hi
    · rw [max_eq_right hi, he.pow_abs]; exact le_add_of_nonneg_left (he.pow_nonneg x)
    · rw [max_eq_left hi, he.pow_abs]; exact le_add_of_nonneg_right (he.pow_nonneg y)
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (diff x y (2 * q)) (abs_nonneg a)).trans
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  calc
    _ = 2 * (2 * (q : ℝ) + 1) * a ^ 2 * max |x| |y| ^ (2 * q) := by
      conv_rhs => rw [← sq_abs a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

variable {K : ℕ}
private def toggle (i : Fin K) (u : Fin K → Bool) (j : Fin K) :=
  if j = i then !(u i) else u j

private lemma balance (i : Fin K) (f : (Fin K → Bool) → ℝ) :
    ∑ u, f (toggle i u) = ∑ u, f u := by
  have hi : Function.Involutive (toggle i) := by
    intro u; funext j
    by_cases h : j = i <;> simp [toggle, h]
  exact Fintype.sum_equiv (hi.toPerm) _ _ fun _ => rfl

private lemma step (v : Fin K → ℝ) (q : ℕ) :
    let S := fun u : Fin K → Bool => ∑ i, v i * signVal (u i)
    ∑ u, S u ^ (2 * (q + 1)) ≤
      2 * (2 * (q : ℝ) + 1) * (∑ i, v i ^ 2) * ∑ u, S u ^ (2 * q) := by
  intro S
  let b := fun i (u : Fin K → Bool) => v i * signVal (u i)
  have flip (i u) : b i (toggle i u) = - b i u := by
    cases h : u i <;> simp [b, toggle, h, signVal]
  have changeS (i u) : S u - S (toggle i u) = 2 * b i u := by
    change (∑ j, b j u) - (∑ j, b j (toggle i u)) = _
    rw [← sum_sub_distrib, sum_eq_single i, flip]
    · ring
    · intro j _ h; simp [b, toggle, h]
    · simp
  let g := fun i u => b i u * S u ^ (2 * q + 1)
  have one (i) : ∑ u, g i u ≤
      2 * (2 * (q : ℝ) + 1) * v i ^ 2 * ∑ u, S u ^ (2 * q) := by
    have h (u) : g i u + g i (toggle i u) ≤
        2 * (2 * (q : ℝ) + 1) * v i ^ 2 * (S u ^ (2 * q) + S (toggle i u) ^ (2 * q)) := by
      have e : (b i u) ^ 2 = v i ^ 2 := by cases h : u i <;> simp [b, h, signVal]
      unfold g
      rw [flip, ← e]
      exact odd_moment_pair_le _ _ _ (changeS i u) q
    have hh := sum_le_sum (s := univ) fun u _ => h u
    rw [sum_add_distrib, balance i (g i), ← mul_sum, sum_add_distrib,
      balance i (fun u => S u ^ (2 * q))] at hh
    linarith only [hh]
  have eqs (u) : S u ^ (2 * (q + 1)) = ∑ i, g i u := by
    unfold g
    rw [← sum_mul, show 2 * (q + 1) = 2 * q + 1 + 1 by omega, pow_succ', show ∑ i, b i u =
        S u from rfl]
  simp_rw [eqs]
  rw [sum_comm, mul_sum _ _ (2 * (2 * (q : ℝ) + 1)), sum_mul]
  exact sum_le_sum fun i _ => one i

theorem moment (v : Fin K → ℝ) (hv : ∑ i, v i ^ 2 ≤ (K : ℝ)) (q : ℕ) :
    (𝔼 u : Fin K → Bool, (∑ i, v i * signVal (u i)) ^ (2 * q)) ≤
      (6 * (q : ℝ) * K) ^ q := by
  let S := fun u : Fin K → Bool => ∑ i, v i * signVal (u i)
  let B := 6 * (q : ℝ) * K
  have hB : 0 ≤ B := by unfold B; positivity
  have claim (r : ℕ) (hr : r ≤ q) :
      ∑ u, S u ^ (2 * r) ≤ B ^ r * (Fintype.card (Fin K → Bool) : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hco : 2 * (2 * (r : ℝ) + 1) * (∑ i, v i ^ 2) ≤ B := by
        have hr' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hr
        exact mul_le_mul (by linarith) hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      apply (step v r).trans
      rw [pow_succ' B, mul_assoc B]
      exact mul_le_mul hco (ih (by omega))
        (sum_nonneg fun _ _ => (even_two_mul r).pow_nonneg _) hB
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  exact claim q le_rfl

end

end Transfer.Signs
