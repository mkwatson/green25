module
public import Transfer.Tilt

/-! A sparse set of rotations suffices to detect a large midpoint value. -/
@[expose] public section
open Finset Real
namespace Transfer.Scale
noncomputable section

variable {m n d p K r : ℕ}

/-- Round down to a grid by rounding the left edge of a bin up. -/
lemma rounded (hp : 0 < p) (hk : 0 < K) (hr : r < p) :
    ∃ i : Fin K, let t := (i.val * p + K - 1) / K
                 t ≤ r ∧ K * (r - t) ≤ p := by
  let j := r * K / p
  have hj : j < K := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  refine ⟨⟨j, hj⟩, ?_⟩
  let t := (j * p + K - 1) / K
  change t ≤ r ∧ K * (r - t) ≤ p
  have hlo : j * p ≤ r * K := by rw [mul_comm j]; exact Nat.mul_div_le _ _
  have hhi : r * K < (j + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hrt : t < r + 1 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [add_mul, one_mul]
    omega
  have ht : j * p + K - 1 < (t + 1) * K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [add_mul, one_mul] at ht hhi
  rw [mul_comm K, Nat.sub_mul]
  omega

lemma step_arc (hr : r < p) {a : ℕ} (ha : a ≤ p) :
    arc p ((r + a) % p) ≤ arc p r + (a : ℝ) * p := by
  have h : (r : ℝ) ≤ p := by exact_mod_cast hr.le
  have hh : 0 ≤ arc p r := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  by_cases he : r + a < p
  · rw [Nat.mod_eq_of_lt he]
    unfold arc
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) r]
  · have hu : (r + a) % p ≤ a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hu' : (↑((r + a) % p) : ℝ) ≤ a := by exact_mod_cast hu
    have hb := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) p)
    unfold arc at hh ⊢
    nlinarith

/-- Grid point obtained by rounding up and reducing modulo `m`. -/
def grid [NeZero m] (p : ℕ) (i : Fin K) : Fin m :=
  ⟨((i.val * p + K - 1) / K) % m, Nat.mod_lt _ (NeZero.pos m)⟩

lemma approx [NeZero m] (hp : 0 < p) (hd : p ∣ m) (hn : 1 ≤ n)
    (h : Fin m) (x : Word m d) :
    ∃ j : Fin (32 * n ^ 3), value p h x ≤ value p (grid p j) x + tilt n * d := by
  let K := 32 * n ^ 3
  have hk : 0 < K := by have : 0 < n := hn; unfold K; positivity
  obtain ⟨i, hi⟩ := rounded hp hk (Nat.mod_lt h.val hp)
  let t := (i.val * p + K - 1) / K
  change t ≤ h.val % p ∧ K * (h.val % p - t) ≤ p at hi
  have ht : t < m := hi.1.trans_lt ((Nat.mod_le _ _).trans_lt h.isLt)
  let a := h.val % p - t
  have ha : a ≤ p := (Nat.sub_le _ _).trans (Nat.mod_lt h.val hp).le
  have hα : (32 : ℝ) * (n : ℝ) ^ 3 * a ≤ p := by exact_mod_cast hi.2
  have ha' : (a : ℝ) * p ≤ tilt n * (p : ℝ) ^ 2 := by
    have hn' : 0 < n := hn
    unfold tilt
    field_simp
    linarith [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg (α := ℝ) p)]
  have step (k : Fin d) : arc p (((x k).val + h.val) % p) ≤
      arc p (((x k).val + t) % p) + tilt n * (p : ℝ) ^ 2 := by
    have he : ((x k).val + h.val) % p = (((x k).val + t) % p + a) % p := by
      rw [Nat.mod_add_mod, add_assoc, show t + a = h.val % p from Nat.add_sub_of_le hi.1,
        Nat.add_mod_mod]
    rw [he]
    exact (step_arc (Nat.mod_lt _ hp) ha).trans (by gcongr)
  have hsum := sum_le_sum (s := univ) (fun k _ => step k)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine ⟨i, ?_⟩
  rw [value_eq hd, value_eq hd]
  have he : (grid p i : Fin m).val = t := Nat.mod_eq_of_lt ht
  rw [he]
  unfold energy
  field_simp
  linarith

lemma thin_card [NeZero m] (hn : 1 ≤ n) (hm : m = 2 ^ (2 * n)) :
    ((thin m n d).card : ℝ) * exp (d * tilt n ^ 2) ≤
      (↑(2 * n + 1 : ℕ) : ℝ) * (↑(32 * n ^ 3 : ℕ) : ℝ) * (m : ℝ) ^ d := by
  let W (x : Word m d) (a : Levels n) (i : Fin (32 * n ^ 3)) :=
    exp (tilt n * value (2 ^ a.val) (grid (2 ^ a.val) i) x)
  have top (x : Word m d) (hx : x ∈ thin m n d) :
      exp ((d : ℝ) * tilt n ^ 2) * exp (d * tilt n ^ 2) ≤ ∑ a, ∑ i, W x a i := by
    classical
    obtain ⟨a, h, hh⟩ := (mem_filter.mp hx).2
    have hd : 2 ^ a.val ∣ m := by rw [hm]; exact pow_dvd_pow _ (Nat.le_of_lt_succ a.isLt)
    obtain ⟨i, hi⟩ := approx (by positivity) hd hn h x
    apply le_trans _ (single_le_sum (f := fun a => ∑ i, W x a i)
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) (mem_univ a))
    apply le_trans _ (single_le_sum (f := W x a) (fun _ _ => (exp_pos _).le) (mem_univ i))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hi' : 2 * tilt n * d ≤ value (2 ^ a.val) (grid (2 ^ a.val) i) x := by
      linarith [mul_nonneg (tilt_pos hn).le (Nat.cast_nonneg (α := ℝ) d)]
    linarith only [mul_le_mul_of_nonneg_left hi' (tilt_pos hn).le]
  apply le_of_mul_le_mul_right _ (exp_pos ((d : ℝ) * tilt n ^ 2))
  calc
    _ = ∑ _x ∈ thin m n d, exp ((d : ℝ) * tilt n ^ 2) * exp (d * tilt n ^ 2) := by simp [mul_assoc]
    _ ≤ ∑ x ∈ thin m n d, ∑ a, ∑ i, W x a i := sum_le_sum top
    _ ≤ ∑ x : Word m d, ∑ a, ∑ i, W x a i := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le))
    _ = ∑ a, ∑ i, ∑ x, W x a i := by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _a : Levels n, ∑ _i : Fin (32 * n ^ 3), (m : ℝ) ^ d * exp (d * tilt n ^ 2) :=
      sum_le_sum (fun a _ => sum_le_sum fun i _ =>
        tilted (p := 2 ^ a.val) (by positivity) hn (grid _ i) d)
    _ = _ := by simp [Levels, mul_assoc]

end

end Transfer.Scale
