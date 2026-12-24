module
public import Transfer.Quotient
public import Transfer.Tilt
public import Transfer.Midpoint

@[expose] public section
open Finset
namespace Transfer.Scale
noncomputable section
variable {n m p d a b h L : ℕ}

lemma arc_mid {c : ℕ} (hp : 0 < p) (hm : a + b = 2 * c) (hq : (a + h) / p = (b + h) / p) :
    4 * arc p ((c + h) % p) =
      2 * arc p ((a + h) % p) + 2 * arc p ((b + h) % p) + (gap a b : ℝ) ^ 2 := by
  have h1 := Nat.div_add_mod (a + h) p
  have h2 := Nat.div_add_mod (b + h) p
  rw [← hq] at h2
  have h3 := Nat.mod_lt (a + h) hp
  have h4 := Nat.mod_lt (b + h) hp
  have hc : (c + h) / p = (a + h) / p := by
    have h5 : (a + h) / p ≤ (c + h) / p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
    have h6 : (c + h) / p < (a + h) / p + 1 := by
      rw [Nat.div_lt_iff_lt_mul hp, add_mul, one_mul, mul_comm]; omega
    omega
  have h7 := Nat.div_add_mod (c + h) p
  rw [hc] at h7
  have hh : (((a + h) % p : ℕ) : ℝ) + (↑((b + h) % p) : ℝ) = 2 * (↑((c + h) % p) : ℝ) := by
    exact_mod_cast (by omega : (a + h) % p + (b + h) % p = 2 * ((c + h) % p))
  have hs : (gap a b : ℝ) ^ 2 = ((↑((a + h) % p) : ℝ) - (↑((b + h) % p) : ℝ)) ^ 2 := by
    unfold gap
    rcases le_total b a with hba | hab
    · have hy : ((a - b + (b - a) : ℕ) : ℝ) + (↑((b + h) % p) : ℝ) = (↑((a + h) % p) : ℝ) := by
        exact_mod_cast (by omega : a - b + (b - a) + (b + h) % p = (a + h) % p)
      rw [← hy]; ring
    · have hy : ((a - b + (b - a) : ℕ) : ℝ) + (↑((a + h) % p) : ℝ) = (↑((b + h) % p) : ℝ) := by
        exact_mod_cast (by omega : a - b + (b - a) + (a + h) % p = (b + h) % p)
      rw [← hy]; ring
  unfold arc
  linarith only [hs, congrArg (fun t : ℝ => t ^ 2) hh, congrArg (fun t : ℝ => t * p) hh]

/-- Sum of squared coordinate gaps. -/
def mass (x y : Word m d) : ℝ := ∑ i, (gap (x i).val (y i).val : ℝ) ^ 2

lemma gain_cost {x y : Word m d} (hn : 0 < n)
    (hw : 4 * d < n * #(moving L n x y)) (hP : p ≤ 2 * L) :
    (d : ℝ) * (p : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * mass x y := by
  let M := moving L n x y
  have hu (i : Fin d) (hi : i ∈ M) :
      (p : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (gap (x i).val (y i).val : ℝ) ^ 2 := by
    have ht := (Nat.div_lt_iff_lt_mul hn).mp (mem_filter.mp hi).2
    have hh : p ≤ 2 * n * gap (x i).val (y i).val := by
      apply hP.trans
      exact le_trans (Nat.mul_le_mul_left _ ht.le) (by rw [show 2 * (gap (x i).val (y i).val * n) =
        2 * n * gap (x i).val (y i).val by ring])
    have ht' : (p : ℝ) ≤ 2 * (n : ℝ) * gap (x i).val (y i).val := by exact_mod_cast hh
    linarith only [pow_le_pow_left₀ (show (0 : ℝ) ≤ p by positivity) ht' 2]
  have hb : (M.card : ℝ) * (p : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * mass x y := by
    unfold mass
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun _ _ _ => by positivity))
    simpa using sum_le_sum hu
  have hwb : 4 * (d : ℝ) < (n : ℝ) * M.card := by exact_mod_cast hw
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hwb.le (sq_nonneg (p : ℝ))]

lemma score_mid [NeZero m] {x y : Word m d} {t : Fin m}
    (hn : 0 < n) (hp : 0 < p) (hd : p ∣ m)
    (hx : Best p x t.val) (hy : Best p y t.val)
    (hm : ∀ i, (x i).val + (y i).val = 2 * (mid x y i).val)
    (hq : ∀ i, ((x i).val + t.val) / p = ((y i).val + t.val) / p)
    (hcost : (d : ℝ) * (p : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 * mass x y) :
    4 * tilt n * d ≤ value p t (mid x y) := by
  have he : 4 * energy p t.val (mid x y) = 2 * energy p t.val x + 2 * energy p t.val y + mass x y :=
      by
    unfold energy mass
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => arc_mid hp (hm i) (hq i)
  have hpx := hx.nonneg hd
  have hpy := hy.nonneg hd
  rw [value_eq hd] at hpx hpy ⊢
  have h0 : 0 < (p : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ h0, zero_mul] at hpx hpy
  have hle : mass x y ≤ 4 * (energy p t.val (mid x y) - d * mu m p) := by linarith
  unfold tilt
  rw [le_div_iff₀ h0]
  field_simp
  linarith only [hcost, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (p : ℝ)),
      mul_le_mul_of_nonneg_left hle (show 0 ≤ (n : ℝ) ^ 3 by positivity)]

end

end Transfer.Scale
