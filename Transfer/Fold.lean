module
public import Transfer.First
import Mathlib.Tactic.LinearCombination

/-! Fold the interval before deleting diagonals. A coincidence of two survivors
in one class would give a forbidden off-diagonal sum in the same residue. -/
@[expose] public section
open Finset Real
namespace Green25
noncomputable section
variable {N m q : ℕ}

/-- Reduction of a finite set of natural numbers modulo `m`. -/
def residues (m : ℕ) (U : Finset ℕ) := U.image (fun x : ℕ => (x : ZMod m))

/-- Roth number of the whole cyclic group. -/
def cyclic (m : ℕ) [NeZero m] := addRothNumber (univ : Finset (ZMod m))

private lemma cancel_double (ho : Odd m) {x y : ZMod m} (he : x + x = y + y) : x = y := by
  obtain ⟨k, rfl⟩ := ho
  have ht : (↑k + 1 : ZMod (2 * k + 1)) * 2 = 1 := by
    have hs := ZMod.natCast_self (2 * k + 1)
    push_cast at hs
    linear_combination hs
  rw [← two_mul, ← two_mul] at he
  have hh := congrArg (fun z : ZMod (2 * k + 1) => (↑k + 1) * z) he
  simp only [← mul_assoc, ht, one_mul] at hh
  exact hh

/-- The diagonal at x can be deleted only once per block of m integers
by a given residue in the restricted union. -/
lemma dropped (ho : Odd m) (hlen : N ≤ q * m) (T : Finset (ZMod m)) :
    #((Icc 1 N).filter fun x : ℕ => (x : ZMod m) + x ∈ T) ≤ q*#T := by
  have hm : 0 < m := by obtain ⟨k, rfl⟩ := ho; omega
  let f (x : ℕ) := ((x - 1) / m, (x : ZMod m) + x)
  rw [← card_range q, ← card_product]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    obtain ⟨hx, hx'⟩ := mem_Icc.mp hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (by omega)), hy⟩
  · intro x hx y hy he
    have h1 := (mem_Icc.mp (mem_filter.mp hx).1).1
    have h2 := (mem_Icc.mp (mem_filter.mp hy).1).1
    obtain ⟨h, h'⟩ := Prod.mk.inj he
    have hz := cancel_double ho h'
    have hr : ((↑(x - 1)) : ZMod m) = ↑(y - 1) := by
      rw [Nat.cast_sub h1, Nat.cast_sub h2, hz]
    have hr' : (x - 1) % m = (y - 1) % m := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
    have hc := Nat.mod_add_div (x - 1) m
    rw [h, hr', Nat.mod_add_div] at hc
    omega

lemma survivors [NeZero m] (ho : Odd m) (P : Finpartition (Icc 1 N)) (A : Finset ℕ)
    (ha : A ∈ P.parts) :
    #(A.filter fun x : ℕ => (x : ZMod m) + x ∉ residues m (Transfer.sums P)) ≤ cyclic m := by
  let T := residues m (Transfer.sums P)
  let S := A.filter fun x : ℕ => (x : ZMod m) + x ∉ T
  let f := fun x : ℕ => (x : ZMod m)
  have avoid : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, f x + f z = f y + f y → x = z := by
    intro x hx y hy z hz he
    by_contra h
    have hu : x + z ∈ Transfer.sums P :=
      mem_biUnion.mpr ⟨A, ha, mem_image.mpr ⟨(x, z),
        mem_offDiag.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hz).1, h⟩, rfl⟩⟩
    exact (mem_filter.mp hy).2 (mem_image.mpr ⟨x + z, hu, (Nat.cast_add x z).trans he⟩)
  have hi : Set.InjOn f S := by
    intro x hx z hz he
    exact avoid x hx x hx z hz (by rw [he])
  have hp : ThreeAPFree (↑(S.image f) : Set (ZMod m)) := by
    intro a ha b hb c hc he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    rw [← avoid x hx y hy z hz he] at he
    exact cancel_double ho he
  change #S ≤ _
  rw [← card_image_of_injOn hi]
  exact hp.le_addRothNumber (subset_univ _)

/-- A simultaneous inequality for all odd moduli. Repeated sum residues are
charged only once, even when the representations occur in different classes. -/
theorem folded [NeZero m] (ho : Odd m) (hlen : N ≤ q * m) (P : Finpartition (Icc 1 N)) :
    N ≤ q * #(residues m (P.parts.biUnion restrictedSumset)) + #P.parts * cyclic m := by
  let T := residues m (Transfer.sums P)
  let F := fun A : Finset ℕ => A.filter fun x : ℕ => (x : ZMod m) + x ∉ T
  have hb : F (Icc 1 N) ⊆ P.parts.biUnion F := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_filter.mp hx
    obtain ⟨A, hA, hx⟩ := P.exists_mem hx
    exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨hx, hn⟩⟩
  have hbound : #(F (Icc 1 N)) ≤ #P.parts * cyclic m := by
    apply (card_le_card hb).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _A ∈ P.parts, cyclic m := sum_le_sum fun A hA => survivors ho P A hA
      _ = _ := by simp
  have he : #((Icc 1 N).filter fun x : ℕ => (x : ZMod m) + x ∈ T) + #(F (Icc 1 N)) = N := by
    unfold F
    rw [card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  exact he.ge.trans (Nat.add_le_add (dropped ho hlen T) hbound)

lemma cyclic_bound [NeZero m] (ho : Odd m) : (cyclic m : ℝ) * gain m ≤ 2 * m := by
  obtain ⟨A, _, hA, hfree⟩ := addRothNumber_spec (univ : Finset (ZMod m))
  have h := Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_zmod ho hfree
  rw [hA, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at h
  exact (le_div_iff₀ (by unfold gain; positivity : 0 < gain m)).mp h

theorem tradeoff [NeZero m] (ho : Odd m) (hlen : N ≤ q * m) (P : Finpartition (Icc 1 N)) :
    (N : ℝ) * gain m ≤ (q : ℝ) * #(P.parts.biUnion restrictedSumset) * gain m +
      2 * m * #P.parts := by
  have hf := (folded ho hlen P).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left q (show #(residues m (P.parts.biUnion restrictedSumset)) ≤
      #(P.parts.biUnion restrictedSumset) from card_image_le)) _)
  have hr : (N : ℝ) ≤ (q : ℝ) * #(P.parts.biUnion restrictedSumset) + #P.parts * (cyclic m : ℝ) :=
    by exact_mod_cast hf
  have hg : 0 < gain m := by unfold gain; positivity
  linarith only [mul_le_mul_of_nonneg_right hr hg.le,
    mul_le_mul_of_nonneg_left (cyclic_bound ho) (Nat.cast_nonneg (α := ℝ) #P.parts)]

/-- When the sumset union has size u, the relevant scale can be taken
to be 2u+1 even on a much longer interval. -/
theorem small_union (P : Finpartition (Icc 1 N)) :
    let u := #(P.parts.biUnion restrictedSumset)
    10 * u < N → N * gain (2 * u + 1) < 5 * ((2 * u + 1 : ℕ) : ℝ) * #P.parts := by
  intro u hu
  let m := 2 * u + 1
  let q := N / m + 1
  have hm : 0 < m := Nat.succ_pos _
  have : NeZero m := ⟨hm.ne'⟩
  have hl : N ≤ q * m := by
    unfold q
    rw [add_mul, one_mul, mul_comm (N / m)]
    have := Nat.mod_lt N hm
    have := Nat.mod_add_div N m
    omega
  have hq : 5 * (q * u) < 3 * N := by
    have hh : N / m * m ≤ N := Nat.div_mul_le_self _ _
    unfold q
    change N / m * (2 * u + 1) ≤ N at hh
    linarith only [hh, hu, Nat.zero_le (N / m)]
  have hq' : (5 : ℝ) * (q * u) < 3 * N := by exact_mod_cast hq
  have hf : N * gain m ≤ (q : ℝ) * u * gain m + 2 * m*#P.parts :=
    tradeoff (m := m) ⟨u, rfl⟩ hl P
  change N * gain m < 5 * (m : ℝ) * #P.parts
  linarith only [hf, mul_lt_mul_of_pos_right hq' (by unfold gain; positivity : 0 < gain m)]

lemma compare_gain (hp : 0 < N) (hm : 1 ≤ m) (h : N ≤ 5 * m) :
    gain N ≤ 10 / 9 * gain m := by
  have h0 : 0 ≤ logb 2 m := logb_nonneg one_lt_two (by exact_mod_cast hm)
  have h1 : logb 2 N ≤ 3 + logb 2 m := by
    have hh := logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hp)
      (show (N : ℝ) ≤ 2 ^ 3 * (m : ℝ) by exact_mod_cast (show N ≤ 2 ^ 3 * m by omega))
    rw [logb_mul (by positivity) (by positivity), logb_pow,
      logb_self_eq_one one_lt_two, mul_one] at hh
    norm_num at hh
    exact hh
  have h2 : (logb 2 N) ^ ((1 : ℝ) / 9) ≤ 3 + (logb 2 m) ^ ((1 : ℝ) / 9) := by
    apply (rpow_le_rpow (logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ N from hp)))
      h1 (by norm_num : (0 : ℝ) ≤ 1 / 9)).trans
    apply (rpow_add_le_add_rpow (by norm_num) h0 (by norm_num) (by norm_num)).trans
    exact add_le_add (rpow_le_self_of_one_le (by norm_num) (by norm_num)) le_rfl
  have h3 : (2 : ℝ) ^ ((2 : ℝ) ^ (-13 : ℤ) * 3) ≤ 10 / 9 := by
    rw [rpow_def_of_pos (by norm_num)]
    have hi : log 2 * (2 ^ (-13 : ℤ) * 3) ≤ 1 / 10 := by
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (exp_le_exp.mpr hi).trans
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
  unfold gain
  apply (rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ (-13 : ℤ)))).trans
  rw [mul_add, rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- Fold into five blocks. The leading constant in front of the exponential
from the cyclic Roth theorem now exceeds one for N at least 80. -/
theorem gain_lt_K (hN : 80 ≤ N) : gain N < K N := by
  let m := 2 * ((N + 4) / 10) + 1
  have hm : 1 ≤ m := by unfold m; omega
  have : NeZero m := ⟨by omega⟩
  have hl : N ≤ 5 * m := by unfold m; omega
  have hd : 40 * (m : ℝ) ≤ 9 * N := by exact_mod_cast (show 40 * m ≤ 9 * N by unfold m; omega)
  obtain ⟨P, hP, hU⟩ := first (show 0 < N by omega)
  have hu : 10 * (#(P.parts.biUnion restrictedSumset) : ℝ) < N := by exact_mod_cast hU
  have hh := tradeoff (m := m) ⟨(N + 4) / 10, rfl⟩ hl P
  rw [hP] at hh
  push_cast at hh
  apply lt_of_le_of_lt (compare_gain (by omega) hm hl)
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ N by positivity)
  linarith only [hh, mul_lt_mul_of_pos_right hu (by unfold gain; positivity : 0 < gain m),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (K N))]

end

end Green25
