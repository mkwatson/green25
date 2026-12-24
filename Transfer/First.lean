module
public import Transfer.Upper
public import Transfer.Lower

/-! The first counterexample for each interval length. -/
@[expose] public section
open Finset Real Filter Asymptotics
namespace Green25
noncomputable section

/-- Part counts admitting a partition whose restricted sums occupy less than `N / 10`. -/
def failures (N : ℕ) := {k : ℕ | ∃ P : Finpartition (Icc 1 N),
  #P.parts = k ∧ 10 * #(P.parts.biUnion Finset.restrictedSumset) < N}

/-- Least number of parts for which the restricted sum bound fails. -/
def K (N : ℕ) := sInf (failures N)

variable {N k : ℕ}

lemma first (hN : 0 < N) : K N ∈ failures N := by
  apply Nat.sInf_mem
  let P : Finpartition (Icc 1 N) := ⊥
  have empty : P.parts.biUnion Finset.restrictedSumset = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨A, hA, hx⟩ := mem_biUnion.mp hx
    obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    obtain ⟨⟨u, v⟩, huv, _⟩ := mem_image.mp hx
    simp at huv
  exact ⟨#P.parts, P, rfl, by rwa [empty, card_empty, mul_zero]⟩

lemma valid (hN : 0 < N) : 1 ≤ K N ∧ K N ≤ N := by
  obtain ⟨P, hP, _⟩ := first hN
  rw [← hP]
  have h : 1 ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
  exact ⟨card_pos.mpr ⟨P.part 1, P.part_mem.mpr h⟩, by simpa using P.card_parts_le_card⟩

/-- Split off points to obtain any larger feasible number of classes. -/
theorem more (hN : 0 < N) (hk : K N ≤ k) (hk' : k ≤ N) : k ∈ failures N := by
  classical
  obtain ⟨P, hP, hU⟩ := first hN
  let F (x : ℕ) : P.parts := if h : x ∈ Icc 1 N then ⟨P.part x, P.part_mem.mpr h⟩
    else ⟨P.part 1, P.part_mem.mpr (mem_Icc.mpr ⟨le_rfl, hN⟩)⟩
  have hF : Fintype.card P.parts ≤ k := by simpa [hP] using hk
  have hu : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, F x = F y → x ≠ y → x + y ∈ Transfer.sums P := by
    intro x hx y hy he hn
    have hxy : P.part x = P.part y := by
      simpa only [F, dite_eq_left hx, dite_eq_left hy] using congrArg Subtype.val he
    exact mem_biUnion.mpr ⟨P.part x, P.part_mem.mpr hx, mem_image.mpr
      ⟨(x, y), mem_offDiag.mpr ⟨P.mem_part hx, hxy.symm ▸ P.mem_part hy, hn⟩, rfl⟩⟩
  obtain ⟨Q, hQ, hs⟩ := Transfer.partition F hF (by simpa using hk') (Transfer.sums P) hu
  exact ⟨Q, hQ, (Nat.mul_le_mul_left 10 (card_le_card hs)).trans_lt hU⟩

theorem property_iff (hN : 0 < N) : Property25 k N ↔ 1 ≤ k ∧ k < K N := by
  constructor
  · rintro ⟨hk, hk', h⟩
    refine ⟨hk, lt_of_not_ge fun he => ?_⟩
    obtain ⟨P, hP, hs⟩ := more hN he hk'
    exact hs.not_ge (h P hP)
  · rintro ⟨hk, h⟩
    refine ⟨hk, h.le.trans (valid hN).2, fun P hp => le_of_not_gt fun hs => ?_⟩
    exact h.not_ge (Nat.sInf_le (s := failures N) (show k ∈ failures N from ⟨P, hp, hs⟩))

theorem lower_K (hN : 0 < N) :
    9 * N < 10 * K N * rothNumberNat N ∧ gain N < 8 * (K N : ℝ) := by
  obtain ⟨P, hP, hU⟩ := first hN
  have h := roth P
  rw [hP] at h
  constructor
  · rw [mul_assoc]; omega
  · by_contra! he
    exact ((property_iff hN).mp (lower (valid hN).1 (valid hN).2 he)).2.false

theorem upper_K (h : 2 ^ 40 ≤ Nat.log 2 N) :
    (Real.logb 2 (K N)) ^ 3 ≤ 512 * (Nat.log 2 N : ℝ) ^ 2 * Nat.log 2 (Nat.log 2 N) := by
  obtain ⟨b, hb, hN, hp⟩ := upper N h
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨P, hP, hu⟩ := hp _ le_rfl hN
  have hu' : 10 * #(P.parts.biUnion Finset.restrictedSumset) < N := by
    apply lt_of_le_of_lt _ hu
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 10 (by positivity))
  have hK : K N ≤ 2 ^ b := Nat.sInf_le (show 2 ^ b ∈ failures N from ⟨P, hP, hu'⟩)
  have hlo : (1 : ℝ) ≤ K N := by exact_mod_cast (valid hn).1
  have hlog : logb 2 (K N) ≤ b := by
    have he := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le hlo)
      (show (K N : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast hK)
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at he
  exact (pow_le_pow_left₀ (Real.logb_nonneg one_lt_two hlo) hlog 3).trans
    (by exact_mod_cast hb)

/-- Every fixed logarithmic power is little-o of the actual threshold. -/
theorem beats_powers (A : ℝ) : (fun N : ℕ => (log N) ^ A) =o[atTop] fun N => (K N : ℝ) := by
  apply (powers A).trans_isBigO
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (by unfold gain; positivity : 0 ≤ gain N),
    Real.norm_of_nonneg (Nat.cast_nonneg (K N))]
  exact (lower_K hN).2.le

end

end Green25
