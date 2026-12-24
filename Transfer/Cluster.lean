module
public import Transfer.Volume

/-! One colour at one scale, made up of separated clusters. -/
@[expose] public section
open Finset
namespace Transfer.Shell
noncomputable section
variable {d : ℕ} {X : Type} {r δ α β q : ℝ}

/-- Factor by which the inner radius is reduced. -/
def innerFactor (δ : ℝ) := 1 - δ ^ 2 / 32

lemma inner_pos (hδ : 0 < δ) (h1 : δ ≤ 1) : 0 < innerFactor δ := by
  unfold innerFactor
  nlinarith

lemma deep {x y w z : V d} (hr : 0 < r) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hx : dist z x ≤ r) (hy : dist z y ≤ r) (he : x + y = w + w)
    (hl : δ * r ≤ 2 * dist x y) : dist z w ≤ innerFactor δ * r := by
  have hp := parallelogram_law_with_norm ℝ (z - x) (z - y)
  have e1 : z - x + (z - y) = (2 : ℝ) • (z - w) := by
    rw [two_smul, show z - x + (z - y) = z + z - (x + y) by abel, he]
    abel
  have e2 : z - x - (z - y) = y - x := by abel
  rw [e1, e2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm y x] at hp
  have e3 : 4 * dist z w ^ 2 ≤ 4 * r ^ 2 - (δ * r) ^ 2 / 4 := by
    nlinarith only [hp, pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2,
      pow_le_pow_left₀ (mul_pos hδ hr).le hl 2]
  have e4 : dist z w ^ 2 ≤ (innerFactor δ * r) ^ 2 := by
    unfold innerFactor
    nlinarith only [e3, sq_nonneg (δ ^ 2 * r)]
  exact le_of_sq_le_sq e4 (mul_pos (inner_pos hδ h1) hr).le

variable (v : X → V d)

/-- Every midpoint from the distance band has its preimage in `T`. -/
def safe (s : ℝ) (A T : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, s ≤ 2 * dist (v x) (v y) → dist (v x) (v y) ≤ s →
    ∀ w, v x + v y = v w + v w → w ∈ T

lemma join [Fintype X] [DecidableEq X] (hr : 0 < r) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (U : Finset X) (z : V d) {A T : Finset X}
    (ha : A ⊆ U \ hits v U ((1 + δ) * r) z) (hs : safe v (δ * r) A T) :
    safe v (δ * r) (hits v U r z ∪ A) (hits v univ (innerFactor δ * r) z ∪ T) := by
  have sep {x y} (hx : x ∈ hits v U r z) (hy : y ∈ A) (h : dist (v x) (v y) ≤ δ * r) : False := by
    obtain ⟨hy', hn⟩ := mem_sdiff.mp (ha hy)
    exact hn (mem_filter.mpr ⟨hy', (dist_triangle z (v x) (v y)).trans
      (by linarith [(mem_filter.mp hx).2])⟩)
  intro x hx y hy hl hu w hw
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      deep hr hδ h1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hw hl⟩)
  · exact (sep hx hy hu).elim
  · exact (sep hy hx (by rwa [dist_comm])).elim
  · exact mem_union_right _ (hs x hx y hy hl hu w hw)

/-- While over half the original points remain eligible, choose one more
ball. Charge each point removed from eligibility once, even if it is
outside the actual cluster. -/
lemma cluster [Fintype X] (hr : 0 < r) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (ha : 0 < α) (hb : 0 < β) (ha' : α * (1 + δ) ^ d ≤ 1 / 4)
    (hb' : β * Fintype.card X * (innerFactor δ) ^ d ≤ q / 4) (U : Finset X) :
    ∃ A T, A ⊆ U ∧ safe v (δ * r) A T ∧
      α * ((U.card : ℝ) - q / 2) + β * T.card ≤ (A.card : ℝ) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : (U.card : ℝ) ≤ q / 2
    · refine ⟨∅, ∅, empty_subset _, by simp [safe], ?_⟩
      simpa using mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr he)
    have hp : α * U.card * (1 + δ) ^ d + β * Fintype.card X * (innerFactor δ) ^ d < U.card := by
      linarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) U.card)]
    obtain ⟨z, hz⟩ := pick v U U hr (by linarith : 0 ≤ 1 + δ) (inner_pos hδ h1).le hp
    let C := hits v U r z
    let B := hits v U ((1 + δ) * r) z
    let D := hits v univ (innerFactor δ * r) z
    change α * B.card + β * D.card < (C.card : ℝ) at hz
    have hCB : C ⊆ B := by
      intro x hx
      obtain ⟨hu, hx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hu, by nlinarith⟩
    have hBU : B ⊆ U := filter_subset _ _
    have hc : 0 < (C.card : ℝ) := lt_of_le_of_lt (by positivity) hz
    have hne : C.Nonempty := card_pos.mp (by exact_mod_cast hc)
    have hsub : U \ B ⊂ U := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (hBU (hCB hx)))).2 (hCB hx)⟩
    obtain ⟨A, T, hA, hS, hs⟩ := ih (U \ B) hsub
    refine ⟨C ∪ A, D ∪ T, union_subset (hCB.trans hBU) (hA.trans sdiff_subset),
      join v hr hδ h1 U z hA hS, ?_⟩
    have hdis : Disjoint C A :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hA hy)).2 (hCB hx)
    have hcard : (#(U \ B) : ℝ) = U.card - (B.card : ℝ) := by
      rw [card_sdiff_of_subset hBU, Nat.cast_sub (card_le_card hBU)]
    have hcost : (#(D ∪ T) : ℝ) ≤ D.card + (T.card : ℝ) := by
      exact_mod_cast card_union_le D T
    rw [card_union_of_disjoint hdis, Nat.cast_add]
    rw [hcard] at hs
    linarith only [hs, hz, mul_le_mul_of_nonneg_left hcost hb.le]

end

end Transfer.Shell
