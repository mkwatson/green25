module
public import Transfer.Cost

/-! Use the covering at every dyadic distance between one and the diameter. -/
@[expose] public section
open Finset Real
namespace Transfer.Shell
noncomputable section
variable {t n d : ℕ} {X : Type} [Fintype X]

/-- Labels available at a single scale. -/
abbrev Label (n t : ℕ) := Fin (2 ^ (65536 * n * t))

/-- Indices of the `8 * n` scales in the net. -/
abbrev Scales (n : ℕ) := Fin (8 * n)

theorem one (H : Range t n d) (v : X → V d) (hM : Fintype.card X = (2 ^ n) ^ d)
    (s : ℝ) (hs : 0 < s) :
    ∃ (f : X → Label n t) (T : Finset X), 40 * n * (8 * n)*#T ≤ Fintype.card X ∧
      ∀ x y, f x = f y → s ≤ 2 * dist (v x) (v y) → dist (v x) (v y) ≤ s →
        ∀ w, v x + v y = v w + v w → w ∈ T := by
  have hn := H.pos
  have hδ : 1 / (n : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤
      1 * n)
  have hb : (Fintype.card X : ℝ) * innerFactor (1 / (n : ℝ)) ^ d ≤
      ((2 : ℝ) ^ n) ^ d / 2 ^ (32 * t) := by
    rw [hM, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left H.inner (by positivity : 0 ≤ ((2 : ℝ) ^ n) ^ d)).trans
    exact le_of_eq (by ring)
  obtain ⟨k, T, f, hf, hg, hk, hT⟩ := cover v (show 0 < (n : ℝ) * s by positivity)
    (by positivity) hδ (by positivity) (by positivity) H.outer hb univ
  rw [show 1 / (n : ℝ) * (n * s) = s by field_simp] at hg
  rw [card_univ, hM, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hk hT
  have hk' : k ≤ 2 ^ (65536 * n * t) := by exact_mod_cast hk.trans H.fees.1
  refine ⟨fun x => ⟨f x, (hf x (mem_univ x)).trans_le hk'⟩, T, ?_, ?_⟩
  · rw [hM]
    have h := (mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤
        40 * (n : ℝ) * (8 * n))).trans H.fees.2
    exact_mod_cast h
  · intro x y he
    exact hg x (mem_univ _) y (mem_univ _) (congrArg Fin.val he)

lemma dyadic {a : ℝ} (ha : 1 ≤ a) (k : ℕ) (hk : a ≤ 2 ^ k) :
    ∃ j : ℕ, j ≤ k ∧ 2 ^ j ≤ 2 * a ∧ a ≤ 2 ^ j := by
  induction k with
  | zero => exact ⟨0, le_rfl, by norm_num; linarith, hk⟩
  | succ i ih =>
    by_cases h : a ≤ 2 ^ i
    · obtain ⟨j, hj, hl, hu⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, hl, hu⟩
    exact ⟨i + 1, le_rfl, by rw [pow_succ]; linarith, hk⟩

/-- Combine arbitrary uniform per-band budgets. -/
theorem assemble {J F : ℕ} (hj : 0 < J) {C : Type} (v : X → V d)
    (test : ∀ s : ℝ, 0 < s → ∃ (f : X → C) (T : Finset X),
      F * J*#T ≤ Fintype.card X ∧ ∀ x y, f x = f y →
        s ≤ 2 * dist (v x) (v y) → dist (v x) (v y) ≤ s →
        ∀ w, v x + v y = v w + v w → w ∈ T) :
    ∃ (f : X → Fin J → C) (T : Finset X), F*#T ≤ Fintype.card X ∧
      ∀ x y, f x = f y → 1 ≤ dist (v x) (v y) → dist (v x) (v y) ≤ 2 ^ (J - 1) →
        ∀ w, v x + v y = v w + v w → w ∈ T := by
  classical
  choose f T hT hf using fun i : Fin J => test (2 ^ i.val) (by positivity)
  refine ⟨fun x i => f i x, univ.biUnion T, ?_, ?_⟩
  · have hn := hj
    apply Nat.le_of_mul_le_mul_left _ (show 0 < J by omega)
    calc
      _ = F * (J)*#(univ.biUnion T) := by ring
      _ ≤ F * (J)*∑ i, #(T i) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i, F * (J)*#(T i) := by rw [mul_sum]
      _ ≤ ∑ _ : Fin J, Fintype.card X := sum_le_sum fun i _ => hT i
      _ = _ := by simp
  · intro x y he hl hu w hw
    obtain ⟨j, hj, h₁, h₂⟩ := dyadic hl _ hu
    let i : Fin J := ⟨j, by omega⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _, hf i _ _ (congrFun he i) h₁ h₂ w hw⟩

theorem net (H : Range t n d) (v : X → V d) (hM : Fintype.card X = (2 ^ n) ^ d) :
    ∃ (f : X → Scales n → Label n t) (T : Finset X), 40 * n*#T ≤ Fintype.card X ∧
      ∀ x y, f x = f y → 1 ≤ dist (v x) (v y) → dist (v x) (v y) ≤ 2 ^ (8 * n - 1) →
        ∀ w, v x + v y = v w + v w → w ∈ T := by
  exact assemble (J := 8 * n) (F := 40 * n) (by have := H.pos; omega) v (one H v hM)

end

end Transfer.Shell
