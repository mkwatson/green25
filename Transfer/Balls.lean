module
public import Transfer.Net
public import Transfer.Partition

/-! Digit parity makes the Euclidean midpoint integral. The exceptional
set then bounds the union of sums over all classes simultaneously. -/
@[expose] public section
open Finset
namespace Transfer.Shell
noncomputable section
variable {n m d t N k : ℕ}

/-- Embed a word by its real coordinate values. -/
def point (x : Word m d) : V d := WithLp.toLp 2 (fun i => ((x i).val : ℝ))

lemma spread {u j : ℕ} (hd : d ≤ 2 ^ u) (hj : u + 2 * n ≤ 2 * j) (x y : Word (2 ^ n) d)
    (hne : x ≠ y) :
    1 ≤ Dist.dist (point x) (point y) ∧ Dist.dist (point x) (point y) ≤ 2 ^ (j) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi' : (x i).val ≠ (y i).val := fun h => hi (Fin.ext h)
  have hs : 1 ≤ Dist.dist (point x i) (point y i) := by
    rw [Real.dist_eq]
    change 1 ≤ |((x i).val : ℝ) - (y i).val|
    rcases lt_or_gt_of_ne hi' with h | h
    · have hh : ((x i).val : ℝ) + 1 ≤ (y i).val := by exact_mod_cast h
      linarith [neg_le_abs (((x i).val : ℝ) - (y i).val)]
    · have hh : ((y i).val : ℝ) + 1 ≤ (x i).val := by exact_mod_cast h
      linarith [le_abs_self (((x i).val : ℝ) - (y i).val)]
  have hu (j) : Dist.dist (point x j) (point y j) ≤ 2 ^ n := by
    have hx : ((x j).val : ℝ) < 2 ^ n := by exact_mod_cast (x j).isLt
    have hy : ((y j).val : ℝ) < 2 ^ n := by exact_mod_cast (y j).isLt
    rw [Real.dist_eq]
    change |((x j).val : ℝ) - (y j).val| ≤ _
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x j).val,
      Nat.cast_nonneg (α := ℝ) (y j).val]
  constructor
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [EuclideanSpace.dist_sq_eq]
    exact (pow_le_pow_left₀ (by norm_num) hs 2).trans
      (single_le_sum (f := fun j => Dist.dist (point x j) (point y j) ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, ((2 : ℝ) ^ n) ^ 2 :=
        sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (hu j) 2
      _ = d * ((2 : ℝ) ^ n) ^ 2 := by simp
      _ ≤ 2 ^ (u) * ((2 : ℝ) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
      _ ≤ ((2 : ℝ) ^ (j)) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma distance (H : Range t n d) (x y : Word (2 ^ n) d) (hne : x ≠ y) :
    1 ≤ Dist.dist (point x) (point y) ∧ Dist.dist (point x) (point y) ≤ 2 ^ (8 * n - 1) := by
  exact spread H.digits (by have := H.small; have := H.large; omega) x y hne

/-- Parities of the coordinates together with a label at each scale. -/
abbrev Ink (t n d : ℕ) := (Fin d → Fin 2) × (Scales n → Label n t)

lemma supply (H : Range t n d) :
    2 ^ n * Fintype.card (Ink t n d) ≤ 2 ^ (1048576 * n ^ 2 * t) := by
  simp only [Ink, Scales, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ht := H.large
  have hn := H.pos
  have h : n ≤ n ^ 2 * t :=
    (by nlinarith : n ≤ n ^ 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  linarith only [h, H.high]

/-- Turn a midpoint constraint on matching words into a sum constraint. -/
lemma parity {C : Type} (f : Word (2 ^ n) d → C) (T : Finset (Word (2 ^ n) d))
    (hf : ∀ x y, f x = f y → x ≠ y →
        ∀ w, point x + point y = point w + point w → w ∈ T) :
    ∃ F : Word (2 ^ n) d → (Fin d → Fin 2) × C,
      ∀ x y, F x = F y → x ≠ y →
        mid x y ∈ T ∧ readout x + readout y = 2 * readout (mid x y) := by
  have hn : NeZero (2 ^ n) := ⟨by positivity⟩
  refine ⟨fun x => (fun i => ⟨(x i).val % 2, by omega⟩, f x), ?_⟩
  intro x y he hne
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have hm (i) : (x i).val + (y i).val = 2 * (mid x y i).val := by
    have hi := congrArg Fin.val (congrFun ha i)
    change (x i).val % 2 = (y i).val % 2 at hi
    unfold mid half
    simp only
    omega
  refine ⟨hf _ _ hb hne _ ?_, ?_⟩
  · ext i
    change ((x i).val : ℝ) + (y i).val = (mid x y i).val + ((mid x y i).val : ℝ)
    rw [← two_mul]
    exact_mod_cast hm i
  · rw [readout, readout, ← sum_add_distrib, readout, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← add_mul, hm i, mul_assoc]

theorem cube (H : Range t n d) :
    ∃ (F : Word (2 ^ n) d → Ink t n d) (T : Finset (Word (2 ^ n) d)),
      40 * n*#T ≤ (2 ^ n) ^ d ∧ ∀ x y, F x = F y → x ≠ y →
        mid x y ∈ T ∧ readout x + readout y = 2 * readout (mid x y) := by
  have hM : Fintype.card (Word (2 ^ n) d) = (2 ^ n) ^ d := by simp [Word]
  obtain ⟨f, T, hT, hf⟩ := net H point hM
  obtain ⟨F, hF⟩ := parity f T (fun x y h hne =>
    hf x y h (distance H x y hne).1 (distance H x y hne).2)
  exact ⟨F, T, hT.trans hM.le, hF⟩

theorem intervals (H : Range t n d)
    (lo : (2 ^ n) ^ d ≤ N) (hi : N < (2 ^ n) ^ (d + 1))
    (hk : 2 ^ (1048576 * n ^ 2 * t) ≤ k) (hkN : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ 10 * n*#(sums P) < N := by
  obtain ⟨F, T, hT, hF⟩ := cube H
  obtain ⟨P, hp, hs⟩ := blocks lo hi ((supply H).trans hk) hkN T F hF
  refine ⟨P, hp, ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity) lo
  suffices 10 * n*#(sums P) * (2 ^ n) ^ d < N * (2 ^ n) ^ d from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 10 * n * (#(sums P) * (2 ^ n) ^ d) := by ring
    _ ≤ 10 * n * (2 * N*#T) := Nat.mul_le_mul_left _ hs
    _ = N * (20 * n*#T) := by ring
    _ < N * (2 ^ n) ^ d := Nat.mul_lt_mul_of_pos_left (by
      have : 0 < (2 ^ n) ^ d := by positivity
      rw [show 40 * n*#T = 2 * (20 * n*#T) by ring] at hT
      omega) hn

end

end Transfer.Shell
