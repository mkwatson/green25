module
public import Transfer.Midpoint
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Interval.Finset.Nat

/-! Pass from a palette to precisely k nonempty classes. -/
@[expose] public section
open Finset
namespace Transfer

/-- Sums of two distinct elements of the same set. -/
def restricted (s : Finset ℕ) : Finset ℕ :=
  s.offDiag.image fun p => p.1 + p.2

/-- Union of the restricted sumsets of the parts. -/
def sums {s : Finset ℕ} (P : Finpartition s) := P.parts.biUnion restricted

variable {C : Type} [DecidableEq C] {s : Finset ℕ} {k : ℕ}

/-- Split off an initial segment. Each step creates at most one new class. -/
lemma refineColour (f : ℕ → C) (h0 : #(s.image f) ≤ k) (h1 : k ≤ #s) :
    ∃ g : ℕ → ℕ ⊕ C, #(s.image g) = k ∧ ∀ x y, g x = g y → f x = f y := by
  let F (t x : ℕ) : ℕ ⊕ C := if x < t then .inl x else .inr (f x)
  have first : #(s.image (F 0)) ≤ k := by
    have e : s.image (F 0) = (s.image f).image (Sum.inr : C → ℕ ⊕ C) := by
      simp [image_image, F, Function.comp_def]
    rw [e]
    exact card_image_le.trans h0
  have last : k ≤ #(s.image (F (s.sup id + 1))) := by
    have hi : Set.InjOn (F (s.sup id + 1)) s := by
      intro a ha b hb h
      have hA : a < s.sup id + 1 := Nat.lt_succ_of_le (le_sup (f := id) ha)
      have hB : b < s.sup id + 1 := Nat.lt_succ_of_le (le_sup (f := id) hb)
      simpa [F, hA, hB] using h
    rwa [card_image_iff.mpr hi]
  have step (t : ℕ) : #(s.image (F (t + 1))) ≤ #(s.image (F t)) + 1 := by
    have inc : s.image (F (t + 1)) ⊆ insert (F (t + 1) t) (s.image (F t)) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      by_cases h : x = t
      · subst x; exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_image.mpr ⟨x, hx, by
          simp only [F, show x < t + 1 ↔ x < t by omega]⟩)
    exact (card_le_card inc).trans (card_insert_le ..)
  obtain ⟨t, ht⟩ : ∃ t, #(s.image (F t)) = k := by
    suffices ∀ u, k ≤ #(s.image (F u)) → ∃ t, #(s.image (F t)) = k from this _ last
    intro u
    induction u with
    | zero => exact fun h => ⟨0, le_antisymm first h⟩
    | succ u ih =>
      intro hu
      by_cases h : k ≤ #(s.image (F u))
      · exact ih h
      · have hs := step u
        exact ⟨u + 1, by omega⟩
  refine ⟨F t, ht, ?_⟩
  intro x y h
  unfold F at h
  split_ifs at h <;> simp_all only [Sum.inl.injEq, Sum.inr.injEq]

lemma partition [Fintype C] (f : ℕ → C) (hk : Fintype.card C ≤ k) (h1 : k ≤ #s)
    (U : Finset ℕ) (hu : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x ≠ y → x + y ∈ U) :
    ∃ P : Finpartition s, #P.parts = k ∧ sums P ⊆ U := by
  classical
  obtain ⟨g, hg, hf⟩ := refineColour f ((card_le_univ _).trans hk) h1
  let P := Finpartition.ofSetSetoid (Setoid.ker g) s
  let B (a : ℕ ⊕ C) := s.filter fun b => a = g b
  have hP : P.parts = (s.image g).image B := by
    unfold P
    rw [Finpartition.ofSetSetoid_parts, image_image]
    apply image_congr
    intro i _
    ext j
    simp [B, Setoid.ker_def]
  refine ⟨P, ?_, ?_⟩
  · rw [hP, ← hg]
    apply card_image_iff.mpr
    intro a ha b _ e
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have hz' : z ∈ B b := e ▸ show z ∈ B (g z) from mem_filter.mpr ⟨hz, rfl⟩
    exact (mem_filter.mp hz').2.symm
  · intro n hn
    obtain ⟨t, ht, hn⟩ := mem_biUnion.mp hn
    rw [hP] at ht
    obtain ⟨a, _, rfl⟩ := mem_image.mp ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hn
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
    obtain ⟨hxs, hxa⟩ := mem_filter.mp hx
    obtain ⟨hys, hya⟩ := mem_filter.mp hy
    exact hu _ hxs _ hys (hf _ _ (hxa.symm.trans hya)) hne

theorem from_cube [Fintype C] {m d N : ℕ} [NeZero m] (hN : N ≤ m ^ d)
    (hk' : Fintype.card C ≤ k) (hkn : k ≤ N)
    (R : Finset (Word m d)) (F : Word m d → C)
    (hF : ∀ x y, F x = F y → x ≠ y →
      mid x y ∈ R ∧ readout x + readout y = 2 * readout (mid x y)) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ #(sums P) ≤ #R := by
  classical
  have hw : ∀ n : ℕ, ∃ x : Word m d, n ∈ Icc 1 N → readout x = n - 1 := by
    intro n
    by_cases hn : n ∈ Icc 1 N
    · obtain ⟨h, h'⟩ := mem_Icc.mp hn
      obtain ⟨x, hx⟩ := readout_surj (m := m) (d := d) (n - 1) (by omega)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨fun _ => 0, fun h => (hn h).elim⟩
  choose x hx using hw
  let U := R.image fun z => 2 * readout z + 2
  have h1 : k ≤ #(Icc 1 N) := by simpa using hkn
  have hu : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, F (x a) = F (x b) → a ≠ b → a + b ∈ U := by
    intro a ha b hb he hne
    have hxa := hx a ha
    have hxb := hx b hb
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    have hn : x a ≠ x b := by intro e; rw [e] at hxa; omega
    obtain ⟨hz, hh⟩ := hF _ _ he hn
    exact mem_image.mpr ⟨_, hz, by omega⟩
  obtain ⟨P, hp, hs⟩ := partition (F ∘ x) hk' h1 U hu
  exact ⟨P, hp, (card_le_card hs).trans card_image_le⟩

/-- Finite form, including incomplete top intervals. -/
theorem interval {m d N k : ℕ} [NeZero m] (hN : N ≤ m ^ d)
    (hk : m * 4 ^ d * (4 ^ d + 1) ≤ k) (hkn : k ≤ N) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧
      ((sums P).card : ℝ) * Real.exp (d * rate m) ≤ (m : ℝ) * m ^ d := by
  obtain ⟨F, hF⟩ := cube m d
  have hk' : Fintype.card (Palette m d) ≤ k := by
    simpa [Palette, Fintype.card_fun, mul_assoc] using hk
  obtain ⟨P, hp, hc⟩ := from_cube hN hk' hkn (rare m d) F hF
  refine ⟨P, hp, le_trans ?_ (rare_card (m := m) (d := d))⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

/-- Divide the interval into full cubes and at most one shorter block.
Remember the block index in the colour, and pay at most twice the length. -/
theorem blocks [Fintype C] {m d N : ℕ} [NeZero m]
    (lo : m ^ d ≤ N) (hi : N < m ^ (d + 1))
    (hk : m * Fintype.card C ≤ k) (hkn : k ≤ N)
    (R : Finset (Word m d)) (F : Word m d → C)
    (hF : ∀ x y, F x = F y → x ≠ y →
      mid x y ∈ R ∧ readout x + readout y = 2 * readout (mid x y)) :
    ∃ P : Finpartition (Icc 1 N), #P.parts = k ∧ #(sums P) * m ^ d ≤ 2 * N*#R := by
  classical
  let D := m ^ d
  let q := N / D + 1
  have hD : 0 < D := pow_pos (NeZero.pos m) _
  have hq : q ≤ m := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    rwa [mul_comm, ← pow_succ]
  have hqn : q * D ≤ 2 * N := by
    unfold q
    rw [add_mul, one_mul]
    have h := Nat.mul_div_le N D
    rw [mul_comm] at h
    change D ≤ N at lo
    omega
  choose x hx using fun a : ℕ =>
    readout_surj (m := m) (d := d) ((a - 1) % D) (Nat.mod_lt _ hD)
  let idx := fun a : ℕ => (a - 1) / D
  let f := fun a : ℕ => ((⟨idx a % q, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin q), F (x a))
  let U := ((range q) ×ˢ R).image (fun z => 2 * (z.1 * D + readout z.2) + 2)
  have top (a) (ha : a ∈ Icc 1 N) : idx a < q :=
    Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.sub_le a 1).trans (mem_Icc.mp ha).2))
  have val (a) : idx a * D + readout (x a) = a - 1 := by
    rw [hx, mul_comm]
    exact Nat.div_add_mod _ _
  have hu : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, f a = f b → a ≠ b → a + b ∈ U := by
    intro a ha b hb he hne
    obtain ⟨hidx, hc⟩ := Prod.mk.inj he
    have hidx' : idx a = idx b := by
      have h := congrArg Fin.val hidx
      simpa only [Nat.mod_eq_of_lt (top a ha), Nat.mod_eq_of_lt (top b hb)] using h
    have hxa := val a
    have hxb := val b
    rw [← hidx'] at hxb
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    have hn : x a ≠ x b := by intro e; rw [e] at hxa; omega
    obtain ⟨hz, hs⟩ := hF _ _ hc hn
    exact mem_image.mpr ⟨(idx a, mid (x a) (x b)), mem_product.mpr ⟨mem_range.mpr (top a ha), hz⟩,
      by dsimp only; omega⟩
  have hk' : Fintype.card (Fin q × C) ≤ k := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hq).trans hk
  obtain ⟨P, hp, hs⟩ := partition f hk' (by simpa using hkn) U hu
  refine ⟨P, hp, ?_⟩
  have hc : #(sums P) ≤ q*#R := by
    apply (card_le_card hs).trans
    apply card_image_le.trans
    rw [card_product, card_range]
  exact (Nat.mul_le_mul_right D hc).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hqn)

end Transfer
