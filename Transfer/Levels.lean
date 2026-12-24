module
public import Transfer.Lift
public import Transfer.SmallCode

/-! At the lower period many digits move. At the upper one no cut is crossed. -/
@[expose] public section
open Finset
namespace Transfer.Scale
variable {m n d : ℕ}

/-- The last period where a full quotient changes. One step higher all
digits stay together. In particular reduction mod four loses no change. -/
lemma adjacent {x y : Word m d} (hne : x ≠ y) (r : Levels n → ℕ)
    (top : ∀ i, ((x i).val + r ⟨2 * n, by omega⟩) / 2 ^ (2 * n) =
      ((y i).val + r ⟨2 * n, by omega⟩) / 2 ^ (2 * n)) :
    ∃ l u : Levels n, 2 ^ u.val = 2 * 2 ^ l.val ∧
      quotient (2 ^ l.val) (r l) x ≠ quotient (2 ^ l.val) (r l) y ∧
      ∀ i, ((x i).val + r u) / 2 ^ u.val = ((y i).val + r u) / 2 ^ u.val := by
  classical
  let S := univ.filter fun a : Levels n => ∃ i,
    ((x i).val + r a) / 2 ^ a.val ≠ ((y i).val + r a) / 2 ^ a.val
  have h0 : (⟨0, by omega⟩ : Levels n) ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! hr
    apply hne
    funext i
    exact Fin.ext (by simpa using hr i)
  let l := S.max' ⟨_, h0⟩
  obtain ⟨j, hj⟩ := (mem_filter.mp (max'_mem S ⟨_, h0⟩)).2
  change ((x j).val + r l) / 2 ^ l.val ≠ ((y j).val + r l) / 2 ^ l.val at hj
  have hl : l.val < 2 * n := by
    have hl' := l.isLt
    by_contra! hh
    have he : l = ⟨2 * n, by omega⟩ := Fin.ext (by change l.val = 2 * n; omega)
    rw [he] at hj
    exact hj (top j)
  let u : Levels n := ⟨l.val + 1, by omega⟩
  have he : 2 ^ u.val = 2 * 2 ^ l.val := pow_succ' 2 l.val
  have same (i) : ((x i).val + r u) / 2 ^ u.val = ((y i).val + r u) / 2 ^ u.val := by
    by_contra h
    have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, i, h⟩
    exact (show l < u from Nat.lt_succ_self l.val).not_ge (le_max' _ _ hu)
  refine ⟨l, u, he, ?_, same⟩
  intro eq
  apply hj
  apply nearby (by positivity) _ (congrFun eq j)
  have hu := same j
  have hx := Nat.div_add_mod ((x j).val + r u) (2 ^ u.val)
  have hy := Nat.div_add_mod ((y j).val + r u) (2 ^ u.val)
  rw [← hu] at hy
  have h1 := Nat.mod_lt ((x j).val + r u) (show 0 < 2 ^ u.val by positivity)
  have h2 := Nat.mod_lt ((y j).val + r u) (show 0 < 2 ^ u.val by positivity)
  unfold gap
  rw [← he]
  omega

/-- Parity and the index of the coarse interval containing a digit. -/
def tag (n : ℕ) [NeZero n] [NeZero m] (a : Fin m) : Fin 2 × Fin (4 * n) :=
  (⟨a.val % 2, by omega⟩, ⟨4 * n * a.val / m, by
    have hm := NeZero.pos m
    have hn := NeZero.pos n
    rw [Nat.div_lt_iff_lt_mul hm]
    exact Nat.mul_lt_mul_of_pos_left a.isLt (by positivity)⟩)

lemma tags [NeZero m] [NeZero n] {a b : Fin m} (he : tag n a = tag n b) :
    a.val + b.val = 2 * (half a b).val ∧ 4 * n * gap a.val b.val < m := by
  have h1 := congrArg (fun z => z.1.val) he
  have h2 := congrArg (fun z => z.2.val) he
  simp only [tag] at h1 h2
  have hx := Nat.div_add_mod (4 * n * a.val) m
  have hy := Nat.div_add_mod (4 * n * b.val) m
  have hax := Nat.mod_lt (4 * n * a.val) (NeZero.pos m)
  have hay := Nat.mod_lt (4 * n * b.val) (NeZero.pos m)
  rw [h2] at hx
  unfold half gap
  simp only [mul_add, Nat.mul_sub_left_distrib]
  constructor <;> omega

/-- Colour data recording digit tags and the auxiliary labels. -/
abbrev Paint (m n d : ℕ) := (Fin d → Fin 2 × Fin (4 * n)) ×
  (Levels n → Fin m × Fin (cost n d + 1))

lemma cube (hn : 4 ≤ n) (hm : m = 2 ^ (2 * n)) :
    ∃ F : Word m d → Paint m n d, ∀ x y, F x = F y → x ≠ y →
      mid x y ∈ thin m n d ∧ readout x + readout y = 2 * readout (mid x y) := by
  classical
  have hm0 : NeZero m := ⟨by rw [hm]; positivity⟩
  have hn0 : NeZero n := ⟨by omega⟩
  have hp (a : Levels n) : 2 ^ a.val ∣ m := by
    rw [hm]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ a.isLt)
  choose r hr using (fun (a : Levels n) (x : Word m d) => bestExists (hp a) x)
  obtain ⟨C, hC⟩ := greedy n (8 * d) (cost n d) (smallBall hn)
  refine ⟨fun x => (fun i => tag n (x i), fun a =>
    (r a x, C (quotient (2 ^ a.val) (r a x).val x))), ?_⟩
  intro x y he hne
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  have ht (i : Fin d) := tags (a := x i) (b := y i) (n := n) (congrFun he₁ i)
  have hal (i) : (x i).val + (y i).val = 2 * (mid x y i).val := (ht i).1
  refine ⟨?_, ?_⟩
  · have hsame (a : Levels n) : r a x = r a y ∧
        C (quotient (2 ^ a.val) (r a x).val x) = C (quotient (2 ^ a.val) (r a y).val y) :=
      Prod.mk.inj (congrFun he₂ a)
    have hc (a : Levels n) := hC (quotient (2 ^ a.val) (r a x).val x)
      (quotient (2 ^ a.val) (r a x).val y) (by
        have eq := (hsame a).2
        rw [← (hsame a).1] at eq
        exact eq)
    let a : Levels n := ⟨2 * n, by omega⟩
    have htop := lock hn (by positivity : 0 < 2 ^ a.val) (hr a x) (hc a) (by
      intro j
      apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
      change _ ≤ 2 ^ (2 * n)
      rw [← hm]
      have := (ht j).2
      nlinarith)
    obtain ⟨l, u, he, hdiff, hlock⟩ := adjacent hne (fun i => (r i x).val) htop
    have hmoves := spread hn (by positivity : 0 < 2 ^ l.val) (hr l x) (hc l) hdiff
    have hy := hr u y
    rw [← (hsame u).1] at hy
    refine mem_filter.mpr ⟨mem_univ _, u, r u x, ?_⟩
    exact score_mid (by omega : 0 < n) (by positivity) (hp u) (hr u x) hy hal hlock
      (gain_cost (by omega : 0 < n) hmoves (by omega))
  · rw [readout, readout, ← sum_add_distrib, readout, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← add_mul, hal i, mul_assoc]

end Transfer.Scale
