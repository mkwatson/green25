module
public import Transfer.Cuts

/-! A quotient word detects motion at one scale. -/
@[expose] public section
open Finset
namespace Transfer.Scale
variable {n m p d a b h : ℕ}

/-- Absolute difference of two natural numbers. -/
def gap (a b : ℕ) := a - b + (b - a)

/-- The shifted quotient modulo four. -/
def label (p h a : ℕ) : Fin 4 := ⟨((a + h) / p) % 4, by omega⟩

/-- Word of quotient labels for the given shift. -/
def quotient (p h : ℕ) (x : Word m d) : Word 4 d := fun i => label p h (x i).val

lemma nearby (hp : 0 < p) (hab : gap a b < 2 * p) (he : label p h a = label p h b) :
    (a + h) / p = (b + h) / p := by
  have bound (x y : ℕ) (hxy : x < y + 2 * p) : (x + h) / p < (y + h) / p + 3 := by
    rw [Nat.div_lt_iff_lt_mul hp]
    have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self ((y + h) / p))
    linarith
  unfold gap at hab
  have h1 := bound a b (by omega)
  have h2 := bound b a (by omega)
  have ht := congrArg Fin.val he
  simp only [label] at ht
  omega

lemma boundary (hp : 0 < p) (hg : gap a b ≤ p / n)
    (he : label p h a ≠ label p h b) : near p (p / n) ((a + h) % p) := by
  unfold near
  by_contra! hh
  have hl := Nat.div_add_mod (a + h) p
  unfold gap at hg
  have hl' : (a + h) / p ≤ (b + h) / p := by
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    omega
  have hu : (b + h) / p < (a + h) / p + 1 := by
    rw [Nat.div_lt_iff_lt_mul hp, add_mul, one_mul, mul_comm]
    omega
  apply he
  apply Fin.ext
  simp only [label]
  omega

lemma lock {x y : Word m d} (hn : 4 ≤ n) (hp : 0 < p) (he : Best p x h)
    (hc : quotient p h x ≠ quotient p h y →
      8 * d < n * dist (quotient p h x) (quotient p h y))
    (hl : ∀ i, gap (x i).val (y i).val ≤ p / n) :
    ∀ i, ((x i).val + h) / p = ((y i).val + h) / p := by
  have eq : quotient p h x = quotient p h y := by
    by_contra hne
    have hd : dist (quotient p h x) (quotient p h y) ≤ #(edge p n h x) := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, boundary hp (hl i) (mem_filter.mp hi).2⟩
    have := (Nat.mul_le_mul_left n hd).trans (he.edges hn hp)
    exact (hc hne).not_ge (by omega)
  intro i
  have hb := hl i
  have := Nat.div_le_self p n
  exact nearby hp (by omega) (congrFun eq i)

/-- Coordinates whose gap exceeds `p / n`. -/
def moving (p n : ℕ) (x y : Word m d) : Finset (Fin d) :=
  univ.filter fun i => p / n < gap (x i).val (y i).val

lemma spread {x y : Word m d} (hn : 4 ≤ n) (hp : 0 < p) (he : Best p x h)
    (hc : quotient p h x ≠ quotient p h y →
      8 * d < n * dist (quotient p h x) (quotient p h y))
    (hw : quotient p h x ≠ quotient p h y) :
    4 * d < n * #(moving p n x y) := by
  have hd := hc hw
  have hs : dist (quotient p h x) (quotient p h y) ≤ #(edge p n h x) + #(moving p n x y) := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro j hj
    by_cases hlt : gap (x j).val (y j).val ≤ p / n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, boundary hp hlt (mem_filter.mp hj).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hlt⟩)
  have hm := Nat.mul_le_mul_left n hs
  rw [mul_add] at hm
  have := he.edges hn hp
  omega

end Transfer.Scale
