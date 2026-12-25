import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Three sets of seven numbers with many solutions of a*b*c = 1, by signs

Let A, B, C have seven nonzero numbers each. Suppose that each number is in at least three solutions
of a*b*c = 1 and that the defects are at most 9. The claim is that at most three points are on five
lines of solutions. The hypotheses are the same claim with conditions on the signs.

* H1: all numbers are positive.
* H2, H3: the numbers of positive elements are 5, 4, 3 and 5, 4, 4.
* H4: they are 4, 4, 3 or 4, 4, 4.

Proof of main. Changing the signs in two of the sets, or taking the sets in cyclic order, changes
neither the conditions nor the conclusion. The solutions are in four classes by sign. In each class
the products along a hook of the table are different, so there are few solutions. At least 33 are
needed. Up to the symmetries this leaves the cases above and the numbers 3, 5, 5. In that last case
the count is tight, and two different numbers would have full matchings between the same two sets.

The statement of the problem is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1
open Finset

/-! ### Two tables -/

/-- The count behind `no_three_five_five`: `X = X1+X2` at most, for three numbers. -/
theorem count_355 {X Y Z X1 Y1 Z1 X2 Y2 Z2 l : ℕ} (l8 : 4*2 ≤ l) (D : (6-X)+(6-Y)+(6-Z)+l ≤ 9)
    (S1 : X1+Y1+Z1 ≤ 13) (S2 : X2+Y2+Z2 ≤ 4) (a1 : X ≤ X1+X2) (a2 : Y ≤ Y1+Y2) (a3 : Z ≤ Z1+Z2)
    (b1 : X1 ≤ 5) (b2 : Y1 ≤ 5) (b3 : Z1 ≤ 5) (c1 : X2 ≤ 2) (c2 : Y2 ≤ 2) (c3 : Z2 ≤ 2)
    (d1 : ¬(5 ≤ X1 ∧ 5 ≤ Y1)) (d2 : ¬(5 ≤ X1 ∧ 5 ≤ Z1)) (d3 : ¬(5 ≤ Y1 ∧ 5 ≤ Z1))
    (e1 : ¬(2 ≤ X2 ∧ 2 ≤ Y2)) (e2 : ¬(2 ≤ X2 ∧ 2 ≤ Z2)) (e3 : ¬(2 ≤ Y2 ∧ 2 ≤ Z2)) :
    4 ≤ X1 ∧ 4 ≤ Y1 ∧ 4 ≤ Z1 ∧ 1 ≤ X2 ∧ 1 ≤ Y2 ∧ 1 ≤ Z2 ∧
      ((5 ≤ X1 ∧ 2 ≤ Y2) ∨ (5 ≤ X1 ∧ 2 ≤ Z2) ∨ (5 ≤ Y1 ∧ 2 ≤ X2) ∨ (5 ≤ Y1 ∧ 2 ≤ Z2) ∨ (5 ≤ Z1 ∧ 2 ≤ X2) ∨
        (5 ≤ Z1 ∧ 2 ≤ Y2)) := by
  have D' : (6-X)+(6-Y)+(6-Z) ≤ 1 := by omega
  clear D l8
  have x5 : 5 ≤ X := by omega
  have y5 : 5 ≤ Y := by omega
  have z5 : 5 ≤ Z := by omega
  have T : 17 ≤ X+Y+Z := by omega
  have x6 : X ≤ 6 := by omega
  have y6 : Y ≤ 6 := by omega
  have z6 : Z ≤ 6 := by omega
  clear D'
  have s1 : X1+Y1+Z1 = 13 := by omega
  have s2 : X2+Y2+Z2 = 4 := by omega
  have t1 : X = X1+X2 := by omega
  have t2 : Y = Y1+Y2 := by omega
  have t3 : Z = Z1+Z2 := by omega
  subst t1 t2 t3
  clear a1 a2 a3 S1 S2 T
  have F : 5 ≤ X1 ∨ 5 ≤ Y1 ∨ 5 ≤ Z1 := by clear d1 d2 d3 e1 e2 e3; omega
  have G : 2 ≤ X2 ∨ 2 ≤ Y2 ∨ 2 ≤ Z2 := by clear d1 d2 d3 e1 e2 e3; omega
  rcases F with f | f | f <;> rcases G with g | g | g <;>
    simp only [f,g,true_and,and_true,not_le] at d1 d2 d3 e1 e2 e3 <;> first | (exfalso; omega) | omega

theorem sign_bool : ((List.range 8).all fun p => (List.range 8).all fun q => (List.range 8).all fun r =>
    decide (33 ≤ (∑ k ∈ range (min p q), min r (p+q-1-2*k))+(∑ k ∈ range (min p (7-q)), min (7-r) (p+(7-q)-1-2*k))+
      (∑ k ∈ range (min (7-p) q), min (7-r) (7-p+q-1-2*k))+
      (∑ k ∈ range (min (7-p) (7-q)), min r (7-p+(7-q)-1-2*k)) →
    (p = 0 ∨ 3 ≤ min q r+min (7-q) (7-r)) ∧ (p = 7 ∨ 3 ≤ min q (7-r)+min (7-q) r) →
    (q = 0 ∨ 3 ≤ min r p+min (7-r) (7-p)) ∧ (q = 7 ∨ 3 ≤ min r (7-p)+min (7-r) p) →
    (r = 0 ∨ 3 ≤ min p q+min (7-p) (7-q)) ∧ (r = 7 ∨ 3 ≤ min p (7-q)+min (7-p) q) →
    ∃ s ∈ ([(5,4,3),(5,4,4),(4,4,3),(4,4,4),(7,7,7),(3,5,5)] : List (ℕ × ℕ × ℕ)), ∃ t ∈ [(p,q,r),(q,r,p),(r,p,q)],
      t ∈ [(s.1,s.2.1,s.2.2),(s.1,7-s.2.1,7-s.2.2),(7-s.1,s.2.1,7-s.2.2),(7-s.1,7-s.2.1,s.2.2)])) = true := by
  decide +kernel

/-- The signs that the counts leave: six types, each with the changes of sign in two sets and the cyclic order. -/
theorem sign_table : ∀ p < 8, ∀ q < 8, ∀ r < 8,
    33 ≤ (∑ k ∈ range (min p q), min r (p+q-1-2*k))+(∑ k ∈ range (min p (7-q)), min (7-r) (p+(7-q)-1-2*k))+
      (∑ k ∈ range (min (7-p) q), min (7-r) (7-p+q-1-2*k))+
      (∑ k ∈ range (min (7-p) (7-q)), min r (7-p+(7-q)-1-2*k)) →
    (p = 0 ∨ 3 ≤ min q r+min (7-q) (7-r)) ∧ (p = 7 ∨ 3 ≤ min q (7-r)+min (7-q) r) →
    (q = 0 ∨ 3 ≤ min r p+min (7-r) (7-p)) ∧ (q = 7 ∨ 3 ≤ min r (7-p)+min (7-r) p) →
    (r = 0 ∨ 3 ≤ min p q+min (7-p) (7-q)) ∧ (r = 7 ∨ 3 ≤ min p (7-q)+min (7-p) q) →
    ∃ s ∈ ([(5,4,3),(5,4,4),(4,4,3),(4,4,4),(7,7,7),(3,5,5)] : List (ℕ × ℕ × ℕ)), ∃ t ∈ [(p,q,r),(q,r,p),(r,p,q)],
      t ∈ [(s.1,s.2.1,s.2.2),(s.1,7-s.2.1,7-s.2.2),(7-s.1,s.2.1,7-s.2.2),(7-s.1,7-s.2.1,s.2.2)] := by
  intro p hp q hq r hr
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sign_bool p (List.mem_range.mpr hp)) q
    (List.mem_range.mpr hq)) r (List.mem_range.mpr hr)
  exact of_decide_eq_true h

open scoped Classical

/-! ### The hypotheses -/

/-- All 21 numbers are positive. -/
def H1 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (∀ a ∈ A, 0 < a) → (∀ b ∈ B, 0 < b) → (∀ c ∈ C, 0 < c) →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3
/-- Five, four and three of the numbers in the sets are positive. -/
def H2 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (A.filter (0 < ·)).card = 5 → (B.filter (0 < ·)).card = 4 → (C.filter (0 < ·)).card = 3 →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3
/-- Five, four and four of the numbers in the sets are positive. -/
def H3 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (A.filter (0 < ·)).card = 5 → (B.filter (0 < ·)).card = 4 → (C.filter (0 < ·)).card = 4 →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3
/-- Four of the numbers are positive in two sets, three or four in the last set. -/
def H4 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    (A.filter (0 < ·)).card = 4 → (B.filter (0 < ·)).card = 4 → (C.filter (0 < ·)).card ∈ ({3,4} : Set ℕ) →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3
/-! ### Counting solutions -/

/-- The products along a hook are different, so `C` bounds their number. -/
theorem grid (Z : Finset ℝ) : ∀ (n : ℕ) (X Y : Finset ℝ), X.card = n → 0 ∉ X → 0 ∉ Y → Set.InjOn abs (X : Set ℝ) →
    Set.InjOn abs (Y : Set ℝ) → ((X ×ˢ Y).filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1).card ≤
      ∑ k ∈ range (min X.card Y.card), min Z.card (X.card+Y.card-1-2*k) := by
  intro n
  induction n with
  | zero =>
    intro X Y hn _ _ _ _
    have : X = ∅ := card_eq_zero.mp hn
    subst this; simp
  | succ n ih =>
    intro X Y hn hX hY iX iY
    rcases Y.eq_empty_or_nonempty with rfl | neY
    · simp
    have neX : X.Nonempty := card_pos.mp (by omega)
    obtain ⟨M,hM,maxM⟩ := X.exists_max_image abs neX
    obtain ⟨m,hm,minm⟩ := Y.exists_min_image abs neY
    have cX : (X.erase M).card = n := by rw [card_erase_of_mem hM]; omega
    obtain ⟨q,hq⟩ : ∃ q, Y.card = q+1 := ⟨Y.card-1,by have := card_pos.mpr neY; omega⟩
    have cY : (Y.erase m).card = q := by rw [card_erase_of_mem hm]; omega
    have I := ih (X.erase M) (Y.erase m) cX (fun h => hX (mem_of_mem_erase h)) (fun h => hY (mem_of_mem_erase h))
      (iX.mono (by simp)) (iY.mono (by simp))
    let H : Finset (ℝ × ℝ) := X ×ˢ {m} ∪ {M} ×ˢ Y.erase m
    have cH : H.card ≤ n+q+1 := by
      refine (card_union_le _ _).trans ?_
      rw [card_product,card_product,card_singleton,card_singleton,cY]; omega
    have sub : ((X ×ˢ Y).filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1) ⊆ (H.filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1) ∪
        (((X.erase M) ×ˢ (Y.erase m)).filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1) := by
      intro t ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      obtain ⟨x,y⟩ := mem_product.mp h1
      by_cases e : t.2 = m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ (mem_product.mpr ⟨x,mem_singleton.mpr e⟩),h2⟩)
      by_cases f : t.1 = M
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr f,
          mem_erase.mpr ⟨e,y⟩⟩),h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨f,x⟩,mem_erase.mpr ⟨e,y⟩⟩,h2⟩)
    have hook : (H.filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1).card ≤ Z.card := by
      refine card_le_card_of_injOn (fun t => (t.1*t.2)⁻¹) (fun t ht => ?_) fun s hs t ht e => ?_
      · obtain ⟨c,hc,h⟩ := (mem_filter.mp (mem_coe.mp ht)).2
        have : (t.1*t.2)⁻¹ = c := inv_eq_of_mul_eq_one_right h
        simp only [this]; exact mem_coe.mpr hc
      · have e : s.1*s.2 = t.1*t.2 := inv_injective e
        have pM : 0 < |M| := abs_pos.mpr fun h => hX (h ▸ hM)
        have m0 : m ≠ 0 := fun h => hY (h ▸ hm)
        have strict : ∀ y ∈ Y.erase m, |m| < |y| := fun y hy => by
          obtain ⟨p,q⟩ := mem_erase.mp hy
          exact lt_of_le_of_ne (minm y q) fun h => p (iY hm q h).symm
        have cross : ∀ x ∈ X, ∀ y ∈ Y.erase m, x*m ≠ M*y := fun x hx y hy h => by
          have := congrArg abs h
          rw [abs_mul,abs_mul] at this
          have := mul_le_mul_of_nonneg_right (maxM x hx) (abs_nonneg m)
          have := mul_lt_mul_of_pos_left (strict y hy) pM
          linarith
        have key : ∀ u ∈ H, (u.1 ∈ X ∧ u.2 = m) ∨ (u.1 = M ∧ u.2 ∈ Y.erase m) := fun u hu => by
          rcases mem_union.mp hu with h | h
          · exact Or.inl ⟨(mem_product.mp h).1,mem_singleton.mp (mem_product.mp h).2⟩
          · exact Or.inr ⟨mem_singleton.mp (mem_product.mp h).1,(mem_product.mp h).2⟩
        rcases key s (mem_filter.mp (mem_coe.mp hs)).1 with ⟨a,b⟩ | ⟨a,b⟩ <;>
          rcases key t (mem_filter.mp (mem_coe.mp ht)).1 with ⟨a',b'⟩ | ⟨a',b'⟩
        · rw [b,b'] at e; exact Prod.ext (mul_right_cancel₀ m0 e) (b.trans b'.symm)
        · rw [b,a'] at e; exact absurd e (cross _ a _ b')
        · rw [a,b'] at e; exact absurd e.symm (cross _ a' _ b)
        · rw [a,a'] at e; exact Prod.ext (a.trans a'.symm) (mul_left_cancel₀ (fun h => by simp [h] at pM) e)
    have h1 := card_le_card sub
    have h2 := card_union_le (H.filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1)
      (((X.erase M) ×ˢ (Y.erase m)).filter fun t => ∃ c ∈ Z, t.1*t.2*c = 1)
    have h3 := (card_filter_le H fun t => ∃ c ∈ Z, t.1*t.2*c = 1).trans cH
    rw [cX,cY] at I
    rw [hn,hq,show min (n+1) (q+1) = min n q+1 by omega,sum_range_succ']
    have e : ∀ k, n+1+(q+1)-1-2*(k+1) = n+q-1-2*k := fun k => by omega
    simp only [e]
    omega

theorem abs_inj_pos (A : Finset ℝ) : Set.InjOn abs ((A.filter (0 < ·) : Finset ℝ) : Set ℝ) := fun x hx y hy e => by
  have p := (mem_filter.mp (mem_coe.mp hx)).2
  have q := (mem_filter.mp (mem_coe.mp hy)).2
  rwa [abs_of_pos p,abs_of_pos q] at e

theorem abs_inj_neg (A : Finset ℝ) : Set.InjOn abs ((A.filter (¬0 < ·) : Finset ℝ) : Set ℝ) := fun x hx y hy e => by
  have p := not_lt.mp (mem_filter.mp (mem_coe.mp hx)).2
  have q := not_lt.mp (mem_filter.mp (mem_coe.mp hy)).2
  rw [abs_of_nonpos p,abs_of_nonpos q] at e; exact neg_injective e

theorem parts_card (A : Finset ℝ) : (A.filter (0 < ·)).card+(A.filter (¬0 < ·)).card = A.card :=
  card_filter_add_card_filter_not _

theorem zero_parts {A : Finset ℝ} (h : 0 ∉ A) : 0 ∉ A.filter (0 < ·) ∧ 0 ∉ A.filter (¬0 < ·) :=
  ⟨fun k => h (mem_filter.mp k).1,fun k => h (mem_filter.mp k).1⟩

/-- The signs of the numbers in a solution. -/
theorem sol_signs {a b c : ℝ} (h : a*b*c = 1) : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ b < 0 ∧ c < 0) ∨
    (a < 0 ∧ 0 < b ∧ c < 0) ∨ (a < 0 ∧ b < 0 ∧ 0 < c) := by
  have a0 : a ≠ 0 := by rintro rfl; simp at h
  have b0 : b ≠ 0 := by rintro rfl; simp at h
  have c0 : c ≠ 0 := by rintro rfl; simp at h
  rcases lt_or_gt_of_ne a0 with x | x <;> rcases lt_or_gt_of_ne b0 with y | y <;> rcases lt_or_gt_of_ne c0 with z | z
  · have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg x y) z; linarith
  · simp [x,y,z]
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos x y) z; linarith
  · simp [x,y,z]
  · have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg x y) z; linarith
  · have := mul_neg_of_pos_of_neg (mul_pos x y) z; linarith
  · simp [x,y,z]

theorem pairs_split {A B C : Finset ℝ} (cA : A.card = 7) (cB : B.card = 7) (cC : C.card = 7) (hA : 0 ∉ A)
    (hB : 0 ∉ B) {p q r : ℕ} (hp : (A.filter (0 < ·)).card = p) (hq : (B.filter (0 < ·)).card = q)
    (hr : (C.filter (0 < ·)).card = r) : ((A ×ˢ B).filter fun t => ∃ c ∈ C, t.1*t.2*c = 1).card ≤
      (∑ k ∈ range (min p q), min r (p+q-1-2*k))+(∑ k ∈ range (min p (7-q)), min (7-r) (p+(7-q)-1-2*k))+
      (∑ k ∈ range (min (7-p) q), min (7-r) (7-p+q-1-2*k))+
      (∑ k ∈ range (min (7-p) (7-q)), min r (7-p+(7-q)-1-2*k)) := by
  have sub : ((A ×ˢ B).filter fun t => ∃ c ∈ C, t.1*t.2*c = 1) ⊆
      ((((A.filter (0 < ·)) ×ˢ (B.filter (0 < ·))).filter fun t => ∃ c ∈ C.filter (0 < ·), t.1*t.2*c = 1) ∪
        (((A.filter (0 < ·)) ×ˢ (B.filter (¬0 < ·))).filter fun t => ∃ c ∈ C.filter (¬0 < ·), t.1*t.2*c = 1)) ∪
      ((((A.filter (¬0 < ·)) ×ˢ (B.filter (0 < ·))).filter fun t => ∃ c ∈ C.filter (¬0 < ·), t.1*t.2*c = 1) ∪
        (((A.filter (¬0 < ·)) ×ˢ (B.filter (¬0 < ·))).filter fun t => ∃ c ∈ C.filter (0 < ·), t.1*t.2*c = 1)) := by
    intro t ht
    obtain ⟨h1,c,hc,e⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp h1
    simp only [mem_union,mem_filter,mem_product]
    rcases sol_signs e with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩
    · exact Or.inl (Or.inl ⟨⟨⟨ha,x⟩,hb,y⟩,c,⟨hc,z⟩,e⟩)
    · exact Or.inl (Or.inr ⟨⟨⟨ha,x⟩,hb,y.not_gt⟩,c,⟨hc,z.not_gt⟩,e⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨ha,x.not_gt⟩,hb,y⟩,c,⟨hc,z.not_gt⟩,e⟩)
    · exact Or.inr (Or.inr ⟨⟨⟨ha,x.not_gt⟩,hb,y.not_gt⟩,c,⟨hc,z⟩,e⟩)
  have pA := parts_card A; have pB := parts_card B; have pC := parts_card C
  have eA : (A.filter (¬0 < ·)).card = 7-p := by omega
  have eB : (B.filter (¬0 < ·)).card = 7-q := by omega
  have eC : (C.filter (¬0 < ·)).card = 7-r := by omega
  have b1 := grid (C.filter (0 < ·)) _ _ _ rfl (zero_parts hA).1 (zero_parts hB).1 (abs_inj_pos A) (abs_inj_pos B)
  have b2 := grid (C.filter (¬0 < ·)) _ _ _ rfl (zero_parts hA).1 (zero_parts hB).2 (abs_inj_pos A) (abs_inj_neg B)
  have b3 := grid (C.filter (¬0 < ·)) _ _ _ rfl (zero_parts hA).2 (zero_parts hB).1 (abs_inj_neg A) (abs_inj_pos B)
  have b4 := grid (C.filter (0 < ·)) _ _ _ rfl (zero_parts hA).2 (zero_parts hB).2 (abs_inj_neg A) (abs_inj_neg B)
  rw [hp,hq,hr] at b1; rw [hp,eB,eC] at b2; rw [eA,hq,eC] at b3; rw [eA,eB,hr] at b4
  have := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _)))
  rw [add_assoc]
  refine this.trans (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))
  · exact le_trans (le_of_eq (by congr)) b1
  · exact le_trans (le_of_eq (by congr)) b2
  · exact le_trans (le_of_eq (by congr)) b3
  · exact le_trans (le_of_eq (by congr)) b4

section
variable {N : Finset ℝ → Finset ℝ → ℝ → ℕ} (hN : ∀ B C a, N B C a = (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card)
include hN

theorem fibre (A B C : Finset ℝ) :
    ((A ×ˢ B).filter fun t => ∃ c ∈ C, t.1*t.2*c = 1).card = ∑ a ∈ A, N B C a := by
  rw [card_filter,sum_product]
  exact sum_congr rfl fun a _ => by rw [hN,card_filter]

/-- At least 33 solutions. -/
theorem pairs_ge {A B C : Finset ℝ} (s : A.card = 7) (n : ∑ a ∈ A, (6-N B C a) ≤ 9) :
    33 ≤ ((A ×ˢ B).filter fun t => ∃ c ∈ C, t.1*t.2*c = 1).card := by
  have : ∑ a ∈ A, 6 ≤ ∑ a ∈ A, (6-N B C a)+∑ a ∈ A, N B C a := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => by omega
  rw [← fibre hN,sum_const,s,smul_eq_mul] at this
  omega

/-- The solutions with one number: `b` and `c` have the same sign, or opposite signs. -/
theorem count_le {B C : Finset ℝ} {a : ℝ} (a0 : a ≠ 0) :
    N B C a ≤
      if 0 < a then min (B.filter (0 < ·)).card (C.filter (0 < ·)).card+min (B.filter (¬0 < ·)).card (C.filter (¬0 < ·)).card
      else min (B.filter (0 < ·)).card (C.filter (¬0 < ·)).card+min (B.filter (¬0 < ·)).card (C.filter (0 < ·)).card := by
  have one : ∀ {X Y : Finset ℝ}, X ⊆ B → ((X.filter fun b => ∃ c ∈ C, a*b*c = 1) : Finset ℝ).card ≤ X.card ∧
      ((∀ b ∈ X, ∀ c ∈ C, a*b*c = 1 → c ∈ Y) → (X.filter fun b => ∃ c ∈ C, a*b*c = 1).card ≤ Y.card) := by
    intro X Y sub
    refine ⟨card_filter_le _ _,fun h => card_le_card_of_injOn (fun b => (a*b)⁻¹) (fun b hb => ?_) fun b _ b' _ e => ?_⟩
    · obtain ⟨x,c,hc,k⟩ := mem_filter.mp (mem_coe.mp hb)
      have : (a*b)⁻¹ = c := inv_eq_of_mul_eq_one_right k
      simp only [this]; exact mem_coe.mpr (h b x c hc k)
    · exact mul_left_cancel₀ a0 (inv_injective e)
  have cover : N B C a ≤ ((B.filter (0 < ·)).filter fun b => ∃ c ∈ C, a*b*c = 1).card+
      ((B.filter (¬0 < ·)).filter fun b => ∃ c ∈ C, a*b*c = 1).card := by
    rw [hN]; refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    obtain ⟨x,k⟩ := mem_filter.mp hb
    by_cases y : 0 < b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,y⟩,k⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,y⟩,k⟩)
  have P := @one (B.filter (0 < ·))
  have N := @one (B.filter (¬0 < ·))
  have pb : ∀ b ∈ (B.filter (0 < ·)), 0 < b := fun b hb => (mem_filter.mp hb).2
  have nb : ∀ b ∈ (B.filter (¬0 < ·)), ¬0 < b := fun b hb => (mem_filter.mp hb).2
  split_ifs with h
  · have p := (P (Y := (C.filter (0 < ·))) (filter_subset _ _)).2 fun b hb c hc k => mem_filter.mpr ⟨hc,by
      have := pb b hb
      rcases sol_signs k with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> linarith⟩
    have n := (N (Y := (C.filter (¬0 < ·))) (filter_subset _ _)).2 fun b hb c hc k => mem_filter.mpr ⟨hc,by
      have := not_lt.mp (nb b hb)
      rcases sol_signs k with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> linarith⟩
    have p' := (P (Y := ∅) (filter_subset _ _)).1
    have n' := (N (Y := ∅) (filter_subset _ _)).1
    omega
  · have p := (P (Y := (C.filter (¬0 < ·))) (filter_subset _ _)).2 fun b hb c hc k => mem_filter.mpr ⟨hc,by
      have := pb b hb
      rcases sol_signs k with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> linarith⟩
    have n := (N (Y := (C.filter (0 < ·))) (filter_subset _ _)).2 fun b hb c hc k => mem_filter.mpr ⟨hc,by
      have := not_lt.mp (nb b hb)
      rcases sol_signs k with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> linarith⟩
    have p' := (P (Y := ∅) (filter_subset _ _)).1
    have n' := (N (Y := ∅) (filter_subset _ _)).1
    omega

theorem row_bound {A B C : Finset ℝ} (cA : A.card = 7) (cB : B.card = 7) (cC : C.card = 7) (hA : 0 ∉ A)
    (three : ∀ a ∈ A, 3 ≤ N B C a) {p q r : ℕ} (hp : (A.filter (0 < ·)).card = p) (hq : (B.filter (0 < ·)).card = q)
    (hr : (C.filter (0 < ·)).card = r) :
    (p = 0 ∨ 3 ≤ min q r+min (7-q) (7-r)) ∧ (p = 7 ∨ 3 ≤ min q (7-r)+min (7-q) r) := by
  have pA := parts_card A; have pB := parts_card B; have pC := parts_card C
  constructor
  · by_cases h : (A.filter (0 < ·)).card = 0
    · exact Or.inl (hp.symm.trans h)
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨x,y⟩ := mem_filter.mp ha
      have := (three a x).trans (count_le hN y.ne')
      rw [if_pos y] at this
      exact Or.inr (by omega)
  · by_cases h : (A.filter (¬0 < ·)).card = 0
    · exact Or.inl (by omega)
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨x,y⟩ := mem_filter.mp ha
      have := (three a x).trans (count_le hN fun e => hA (e ▸ x))
      rw [if_neg y] at this
      exact Or.inr (by omega)

/-! ### Full matchings, and the numbers 3, 5, 5 -/

/-- A full matching determines the power of the number. -/
theorem full_match {Y Z : Finset ℝ} {a : ℝ} (c : Y.card = Z.card) (a0 : a ≠ 0) (h : Y.card ≤ N Y Z a) :
    a^Y.card*((∏ y ∈ Y, y)*∏ z ∈ Z, z) = 1 := by
  rw [hN] at h
  have all : Y.filter (fun b => ∃ c ∈ Z, a*b*c = 1) = Y := eq_of_subset_of_card_le (filter_subset _ _) h
  have get : ∀ y ∈ Y, a*y ≠ 0 ∧ (a*y)⁻¹ ∈ Z := fun y hy => by
    rw [← all] at hy
    obtain ⟨-,z,hz,e⟩ := mem_filter.mp hy
    exact ⟨left_ne_zero_of_mul_eq_one e,(inv_eq_of_mul_eq_one_right e).symm ▸ hz⟩
  have inj : Set.InjOn (fun y => (a*y)⁻¹) (Y : Set ℝ) := fun x _ y _ e => mul_left_cancel₀ a0 (inv_injective e)
  have im : Y.image (fun y => (a*y)⁻¹) = Z := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_image_of_injOn inj,c])
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (get y hy).2
  rw [← im,prod_image inj,← mul_assoc,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_eq_one fun y hy => mul_inv_cancel₀ (get y hy).1

theorem full_unique {Y Z : Finset ℝ} {a b : ℝ} (c : Y.card = Z.card) (n : Y.card ≠ 0) (pa : 0 < a) (pb : 0 < b)
    (ha : Y.card ≤ N Y Z a) (hb : Y.card ≤ N Y Z b) : a = b := by
  have h := full_match hN c pa.ne' ha
  have k := full_match hN c pb.ne' hb
  exact (pow_left_inj₀ pa.le pb.le n).mp (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans k.symm))

theorem N_le (Y Z : Finset ℝ) (a : ℝ) : N Y Z a ≤ Y.card := by rw [hN]; exact card_filter_le _ _

/-- The solutions avoid two numbers. -/
theorem N_erase {Y Z : Finset ℝ} {a m n : ℝ} (h1 : ∀ z ∈ Z, a*m*z ≠ 1) (h2 : ∀ y ∈ Y, a*y*n ≠ 1) :
    N Y Z a ≤ N (Y.erase m) (Z.erase n) a := by
  rw [hN,hN]
  refine card_le_card fun y hy => ?_
  obtain ⟨u,z,hz,e⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun k => h1 z hz (k ▸ e),u⟩,z,
    mem_erase.mpr ⟨fun k => h2 y u (k ▸ e),hz⟩,e⟩

/-- With five solutions for `a`, two numbers on the same side of `a` do not both have four. -/
theorem five_four_four {Y Z : Finset ℝ} {a b c : ℝ} (cY : Y.card = 5) (cZ : Z.card = 5) (pY : ∀ y ∈ Y, 0 < y)
    (pZ : ∀ z ∈ Z, 0 < z) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (side : (a < b ∧ a < c) ∨ (b < a ∧ c < a))
    (ha : 5 ≤ N Y Z a) (hb : 4 ≤ N Y Z b) (hc : 4 ≤ N Y Z c) : b = c := by
  have all : Y.filter (fun b => ∃ c ∈ Z, a*b*c = 1) = Y :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [cY,← hN]; exact ha)
  have get : ∀ y ∈ Y, ∃ z ∈ Z, a*y*z = 1 := fun y hy => by rw [← all] at hy; exact (mem_filter.mp hy).2
  have get' : ∀ z ∈ Z, ∃ y ∈ Y, a*y*z = 1 := fun z hz => by
    have inj : Set.InjOn (fun y => (a*y)⁻¹) (Y : Set ℝ) := fun x _ y _ e =>
      mul_left_cancel₀ pa.ne' (inv_injective e)
    have im : Y.image (fun y => (a*y)⁻¹) = Z := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_image_of_injOn inj,cY,cZ])
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨z,hz,e⟩ := get y hy
      exact (inv_eq_of_mul_eq_one_right e).symm ▸ hz
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact ⟨y,hy,mul_inv_cancel₀ (mul_pos pa (pY y hy)).ne'⟩
  have neY : Y.Nonempty := card_pos.mp (by omega)
  have neZ : Z.Nonempty := card_pos.mp (by omega)
  have fin : ∀ m ∈ Y, ∀ n ∈ Z, (∀ x, x = b ∨ x = c → (∀ z ∈ Z, x*m*z ≠ 1) ∧ ∀ y ∈ Y, x*y*n ≠ 1) → b = c := by
    intro m hm n hn h
    have eY : (Y.erase m).card = 4 := by rw [card_erase_of_mem hm,cY]
    have eZ : (Z.erase n).card = 4 := by rw [card_erase_of_mem hn,cZ]
    exact full_unique hN (eY.trans eZ.symm) (by omega) pb pc
      (by rw [eY]; exact hb.trans (N_erase hN (h b (Or.inl rfl)).1 (h b (Or.inl rfl)).2))
      (by rw [eY]; exact hc.trans (N_erase hN (h c (Or.inr rfl)).1 (h c (Or.inr rfl)).2))
  rcases side with ⟨s,t⟩ | ⟨s,t⟩
  · obtain ⟨m,hm,xm⟩ := Y.exists_max_image id neY
    obtain ⟨n,hn,xn⟩ := Z.exists_max_image id neZ
    refine fin m hm n hn fun x hx => ?_
    have ax : a < x := by rcases hx with rfl | rfl <;> assumption
    constructor
    · intro z hz e
      obtain ⟨y,hy,k⟩ := get' z hz
      have h1 : a*y*z ≤ a*m*z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (xm y hy) pa.le) (pZ z hz).le
      have h2 : a*m*z < x*m*z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ax (pY m hm)) (pZ z hz)
      linarith
    · intro y hy e
      obtain ⟨z,hz,k⟩ := get y hy
      have h1 : a*y*z ≤ a*y*n := mul_le_mul_of_nonneg_left (xn z hz) (mul_pos pa (pY y hy)).le
      have h2 : a*y*n < x*y*n := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ax (pY y hy)) (pZ n hn)
      linarith
  · obtain ⟨m,hm,xm⟩ := Y.exists_min_image id neY
    obtain ⟨n,hn,xn⟩ := Z.exists_min_image id neZ
    refine fin m hm n hn fun x hx => ?_
    have ax : x < a := by rcases hx with rfl | rfl <;> assumption
    constructor
    · intro z hz e
      obtain ⟨y,hy,k⟩ := get' z hz
      have h1 : a*m*z ≤ a*y*z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (xm y hy) pa.le) (pZ z hz).le
      have h2 : x*m*z < a*m*z := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ax (pY m hm)) (pZ z hz)
      linarith
    · intro y hy e
      obtain ⟨z,hz,k⟩ := get y hy
      have h1 : a*y*n ≤ a*y*z := mul_le_mul_of_nonneg_left (xn z hz) (mul_pos pa (pY y hy)).le
      have h2 : x*y*n < a*y*n := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ax (pY y hy)) (pZ n hn)
      linarith

/-- In a `2 × 2` table: if `b` has two solutions and `a`, `c` have one, then `a c = b²`. -/
theorem two_one_one {Y Z : Finset ℝ} {a b c : ℝ} (cY : Y.card = 2) (cZ : Z.card = 2) (hab : a ≠ b) (hbc : c ≠ b)
    (hac : a ≠ c) (ha : 1 ≤ N Y Z a) (hb : 2 ≤ N Y Z b) (hc : 1 ≤ N Y Z c) : a*c = b*b := by
  have P0 := fun h : b ≠ 0 => full_match hN (cY.trans cZ.symm) h (by rw [cY]; exact hb)
  rw [hN] at ha hb hc
  have b0 : b ≠ 0 := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Y.filter fun y => ∃ z ∈ Z, b*y*z = 1).card from by
      exact lt_of_lt_of_le (by norm_num) hb)
    obtain ⟨-,z,-,e⟩ := mem_filter.mp hy
    rintro rfl; simp at e
  have P := P0 b0
  have all : Y.filter (fun y => ∃ z ∈ Z, b*y*z = 1) = Y :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [cY]; exact hb)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Y.filter fun y => ∃ z ∈ Z, a*y*z = 1).card from ha)
  obtain ⟨y',hy'⟩ := card_pos.mp (show 0 < (Y.filter fun y => ∃ z ∈ Z, c*y*z = 1).card from hc)
  obtain ⟨hy,z,hz,e⟩ := mem_filter.mp hy
  obtain ⟨hy',z',hz',e'⟩ := mem_filter.mp hy'
  have uniq : ∀ {p q u v : ℝ}, p*u*v = 1 → q*u*v = 1 → p = q := fun {p q u v} h k => by
    have : u*v ≠ 0 := by intro h0; rw [mul_assoc,h0] at h; simp at h
    exact mul_right_cancel₀ this (by linear_combination h-k)
  -- the partner of a number under `b`
  obtain ⟨w,hw,f⟩ := (mem_filter.mp (all.symm ▸ hy : y ∈ Y.filter fun y => ∃ z ∈ Z, b*y*z = 1)).2
  obtain ⟨w',hw',f'⟩ := (mem_filter.mp (all.symm ▸ hy' : y' ∈ Y.filter fun y => ∃ z ∈ Z, b*y*z = 1)).2
  have zw : z ≠ w := fun k => hab (uniq e (k ▸ f))
  have zw' : z' ≠ w' := fun k => hbc (uniq e' (k ▸ f'))
  have two : ∀ {S : Finset ℝ} {u v t : ℝ}, S.card = 2 → u ∈ S → v ∈ S → t ∈ S → u ≠ v → t = u ∨ t = v :=
    fun {S u v t} h hu hv ht n => by
      have : ({u,v} : Finset ℝ) = S := eq_of_subset_of_card_le (by
        intro x hx; rcases mem_insert.mp hx with rfl | hx
        · exact hu
        · exact (mem_singleton.mp hx) ▸ hv) (by rw [h,card_pair n])
      rw [← this] at ht; simpa using ht
  have yy : y ≠ y' := by
    rintro rfl
    have k : w = w' := by
      have : b*y ≠ 0 := left_ne_zero_of_mul_eq_one f
      exact mul_left_cancel₀ this (f.trans f'.symm)
    subst k
    rcases two cZ hz hw hz' zw with k | k
    · exact hac (uniq e (k ▸ e'))
    · exact zw' k
  have pY : ∏ x ∈ Y, x = y*y' := by
    have : ({y,y'} : Finset ℝ) = Y := eq_of_subset_of_card_le (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hy
      · exact (mem_singleton.mp hx) ▸ hy') (by rw [cY,card_pair yy])
    rw [← this,prod_pair yy]
  have zz : z ≠ z' := by
    intro k
    have ww : w ≠ w' := fun k' => yy (by
      have : b*w ≠ 0 := mul_ne_zero b0 (right_ne_zero_of_mul_eq_one f)
      exact mul_left_cancel₀ this (by rw [← k'] at f'; linear_combination f-f'))
    rcases two cZ hw hw' hz ww with h | h
    · exact zw h
    · exact zw' (k ▸ h)
  have pZ : ∏ x ∈ Z, x = z*z' := by
    have : ({z,z'} : Finset ℝ) = Z := eq_of_subset_of_card_le (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hz
      · exact (mem_singleton.mp hx) ▸ hz') (by rw [cZ,card_pair zz])
    rw [← this,prod_pair zz]
  rw [cY,pY,pZ] at P
  have Q : a*c*(y*y'*(z*z')) = 1 := by
    calc a*c*(y*y'*(z*z')) = (a*y*z)*(c*y'*z') := by ring
      _ = 1 := by rw [e,e',one_mul]
  have n : y*y'*(z*z') ≠ 0 := right_ne_zero_of_mul_eq_one Q
  exact mul_right_cancel₀ n (by rw [Q,← pow_two,P])

/-- The solutions of a positive number split by sign. -/
theorem N_split {B C : Finset ℝ} {a : ℝ} (pa : 0 < a) : N B C a ≤
    N (B.filter (0 < ·)) (C.filter (0 < ·)) a+N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) a := by
  rw [hN,hN,hN]
  refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
  obtain ⟨x,c,hc,e⟩ := mem_filter.mp hb
  rcases sol_signs e with ⟨-,y,z⟩ | ⟨-,y,z⟩ | ⟨y,-,-⟩ | ⟨y,-,-⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,y⟩,c,mem_filter.mpr ⟨hc,z⟩,e⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨x,not_lt.mpr y.le⟩,c,
      mem_filter.mpr ⟨hc,not_lt.mpr z.le⟩,e⟩)
  · linarith
  · linarith

/-- Three, five and five positive numbers do not occur. -/
theorem no_355 {A B C : Finset ℝ} (cA : A.card = 7) (cB : B.card = 7) (cC : C.card = 7) (hA : 0 ∉ A) (hB : 0 ∉ B)
    (D : ∑ a ∈ A, (6-N B C a) ≤ 9) (p : (A.filter (0 < ·)).card = 3) (q : (B.filter (0 < ·)).card = 5)
    (r : (C.filter (0 < ·)).card = 5) : False := by
  have nA := parts_card A; have nB := parts_card B; have nC := parts_card C
  replace nA : (A.filter (¬0 < ·)).card = 4 := by omega
  replace nB : (B.filter (¬0 < ·)).card = 2 := by omega
  replace nC : (C.filter (¬0 < ·)).card = 2 := by omega
  have pos : ∀ {S : Finset ℝ}, ∀ x ∈ S.filter (0 < ·), 0 < x := fun x hx => (mem_filter.mp hx).2
  -- the defect of the positive numbers is at most one
  have split : ∑ a ∈ A, (6-N B C a) =
      ∑ a ∈ A.filter (0 < ·), (6-N B C a)+∑ a ∈ A.filter (¬0 < ·), (6-N B C a) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have low : ∑ a ∈ A.filter (¬0 < ·), 2 ≤ ∑ a ∈ A.filter (¬0 < ·), (6-N B C a) := sum_le_sum fun a ha => by
    have na : ¬0 < a := (mem_filter.mp ha).2
    have := count_le hN (B := B) (C := C) (a := a) fun e => hA (e ▸ (mem_filter.mp ha).1)
    rw [if_neg na,q,r,nB,nC] at this
    have : N B C a ≤ 4 := this
    omega
  rw [sum_const,nA,smul_eq_mul] at low
  -- the numbers of solutions by sign
  have S1 := grid (C.filter (0 < ·)) _ _ _ rfl (zero_parts hA).1 (zero_parts hB).1 (abs_inj_pos A) (abs_inj_pos B)
  have S2 := grid (C.filter (¬0 < ·)) _ _ _ rfl (zero_parts hA).1 (zero_parts hB).2 (abs_inj_pos A) (abs_inj_neg B)
  rw [fibre hN,p,q,r,show ∑ k ∈ range (min 3 5), min 5 (3+5-1-2*k) = 13 from rfl] at S1
  rw [fibre hN,p,nB,nC,show ∑ k ∈ range (min 3 2), min 2 (3+2-1-2*k) = 4 from rfl] at S2
  have up : ∀ a, N (B.filter (0 < ·)) (C.filter (0 < ·)) a ≤ 5 := fun a => (N_le hN _ _ a).trans q.le
  have un : ∀ a, N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) a ≤ 2 := fun a => (N_le hN _ _ a).trans nB.le
  have sp : ∀ a ∈ A.filter (0 < ·), N B C a ≤
      N (B.filter (0 < ·)) (C.filter (0 < ·)) a+N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) a :=
    fun a ha => N_split hN (pos a ha)
  have u5 : ∀ x ∈ (A.filter (0 < ·)), ∀ y ∈ (A.filter (0 < ·)), 5 ≤ N (B.filter (0 < ·)) (C.filter (0 < ·)) x →
      5 ≤ N (B.filter (0 < ·)) (C.filter (0 < ·)) y → x = y := fun x hx y hy h k =>
    full_unique hN (q.trans r.symm) (by omega) (pos x hx) (pos y hy) (by rw [q]; exact h) (by rw [q]; exact k)
  have u2 : ∀ x ∈ (A.filter (0 < ·)), ∀ y ∈ (A.filter (0 < ·)), 2 ≤ N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) x →
      2 ≤ N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) y → x = y := fun x hx y hy h k =>
    full_unique hN (nB.trans nC.symm) (by omega) (pos x hx) (pos y hy) (by rw [nB]; exact h) (by rw [nB]; exact k)
  -- the last step for named numbers
  have key : ∀ x ∈ (A.filter (0 < ·)), ∀ y ∈ (A.filter (0 < ·)), ∀ z ∈ (A.filter (0 < ·)), x ≠ y → x ≠ z → y ≠ z →
      5 ≤ N (B.filter (0 < ·)) (C.filter (0 < ·)) x → 4 ≤ N (B.filter (0 < ·)) (C.filter (0 < ·)) y →
      4 ≤ N (B.filter (0 < ·)) (C.filter (0 < ·)) z → 1 ≤ N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) x →
      2 ≤ N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) y → 1 ≤ N (B.filter (¬0 < ·)) (C.filter (¬0 < ·)) z → False := by
    intro x hx y hy z hz xy xz yz h1 h2 h3 h4 h5 h6
    have e := two_one_one hN nB nC xy yz.symm xz h4 h5 h6
    have px := pos x hx; have py := pos y hy; have pz := pos z hz
    refine yz (five_four_four hN q r pos pos px py pz ?_ h1 h2 h3)
    rcases lt_or_gt_of_ne xy with s | s
    · refine Or.inl ⟨s,s.trans ?_⟩
      by_contra k
      have := mul_lt_mul_of_pos_right s pz
      have := mul_le_mul_of_nonneg_left (not_lt.mp k) py.le
      linarith
    · refine Or.inr ⟨s,lt_trans ?_ s⟩
      by_contra k
      have := mul_lt_mul_of_pos_right s pz
      have := mul_le_mul_of_nonneg_left (not_lt.mp k) py.le
      linarith
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp p
  have hx : x ∈ (A.filter (0 < ·)) := by rw [e]; simp
  have hy : y ∈ (A.filter (0 < ·)) := by rw [e]; simp
  have hz : z ∈ (A.filter (0 < ·)) := by rw [e]; simp
  have three : ∀ f : ℝ → ℕ, ∑ a ∈ (A.filter (0 < ·)), f a = f x+f y+f z := fun f => by
    rw [e,sum_insert (by simp [xy,xz]),sum_pair yz,add_assoc]
  rw [split,three] at D
  rw [three] at S1 S2
  obtain ⟨f1,f2,f3,g1,g2,g3,h⟩ := count_355 low D S1 S2 (sp x hx) (sp y hy) (sp z hz) (up x) (up y) (up z)
    (un x) (un y) (un z) (fun h => xy (u5 x hx y hy h.1 h.2)) (fun h => xz (u5 x hx z hz h.1 h.2))
    (fun h => yz (u5 y hy z hz h.1 h.2)) (fun h => xy (u2 x hx y hy h.1 h.2))
    (fun h => xz (u2 x hx z hz h.1 h.2)) (fun h => yz (u2 y hy z hz h.1 h.2))
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact key x hx y hy z hz xy xz yz h f2 f3 g1 k g3
  · exact key x hx z hz y hy xz xy yz.symm h f3 f2 g1 k g2
  · exact key y hy x hx z hz xy.symm yz xz h f1 f3 g2 k g3
  · exact key y hy z hz x hx yz xy.symm xz.symm h f3 f1 g2 k g1
  · exact key z hz x hx y hy xz.symm yz.symm xy h f1 f2 g3 k g2
  · exact key z hz y hy x hx yz.symm xz.symm xy.symm h f2 f1 g3 k g1

/-! ### Changing signs and the cyclic order -/

/-- The conditions of one set, for the product `P` of all numbers, after a change of scale. -/
theorem scale_cond {x y z P : ℝ} (h : x*y*z = 1) {X Y Z : Finset ℝ}
    (H : X.card = 7 ∧ (∀ a ∈ X, 3 ≤ N Y Z a) ∧ ∑ a ∈ X, (6+(if ∃ s ∈ X, a*P = s then 1 else 0)-N Y Z a) ≤ 9) :
    (X.image (x*·)).card = 7 ∧ (∀ a ∈ X.image (x*·), 3 ≤ N (Y.image (y*·)) (Z.image (z*·)) a) ∧
      ∑ a ∈ X.image (x*·), (6+(if ∃ s ∈ X.image (x*·), a*P = s then 1 else 0)-N (Y.image (y*·)) (Z.image (z*·)) a) ≤ 9 := by
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  have y0 : y ≠ 0 := by rintro rfl; simp at h
  have k : ∀ a b c, x*a*(y*b)*(z*c) = a*b*c := fun a b c => by linear_combination a*b*c*h
  have e : ∀ a, N (Y.image (y*·)) (Z.image (z*·)) (x*a) = N Y Z a := fun a => by
    rw [hN,hN]; symm
    refine card_bij (fun b _ => y*b) (fun b hb => ?_) (fun b _ b' _ e => mul_left_cancel₀ y0 e) fun t ht => ?_
    · obtain ⟨u,c,hc,e⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ u,z*c,mem_image_of_mem _ hc,(k a b c).trans e⟩
    · obtain ⟨u,v,hv,e⟩ := mem_filter.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp u
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
      exact ⟨b,mem_filter.mpr ⟨hb,c,hc,(k a b c).symm.trans e⟩,rfl⟩
  have s : ∀ a, (∃ s ∈ X.image (x*·), x*a*P = s) ↔ ∃ s ∈ X, a*P = s := fun a => by
    constructor
    · rintro ⟨s,hs,e⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
      exact ⟨t,ht,mul_left_cancel₀ x0 ((mul_assoc _ _ _).symm.trans e)⟩
    · rintro ⟨s,hs,e⟩
      exact ⟨x*s,mem_image_of_mem _ hs,by rw [mul_assoc,e]⟩
  refine ⟨(card_image_of_injective _ (mul_right_injective₀ x0)).trans H.1,fun a ha => ?_,?_⟩
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    simp only [e]; exact H.2.1 b hb
  · rw [sum_image fun _ _ _ _ k => mul_left_cancel₀ x0 k]
    refine (sum_le_sum fun a _ => ?_).trans H.2.2
    simp only [e,s]; exact le_rfl

end

theorem prod_scale {A B C : Finset ℝ} (cA : A.card = 7) (cB : B.card = 7) (cC : C.card = 7) {x y z : ℝ}
    (h : x*y*z = 1) : (∏ a ∈ A.image (x*·), a)*(∏ b ∈ B.image (y*·), b)*(∏ c ∈ C.image (z*·), c) =
      (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c := by
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  have y0 : y ≠ 0 := by rintro rfl; simp at h
  have z0 : z ≠ 0 := by rintro rfl; simp at h
  rw [prod_image fun _ _ _ _ k => mul_left_cancel₀ x0 k,prod_image fun _ _ _ _ k => mul_left_cancel₀ y0 k,
    prod_image fun _ _ _ _ k => mul_left_cancel₀ z0 k,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,
    prod_const,prod_const,prod_const,cA,cB,cC]
  have h7 : x^7*y^7*z^7 = 1 := by rw [← mul_pow,← mul_pow,h,one_pow]
  linear_combination ((∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c)*h7

/-- The points after a change of scale. -/
theorem scale_points {A B C : Finset ℝ} {x y z : ℝ} (h : x*y*z = 1) (Q : Finset (ℝ × ℝ))
    (hQ : ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card) :
    ∃ R : Finset (ℝ × ℝ), R.card = Q.card ∧ ∀ p ∈ R, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      5 ≤ ((A.image (x*·) ×ˢ B.image (y*·)).filter fun t =>
        (∃ c ∈ C.image (z*·), t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card := by
  have x0 : x ≠ 0 := by rintro rfl; simp at h
  have y0 : y ≠ 0 := by rintro rfl; simp at h
  have hf : Function.Injective fun p : ℝ × ℝ => (x*y*p.1,y*p.2) := fun p q e => by
    have e1 : x*y*p.1 = x*y*q.1 := congrArg Prod.fst e
    have e2 : y*p.2 = y*q.2 := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero x0 y0) e1) (mul_left_cancel₀ y0 e2)
  refine ⟨Q.image fun p => (x*y*p.1,y*p.2),card_image_of_injective _ hf,fun p hp => ?_⟩
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
  obtain ⟨u,v,w⟩ := hQ p hp'
  refine ⟨mul_ne_zero (mul_ne_zero x0 y0) u,mul_ne_zero y0 v,w.trans ?_⟩
  refine card_le_card_of_injOn (fun t => (x*t.1,y*t.2)) (fun t ht => ?_) fun s _ t _ e => ?_
  · obtain ⟨u,⟨c,hc,v⟩,w⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨m,n⟩ := mem_product.mp u
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ n⟩,
      ⟨z*c,mem_image_of_mem _ hc,?_⟩,?_⟩)
    · simp only; linear_combination t.1*t.2*c*h+v
    · simp only; linear_combination x*y*w
  · have e1 : x*s.1 = x*t.1 := congrArg Prod.fst e
    have e2 : y*s.2 = y*t.2 := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ x0 e1) (mul_left_cancel₀ y0 e2)

/-- The points for the sets in cyclic order. -/
theorem turn_points {A B C : Finset ℝ} (Q : Finset (ℝ × ℝ))
    (hQ : ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card) :
    ∃ R : Finset (ℝ × ℝ), R.card = Q.card ∧ ∀ p ∈ R, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((B ×ˢ C).filter fun t =>
      (∃ c ∈ A, t.1*t.2*c = 1) ∧ t.1*t.2+t.1*p.2+p.1 = 0).card := by
  refine ⟨Q.image fun p => (p.2*p.1⁻¹,p.1⁻¹),card_image_of_injOn fun p hp q hq e => ?_,fun p hp => ?_⟩
  · have e1 : p.2*p.1⁻¹ = q.2*q.1⁻¹ := congrArg Prod.fst e
    have e2 : p.1⁻¹ = q.1⁻¹ := congrArg Prod.snd e
    rw [e2] at e1
    exact Prod.ext (inv_injective e2) (mul_right_cancel₀ (inv_ne_zero (hQ q (mem_coe.mp hq)).1) e1)
  · obtain ⟨p,hp',rfl⟩ := mem_image.mp hp
    obtain ⟨u,v,w⟩ := hQ p hp'
    refine ⟨mul_ne_zero v (inv_ne_zero u),inv_ne_zero u,w.trans ?_⟩
    refine card_le_card_of_injOn (fun t => (t.2,(t.1*t.2)⁻¹)) (fun t ht => ?_) fun s hs t ht e => ?_
    · obtain ⟨m,⟨c,hc,k⟩,l⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨m,n⟩ := mem_product.mp m
      have ec : (t.1*t.2)⁻¹ = c := inv_eq_of_mul_eq_one_right k
      have a0 : t.1 ≠ 0 := by intro h; rw [h] at k; simp at k
      have k' : t.2*c*t.1 = 1 := by linear_combination k
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨n,by simp only [ec]; exact hc⟩,⟨t.1,m,?_⟩,?_⟩)
      · simp only [ec]; exact k'
      · simp only [ec]
        have : t.1*p.1*(t.2*c+t.2*p.1⁻¹+p.2*p.1⁻¹) = 0 := by
          have i : p.1*p.1⁻¹ = 1 := mul_inv_cancel₀ u
          linear_combination p.1*k'+(t.1*t.2+t.1*p.2)*i+l
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero a0 u)
    · obtain ⟨-,⟨c,-,k⟩,-⟩ := mem_filter.mp (mem_coe.mp hs)
      have e1 : s.2 = t.2 := congrArg Prod.fst e
      have e2 : s.1*s.2 = t.1*t.2 := inv_injective (congrArg Prod.snd e)
      have b0 : s.2 ≠ 0 := by intro h; rw [h] at k; simp at k
      exact Prod.ext (mul_right_cancel₀ b0 (by rw [e2,e1])) e1

theorem zero_scale {S : Finset ℝ} (h : 0 ∉ S) {x : ℝ} (hx : x ≠ 0) : 0 ∉ S.image (x*·) := fun k => by
  obtain ⟨s,hs,e⟩ := mem_image.mp k
  exact h ((mul_eq_zero.mp e).resolve_left hx ▸ hs)

theorem pos_one (S : Finset ℝ) : ((S.image ((1 : ℝ)*·)).filter (0 < ·)).card = (S.filter (0 < ·)).card := by
  have : S.image ((1 : ℝ)*·) = S := by simp
  rw [this]

theorem pos_neg {S : Finset ℝ} (h : 0 ∉ S) (c : S.card = 7) :
    ((S.image ((-1 : ℝ)*·)).filter (0 < ·)).card = 7-(S.filter (0 < ·)).card := by
  have : (S.image ((-1 : ℝ)*·)).filter (0 < ·) = (S.filter (¬0 < ·)).image ((-1 : ℝ)*·) := by
    ext x; constructor
    · intro hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp u
      refine mem_image_of_mem _ (mem_filter.mpr ⟨hs,fun k => ?_⟩)
      have v : 0 < (-1 : ℝ)*s := v
      linarith
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨u,v⟩ := mem_filter.mp hs
      have n : s ≠ 0 := fun e => h (e ▸ u)
      refine mem_filter.mpr ⟨mem_image_of_mem _ u,?_⟩
      have := lt_of_le_of_ne (not_lt.mp v) n
      change 0 < (-1 : ℝ)*s
      linarith
  rw [this,card_image_of_injective _ (mul_right_injective₀ (by norm_num))]
  have := parts_card S
  omega

/-- A property that is kept by the symmetries holds for a type of signs if it holds for one member. -/
theorem orbit {K : Finset ℝ → Finset ℝ → Finset ℝ → Prop} (turn : ∀ A B C, K B C A → K A B C)
    (scale : ∀ A B C : Finset ℝ, ∀ x y z : ℝ, x*y*z = 1 → A.card = 7 → B.card = 7 → C.card = 7 →
      K (A.image (x*·)) (B.image (y*·)) (C.image (z*·)) → K A B C) {s : ℕ × ℕ × ℕ}
    (h : ∀ A B C : Finset ℝ, 0 ∉ A → 0 ∉ B → 0 ∉ C → A.card = 7 → B.card = 7 → C.card = 7 →
      (A.filter (0 < ·)).card = s.1 → (B.filter (0 < ·)).card = s.2.1 → (C.filter (0 < ·)).card = s.2.2 → K A B C)
    (hs : s.1 ≤ 7 ∧ s.2.1 ≤ 7 ∧ s.2.2 ≤ 7)
    {A B C : Finset ℝ} (hA : 0 ∉ A) (hB : 0 ∉ B) (hC : 0 ∉ C) (cA : A.card = 7) (cB : B.card = 7) (cC : C.card = 7)
    {p q r : ℕ} (hp : (A.filter (0 < ·)).card = p) (hq : (B.filter (0 < ·)).card = q)
    (hr : (C.filter (0 < ·)).card = r) {t : ℕ × ℕ × ℕ} (ht : t ∈ [(p,q,r),(q,r,p),(r,p,q)])
    (hst : t ∈ [(s.1,s.2.1,s.2.2),(s.1,7-s.2.1,7-s.2.2),(7-s.1,s.2.1,7-s.2.2),(7-s.1,7-s.2.1,s.2.2)]) : K A B C := by
  have o : (1 : ℝ) ≠ 0 := by norm_num
  have m : (-1 : ℝ) ≠ 0 := by norm_num
  have one : ∀ {S : Finset ℝ} {x : ℝ}, x ≠ 0 → S.card = 7 → (S.image (x*·)).card = 7 := fun hx c =>
    (card_image_of_injective _ (mul_right_injective₀ hx)).trans c
  have sg : ∀ A B C : Finset ℝ, 0 ∉ A → 0 ∉ B → 0 ∉ C → A.card = 7 → B.card = 7 → C.card = 7 →
      ((A.filter (0 < ·)).card,(B.filter (0 < ·)).card,(C.filter (0 < ·)).card) ∈
        [(s.1,s.2.1,s.2.2),(s.1,7-s.2.1,7-s.2.2),(7-s.1,s.2.1,7-s.2.2),(7-s.1,7-s.2.1,s.2.2)] → K A B C := by
    intro A B C a0 b0 c0 cA cB cC e
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
    rcases e with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
    · exact h A B C a0 b0 c0 cA cB cC u v w
    · exact scale A B C 1 (-1) (-1) (by norm_num) cA cB cC (h _ _ _ (zero_scale a0 o) (zero_scale b0 m)
        (zero_scale c0 m) (one o cA) (one m cB) (one m cC) (by rw [pos_one]; omega) (by rw [pos_neg b0 cB]; omega)
        (by rw [pos_neg c0 cC]; omega))
    · exact scale A B C (-1) 1 (-1) (by norm_num) cA cB cC (h _ _ _ (zero_scale a0 m) (zero_scale b0 o)
        (zero_scale c0 m) (one m cA) (one o cB) (one m cC) (by rw [pos_neg a0 cA]; omega) (by rw [pos_one]; omega)
        (by rw [pos_neg c0 cC]; omega))
    · exact scale A B C (-1) (-1) 1 (by norm_num) cA cB cC (h _ _ _ (zero_scale a0 m) (zero_scale b0 m)
        (zero_scale c0 o) (one m cA) (one m cB) (one o cC) (by rw [pos_neg a0 cA]; omega)
        (by rw [pos_neg b0 cB]; omega) (by rw [pos_one]; omega))
  subst hp hq hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact sg A B C hA hB hC cA cB cC hst
  · exact turn A B C (sg B C A hB hC hA cB cC cA hst)
  · exact turn A B C (turn B C A (sg C A B hC hA hB cC cA cB hst))

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro pos h543 h544 h44 A B C Q a0 b0 c0 P r d ne x y z pts
  -- the claim for three sets, with the conditions
  let N := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
  have hN : ∀ B C a, N B C a = (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card := fun _ _ _ => rfl
  let D := fun (P : ℝ) (A B C : Finset ℝ) => A.card = 7 ∧ (∀ a ∈ A, 3 ≤ N B C a) ∧
    ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - N B C a) ≤ 9
  let K := fun A B C : Finset ℝ => ∀ P, P = (∏ a ∈ A, a)*(∏ b ∈ B, b)*(∏ c ∈ C, c) → P ≠ 1 →
    D P A B C → D P B C A → D P C A B → ∀ Q : Finset (ℝ × ℝ), (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      5 ≤ ((A ×ˢ B).filter fun t => (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3
  have turn : ∀ A B C, K B C A → K A B C := by
    intro A B C k P e n x y z Q hQ
    obtain ⟨R,c,hR⟩ := turn_points Q hQ
    exact c ▸ k P (by rw [e]; ring) n y z x R hR
  have scale : ∀ A B C : Finset ℝ, ∀ x y z : ℝ, x*y*z = 1 → A.card = 7 → B.card = 7 → C.card = 7 →
      K (A.image (x*·)) (B.image (y*·)) (C.image (z*·)) → K A B C := by
    intro A B C x y z h cA cB cC k P e n u v w Q hQ
    obtain ⟨R,c,hR⟩ := scale_points h Q hQ
    exact c ▸ k P (by rw [prod_scale cA cB cC h]; exact e) n (scale_cond hN h u)
      (scale_cond hN (by linear_combination h) v) (scale_cond hN (by linear_combination h) w) R hR
  have low : ∀ {P A B C}, D P A B C → ∑ a ∈ A, (6-N B C a) ≤ 9 := fun h =>
    (sum_le_sum fun a _ => Nat.sub_le_sub_right (Nat.le_add_right _ _) _).trans h.2.2
  have b8 : ∀ {S : Finset ℝ}, S.card = 7 → (S.filter (0 < ·)).card < 8 := fun h =>
    Nat.lt_succ_of_le (h ▸ card_filter_le _ _)
  have all : ∀ {S : Finset ℝ}, S.card = 7 → (S.filter (0 < ·)).card = 7 → ∀ x ∈ S, 0 < x := fun {S} c k x hx => by
    have : S.filter (0 < ·) = S := eq_of_subset_of_card_le (filter_subset _ _) (by rw [c]; exact k.ge)
    rw [← this] at hx; exact (mem_filter.mp hx).2
  obtain ⟨s,hs,t,ht,hst⟩ := sign_table _ (b8 x.1) _ (b8 y.1) _ (b8 z.1)
    ((pairs_ge hN x.1 (low x)).trans (pairs_split x.1 y.1 z.1 a0 b0 rfl rfl rfl))
    (row_bound hN x.1 y.1 z.1 a0 x.2.1 rfl rfl rfl) (row_bound hN y.1 z.1 x.1 b0 y.2.1 rfl rfl rfl)
    (row_bound hN z.1 x.1 y.1 c0 z.2.1 rfl rfl rfl)
  refine orbit (K := K) turn scale (s := s) ?_ ?_ a0 b0 c0 x.1 y.1 z.1 rfl rfl rfl ht hst P rfl ne x y z Q pts
  · clear ht hst x y z pts ne a0 b0 c0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> intro A B C a0 b0 c0 cA cB cC u v w P e n x y z Q hQ
    · subst e; exact h543 A B C Q a0 b0 c0 u v w n x y z hQ
    · subst e; exact h544 A B C Q a0 b0 c0 u v w n x y z hQ
    · subst e; exact h44 A B C Q a0 b0 c0 u v (Or.inl w) n x y z hQ
    · subst e; exact h44 A B C Q a0 b0 c0 u v (Or.inr w) n x y z hQ
    · subst e; exact pos A B C Q a0 b0 c0 (all cA u) (all cB v) (all cC w) n x y z hQ
    · exact (no_355 hN cA cB cC a0 b0 (low x) u v w).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1_H2_R1
