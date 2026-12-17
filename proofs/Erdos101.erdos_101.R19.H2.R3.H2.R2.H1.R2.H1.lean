import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Octahedra in a tripartite family

A minimum pair degree gives a cubic lower bound on the family size.
Three applications of Cauchy–Schwarz then count ordered opposite corners.
-/

-- Credit: @longvvy

open Finset
open scoped Classical

namespace OctahedronCount

variable {X Y Z : Type*}

private lemma count_fibers [DecidableEq Y] (S : Finset X) (f : X → Y) (m k : ℕ)
    (hm : m ≤ (S.image f).card)
    (hk : ∀ t ∈ S, k ≤ (S.filter fun u => f u = f t).card) :
    m * k ≤ S.card := by
  calc
    _ ≤ (S.image f).card * k := Nat.mul_le_mul_right _ hm
    _ = ∑ _ ∈ S.image f, k := by simp
    _ ≤ ∑ y ∈ S.image f, (S.filter fun u => f u = y).card := by
      apply sum_le_sum
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact hk t ht
    _ = _ := (card_eq_sum_card_image f S).symm

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

-- First count possible first coordinates, then second coordinates in each slice.
private lemma core_size (F : Finset (X × Y × Z)) (hne : F.Nonempty) (k : ℕ)
    (hab : ∀ t ∈ F, k ≤ (F.filter fun u => u.1 = t.1 ∧ u.2.1 = t.2.1).card)
    (hbc : ∀ t ∈ F, k ≤ (F.filter fun u => u.2.1 = t.2.1 ∧ u.2.2 = t.2.2).card)
    (hca : ∀ t ∈ F, k ≤ (F.filter fun u => u.2.2 = t.2.2 ∧ u.1 = t.1).card) :
    k ^ 3 ≤ F.card := by
  rw [show k ^ 3 = k * (k * k) by ring]
  apply count_fibers F Prod.fst
  · obtain ⟨t, ht⟩ := hne
    refine (hbc t ht).trans (card_le_card_of_injOn Prod.fst ?_ ?_)
    · exact fun u hu => mem_image_of_mem _ (mem_filter.mp hu).1
    · intro u hu v hv e
      obtain ⟨_, ub, uc⟩ := mem_filter.mp hu
      obtain ⟨_, vb, vc⟩ := mem_filter.mp hv
      exact Prod.ext e (Prod.ext (ub.trans vb.symm) (uc.trans vc.symm))
  intro t ht
  apply count_fibers _ (fun u => u.2.1)
  · refine (hca t ht).trans (card_le_card_of_injOn (fun u => u.2.1) ?_ ?_)
    · intro u hu
      obtain ⟨hf, _, ha⟩ := mem_filter.mp hu
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hf, ha⟩)
    · intro u hu v hv e
      obtain ⟨_, uc, ua⟩ := mem_filter.mp hu
      obtain ⟨_, vc, va⟩ := mem_filter.mp hv
      exact Prod.ext (ua.trans va.symm) (Prod.ext e (uc.trans vc.symm))
  intro v hv
  obtain ⟨hf, hva⟩ := mem_filter.mp hv
  refine (hab v hf).trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu, ha, hb⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu, ha.trans hva⟩, hb⟩

-- Double the first coordinate and rotate it to the end.
private noncomputable def double (A : Finset X) (B : Finset Y) (C : Finset Z)
    (S : Finset (X × Y × Z)) : Finset (Y × Z × X × X) :=
  (B ×ˢ C ×ˢ A ×ˢ A).filter fun p =>
    (p.2.2.1, p.1, p.2.1) ∈ S ∧ (p.2.2.2, p.1, p.2.1) ∈ S

private lemma double_bound (A : Finset X) (B : Finset Y) (C : Finset Z)
    (S : Finset (X × Y × Z)) (h : S ⊆ A ×ˢ B ×ˢ C) :
    S.card ^ 2 ≤ (B.card * C.card) * (double A B C S).card := by
  let f := fun p : Y × Z × X × X => (p.1, p.2.1)
  have hs : (S : Set (X × Y × Z)).MapsTo Prod.snd (↑(B ×ˢ C) : Set (Y × Z)) :=
    fun _ hp => (mem_product.mp (h hp)).2
  rw [card_eq_sum_card_fiberwise hs, ← card_product]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  refine le_trans ?_ ((sum_card_fiberwise_eq_card_filter (double A B C S)
    (B ×ˢ C) f).le.trans (card_filter_le _ _))
  apply sum_le_sum
  rintro ⟨b, c⟩ hbc
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun p => (b, c, p.1.1, p.2.1))
  · rintro ⟨⟨a, u⟩, ⟨a', v⟩⟩ hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    obtain ⟨ha, eu⟩ := mem_filter.mp hu
    obtain ⟨ha', ev⟩ := mem_filter.mp hv
    change u = (b, c) at eu
    change v = (b, c) at ev
    subst u v
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_product.mpr
      ⟨hc, mem_product.mpr ⟨(mem_product.mp (h ha)).1, (mem_product.mp (h ha')).1⟩⟩⟩,
      ha, ha'⟩, rfl⟩
  · intro p hp q hq e
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := mem_product.mp hq
    have ep := congrArg (fun w : Y × Z × X × X => w.2.2) e
    have e₁ : p.1.1 = q.1.1 := congrArg (fun u : X × X => u.1) ep
    have e₂ : p.2.1 = q.2.1 := congrArg (fun u : X × X => u.2) ep
    exact Prod.ext
      (Prod.ext e₁ ((mem_filter.mp hp₁).2.trans (mem_filter.mp hq₁).2.symm))
      (Prod.ext e₂ ((mem_filter.mp hp₂).2.trans (mem_filter.mp hq₂).2.symm))

private lemma corners {A : Finset X} {B : Finset Y} {C : Finset Z}
    {S : Finset (X × Y × Z)} {b : Y} {c : Z} {x x' : X}
    (h : (b, c, x, x') ∈ double A B C S) :
    ∀ a ∈ ({x, x'} : Finset X), (a, b, c) ∈ S := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact (mem_filter.mp h).2.1
  · rw [mem_singleton.mp ha]
    exact (mem_filter.mp h).2.2

private noncomputable def boxes (T : Finset (X × Y × Z)) :=
  (T ×ˢ T).filter fun p =>
    ∀ a ∈ ({p.1.1, p.2.1} : Finset X),
    ∀ b ∈ ({p.1.2.1, p.2.2.1} : Finset Y),
    ∀ c ∈ ({p.1.2.2, p.2.2.2} : Finset Z), (a,b,c) ∈ T

private lemma box_bound (A : Finset X) (B : Finset Y) (C : Finset Z)
    (T : Finset (X × Y × Z)) (h : T ⊆ A ×ˢ B ×ˢ C)
    (n : ℕ) (ha : A.card ≤ n) (hb : B.card ≤ n) (hc : C.card ≤ n) :
    T.card ^ 8 ≤ n ^ 18 * (boxes T).card := by
  let U := double A B C T
  let V := double B C (A ×ˢ A) U
  let W := double C (A ×ˢ A) (B ×ˢ B) V
  have h₁ : T.card ^ 2 ≤ n ^ 2 * U.card := by
    refine (double_bound A B C T h).trans (Nat.mul_le_mul_right _ ?_)
    rw [sq]
    exact Nat.mul_le_mul hb hc
  have h₂ : U.card ^ 2 ≤ n ^ 3 * V.card := by
    refine (double_bound B C (A ×ˢ A) U (filter_subset _ _)).trans
      (Nat.mul_le_mul_right _ ?_)
    rw [card_product, show n ^ 3 = n * (n * n) by ring]
    exact Nat.mul_le_mul hc (Nat.mul_le_mul ha ha)
  have h₃ : V.card ^ 2 ≤ n ^ 4 * W.card := by
    refine (double_bound C (A ×ˢ A) (B ×ˢ B) V (filter_subset _ _)).trans
      (Nat.mul_le_mul_right _ ?_)
    rw [card_product, card_product, show n ^ 4 = n * n * (n * n) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hb hb)
  have hw : W.card ≤ (boxes T).card := by
    apply card_le_card_of_injOn (fun p =>
      ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2)))
    · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ hp
      have hall : ∀ i ∈ ({a, a'} : Finset X), ∀ j ∈ ({b, b'} : Finset Y),
          ∀ l ∈ ({c, c'} : Finset Z), (i,j,l) ∈ T := by
        intro i hi j hj l hl
        exact corners (corners (corners hp l hl) j hj) i hi
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨hall a (by simp) b (by simp) c (by simp),
         hall a' (by simp) b' (by simp) c' (by simp)⟩, hall⟩
    · intro p _ q _ e
      exact congrArg (fun z : (X × Y × Z) × (X × Y × Z) =>
        ((z.1.1, z.2.1), (z.1.2.1, z.2.2.1), (z.1.2.2, z.2.2.2))) e
  calc
    T.card ^ 8 = (T.card ^ 2) ^ 4 := by ring
    _ ≤ (n ^ 2 * U.card) ^ 4 := Nat.pow_le_pow_left h₁ _
    _ = n ^ 8 * (U.card ^ 2) ^ 2 := by ring
    _ ≤ n ^ 8 * (n ^ 3 * V.card) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = n ^ 14 * V.card ^ 2 := by ring
    _ ≤ n ^ 14 * (n ^ 4 * W.card) := Nat.mul_le_mul_left _ h₃
    _ = n ^ 18 * W.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

end OctahedronCount

open OctahedronCount EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2_H1_R2.H1 := by
  intro ε he
  refine ⟨(ε / 2) ^ 24, by positivity, 1, ?_⟩
  intro A B C T n hn hT hsmall
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  let d := ⌊ε / 2 * n⌋₊
  have hd : (d : ℝ) ≤ ε / 2 * n := Nat.floor_le (by positivity)
  refine ⟨d, hd.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn'), ?_⟩
  intro F hF hne
  by_contra h
  push Not at h
  have hcore := core_size F hne (d + 1) (fun t ht => Nat.succ_le_of_lt (h t ht).1)
    (fun t ht => Nat.succ_le_of_lt (h t ht).2.1)
    (fun t ht => Nat.succ_le_of_lt (h t ht).2.2)
  have hcount := box_bound A B C T hT n (by unfold n; omega)
    (by unfold n; omega) (by unfold n; omega)
  have hbound : (d + 1) ^ 3 ≤ T.card := hcore.trans (card_le_card hF)
  have hreal : (((d : ℝ) + 1) ^ 3) ^ 8 ≤ (n : ℝ) ^ 18 * (boxes T).card := by
    exact_mod_cast (Nat.pow_le_pow_left hbound 8).trans hcount
  have hfloor : ε / 2 * n < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  change ((boxes T).card : ℝ) < _ at hsmall
  apply (not_lt_of_ge hreal)
  calc
    _ < (n : ℝ) ^ 18 * ((ε / 2) ^ 24 * (n : ℝ) ^ 6) :=
      mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = ((ε / 2 * n) ^ 3) ^ 8 := by ring
    _ ≤ _ := by gcongr
