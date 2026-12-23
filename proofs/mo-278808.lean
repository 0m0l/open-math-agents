import OMAStatements.S_mo_278808
import Mathlib

-- Problem: mo-278808
-- Upstream: https://mathoverflow.net/questions/278808
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_278808
open OMA.S_mo_278808 Finset AddMonoidAlgebra

def edges (n : ℕ) := univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

lemma count (n : ℕ) : (edges n).card = n.choose 2 := by
  rw [edges, card_filter, Fintype.sum_prod_type, sum_comm]
  have h (j : Fin n) : ∑ i : Fin n, (if i < j then 1 else 0 : ℕ) = j.val := by
    rw [← card_filter]
    rw [show univ.filter (fun i => i < j) = Iio j by ext; simp, Fin.card_Iio]
  simp_rw [h]
  rw [sum_fin_eq_sum_range, Nat.choose_two_right, ← sum_range_id]
  exact sum_congr rfl fun i hi => dif_pos (mem_range.mp hi)

lemma total {M I : Type} [AddCommMonoid M] (s : Finset I) (f : I → M) :
    (∑ i ∈ s, single (f i) (1 : ℤ)).coeff.sum (fun _ c => c) = (s.card : ℤ) := by
  classical
  rw [coeff_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, Finsupp.sum_add_index' (by simp) (by simp), ih, coeff_single,
      Finsupp.sum_single_index rfl, card_insert_of_notMem ha]
    simp [add_comm]

lemma expandA (n : ℕ) : charRhoA n =
    ∑ S ∈ (pairsA n).powerset, single (Finsupp.equivFunOnFinite.symm (outdegA n S)) (1 : ℤ) := by
  unfold charRhoA
  rw [prod_add]
  apply sum_congr rfl
  intro S _
  change (∏ p ∈ S, single (Finsupp.single p.1 (1 : ℕ)) (1 : ℤ)) *
    (∏ p ∈ pairsA n \ S, single (Finsupp.single p.2 (1 : ℕ)) (1 : ℤ)) = _
  rw [prod_single, prod_single, single_mul_single, prod_const_one, prod_const_one, one_mul]
  congr 1
  ext i
  simp [Finsupp.single_apply, outdegA, sum_boole]

lemma expandC (n : ℕ) : charRhoC n =
    ∑ S ∈ (posRootsC n).powerset, single (rhoC n - ∑ a ∈ S, a) (1 : ℤ) := by
  unfold charRhoC
  rw [prod_one_add, mul_sum]
  apply sum_congr rfl
  intro S _
  rw [prod_single, single_mul_single, prod_const_one, one_mul, sum_neg_distrib, sub_eq_add_neg]

lemma roots (n : ℕ) : 2 • rhoC n = ∑ a ∈ posRootsC n, a ∧
    (posRootsC n).card = n ^ 2 := by
  let f := fun p : Fin n × Fin n => stdVec n p.1 - stdVec n p.2
  let g := fun p : Fin n × Fin n => stdVec n p.1 + stdVec n p.2
  let h := fun i : Fin n => (2 : ℤ) • stdVec n i
  have hf : Set.InjOn f ↑(edges n) := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
    have a := congrFun e i
    have b := congrFun e j
    simp [edges, f, stdVec] at hij hkl a b
    grind
  have hg : Set.InjOn g ↑(edges n) := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
    have a := congrFun e i
    have b := congrFun e j
    simp [edges, g, stdVec] at hij hkl a b
    grind
  have hh : Set.InjOn h ↑(univ : Finset (Fin n)) := by
    intro i _ j _ e
    have a := congrFun e i
    simp [h, stdVec] at a
    grind
  have d : Disjoint ((edges n).image f) ((edges n).image g) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨k,l⟩, _, e⟩ := mem_image.mp hy
    have a := congrFun e j
    simp [edges, f, g, stdVec] at hij a
    grind
  have dh : Disjoint ((edges n).image f ∪ (edges n).image g) (univ.image h) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    rcases mem_union.mp hx with hx | hx <;>
      obtain ⟨⟨i,j⟩, hij, e⟩ := mem_image.mp hx <;>
      have a := congrFun e i <;>
      simp [edges, f, g, h, stdVec] at hij a <;> grind
  have he : posRootsC n = (edges n).image f ∪ (edges n).image g ∪ univ.image h := rfl
  rw [he, sum_union dh, sum_union d, sum_image hf, sum_image hg, sum_image hh,
    card_union_of_disjoint dh, card_union_of_disjoint d, card_image_of_injOn hf,
    card_image_of_injOn hg, card_image_of_injOn hh, count, card_univ, Fintype.card_fin]
  constructor
  · rw [← sum_add_distrib]
    have fg (p : Fin n × Fin n) : f p + g p = (2 : ℤ) • stdVec n p.1 := by
      unfold f g
      rw [two_smul]
      abel
    simp_rw [fg]
    ext i
    rw [edges, sum_filter, Fintype.sum_prod_type]
    have hi : (univ.filter (fun j => i < j)).card = n - 1 - i.val := by
      rw [show univ.filter (fun j => i < j) = Ioi i by ext; simp, Fin.card_Ioi]
    simp [Pi.smul_apply, h, stdVec, rhoC, ← sum_filter, hi]
    omega
  · cases n with
    | zero => simp
    | succ n =>
      have hc := Nat.add_one_mul_choose_eq n 1
      simp at hc
      nlinarith

end OMA.Aux_mo_278808

open OMA.S_mo_278808 OMA.Aux_mo_278808 Finset AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_278808.main := by
  constructor
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · unfold weylDenomA charRhoA weylNumRhoA
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by ring
    · intro d
      rw [expandA, MvPolynomial.coeff, coeff_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, sum_boole]
    · have hp : (pairsA n).card = (n+1).choose 2 := count _
      rw [expandA, total, card_powerset, hp]
      norm_cast
  · intro n
    obtain ⟨hs, hc⟩ := roots n
    refine ⟨hs, hc, ?_, ?_, ?_⟩
    · unfold weylDenomC charRhoC weylNumRhoC
      rw [mul_mul_mul_comm, single_mul_single, one_mul, two_smul, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro a _
      rw [mul_comm, ← sq_sub_sq, one_pow, pow_two, single_mul_single, one_mul, two_smul, neg_add]
    · intro μ
      rw [expandC, coeff_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, sum_boole]
    · rw [expandC, total, card_powerset, hc]
      norm_cast
