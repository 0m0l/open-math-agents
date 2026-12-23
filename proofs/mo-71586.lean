import OMAStatements.S_mo_71586
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_71586

namespace OMA.P_mo_71586

lemma haar_unique {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) (l r : ι → k) (hl : IsLeftHaar H l) (hr : IsRightHaar H r) :
    l = r := by
  funext a
  calc
    l a = ∑ c, (∑ b, H.comul a b c * l b) * r c := by
      simp only [hl.2, mul_assoc, ← Finset.mul_sum, hr.1, mul_one]
    _ = ∑ b, (∑ c, H.comul a b c * r c) * l b := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      funext b
      congr 1
      funext c
      rw [mul_right_comm]
    _ = r a := by simp only [hr.2, mul_assoc, ← Finset.mul_sum, hl.1, mul_one]

lemma dual_example (k : Type) [CommRing k] [Nontrivial k] (h2 : (2 : k) = 0) :
    Nonempty (Coquasitriangular (dualNumbersHopf k h2)) ∧
      ¬ ∃ h : Fin 2 → k, IsLeftHaar (dualNumbersHopf k h2) h := by
  let e := (dualNumbersHopf k h2).counit
  refine ⟨⟨{ r := fun a b => e a * e b
             rInv := fun a b => e a * e b
             conv_right_inv := ?_, conv_left_inv := ?_, braided_comm := ?_
             hexagon_left := ?_, hexagon_right := ?_ }⟩, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [e, dualNumbersHopf, Fin.sum_univ_two]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [e, dualNumbersHopf, Fin.sum_univ_two]
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e, dualNumbersHopf, Fin.sum_univ_two]
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e, dualNumbersHopf, Fin.sum_univ_two]
  · intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [e, dualNumbersHopf, Fin.sum_univ_two]
  · rintro ⟨h, hh⟩
    have hn : h 0 = 1 := by simpa [dualNumbersHopf, Fin.sum_univ_two] using hh.1
    have hz : h 0 = 0 := by simpa [dualNumbersHopf, Fin.sum_univ_two] using hh.2 1 1
    exact one_ne_zero (hn.symm.trans hz)

lemma group_haar (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k] :
    IsHaar (groupHopfAlg G k) (groupHaar G k) := by
  have norm : (∑ a, (groupHopfAlg G k).one a * groupHaar G k a) = 1 := by
    simp [groupHopfAlg, groupHaar, ite_mul]
  refine ⟨⟨norm, ?_⟩, ⟨norm, ?_⟩⟩
  · intro a c
    by_cases hc : c = a <;> simp [groupHopfAlg, groupHaar, hc, ite_mul, mul_ite] <;> grind
  · intro a b
    by_cases hb : b = a <;> simp [groupHopfAlg, groupHaar, hb, ite_mul, mul_ite] <;> grind

lemma group_pos (G : Type) [Group G] [Fintype G] [DecidableEq G] (x : G → ℚ) (hx : x ≠ 0) :
    0 < evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x) := by
  simp only [evalFun, groupHaar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, mulVec, groupHopfAlg, groupStar, mul_eq_one_iff_eq_inv']
  apply Finset.sum_pos' (fun a _ => mul_self_nonneg (x a⁻¹))
  by_contra! h
  apply hx
  funext a
  have ha := h a⁻¹ (Finset.mem_univ _)
  rw [inv_inv] at ha
  exact le_antisymm (le_of_not_gt (fun hn => ha.not_gt (mul_pos hn hn)))
    (le_of_not_gt (fun hn => ha.not_gt (mul_pos_of_neg_of_neg hn hn)))

section GroupForm

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [CommRing k]

lemma diagonal (a : G) (f : G → G → k) :
    (∑ i, ∑ j, (if i = a ∧ j = a then 1 else 0) * f i j) = f a a := by
  rw [Finset.sum_eq_single a]
  · simp [ite_mul]
  · intro i _ hi
    simp [hi]
  · simp

lemma diagonal_pair (a b : G) (f : G → G → G → G → k) :
    (∑ i, ∑ j, ∑ s, ∑ t, (if i = a ∧ j = a then 1 else 0) *
      ((if s = b ∧ t = b then 1 else 0) * f i j s t)) = f a a b b := by
  simp_rw [← Finset.mul_sum, diagonal]

def group_form (r : G → G → k) (hc : ∀ a b : G, a * b = b * a)
    (hi : ∀ a b, r a b * r a b = 1)
    (hl : ∀ a b c, r (a * b) c = r a c * r b c)
    (hr : ∀ a b c, r a (b * c) = r a c * r a b) :
    Coquasitriangular (groupHopfAlg G k) where
  r := r
  rInv := r
  conv_right_inv a b := by simpa only [groupHopfAlg, mul_assoc, diagonal_pair, mul_one] using hi a b
  conv_left_inv a b := by simpa only [groupHopfAlg, mul_assoc, diagonal_pair, mul_one] using hi a b
  braided_comm a b c := by
    simp only [groupHopfAlg, mul_assoc, diagonal_pair, hc b a]
    exact mul_comm _ _
  hexagon_left a b c := by
    simp only [groupHopfAlg, mul_assoc, diagonal]
    simpa only [ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] using hl a b c
  hexagon_right a b c := by
    simp only [groupHopfAlg, mul_assoc, diagonal]
    simpa only [ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] using hr a b c

lemma group_abelian [Nontrivial k] (C : Coquasitriangular (groupHopfAlg G k)) (a b : G) :
    a * b = b * a := by
  by_contra h
  have hn : b * a ≠ a * b := Ne.symm h
  have hz : C.r a b = 0 := by
    simpa only [groupHopfAlg, mul_assoc, diagonal_pair, if_neg hn, if_pos rfl, if_true, mul_one,
      zero_mul] using C.braided_comm a b (a * b)
  have hi : C.r a b * C.rInv a b = 1 := by
    simpa only [groupHopfAlg, mul_assoc, diagonal_pair, mul_one] using C.conv_right_inv a b
  rw [hz, zero_mul] at hi
  exact zero_ne_one hi

end GroupForm

def super_form (a b : Equiv.Perm (Fin 2)) : ℚ := if a = 1 ∨ b = 1 then 1 else -1

end OMA.P_mo_71586

open OMA.P_mo_71586

theorem OMA.solution : type_of% @OMA.S_mo_71586.main := by
  refine ⟨fun _ _ _ _ _ H l r => haar_unique H l r, fun _ _ _ => dual_example _,
    ?_, fun G _ _ _ => group_pos G, ?_, ?_, ?_⟩
  · intro G _ _ _ k _
    exact ⟨group_haar G k, fun h hh => haar_unique _ h _ hh.1 (group_haar G k).2⟩
  · intro G _ _ _ k _ _
    exact ⟨fun ⟨C⟩ => group_abelian C, fun hc => ⟨group_form (fun _ _ => 1) hc
      (by simp) (by simp) (by simp)⟩⟩
  · refine ⟨group_haar _ _, ⟨fun C => ?_⟩⟩
    exact (by decide +kernel : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1) (group_abelian C _ _)
  · have hc : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide +kernel
    refine ⟨group_form (fun _ _ => 1) hc (by simp) (by simp) (by simp),
      group_form super_form hc (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
      fun h hh => haar_unique _ h _ hh.1 (group_haar _ _).2⟩
    intro h
    let s := Equiv.swap (0 : Fin 2) 1
    have he : (1 : ℚ) = super_form s s := congrFun (congrFun h s) s
    have hn : s ≠ 1 := by decide +kernel
    simp [super_form, hn] at he
    exact (by decide +kernel : (1 : ℚ) ≠ -1) he
