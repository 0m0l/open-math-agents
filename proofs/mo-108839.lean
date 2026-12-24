import OMAStatements.S_mo_108839
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/108839
-- Crux: on the exceptional slice x=1 swap the two coordinates,
-- preserving every local max. The real source of a putative continuous
-- surjection has three convex strips, whereas the target meets four
-- quadrants separated by the removed lines.

namespace OMA.S_mo_108839
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d : ℕ}

private def iso (K : Type) [Field K] (d : ℕ) : X K d ≃ Y K d where
  toFun p := if h : p.val.1 = 1 then
    ⟨(p.val.2.1,1,p.val.2.2),p.property.2.2.resolve_left (not_not.mpr h),p.property.2.1⟩
    else ⟨p.val,p.property.1,h⟩
  invFun q := if h : q.val.2.1 = 1 then
    ⟨(1,q.val.1,q.val.2.2),one_ne_zero,q.property.2,Or.inr q.property.1⟩
    else ⟨q.val,q.property.1,h,Or.inl q.property.2⟩
  left_inv p := by
    apply Subtype.ext
    by_cases h : p.val.1 = 1
    · simp [h]; rw [← h]
    · simp [h,p.property.2.1]
  right_inv q := by
    apply Subtype.ext
    by_cases h : q.val.2.1 = 1
    · simp [h]; rw [← h]
    · simp [h,q.property.2]

private lemma equalHeight [Height.AdmissibleAbsValues K] (p : X K d) :
    height ((iso K d) p).val = height p.val := by
  by_cases h : p.val.1 = 1
  · let e : (Fin 3 ⊕ Fin d) ≃ (Fin 3 ⊕ Fin d) :=
      Equiv.sumCongr (Equiv.swap 1 2) (Equiv.refl _)
    unfold height
    refine Eq.trans ?_ (Height.mulHeight_comp_equiv e _)
    congr 1
    funext z
    cases z with
    | inl i => fin_cases i <;> simp [e,iso,h,Equiv.swap_apply_def]
    | inr i => simp [iso,h,e,Equiv.swap_apply_def]
  · simp [iso,h]

private def strip (x : ℝ) : Fin 3 := if x < 0 then 0 else if x < 1 then 1 else 2

private lemma segment (x y t : ℝ) (hx : x ≠ 0 ∧ x ≠ 1) (hy : y ≠ 0 ∧ y ≠ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : strip x = strip y) :
    (1-t)*x + t*y ≠ 0 ∧ (1-t)*x + t*y ≠ 1 := by
  have between : min x y ≤ (1-t)*x+t*y ∧ (1-t)*x+t*y ≤ max x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,max_eq_right h]
      constructor <;> nlinarith
    · rw [min_eq_right h,max_eq_left h]
      constructor <;> nlinarith
  unfold strip at he
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h] at between
    split_ifs at he <;> first | contradiction | (constructor <;> intro e <;>
      first | linarith | exact hx.1 (by linarith) | exact hx.2 (by linarith))
  · rw [min_eq_right h,max_eq_left h] at between
    split_ifs at he <;> first | contradiction | (constructor <;> intro e <;>
      first | linarith | exact hx.1 (by linarith) | exact hx.2 (by linarith) | exact hy.1 (by linarith) | exact hy.2 (by linarith))

private abbrev J := Set.Icc (0:ℝ) 1

private lemma sameSide (a : J → ℝ) (ha : Continuous a) (c : ℝ)
    (avoid : ∀ t, a t ≠ c) : a 0 < c ↔ a 1 < c := by
  constructor
  · intro l
    by_contra r
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 ha (show c ∈ Set.Icc (a 0) (a 1) from
      ⟨l.le,le_of_not_gt r⟩)
    exact avoid t ht
  · intro r
    by_contra l
    obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 ha (show c ∈ Set.Icc (a 1) (a 0) from
      ⟨r.le,le_of_not_gt l⟩)
    exact avoid t ht

private def quadrant (p : X ℝ d) : Bool × Bool :=
  (decide (p.val.1 < 0), decide (p.val.2.1 < 1))

private lemma ontoQuadrant : Function.Surjective (quadrant (d := d)) := by
  rintro ⟨i,j⟩
  refine ⟨⟨(if i then -2 else 2, if j then 0 else 2, fun _ => 0),?_⟩,?_⟩
  · cases i <;> cases j <;> norm_num [X]
  · cases i <;> cases j <;> norm_num [quadrant]

private lemma noSurj (d : ℕ) :
    ¬ ∃ f : Y ℝ d → X ℝ d, Continuous f ∧ Function.Surjective f := by
  rintro ⟨f,hf,hs⟩
  have constant (p q : Y ℝ d) (he : strip p.val.1 = strip q.val.1) :
      quadrant (f p) = quadrant (f q) := by
    let path : J → Y ℝ d := fun t =>
      ⟨(1-t.val) • p.val + t.val • q.val,
        segment _ _ _ p.property q.property t.property.1 t.property.2 he⟩
    have hc : Continuous path := by unfold path; fun_prop
    have z : path 0 = p := by apply Subtype.ext; simp [path]
    have o : path 1 = q := by apply Subtype.ext; simp [path]
    have h := sameSide (fun t => (f (path t)).val.1) (by fun_prop) 0
      (fun t => (f (path t)).property.1)
    have k := sameSide (fun t => (f (path t)).val.2.1) (by fun_prop) 1
      (fun t => (f (path t)).property.2.1)
    rw [z,o] at h k
    simp [quadrant,h,k]
  choose pick hp using (show Function.Surjective (fun y => quadrant (f y)) from
    ontoQuadrant.comp hs)
  let code := fun b => strip (pick b).val.1
  have inj : Function.Injective code := by
    intro i j h
    exact (hp i).symm.trans ((constant (pick i) (pick j) h).trans (hp j))
  have hi := Fintype.card_le_of_injective code inj
  simp at hi

end
end OMA.S_mo_108839

open OMA.S_mo_108839
theorem OMA.solution : type_of% @OMA.S_mo_108839.main := by
  intro d
  refine ⟨?_,noSurj d⟩
  intro K _ _
  refine ⟨⟨iso K d,equalHeight⟩,fun T => ⟨(iso K d).subtypeEquiv ?_⟩⟩
  intro p
  rw [equalHeight]
