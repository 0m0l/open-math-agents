import OMAStatements.S_mo_176316

-- Credit: @pankajarm

open OMA.S_mo_176316

namespace OMA.P_mo_176316

lemma point_eq_iff (p q : PG23Point) : p.vec = q.vec ↔ p = q := by
  constructor
  · cases p
    cases q
    intro h
    cases h
    rfl
  · exact congrArg PG23Point.vec

lemma unit_count : Fintype.card PG23Point = 13 := by decide +kernel

set_option maxRecDepth 4096 in
lemma line_count : ∀ l : PG23Point,
    (Finset.univ.filter (fun p : PG23Point => incident p l)).card = 4 := by decide +kernel

set_option maxRecDepth 4096 in
lemma point_count : ∀ p : PG23Point,
    (Finset.univ.filter (fun l : PG23Point => incident p l)).card = 4 := by decide +kernel

set_option maxRecDepth 4096 in
lemma join : ∀ p q : PG23Point, p ≠ q →
    incident p (lineThrough p q) ∧ incident q (lineThrough p q) ∧
    ∀ l : PG23Point, incident p l → incident q l → l = lineThrough p q := by
  simp only [ne_eq, ← point_eq_iff]
  decide +kernel

lemma incidence_symm (p l : PG23Point) : incident p l ↔ incident l p := by
  simp only [incident, mul_comm (p.vec _) (l.vec _)]

lemma meet (l₁ l₂ : PG23Point) (hne : l₁ ≠ l₂) :
    ∃! p : PG23Point, incident p l₁ ∧ incident p l₂ := by
  obtain ⟨h₁, h₂, h⟩ := join l₁ l₂ hne
  refine ⟨lineThrough l₁ l₂, ⟨(incidence_symm _ _).mp h₁, (incidence_symm _ _).mp h₂⟩, ?_⟩
  exact fun p hp => h p ((incidence_symm _ _).mp hp.1) ((incidence_symm _ _).mp hp.2)

def plusPoint (p q : PG23Point) : PG23Point :=
  if h : p.vec + q.vec ≠ 0 then mkPoint (p.vec + q.vec) h else p

def minusPoint (p q : PG23Point) : PG23Point :=
  if h : p.vec - q.vec ≠ 0 then mkPoint (p.vec - q.vec) h else q

def swapPoint (p q x : PG23Point) : PG23Point :=
  if x.vec = p.vec then q else if x.vec = q.vec then p else x

lemma swapPoint_eq (p q x : PG23Point) : swapPoint p q x = Equiv.swap p q x := by
  simp only [swapPoint, Equiv.swap_apply_def, point_eq_iff]

def movePoint (p q x : PG23Point) : PG23Point :=
  if p.vec = q.vec then x else swapPoint p q (swapPoint (plusPoint p q) (minusPoint p q) x)

lemma movePoint_eq (p q x : PG23Point) : movePoint p q x = conwayMove p q x := by
  by_cases h : p = q
  · simp [movePoint, point_eq_iff, conwayMove, h]
  · have hv : p.vec ≠ q.vec := mt (point_eq_iff _ _).mp h
    simp [movePoint, hv, conwayMove, h, Equiv.Perm.mul_apply, swapPoint_eq, plusPoint, minusPoint]

set_option maxRecDepth 4096 in
lemma other_ne : ∀ p q : PG23Point, p ≠ q → plusPoint p q ≠ minusPoint p q := by
  decide +kernel

lemma move_sign (p q : PG23Point) : Equiv.Perm.sign (conwayMove p q) = 1 := by
  by_cases h : p = q
  · simp [conwayMove, h]
  · rw [show conwayMove p q = Equiv.swap p q * Equiv.swap (plusPoint p q) (minusPoint p q)
        by simp only [conwayMove, dif_pos h, plusPoint, minusPoint]]
    simp [Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap (other_ne p q h)]

set_option maxRecDepth 4096 in
lemma endpoints : ∀ p q : PG23Point, conwayMove p q p = q ∧ conwayMove p q q = p := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma move_basic : ∀ p q : PG23Point, p ≠ q → ∀ x : PG23Point,
    conwayMove p q (conwayMove p q x) = x ∧ conwayMove p q x = conwayMove q p x ∧
    (incident x (lineThrough p q) ↔ conwayMove p q x ≠ x) := by
  simp only [ne_eq, ← point_eq_iff, ← movePoint_eq]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma klein : ∀ p q r : PG23Point, p ≠ q → p ≠ r → q ≠ r →
    incident r (lineThrough p q) → ∀ x : PG23Point,
    conwayMove q r (conwayMove p q x) = conwayMove p r x := by
  simp only [ne_eq, ← point_eq_iff, ← movePoint_eq]
  decide +kernel

lemma walk_last (p : PG23Point) (w : List PG23Point) :
    walkPerm p w p = w.getLast?.getD p ∧ Equiv.Perm.sign (walkPerm p w) = 1 := by
  induction w generalizing p with
  | nil => simp [walkPerm]
  | cons q w ih =>
    rcases ih q with ⟨ha, hb⟩
    constructor
    · cases w with
      | nil => simpa [walkPerm, Equiv.Perm.mul_apply, (endpoints p q).1] using ha
      | cons r w =>
        simpa [walkPerm, Equiv.Perm.mul_apply, (endpoints p q).1, List.getLast?_cons_cons,
          List.getLast?_eq_some_getLast (by simp : r :: w ≠ [])] using ha
    · simp [walkPerm, hb, move_sign]

def onSpan (p q x : PG23Point) : Prop :=
  ∃ a b : ZMod 3, x.vec = a • p.vec + b • q.vec

instance (p q x : PG23Point) : Decidable (onSpan p q x) :=
  inferInstanceAs (Decidable (∃ a b : ZMod 3, x.vec = a • p.vec + b • q.vec))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma span_move : ∀ p q : PG23Point, p ≠ q → ∀ x : PG23Point,
    (onSpan p q x ↔ conwayMove p q x ≠ x) ∧
    (onSpan p q (conwayMove p q x) ↔ onSpan p q x) := by
  simp only [ne_eq, ← point_eq_iff, ← movePoint_eq]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 256 in
lemma move_unique : ∀ p q x y : PG23Point, p ≠ q → x ≠ p → x ≠ q →
    onSpan p q x → y ≠ p → y ≠ q → y ≠ x →
    onSpan p q y → y = conwayMove p q x := by
  simp only [ne_eq, ← point_eq_iff, ← movePoint_eq]
  decide +kernel

set_option maxRecDepth 4096 in
lemma normalize_scale : ∀ v : Fin 3 → ZMod 3, v ≠ 0 →
    ∃ a : ZMod 3, normalizeVec v = a • v ∧ v = a • normalizeVec v := by decide +kernel

set_option maxRecDepth 4096 in
lemma normalized_unique : ∀ p q : PG23Point, ∀ a : ZMod 3,
    p.vec = a • q.vec → p = q := by decide +kernel

lemma point_ne_zero : ∀ p : PG23Point, p.vec ≠ 0 := by decide +kernel

lemma act_scale (M : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (h : Function.Injective M.mulVec) (p : PG23Point) :
    ∃ a : ZMod 3, (projActFun M p).vec = a • M.mulVec p.vec ∧
      M.mulVec p.vec = a • (projActFun M p).vec := by
  have hn : M.mulVec p.vec ≠ 0 := fun he => point_ne_zero p (h (he.trans (Matrix.mulVec_zero M).symm))
  simpa only [projActFun, dif_pos hn, mkPoint] using normalize_scale (M.mulVec p.vec) hn

lemma act_bijective (M : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (h : Function.Injective M.mulVec) : Function.Bijective (projActFun M) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  intro p q hpq
  obtain ⟨a, _, ha⟩ := act_scale M h p
  obtain ⟨b, hb, _⟩ := act_scale M h q
  apply normalized_unique p q (a * b)
  apply h
  rw [Matrix.mulVec_smul, ha, hpq, hb, smul_smul]

lemma act_span (M : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (h : Function.Injective M.mulVec) (p q x : PG23Point) :
    onSpan (projActFun M p) (projActFun M q) (projActFun M x) ↔ onSpan p q x := by
  obtain ⟨a, ha, ha'⟩ := act_scale M h p
  obtain ⟨b, hb, hb'⟩ := act_scale M h q
  obtain ⟨c, hc, hc'⟩ := act_scale M h x
  constructor
  · rintro ⟨s, t, hx⟩
    refine ⟨c * (s * a), c * (t * b), h ?_⟩
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← smul_smul]
    rw [hc', hx, ha, hb, smul_add]
  · rintro ⟨s, t, hx⟩
    refine ⟨c * (s * a), c * (t * b), ?_⟩
    simp only [← smul_smul]
    rw [hc, hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha', hb', smul_add]

lemma act_move (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (h : Function.Injective M.mulVec)
    (p q x : PG23Point) :
    projActFun M (conwayMove p q x) =
      conwayMove (projActFun M p) (projActFun M q) (projActFun M x) := by
  have hi := (act_bijective M h).1
  by_cases hpq : p = q
  · subst q
    simp [conwayMove]
  by_cases hxp : x = p
  · subst x
    rw [(endpoints p q).1, (endpoints _ _).1]
  by_cases hxq : x = q
  · subst x
    rw [(endpoints p q).2, (endpoints _ _).2]
  by_cases hs : onSpan p q x
  · have hm := span_move p q hpq x
    have hp : conwayMove p q x ≠ p := fun he =>
      hxq ((conwayMove p q).injective (he.trans (endpoints p q).2.symm))
    have hq : conwayMove p q x ≠ q := fun he =>
      hxp ((conwayMove p q).injective (he.trans (endpoints p q).1.symm))
    exact move_unique _ _ _ _ (hi.ne hpq) (hi.ne hxp) (hi.ne hxq) ((act_span M h p q x).2 hs)
      (hi.ne hp) (hi.ne hq) (hi.ne (hm.1.mp hs)) ((act_span M h p q _).2 (hm.2.mpr hs))
  · rw [not_ne_iff.mp (mt (span_move p q hpq x).1.mpr hs)]
    exact (not_ne_iff.mp (mt (span_move _ _ (hi.ne hpq) _).1.mpr
      (mt (act_span M h p q x).1 hs))).symm

end OMA.P_mo_176316

open OMA.P_mo_176316

theorem OMA.solution : type_of% @OMA.S_mo_176316.main := by
  refine ⟨unit_count, line_count, point_count, join, meet, ?_, ?_, ?_, ?_⟩
  · intro p q h
    refine ⟨Equiv.ext (fun x => by simpa [pow_two, Equiv.Perm.mul_apply] using (move_basic p q h x).1),
      Equiv.ext (fun x => (move_basic p q h x).2.1),
      (endpoints p q).1, (endpoints p q).2, move_sign p q, ?_, ?_⟩
    · exact fun x => (move_basic p q h x).2.2.mp
    · exact fun x hx => not_ne_iff.mp (mt (move_basic p q h x).2.2.mpr hx)
  · intro l p q r hpq hpr hqr hp hq hr
    rw [(join p q hpq).2.2 l hp hq] at hr
    exact Equiv.ext (klein p q r hpq hpr hqr hr)
  · intro p w _ hw
    simpa [hw] using walk_last p w
  · intro M h
    have hi : Function.Injective M.mulVec := by
      intro u v huv
      have hh := congrArg (fun w => (M⁻¹).mulVec w) huv
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h, Matrix.one_mulVec] using hh
    exact ⟨act_bijective M hi, act_move M hi⟩
