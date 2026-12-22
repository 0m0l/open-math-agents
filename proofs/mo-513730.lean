import OMAStatements.S_mo_513730
import Mathlib

-- Problem: mo-513730
-- Upstream: https://mathoverflow.net/questions/513730
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_513730
open OMA.S_mo_513730

variable {G : Type} (M : CMGroup G) (P : G → Prop)

lemma dual :
    (∀ g, rightStab G M (reflexType G M P) g ↔ reflexSubgroup G M P g) ∧
    (∀ g, reflexSubgroup G M (reflexType G M P) g ↔ rightStab G M P g) := by
  let _ : Group G := {
    one := M.one
    mul := M.mul
    inv := M.inv
    mul_assoc := M.mul_assoc
    one_mul := M.one_mul
    mul_one := M.mul_one
    inv_mul_cancel := M.inv_mul_cancel }
  constructor
  · intro g
    change (∀ x : G, P x⁻¹ ↔ P (x * g)⁻¹) ↔ ∀ x : G, P x ↔ P (g * x)
    constructor
    · intro h x
      simpa using (h (g * x)⁻¹).symm
    · intro h x
      simpa using (h (g⁻¹ * x⁻¹)).symm
  · intro g
    change (∀ x : G, P x⁻¹ ↔ P (g * x)⁻¹) ↔ ∀ x : G, P x ↔ P (x * g)
    constructor
    · intro h x
      simpa using (h (x * g)⁻¹).symm
    · intro h x
      simpa using (h (x⁻¹ * g⁻¹)).symm

lemma valid {H : G → Prop} (h : IsCMType G M H P) :
    IsCMType G M (reflexSubgroup G M P) (reflexType G M P) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    rw [M.one_mul]
  · intro a b ha hb x
    rw [M.mul_assoc]
    exact (hb x).trans (ha _)
  · intro a ha x
    simpa only [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] using (ha (M.mul (M.inv a) x)).symm
  · intro hc
    obtain ⟨h₁,h₂⟩ := h.2.2.2 M.one
    exact h₂ (h₁.elim (fun p => ⟨p,(hc _).mp p⟩) (fun p => ⟨(hc _).mpr p,p⟩))
  · intro x g hx hg
    exact (((dual M P).1 g).mpr hg x).mp hx
  · intro x
    have e : M.inv (M.mul M.conj x) = M.mul M.conj (M.inv x) := by
      rw [← M.one_mul (M.mul M.conj (M.inv x)), ← M.inv_mul_cancel (M.mul M.conj x),
        M.mul_assoc, M.conj_comm x, M.mul_assoc x, ← M.mul_assoc M.conj,
        M.conj_sq, M.one_mul, M.mul_inv_cancel, M.mul_one]
    unfold reflexType
    rw [e]
    exact h.2.2.2 _

lemma twice (g : G) : reflexType G M (reflexType G M P) g ↔ P g := by
  unfold reflexType
  rw [← M.mul_one (M.inv (M.inv g)), ← M.inv_mul_cancel g, ← M.mul_assoc,
    M.inv_mul_cancel, M.one_mul]

lemma flip {H : G → Prop} (h : IsCMType G M H P) (x : G) :
    P (M.mul M.conj x) ↔ ¬ P x := by
  obtain ⟨a,b⟩ := h.2.2.2 x
  tauto

open D4

instance allD (Q : D4 → Prop) [DecidablePred Q] : Decidable (∀ x, Q x) :=
  decidable_of_iff (Q e ∧ Q r ∧ Q r2 ∧ Q r3 ∧ Q s ∧ Q rs ∧ Q r2s ∧ Q r3s) (by
    constructor
    · rintro ⟨a,b,c,d,f,g,h,i⟩ x
      cases x <;> assumption
    · intro h
      exact ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩)

def dc (a b : Prop) : D4 → Prop
  | e | s => a
  | r | rs => b
  | r2 | r2s => ¬a
  | r3 | r3s => ¬b

instance decD (a b : Prop) [Decidable a] [Decidable b] : DecidablePred (dc a b) := by
  intro x
  cases x <;> simp only [dc] <;> infer_instance

end OMA.Aux_mo_513730

open OMA.S_mo_513730 OMA.Aux_mo_513730 OMA.S_mo_513730.D4 in
theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G M H P h
    refine ⟨valid M P h, (dual M P).1, (dual M P).2, twice M P, ?_⟩
    unfold IsPrimitive
    simp only [(dual M P).2]
  · intro G M H P comm _ hp g
    rw [← hp g]
    unfold reflexSubgroup rightStab
    exact forall_congr' fun x => by rw [comm g x]
  · intro P h
    have eq : P = (fun x => if x = 0 then P 0 else if x = 1 then P 1 else
        if x = 2 then ¬ P 0 else ¬ P 1) := by
      funext x
      fin_cases x
      · rfl
      · rfl
      · exact propext (flip c4Group P h 0)
      · exact propext (flip c4Group P h 1)
    rw [eq]
    unfold IsPrimitive rightStab reflexSubgroup
    by_cases a : P 0 <;> by_cases b : P 1 <;> simp only [a,b] <;> decide
  · intro P h
    have eq : P = (fun x => if x.1 then
        (if x.2 then ¬ P (false,false) else ¬ P (false,true))
        else if x.2 then P (false,true) else P (false,false)) := by
      funext ⟨x,y⟩
      cases x <;> cases y
      · rfl
      · rfl
      · exact propext (flip v4Group P h (false,true))
      · exact propext (flip v4Group P h (false,false))
    rw [eq]
    unfold IsPrimitive rightStab reflexSubgroup
    by_cases a : P (false,false) <;> by_cases b : P (false,true) <;>
      simp only [a,b] <;> decide
  · intro P h
    have hs (x : D4) : P (d4Mul x s) ↔ P x := by
      have t (y : D4) : P y → P (d4Mul y s) := fun p => h.2.2.1 y s p (.inr rfl)
      refine ⟨?_, t x⟩
      have u := t (d4Mul x s)
      cases x <;> exact u
    have eq : P = dc (P e) (P r) := by
      funext x
      apply propext
      cases x
      · rfl
      · rfl
      · exact flip d4Group P h e
      · exact flip d4Group P h r
      · exact hs e
      · exact hs r
      · exact (hs r2).trans (flip d4Group P h e)
      · exact (hs r3).trans (flip d4Group P h r)
    rw [eq]
    simp only [(dual d4Group _).2]
    unfold IsPrimitive rightStab reflexSubgroup
    by_cases a : P e <;> by_cases b : P r <;> simp only [a,b] <;> decide
