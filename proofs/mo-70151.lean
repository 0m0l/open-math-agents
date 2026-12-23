import OMAStatements.S_mo_70151
import Mathlib

-- Problem: mo-70151
-- Upstream: https://mathoverflow.net/questions/70151
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_70151
open OMA.S_mo_70151
variable {U V : Type} [AddCommGroup U] [AddCommGroup V] {C : SuperCirc U V}

lemma dual : IsLeftPreLie (oppCirc C) ↔ IsRightPreLie C := by
  simp [IsLeftPreLie, IsRightPreLie, oppCirc]
  constructor <;> rintro ⟨p,q,r,s,t,u⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    intro a b c <;> grind

lemma same : commBracket (oppCirc C) = commBracket C := by
  unfold commBracket
  congr 1 <;> ext x y <;> simp [oppCirc] <;> abel

lemma lie (h : IsRightPreLie C) : IsSuperLie (commBracket C) := by
  obtain ⟨p,q,r,s,t,u⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros; simp [commBracket] <;> grind

lemma other (h : IsLeftPreLie C) : IsRightPreLie (oppCirc C) := by
  apply dual.mp
  have inv : oppCirc (oppCirc C) = C := by
    cases C
    unfold oppCirc
    congr 1 <;> ext x y <;> simp
  rwa [inv]

lemma deriv (B : SuperCirc U V) (h : IsSuperLie B) (m : U) : IsDgLieDerivation B m := by
  obtain ⟨p,q,r,s,t,u,_⟩ := h
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b <;> grind

lemma leftLie (h : IsLeftPreLie C) : IsSuperLie (commBracket C) := by
  rw [← same]
  exact lie (other h)

variable (R : Type) [CommRing R]

lemma poly : IsLeftPreLie (circPoly R) := by
  simp [IsLeftPreLie, circPoly, Polynomial.derivative_mul]
  intros
  ring

lemma exterior : IsRightPreLie (circExt R) := by
  simp [IsRightPreLie, circExt, Polynomial.derivative_mul]
  intros
  ring

lemma polyLeib : IsGerstenhaberLeibniz (commBracket (circPoly R)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
    simp [commBracket, circPoly, Polynomial.derivative_mul] <;> ring

lemma extLeib : IsGerstenhaberLeibniz (commBracket (circExt R)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
    simp [commBracket, circExt, Polynomial.derivative_mul] <;> ring

lemma models :
    (∀ (R : Type) [CommRing R],
      (∀ a b c : Polynomial R × Polynomial R,
        cupProd (cupProd a b) c = cupProd a (cupProd b c)) ∧
      (∀ a : Polynomial R × Polynomial R,
        cupProd (1, 0) a = a ∧ cupProd a (1, 0) = a) ∧
      (∀ (a₀ b₀ b₁ : Polynomial R),
        cupProd (a₀, 0) (b₀, b₁) = cupProd (b₀, b₁) (a₀, 0)) ∧
      (∀ a₁ b₁ : Polynomial R, cupProd (0, a₁) (0, b₁) = (0, 0)) ∧
      IsLeftPreLie (circPoly R) ∧
      IsSuperLie (commBracket (circPoly R)) ∧
      IsGerstenhaberLeibniz (commBracket (circPoly R)) ∧
      IsRightPreLie (circExt R) ∧
      IsSuperLie (commBracket (circExt R)) ∧
      IsGerstenhaberLeibniz (commBracket (circExt R))) := by
  intro R _
  refine ⟨?_,?_,?_,?_, poly R, leftLie (poly R), polyLeib R,
    exterior R, lie (exterior R), extLeib R⟩
  all_goals intros; simp [cupProd] <;> constructor <;> ring

lemma iso :
    (∀ (R : Type) [CommRing R],
      (∀ a : Polynomial R × Polynomial R, koszulPhi (koszulPhi a) = a) ∧
      koszulPhi (1, (0 : Polynomial R)) = (1, 0) ∧
      (∀ a b : Polynomial R × Polynomial R,
        koszulPhi (cupProd a b) = cupProd (koszulPhi a) (koszulPhi b)) ∧
      (∀ a b : Polynomial R,
        (commBracket (circExt R)).c00 a b = (commBracket (circPoly R)).c00 a b ∧
        (commBracket (circExt R)).c01 a (-b) = (commBracket (circPoly R)).c01 a b ∧
        (commBracket (circExt R)).c10 (-a) b = (commBracket (circPoly R)).c10 a b ∧
        (commBracket (circExt R)).c11 (-a) (-b) = -((commBracket (circPoly R)).c11 a b)) ∧
      (∀ a b : Polynomial R,
        (oppCirc (circExt R)).c00 a b = (circPoly R).c00 a b ∧
        (oppCirc (circExt R)).c01 a (-b) = (circPoly R).c01 a b ∧
        (oppCirc (circExt R)).c10 (-a) b = (circPoly R).c10 a b ∧
        (oppCirc (circExt R)).c11 (-a) (-b) = -((circPoly R).c11 a b))) := by
  intro R _
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [koszulPhi]
  · simp [koszulPhi]
  · simp [koszulPhi, cupProd, add_comm]
  · simp [commBracket, circPoly, circExt, mul_comm]
    exact fun _ _ => (sub_eq_add_neg _ _).symm
  · simp [oppCirc, circPoly, circExt, mul_comm]

end OMA.Aux_mo_70151

open OMA.S_mo_70151 OMA.Aux_mo_70151

theorem OMA.solution : type_of% @OMA.S_mo_70151.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro U V _ _ C
    constructor
    · intro h
      refine ⟨lie h, dual.mpr h, same, ?_⟩
      intro m
      have d := deriv _ (lie h) m
      refine ⟨d, ?_⟩
      intro hm
      have z : (commBracket C).c00 m m = 0 := by simp [commBracket, hm]
      constructor
      · intro a
        have e := d.1 m a
        rw [z, map_zero, AddMonoidHom.zero_apply] at e
        grind
      · intro a
        have e := d.2.1 m a
        rw [z, map_zero, AddMonoidHom.zero_apply] at e
        grind
    · intro h
      exact ⟨leftLie h, other h, same⟩
  · exact models
  · exact iso
  · intro R _ _ α β ha _ h
    have e := h 1 Polynomial.X
    simp [circExt, circPoly] at e
    exact ha (Polynomial.C_injective (e.symm.trans (map_zero Polynomial.C).symm))
