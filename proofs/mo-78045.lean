import OMAStatements.S_mo_78045
import Mathlib.Tactic.Module

open OMA.S_mo_78045

theorem OMA.solution : type_of% @OMA.S_mo_78045.main := by
  intro P H _ _ _ _ ρ factor
  have zero : ∀ v : H, v = -v → v = 0 := by
    intro v h
    have e : (2 : ℂ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  have block : ∀ T, IndComm ρ T ↔ ∃ A B, Inter ρ A ∧ Inter ρ B ∧
      ∀ x y, T (x,y) = (A x,B y) := by
    intro T
    constructor
    · rintro ⟨diag,flip⟩
      let A := (ContinuousLinearMap.fst ℂ H H).comp
        (T.comp (ContinuousLinearMap.inl ℂ H H))
      let B := (ContinuousLinearMap.snd ℂ H H).comp
        (T.comp (ContinuousLinearMap.inr ℂ H H))
      refine ⟨A,B,?_,?_,?_⟩
      · intro p x
        have e := congrArg Prod.fst (diag p x 0)
        rw [map_zero] at e
        exact e
      · intro p y
        have e := congrArg Prod.snd (diag p 0 y)
        rw [map_zero] at e
        exact e
      · intro x y
        have u := congrArg Prod.snd (flip x 0)
        rw [neg_zero] at u
        have v := congrArg Prod.fst (flip 0 y)
        rw [show ((0 : H),-y) = -((0 : H),y) by simp, map_neg] at v
        have e : (T (x,0)).2 = 0 := zero _ u
        have g : (T (0,y)).1 = 0 := zero _ v.symm
        rw [show (x,y) = (x,(0 : H)) + (0,y) by simp, map_add]
        exact Prod.ext (by change (T (x,0)).1 + (T (0,y)).1 = _; rw [g,add_zero]; rfl)
          (by change (T (x,0)).2 + (T (0,y)).2 = _; rw [e,zero_add]; rfl)
    · rintro ⟨A,B,a,b,h⟩
      constructor
      · intro p x y
        rw [h,h,a p,b p]
      · intro x y
        rw [h,h,map_neg]
  have center : ∀ T, Central (IndComm ρ) T ↔ ∃ a b : ℂ, ∀ x y, T (x,y) = (a • x,b • y) := by
    intro T
    constructor
    · rintro ⟨c,d⟩
      obtain ⟨A,B,a,b,h⟩ := (block T).mp c
      have test (S : Op H) (s : Inter ρ S) (x : H) :
          (A (S x),B (S x)) = (S (A x),S (B x)) := by
        have e := d (S.prodMap S) ((block _).mpr ⟨S,S,s,s,fun _ _ => rfl⟩) (x,x)
        change T (S x,S x) = (S.prodMap S) (T (x,x)) at e
        rw [h,h] at e
        exact e
      obtain ⟨u,hu⟩ := factor A ⟨a,fun S s x => congrArg Prod.fst (test S s x)⟩
      obtain ⟨v,hv⟩ := factor B ⟨b,fun S s x => congrArg Prod.snd (test S s x)⟩
      exact ⟨u,v,fun x y => by rw [h,hu,hv]⟩
    · rintro ⟨u,v,h⟩
      constructor
      · constructor
        · intro p x y
          simp only [h,map_smul]
        · intro x y
          simp only [h,smul_neg]
      · intro S s
        obtain ⟨A,B,_,_,g⟩ := (block S).mp s
        rintro ⟨x,y⟩
        rw [g,h,h,g,map_smul,map_smul]
  refine ⟨?_,block,center,?_⟩
  · let inv := fun z : H × H => ((2 : ℂ)⁻¹ • (z.1 + z.2),(2 : ℂ)⁻¹ • (z.1 - z.2))
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨inv,?_,?_⟩ <;> rintro ⟨x,y⟩ <;> apply Prod.ext <;> dsimp [inv] <;> module
  · let T := (ContinuousLinearMap.id ℂ H).prodMap (0 : Op H)
    refine ⟨T,(center T).mpr ⟨1,0,fun x y => by rw [one_smul,zero_smul]; rfl⟩,?_⟩
    rintro ⟨c,h⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : H)
    have a : x = c • x := congrArg Prod.fst (h (x,x))
    have b : (0 : H) = c • x := congrArg Prod.snd (h (x,x))
    exact hx (a.trans b.symm)
