import OMAStatements.S_mo_97496
import Mathlib.Tactic

open OMA.S_mo_97496

namespace OMA.P_mo_97496

def ambi (C D : SmallCat.{0}) (L : CatFunctor C D) (R : CatFunctor D C)
    (a : Adjunction L R) (b : Adjunction R L) : FrobeniusMonad C where
  F := L.comp R
  η := a.unit
  η_nat := a.unit_nat
  μ x := R.map (a.counit (L.obj x))
  μ_nat f := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, a.counit_nat, R.map_comp]
  μ_η_left x := a.triangle_right (L.obj x)
  μ_η_right x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, a.triangle_left, R.map_id]
  μ_assoc x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, a.counit_nat, R.map_comp]
  ε := b.counit
  ε_nat := b.counit_nat
  δ x := R.map (b.unit (L.obj x))
  δ_nat f := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, b.unit_nat, R.map_comp]
  δ_ε_left x := b.triangle_left (L.obj x)
  δ_ε_right x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, b.triangle_right, R.map_id]
  δ_coassoc x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, ← b.unit_nat, R.map_comp]
  frob_left x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, a.counit_nat, R.map_comp]
  frob_right x := by
    simp only [CatFunctor.comp]
    rw [← R.map_comp, ← b.unit_nat, R.map_comp]

def relF : CatFunctor relCat relCat where
  obj X := Bool × X
  map f a b := a.1 = b.1 ∧ f a.2 b.2
  map_id X := by
    funext a b
    apply propext
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  map_comp f g := by
    funext a c
    apply propext
    constructor
    · rintro ⟨h, b, hf, hg⟩
      exact ⟨(a.1, b), ⟨rfl, hf⟩, h, hg⟩
    · rintro ⟨b, ⟨hi, hf⟩, hj, hg⟩
      exact ⟨hi.trans hj, b.2, hf, hg⟩

set_option maxHeartbeats 1000000 in
def relM : FrobeniusMonad relCat where
  F := relF
  η x a b := a = b.2
  μ x a b := a.1 = b.1 ∧ a.2.1 = b.1 ∧ a.2.2 = b.2
  ε x a b := a.2 = b
  δ x a b := b.1 = a.1 ∧ b.2.1 = a.1 ∧ b.2.2 = a.2
  η_nat f := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, hf, h⟩
      exact ⟨(b.1, a), rfl, rfl, h ▸ hf⟩
    · rintro ⟨c, h, hi, hf⟩
      exact ⟨b.2, h.symm ▸ hf, rfl⟩
  μ_nat f := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind
  μ_η_left x := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, h, h1, h2, h3⟩
      exact h.trans (Prod.ext h2 h3)
    · intro h
      subst b
      exact ⟨(a.1, a), rfl, rfl, rfl, rfl⟩
  μ_η_right x := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, ⟨h1, h2⟩, h3, h4, h5⟩
      exact Prod.ext (h1.trans h3) (h2.trans h5)
    · intro h
      subst b
      exact ⟨(a.1, a), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  μ_assoc x := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind
  ε_nat f := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, ⟨hc, hf⟩, h⟩
      exact ⟨a.2, rfl, h ▸ hf⟩
    · rintro ⟨c, h, hf⟩
      exact ⟨(a.1, b), ⟨rfl, h.symm ▸ hf⟩, rfl⟩
  δ_nat f := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind
  δ_ε_left x := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, ⟨h1, h2, h3⟩, h4⟩
      exact Prod.ext (h2.symm.trans (congrArg Prod.fst h4))
        (h3.symm.trans (congrArg Prod.snd h4))
    · intro h
      subst b
      exact ⟨(a.1, a), ⟨rfl, rfl, rfl⟩, rfl⟩
  δ_ε_right x := by
    funext a b
    apply propext
    constructor
    · rintro ⟨c, ⟨h1, h2, h3⟩, h4, h5⟩
      exact Prod.ext (h1.symm.trans h4) (h3.symm.trans h5)
    · intro h
      subst b
      exact ⟨(a.1, a), ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  δ_coassoc x := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind
  frob_left x := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind
  frob_right x := by
    funext a b
    simp only [relCat, relF, Prod.exists]
    grind

def algEquiv (C : SmallCat.{0}) : FrobeniusMonad C ≃ EndFrobeniusAlg C where
  toFun M := ⟨M.F, ⟨M.η, M.η_nat⟩, ⟨M.μ, M.μ_nat⟩, ⟨M.ε, M.ε_nat⟩,
    ⟨M.δ, M.δ_nat⟩, M.μ_η_left, M.μ_η_right, M.μ_assoc, M.δ_ε_left,
    M.δ_ε_right, M.δ_coassoc, M.frob_left, M.frob_right⟩
  invFun A := ⟨A.carrier, A.unit.app, A.unit.nat, A.mul.app, A.mul.nat,
    A.mul_unit_left, A.mul_unit_right, A.mul_assoc, A.counit.app, A.counit.nat,
    A.comul.app, A.comul.nat, A.comul_counit_left, A.comul_counit_right,
    A.comul_coassoc, A.frob_left, A.frob_right⟩
  left_inv M := by cases M; rfl
  right_inv A := by cases A; rfl

end OMA.P_mo_97496

open OMA.P_mo_97496

theorem OMA.solution : type_of% @OMA.S_mo_97496.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D L R a b
    exact ⟨ambi C D L R a b, rfl⟩
  · refine ⟨relM, (false, ()), (true, ()), ?_⟩
    intro h
    have := congrArg Prod.fst h
    contradiction
  · intro C
    exact ⟨algEquiv C⟩
  · intro W R hr hs ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro P w h
      exact ⟨w, hr w, h⟩
    · intro P w h
      obtain ⟨v, hwv, u, hvu, hu⟩ := h
      exact ⟨u, ht w v u hwv hvu, hu⟩
    · intro P w h
      exact h w (hr w)
    · intro P w h v hv u hu
      exact h u (ht w v u hv hu)
    · intro P Q
      constructor
      · intro h w hp v hv
        exact h v ⟨w, hs w v hv, hp⟩
      · intro h w ⟨v, hv, hp⟩
        exact h v hp w (hs w v hv)
    · intro P Q w
      constructor
      · rintro ⟨v, hv, hp, hq⟩
        exact ⟨⟨v, hv, hp⟩, fun u hu => hq u (ht v w u (hs w v hv) hu)⟩
      · rintro ⟨⟨v, hv, hp⟩, hq⟩
        exact ⟨v, hv, hp, fun u hu => hq u (ht w v u hv hu)⟩
