import OMAStatements.S_mo_86852
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Disproof of the homogeneous linear/quadratic faithfulness criterion for `ℚ`-linear PROPs

We construct a `ℚ`-linear PROP presentation `counterP` having a single generating morphism
`f : x → x` (so at most one generator between any two objects, and strictly in positive arity
`(1, 1)`) and exactly two relations:

1. `f ⊗ id_x - id_x ⊗ f = 0` in `Hom(x^{⊗ 2}, x^{⊗ 2})` (homogeneous linear, degree `1`),
2. `f ≫ f = 0` in `Hom(x, x)` (homogeneous quadratic, degree `2`).

First, interpreting `x` as the rank-one module over the commutative `ℚ`-algebra of dual numbers
`ℚ[ε] / (ε²)` with `f ↦ ε` yields a well-defined invariant on `PresentedProp counterP` sending
`f` to `ε ≠ 0` and `0` to `0`, so `f ≠ 0` in `PresentedProp counterP`.

Second, for any `ℚ`-linear (symmetric) strong monoidal functor
`F : PresentedProp counterP ⥤ ModuleCat.{0} ℚ`, writing `V = F.obj ⟨1⟩` and `φ = F.map f`,
strong monoidal coherence and relation (1) give `(φ v) ⊗ₜ[ℚ] w = v ⊗ₜ[ℚ] (φ w)` for all `v, w : V`,
while relation (2) gives `φ (φ v) = 0`. Setting `w = φ v` yields `(φ v) ⊗ₜ[ℚ] (φ v) = 0`; over the
field `ℚ`, contracting against a linear functional shows `φ v = 0` for every `v : V`. Hence
`F.map f = 0 = F.map 0`, so `F` cannot be faithful.
-/

open CategoryTheory MonoidalCategory OMA.S_mo_86852

namespace Mathoverflow86852

private inductive CounterGen : ℕ → ℕ → Type
  | f : CounterGen 1 1

private instance counterGen_subsingleton (m n : ℕ) : Subsingleton (CounterGen m n) :=
  ⟨fun a b => by
    cases a
    cases b
    rfl⟩

private def relCentral : PropExpr CounterGen (1 + 1) (1 + 1) :=
  .add (.tensor (.gen CounterGen.f) (.id 1)) (.smul (-1) (.tensor (.id 1) (.gen CounterGen.f)))

private def relSqZero : PropExpr CounterGen 1 1 :=
  .comp (.gen .f) (.gen .f)

private inductive CounterRel : {m n : ℕ} → PropExpr CounterGen m n → Prop
  | central : CounterRel relCentral
  | sqZero : CounterRel relSqZero

private def counterP : PropPresentation where
  Gen := CounterGen
  Rel := CounterRel

private lemma counterP_atMostOne : counterP.AtMostOneGeneratorPerHom :=
  counterGen_subsingleton

private lemma counterP_homog : counterP.HasHomogeneousLinearQuadraticRelations := by
  intro m n r hr
  cases hr with
  | central =>
    left
    have h₁ : IsHomogeneousOfDegree 1 (PropExpr.tensor (.gen CounterGen.f) (.id 1)) :=
      .tensor (.gen CounterGen.f) (.id 1)
    have h₂ : IsHomogeneousOfDegree 1 (PropExpr.tensor (.id 1) (.gen CounterGen.f)) := by
      simpa using (IsHomogeneousOfDegree.tensor (.id 1) (.gen CounterGen.f))
    exact (show IsHomogeneousOfDegree 1 relCentral from
      IsHomogeneousOfDegree.add h₁ (IsHomogeneousOfDegree.smul (-1) h₂))
  | sqZero =>
    right
    exact .comp (.gen CounterGen.f) (.gen CounterGen.f)

/-! ## Dual-number invariant showing `f ≠ 0` in `PresentedProp counterP` -/

private structure DualQ where
  re : ℚ
  du : ℚ

private lemma DualQ.ext {x y : DualQ} (h₁ : x.re = y.re) (h₂ : x.du = y.du) : x = y := by
  cases x
  cases y
  cases h₁
  cases h₂
  rfl

private def DualQ.zero : DualQ := ⟨0, 0⟩

private def DualQ.one : DualQ := ⟨1, 0⟩

private def DualQ.eps : DualQ := ⟨0, 1⟩

private def DualQ.add (x y : DualQ) : DualQ := ⟨x.re + y.re, x.du + y.du⟩

private def DualQ.mul (x y : DualQ) : DualQ := ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩

private def DualQ.smul (q : ℚ) (x : DualQ) : DualQ := ⟨q * x.re, q * x.du⟩

private def evalDual : {m n : ℕ} → PropExpr CounterGen m n → DualQ
  | _, _, .gen .f => DualQ.eps
  | _, _, .id _ => DualQ.one
  | _, _, .castObj _ => DualQ.one
  | _, _, .braid _ _ => DualQ.one
  | _, _, .comp a b => DualQ.mul (evalDual a) (evalDual b)
  | _, _, .tensor a b => DualQ.mul (evalDual a) (evalDual b)
  | _, _, .zero _ _ => DualQ.zero
  | _, _, .add a b => DualQ.add (evalDual a) (evalDual b)
  | _, _, .smul q a => DualQ.smul q (evalDual a)

private lemma evalDual_respects :
    ∀ {m n : ℕ} {a b : PropExpr CounterGen m n},
      PropRel counterP a b → evalDual a = evalDual b := by
  refine @PropRel.rec counterP (fun {_ _} a b _ => evalDual a = evalDual b)
    (fun _ => rfl)
    (fun _ ih => ih.symm)
    (fun _ _ ih₁ ih₂ => ih₁.trans ih₂)
    (fun hr => by
      cases hr with
      | central =>
        exact DualQ.ext
          (by simp only [relCentral, evalDual, DualQ.add, DualQ.mul, DualQ.smul,
              DualQ.one, DualQ.eps, DualQ.zero]; norm_num)
          (by simp only [relCentral, evalDual, DualQ.add, DualQ.mul, DualQ.smul,
              DualQ.one, DualQ.eps, DualQ.zero]; norm_num)
      | sqZero =>
        exact DualQ.ext
          (by simp only [relSqZero, evalDual, DualQ.mul, DualQ.eps, DualQ.zero]; norm_num)
          (by simp only [relSqZero, evalDual, DualQ.mul, DualQ.eps, DualQ.zero]; norm_num))
    (fun _ _ ih₁ ih₂ => by simp only [evalDual, ih₁, ih₂])
    (fun _ _ ih₁ ih₂ => by simp only [evalDual, ih₁, ih₂])
    (fun _ _ ih₁ ih₂ => by simp only [evalDual, ih₁, ih₂])
    (by intro _ _ _ _ _ _ ih; simp only [evalDual, ih])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intros
    refine DualQ.ext ?_ ?_ <;>
      simp [evalDual, DualQ.add, DualQ.mul, DualQ.smul, DualQ.one, DualQ.zero] <;> ring

private def genMor : PresentedProp.mk (P := counterP) 1 ⟶ PresentedProp.mk 1 :=
  Quot.mk _ (.gen .f)

private lemma genMor_ne_zero : genMor ≠ 0 := by
  intro h
  have heq : evalDual (.gen .f) = evalDual (.zero 1 1) := by
    let liftEval : (PresentedProp.mk (P := counterP) 1 ⟶ PresentedProp.mk 1) → DualQ :=
      Quot.lift evalDual (fun _ _ hr => evalDual_respects hr)
    exact congrArg liftEval h
  have hdu : (1 : ℚ) = 0 := congrArg DualQ.du heq
  norm_num at hdu

private lemma genMor_whisker_eq :
    genMor ▷ PresentedProp.mk (P := counterP) 1 = PresentedProp.mk 1 ◁ genMor := by
  let X₂ : PresentedProp counterP := PresentedProp.mk 1 ⊗ PresentedProp.mk 1
  have hsub : genMor ▷ PresentedProp.mk (P := counterP) 1 +
      -(PresentedProp.mk (P := counterP) 1 ◁ genMor) = 0 := by
    change (Quot.mk (@PropRel counterP 2 2) relCentral : X₂ ⟶ X₂) =
      (Quot.mk (@PropRel counterP 2 2) (.zero 2 2) : X₂ ⟶ X₂)
    exact Quot.sound (PropRel.rel (P := counterP) CounterRel.central)
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

private lemma genMor_comp_self : genMor ≫ genMor = 0 :=
  Quot.sound (r := @PropRel counterP 1 1) (.rel CounterRel.sqZero)

/-! ## Vanishing of `F.map genMor` in every `ℚ`-linear strong monoidal `Vect_ℚ`-representation -/

private lemma tmul_self_eq_zero {V : Type} [AddCommGroup V] [Module ℚ V] {u : V}
    (h : u ⊗ₜ[ℚ] u = (0 : TensorProduct ℚ V V)) : u = 0 := by
  by_contra hu
  let b := Module.Basis.ofVectorSpace ℚ V
  have hsupp : (b.repr u).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun hr => hu (b.repr.injective (by simpa using hr)))
  rcases hsupp with ⟨i, hi⟩
  have hci : b.repr u i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let α : V →ₗ[ℚ] ℚ := b.coord i
  have hαu : α u ≠ 0 := hci
  let B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    { toFun := fun x => α x • α
      map_add' := fun x y => by ext z; simp [add_mul]
      map_smul' := fun q x => by ext z; simp [mul_assoc] }
  have hval : TensorProduct.lift B (u ⊗ₜ[ℚ] u) = 0 := by rw [h, map_zero]
  have hmul : α u * α u = 0 := by simpa [B, TensorProduct.lift.tmul] using hval
  exact hαu (mul_self_eq_zero.mp hmul)

private lemma map_genMor_eq_zero
    (F : PresentedProp counterP ⥤ ModuleCat.{0} ℚ)
    [F.Additive] [F.Linear ℚ] [F.Monoidal] :
    F.map genMor = 0 := by
  let X₁ : PresentedProp counterP := ⟨1⟩
  let φ : F.obj X₁ ⟶ F.obj X₁ := F.map genMor
  have hnatR := Functor.LaxMonoidal.μ_natural_left F genMor X₁
  have hnatL := Functor.LaxMonoidal.μ_natural_right F X₁ genMor
  have hwhisker : φ ▷ F.obj X₁ = F.obj X₁ ◁ φ := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ F X₁ X₁)]
    calc
      φ ▷ F.obj X₁ ≫ Functor.LaxMonoidal.μ F X₁ X₁
          = Functor.LaxMonoidal.μ F X₁ X₁ ≫ F.map (genMor ▷ X₁) := hnatR
      _ = Functor.LaxMonoidal.μ F X₁ X₁ ≫ F.map (X₁ ◁ genMor) := by rw [genMor_whisker_eq]
      _ = F.obj X₁ ◁ φ ≫ Functor.LaxMonoidal.μ F X₁ X₁ := hnatL.symm
  have hsq : φ ≫ φ = 0 := by
    change F.map genMor ≫ F.map genMor = 0
    rw [← F.map_comp, genMor_comp_self, Functor.map_zero]
  ext v
  have htmul : (φ.hom v) ⊗ₜ[ℚ] (φ.hom v) = 0 := by
    have hev := congrArg (fun ψ : (F.obj X₁ ⊗ F.obj X₁) ⟶ (F.obj X₁ ⊗ F.obj X₁) =>
      ψ.hom (v ⊗ₜ[ℚ] φ.hom v)) hwhisker
    have hL : (φ ▷ F.obj X₁).hom (v ⊗ₜ[ℚ] φ.hom v) = (φ.hom v) ⊗ₜ[ℚ] (φ.hom v) :=
      ModuleCat.MonoidalCategory.whiskerRight_apply φ (F.obj X₁) v (φ.hom v)
    have hR : (F.obj X₁ ◁ φ).hom (v ⊗ₜ[ℚ] φ.hom v) = v ⊗ₜ[ℚ] (φ.hom (φ.hom v)) :=
      ModuleCat.MonoidalCategory.whiskerLeft_apply (F.obj X₁) φ v (φ.hom v)
    have hvv : φ.hom (φ.hom v) = 0 := by
      have := congrArg (fun ψ : F.obj X₁ ⟶ F.obj X₁ => ψ.hom v) hsq
      simpa using this
    rw [hL, hR, hvv, TensorProduct.tmul_zero] at hev
    exact hev
  exact tmul_self_eq_zero htmul

end Mathoverflow86852

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86852.main) := by
  intro hmain
  rcases hmain Mathoverflow86852.counterP Mathoverflow86852.counterP_atMostOne
      Mathoverflow86852.counterP_homog with ⟨F, hAdd, hBr, hLin, hFaith⟩
  have _ : F.Additive := hAdd
  let _ : F.Monoidal := hBr.toMonoidal
  have _ : F.Linear ℚ := hLin
  have hzero : F.map Mathoverflow86852.genMor = F.map 0 := by
    rw [Mathoverflow86852.map_genMor_eq_zero F, Functor.map_zero]
  exact Mathoverflow86852.genMor_ne_zero (hFaith.map_injective hzero)
