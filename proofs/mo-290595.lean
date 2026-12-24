import OMAStatements.S_mo_290595
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Disproof of MO 290595

Over `S0 = Spec ℚ[X]`, consider the representable abelian étale sheaf `Ga` (`T ↦ Γ(T, 𝒪_T)`,
represented by the smooth affine group scheme `𝔸¹_{S0} = Spec ℚ[X][Y]`), the multiplication-by-`X`
endomorphism `tMul : Ga ⟶ Ga`, the pushforward sheaf `Q0 = i0_* 𝔾_{a, ℚ}` along the closed
immersion `i0 : Spec ℚ ↪ S0` (`X ↦ 0`), the canonical restriction `p0 : Ga ⟶ Q0`, and the kernel
sheaf `K0 = ker(p0) ↪ Ga`.

We prove:
1. `0 → K0 —ι0→ Ga —p0→ Q0 → 0` is a short exact sequence in `AbSheaf S0`, and `p0 : Ga ⟶ Q0` is
   also the cokernel of `tMul : Ga ⟶ Ga` in `AbSheaf S0` (by Zariski descent on affine covers).
2. `K0` is NOT representable by any algebraic space (hence not by any scheme) over `S0`: any étale
   surjective scheme cover `π : U ⟶ K0` yields a field point `u0 : Spec L → U` over `0 ∈ K0(Spec L)`
   lying in an affine open `U0 = Spec A ⊆ U` where `(π|_{U0}) = t · z` for some `z ∈ A`. Formal
   étaleness lifts `u0` across `Spec L ↪ Spec (DualNumber L)` (`X ↦ ε`) to two morphisms
   `s0, s1 : Spec (DualNumber L) → U0` with `π(s0) = 0`, `π(s1) = ε`, and
   `s0|_{Spec L} = s1|_{Spec L}`, forcing `0 = ε * s0^*(z) = ε * s1^*(z) = ε` in `DualNumber L`.
3. Consequently `Q0` is not representable by any algebraic space (pulling back `Δ_{Q0}` along
   `(p0, 0)` would represent `K0` by a scheme), neither `ι0` nor `p0` is representable by algebraic
   spaces (or schemes), and the full subcategory of representable abelian sheaves (in either
   schemes or algebraic spaces) is not closed under cokernels, refuting every disjunct of `main`.
-/

namespace OMA.P_mo_290595

open CategoryTheory AlgebraicGeometry Opposite Limits OMA.S_mo_290595

/-! ### Part A: Subcanonicity of `bigEtale`, AddCommGrp sheaves, and scheme → algebraic space -/

lemma etaleTopology_le_fppfTopology :
    Scheme.etaleTopology.{0} ≤ Scheme.fppfTopology.{0} := by
  change Scheme.grothendieckTopology @Etale ≤
    Scheme.grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation)
  exact Scheme.grothendieckTopology_monotone (fun _ _ _ hf => by
    have := hf
    exact ⟨inferInstance, inferInstance⟩)

instance instSubcanonicalEtaleTopology :
    Scheme.etaleTopology.{0}.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_le etaleTopology_le_fppfTopology

lemma isSheaf_yoneda_over (S : Scheme.{0}) (X : Over S) :
    Presieve.IsSheaf (bigEtale S) (yoneda.obj X) := by
  intro T R hR x hx
  have hR' : Sieve.overEquiv T R ∈ Scheme.etaleTopology T.left := by
    simpa [bigEtale, GrothendieckTopology.mem_over_iff] using hR
  let x' : Presieve.FamilyOfElements (yoneda.obj X.left) (Sieve.overEquiv T R).arrows :=
    fun Y f hf =>
      (x (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T) ((Sieve.overEquiv_iff _ _).mp hf)).left
  have hx' : x'.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    let U₁ : Over S := Over.mk (f₁ ≫ T.hom)
    let U₂ : Over S := Over.mk (f₂ ≫ T.hom)
    let W : Over S := Over.mk ((g₁ ≫ f₁) ≫ T.hom)
    let G₁ : W ⟶ U₁ := Over.homMk g₁ (by simp [W, U₁])
    let G₂ : W ⟶ U₂ := Over.homMk g₂ (by simp [W, U₂, hcomm])
    let F₁ : U₁ ⟶ T := Over.homMk f₁ rfl
    let F₂ : U₂ ⟶ T := Over.homMk f₂ rfl
    have hGF : G₁ ≫ F₁ = G₂ ≫ F₂ := Over.OverMorphism.ext hcomm
    have hc := hx G₁ G₂ ((Sieve.overEquiv_iff _ _).mp hf₁) ((Sieve.overEquiv_iff _ _).mp hf₂) hGF
    exact congrArg Over.Hom.left hc
  have hShX : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj X.left) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X.left)
  obtain ⟨g, hg_amalg, hg_uniq⟩ := hShX (Sieve.overEquiv T R) hR' x' hx'
  have hShS : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S)
  have hg_hom : g ≫ X.hom = T.hom := by
    apply (hShS (Sieve.overEquiv T R) hR').isSeparatedFor (fun Y f _ => f ≫ T.hom)
    · intro Y f hf
      have hfg : f ≫ g = x' f hf := hg_amalg f hf
      change f ≫ g ≫ X.hom = f ≫ T.hom
      rw [← Category.assoc, hfg]
      exact (x (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T) ((Sieve.overEquiv_iff _ _).mp hf)).w
    · intro Y f _
      rfl
  refine ⟨Over.homMk g hg_hom, ?_, ?_⟩
  · intro U f hf
    let eU : Over.mk (f.left ≫ T.hom) ⟶ U := Over.homMk (𝟙 U.left) (by simp)
    have hmk : (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ T) = eU ≫ f :=
      Over.OverMorphism.ext (by simp [eU])
    have hf' : (Sieve.overEquiv T R).arrows f.left := by
      rw [Sieve.overEquiv_iff, hmk]
      exact R.downward_closed hf eU
    have hfg : f.left ≫ g = x' f.left hf' := hg_amalg f.left hf'
    have hU : x (Over.homMk f.left rfl : Over.mk (f.left ≫ T.hom) ⟶ T)
        ((Sieve.overEquiv_iff _ _).mp hf') = eU ≫ x f hf := by
      have hc := hx (𝟙 _) eU ((Sieve.overEquiv_iff _ _).mp hf') hf
        (Over.OverMorphism.ext (by simp [eU]))
      simpa using hc
    apply Over.OverMorphism.ext
    change f.left ≫ g = (x f hf).left
    rw [hfg]
    simpa [eU] using congrArg Over.Hom.left hU
  · intro t ht
    apply Over.OverMorphism.ext
    apply hg_uniq
    intro Y f hf
    have := ht (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T) ((Sieve.overEquiv_iff _ _).mp hf)
    exact congrArg Over.Hom.left this

/-- Natural isomorphism between `coyoneda.obj (op ℤ)` and `forget AddCommGrpCat`. -/
def coyonedaIntIsoForget :
    coyoneda.obj (op (AddCommGrpCat.of ℤ)) ≅ forget AddCommGrpCat.{0} :=
  NatIso.ofComponents
    (fun A =>
      Equiv.toIso
        { toFun := fun (f : AddCommGrpCat.of ℤ ⟶ A) => f.hom (1 : ℤ)
          invFun := fun (a : A) =>
            AddCommGrpCat.ofHom
              { toFun := fun n : ℤ => n • a
                map_zero' := zero_zsmul a
                map_add' := fun m n => add_zsmul a m n }
          left_inv := fun f => by
            apply AddCommGrpCat.hom_ext
            apply AddMonoidHom.ext_int
            change (1 : ℤ) • f.hom (1 : ℤ) = f.hom (1 : ℤ)
            exact one_zsmul _
          right_inv := fun a => one_zsmul a })
    (fun {_ _} _ => rfl)

lemma isSheaf_forget_of_addCommGrp {S : Scheme.{0}}
    (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{0})
    (h : Presheaf.IsSheaf (bigEtale S) F) :
    Presieve.IsSheaf (bigEtale S) (F ⋙ forget AddCommGrpCat.{0}) :=
  Presieve.isSheaf_iso (bigEtale S) (Functor.isoWhiskerLeft F coyonedaIntIsoForget)
    (h (AddCommGrpCat.of ℤ))

lemma isSheaf_addCommGrp_of_forget {S : Scheme.{0}}
    (F : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{0})
    (h : Presieve.IsSheaf (bigEtale S) (F ⋙ forget AddCommGrpCat.{0})) :
    Presheaf.IsSheaf (bigEtale S) F := by
  intro A T R hR x hx
  have hElem : ∀ a : A, ∃! t : F.obj (op T),
      ∀ ⦃U : Over S⦄ (f : U ⟶ T) (hf : R.arrows f), (F.map f.op).hom t = (x f hf).hom a := by
    intro a
    let xa : Presieve.FamilyOfElements (F ⋙ forget AddCommGrpCat.{0}) R.arrows :=
      fun U f hf => (x f hf).hom a
    have hxa : xa.Compatible := fun U₁ U₂ V g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm => by
      have hc := hx g₁ g₂ hf₁ hf₂ hcomm
      exact congrArg (fun (φ : A ⟶ F.obj (op V)) => φ.hom a) hc
    obtain ⟨t, ht, huniq⟩ := h R hR xa hxa
    exact ⟨t, ht, huniq⟩
  let gFun : A → F.obj (op T) := fun a => (hElem a).choose
  have hgSpec : ∀ (a : A) ⦃U : Over S⦄ (f : U ⟶ T) (hf : R.arrows f),
      (F.map f.op).hom (gFun a) = (x f hf).hom a := fun a => (hElem a).choose_spec.1
  have hgZero : gFun 0 = 0 := by
    apply (h R hR).isSeparatedFor (fun U f _ => (0 : F.obj (op U)))
    · intro U f hf
      change (F.map f.op).hom (gFun 0) = 0
      rw [hgSpec 0 f hf, map_zero]
    · intro U f _
      exact map_zero (F.map f.op).hom
  have hgAdd : ∀ a b : A, gFun (a + b) = gFun a + gFun b := by
    intro a b
    apply (h R hR).isSeparatedFor (fun U f hf => (x f hf).hom a + (x f hf).hom b)
    · intro U f hf
      change (F.map f.op).hom (gFun (a + b)) = (x f hf).hom a + (x f hf).hom b
      rw [hgSpec (a + b) f hf, map_add]
    · intro U f hf
      change (F.map f.op).hom (gFun a + gFun b) = (x f hf).hom a + (x f hf).hom b
      rw [map_add, hgSpec a f hf, hgSpec b f hf]
  let gHom : A ⟶ F.obj (op T) :=
    AddCommGrpCat.ofHom { toFun := gFun, map_zero' := hgZero, map_add' := hgAdd }
  refine ⟨gHom, ?_, ?_⟩
  · intro U f hf
    apply AddCommGrpCat.hom_ext
    ext a
    exact hgSpec a f hf
  · intro t ht
    apply AddCommGrpCat.hom_ext
    ext a
    apply (hElem a).choose_spec.2
    intro U f hf
    exact congrArg (fun (φ : A ⟶ F.obj (op U)) => φ.hom a) (ht f hf)

/-- Helper: scheme equalizer in `Over S` represents the diagonal pullback. -/
lemma isRepBySchemes_diag_yoneda {S : Scheme.{0}} (X : Over S) :
    IsRepBySchemes (prod.lift (𝟙 (yoneda.obj X)) (𝟙 (yoneda.obj X))) := by
  intro T g
  let g₁ : T ⟶ X := yoneda.preimage (g ≫ prod.fst)
  let g₂ : T ⟶ X := yoneda.preimage (g ≫ prod.snd)
  have hg₁ : yoneda.map g₁ = g ≫ prod.fst := yoneda.map_preimage _
  have hg₂ : yoneda.map g₂ = g ≫ prod.snd := yoneda.map_preimage _
  let diagX : X.left ⟶ pullback X.hom X.hom := pullback.lift (𝟙 X.left) (𝟙 X.left) rfl
  let pairG : T.left ⟶ pullback X.hom X.hom :=
    pullback.lift g₁.left g₂.left (by rw [g₁.w, g₂.w])
  let W_sch : Scheme.{0} := pullback pairG diagX
  let π₁_sch : W_sch ⟶ T.left := pullback.fst pairG diagX
  let W : Over S := Over.mk (π₁_sch ≫ T.hom)
  let π₁ : W ⟶ T := Over.homMk π₁_sch rfl
  have hπ₁_fst : π₁_sch ≫ g₁.left = pullback.snd pairG diagX := by
    have h := congrArg (· ≫ pullback.fst X.hom X.hom)
      (pullback.condition (f := pairG) (g := diagX))
    simp only [Category.assoc, pullback.lift_fst, Category.comp_id, pairG, diagX] at h
    exact h
  have hπ₁_snd : π₁_sch ≫ g₂.left = pullback.snd pairG diagX := by
    have h := congrArg (· ≫ pullback.snd X.hom X.hom)
      (pullback.condition (f := pairG) (g := diagX))
    simp only [Category.assoc, pullback.lift_snd, Category.comp_id, pairG, diagX] at h
    exact h
  have hπ₁_eq : π₁ ≫ g₁ = π₁ ≫ g₂ := Over.OverMorphism.ext (hπ₁_fst.trans hπ₁_snd.symm)
  have hmk : ∀ {U : Over S} (u₁ : U ⟶ T), u₁ ≫ g₁ = u₁ ≫ g₂ →
      ∃! (v : U ⟶ W), v ≫ π₁ = u₁ := by
    intro U u₁ hu
    let lift_sch : U.left ⟶ W_sch :=
      pullback.lift u₁.left (u₁ ≫ g₁).left (by
        apply pullback.hom_ext
        · simp only [Category.assoc, pairG, diagX, pullback.lift_fst, Category.comp_id,
            Over.comp_left]
        · simp only [Category.assoc, pairG, diagX, pullback.lift_snd, Category.comp_id,
            Over.comp_left]
          exact (congrArg Over.Hom.left hu).symm)
    let wLift : U ⟶ W := Over.homMk lift_sch (by
      change (lift_sch ≫ π₁_sch) ≫ T.hom = U.hom
      rw [pullback.lift_fst]
      exact u₁.w)
    refine ⟨wLift, Over.OverMorphism.ext (pullback.lift_fst _ _ _), ?_⟩
    intro v hv
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change v.left ≫ π₁_sch = lift_sch ≫ π₁_sch
      rw [pullback.lift_fst]
      exact congrArg Over.Hom.left hv
    · change v.left ≫ pullback.snd pairG diagX = lift_sch ≫ pullback.snd pairG diagX
      rw [pullback.lift_snd]
      have hv' : v.left ≫ π₁_sch = u₁.left := congrArg Over.Hom.left hv
      calc v.left ≫ pullback.snd pairG diagX
          = v.left ≫ π₁_sch ≫ g₁.left := by rw [← hπ₁_fst]
        _ = (v.left ≫ π₁_sch) ≫ g₁.left := by rw [Category.assoc]
        _ = u₁.left ≫ g₁.left := by rw [hv']
        _ = (u₁ ≫ g₁).left := rfl
  let hlift : ∀ {s : PullbackCone g (prod.lift (𝟙 (yoneda.obj X)) (𝟙 (yoneda.obj X)))}
      (U : (Over S)ᵒᵖ) (u : s.pt.obj U), ∃! (v : U.unop ⟶ W), v ≫ π₁ = s.fst.app U u := by
    intro s U u
    have hs1 : s.fst ≫ yoneda.map g₁ = s.snd := by
      rw [hg₁, ← Category.assoc, s.condition, Category.assoc, prod.lift_fst, Category.comp_id]
    have hs2 : s.fst ≫ yoneda.map g₂ = s.snd := by
      rw [hg₂, ← Category.assoc, s.condition, Category.assoc, prod.lift_snd, Category.comp_id]
    exact hmk (s.fst.app U u)
      (congrArg (fun α : s.pt ⟶ yoneda.obj X => α.app U u) (hs1.trans hs2.symm))
  let diagLift : ∀ (s : PullbackCone g (prod.lift (𝟙 (yoneda.obj X)) (𝟙 (yoneda.obj X)))),
      s.pt ⟶ yoneda.obj W := fun s =>
    { app := fun U => TypeCat.ofHom fun u => (hlift U u).choose
      naturality := fun {U V} f => by
        ext u
        change (hlift V (s.pt.map f u)).choose = f.unop ≫ (hlift U u).choose
        apply ((hlift V (s.pt.map f u)).choose_spec.2 (f.unop ≫ (hlift U u).choose) ?_).symm
        rw [Category.assoc, (hlift U u).choose_spec.1]
        exact (congrArg (fun φ : s.pt.obj U ⟶ (yoneda.obj T).obj V => φ u)
          (s.fst.naturality f)).symm }
  refine ⟨W, π₁, yoneda.map (π₁ ≫ g₁), ?_, trivial⟩
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, Category.comp_id, ← hg₁, ← yoneda.map_comp]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, Category.comp_id, ← hg₂,
          ← yoneda.map_comp, ← hπ₁_eq]
  · refine PullbackCone.IsLimit.mk _ diagLift ?_ ?_ ?_
    · intro s
      ext U u
      exact (hlift U u).choose_spec.1
    · intro s
      have hs1 : s.fst ≫ yoneda.map g₁ = s.snd := by
        rw [hg₁, ← Category.assoc, s.condition, Category.assoc, prod.lift_fst, Category.comp_id]
      ext U u
      change ((hlift U u).choose ≫ π₁) ≫ g₁ = s.snd.app U u
      rw [(hlift U u).choose_spec.1]
      exact congrArg (fun α : s.pt ⟶ yoneda.obj X => α.app U u) hs1
    · intro s m hm1 _
      ext U u
      exact (hlift U u).choose_spec.2 (m.app U u)
        (congrArg (fun α : s.pt ⟶ yoneda.obj T => α.app U u) hm1)

lemma isSchemeRep_to_isAlgSpaceRep {S : Scheme.{0}} {F : (Over S)ᵒᵖ ⥤ Type 0}
    (hF : IsSchemeRepresentable F) : IsAlgSpaceRepresentable F := by
  obtain ⟨X, ⟨e⟩⟩ := hF
  refine ⟨?_, X, e.hom, ?_⟩
  · intro T g
    let e2 : yoneda.obj X ⨯ yoneda.obj X ≅ F ⨯ F := prod.mapIso e e
    obtain ⟨W, π₁, π₂, hpb, _⟩ := isRepBySchemes_diag_yoneda X T (g ≫ e2.inv)
    refine ⟨W, π₁, π₂ ≫ e.hom, ?_, trivial⟩
    have hdiag : prod.lift (𝟙 (yoneda.obj X)) (𝟙 (yoneda.obj X)) ≫ e2.hom =
        e.hom ≫ prod.lift (𝟙 F) (𝟙 F) := by
      apply prod.hom_ext <;> simp [e2]
    have hcond : yoneda.map π₁ ≫ g = (π₂ ≫ e.hom) ≫ prod.lift (𝟙 F) (𝟙 F) := by
      rw [Category.assoc, ← hdiag, ← Category.assoc, ← hpb.w, Category.assoc, Category.assoc,
          e2.inv_hom_id, Category.comp_id]
    refine ⟨⟨hcond⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine hpb.lift s.fst (s.snd ≫ e.inv) ?_
      rw [← Category.assoc, s.condition, Category.assoc, Category.assoc]
      have hdiag' : prod.lift (𝟙 F) (𝟙 F) ≫ e2.inv =
          e.inv ≫ prod.lift (𝟙 (yoneda.obj X)) (𝟙 (yoneda.obj X)) := by
        apply prod.hom_ext <;> simp [e2]
      rw [hdiag']
    · intro s
      exact hpb.lift_fst _ _ _
    · intro s
      rw [← Category.assoc, hpb.lift_snd, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro s m hm1 hm2
      apply hpb.hom_ext
      · rw [hpb.lift_fst]; exact hm1
      · rw [hpb.lift_snd]
        rw [← hm2, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  · intro T g
    refine ⟨T, 𝟙 T, g ≫ e.inv, ?_, ?_⟩
    · refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst)
        (fun _ => by simp)
        (fun s => by
          rw [← Category.assoc, s.condition, Category.assoc, e.hom_inv_id, Category.comp_id])
        (fun s m hm1 _ => by simpa using hm1)⟩⟩
    · change Etale (𝟙 T.left) ∧ Surjective (𝟙 T.left)
      exact ⟨inferInstance, inferInstance⟩

/-! ### Part B: The counterexample `0 → K0 → Ga → Q0 → 0` over `S0 = Spec ℚ[X]` -/

noncomputable abbrev S0 : Scheme.{0} :=
  Scheme.Spec.obj (op (CommRingCat.of (Polynomial ℚ)))

noncomputable abbrev QPt : Scheme.{0} :=
  Scheme.Spec.obj (op (CommRingCat.of ℚ))

noncomputable def i0 : QPt ⟶ S0 :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

noncomputable def GaPresheaf (S : Scheme.{0}) : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj T := AddCommGrpCat.of Γ(T.unop.left, ⊤)
  map f := AddCommGrpCat.ofHom f.unop.left.appTop.hom.toAddMonoidHom
  map_id T := by
    ext x
    change (Scheme.Hom.appTop (𝟙 T.unop.left)).hom x = x
    simp [Scheme.Hom.appTop]
  map_comp f g := by
    ext x
    change (Scheme.Hom.appTop (g.unop.left ≫ f.unop.left)).hom x =
      (Scheme.Hom.appTop g.unop.left).hom ((Scheme.Hom.appTop f.unop.left).hom x)
    rw [Scheme.Hom.comp_appTop]
    rfl

noncomputable abbrev A1_Spec (R : CommRingCat.{0}) : Over (Scheme.Spec.obj (op R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)))

lemma hom_to_Spec_ext {X : Scheme.{0}} {R : CommRingCat.{0}} {f g : X ⟶ Scheme.Spec.obj (op R)}
    (h : (Scheme.ΓSpecIso R).inv ≫ f.appTop = (Scheme.ΓSpecIso R).inv ≫ g.appTop) :
    f = g := by
  have h1 : (ΓSpec.adjunction.homEquiv X (op R)).symm f =
      (ΓSpec.adjunction.homEquiv X (op R)).symm g := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ΓSpec.adjunction_counit_app]
    exact congrArg Quiver.Hom.op h
  exact (ΓSpec.adjunction.homEquiv X (op R)).symm.injective h1

lemma toSpecΓ_comp_Spec_map_appTop {X : Scheme.{0}} {R : CommRingCat.{0}}
    (φ : R ⟶ Γ(X, ⊤)) :
    (Scheme.ΓSpecIso R).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

noncomputable def yonedaA1IsoGa (R : CommRingCat.{0}) :
    yoneda.obj (A1_Spec R) ≅ GaPresheaf (Scheme.Spec.obj (op R)) ⋙ forget AddCommGrpCat.{0} :=
  NatIso.ofComponents
    (fun T =>
      Equiv.toIso
        { toFun := fun (f : T.unop ⟶ A1_Spec R) =>
            ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫ f.left.appTop).hom Polynomial.X
          invFun := fun (a : Γ(T.unop.left, ⊤)) =>
            let φ_base : R →+* Γ(T.unop.left, ⊤) :=
              ((Scheme.ΓSpecIso R).inv ≫ T.unop.hom.appTop).hom
            let φ : CommRingCat.of (Polynomial R) ⟶ Γ(T.unop.left, ⊤) :=
              CommRingCat.ofHom (Polynomial.eval₂RingHom φ_base a)
            Over.homMk (T.unop.left.toSpecΓ ≫ Spec.map φ) (by
              apply hom_to_Spec_ext
              change (Scheme.ΓSpecIso R).inv ≫
                ((T.unop.left.toSpecΓ ≫ Spec.map φ) ≫
                  Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))).appTop = _
              rw [Category.assoc, ← Spec.map_comp, toSpecΓ_comp_Spec_map_appTop]
              apply CommRingCat.hom_ext
              ext r
              change (Polynomial.eval₂RingHom φ_base a) (Polynomial.C r) = φ_base r
              exact Polynomial.eval₂_C φ_base a)
          left_inv := fun f => by
            apply Over.OverMorphism.ext
            apply hom_to_Spec_ext
            change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫
              (T.unop.left.toSpecΓ ≫ Spec.map _).appTop = _
            rw [toSpecΓ_comp_Spec_map_appTop]
            apply CommRingCat.hom_ext
            apply Polynomial.ringHom_ext
            · intro r
              have hC : (Polynomial.eval₂RingHom
                  ((Scheme.ΓSpecIso R).inv ≫ T.unop.hom.appTop).hom
                  (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫
                    f.left.appTop).hom Polynomial.X)) (Polynomial.C r) =
                  ((Scheme.ΓSpecIso R).inv ≫ T.unop.hom.appTop).hom r :=
                Polynomial.eval₂_C _ _
              change (Polynomial.eval₂RingHom _ _) (Polynomial.C r) =
                ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫ f.left.appTop).hom
                  (Polynomial.C r)
              rw [hC]
              have hw : f.left ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) =
                  T.unop.hom := f.w
              rw [← hw, Scheme.Hom.comp_appTop, ← Category.assoc,
                  ← Scheme.ΓSpecIso_inv_naturality]
              rfl
            · exact Polynomial.eval₂_X _ _
          right_inv := fun (a : Γ(T.unop.left, ⊤)) => by
            change ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫
              (T.unop.left.toSpecΓ ≫ Spec.map _).appTop).hom Polynomial.X = a
            rw [toSpecΓ_comp_Spec_map_appTop]
            exact Polynomial.eval₂_X _ a })
    (fun {T U} h => by
      ext f
      change ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫
          (h.unop.left ≫ f.left).appTop).hom Polynomial.X =
        h.unop.left.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv ≫
          f.left.appTop).hom Polynomial.X)
      rw [Scheme.Hom.comp_appTop, ← Category.assoc]
      rfl)

lemma isSheaf_GaPresheaf (R : CommRingCat.{0}) :
    Presheaf.IsSheaf (bigEtale (Scheme.Spec.obj (op R)))
      (GaPresheaf (Scheme.Spec.obj (op R))) :=
  isSheaf_addCommGrp_of_forget _ <|
    Presieve.isSheaf_iso (bigEtale (Scheme.Spec.obj (op R))) (yonedaA1IsoGa R)
      (isSheaf_yoneda_over (Scheme.Spec.obj (op R)) (A1_Spec R))

noncomputable def GaSheaf (R : CommRingCat.{0}) : AbSheaf (Scheme.Spec.obj (op R)) :=
  ⟨GaPresheaf (Scheme.Spec.obj (op R)), isSheaf_GaPresheaf R⟩

noncomputable def Ga : AbSheaf S0 :=
  GaSheaf (CommRingCat.of (Polynomial ℚ))

noncomputable def Ga_Q : AbSheaf QPt :=
  GaSheaf (CommRingCat.of ℚ)

lemma isSchemeRep_Ga : IsSchemeRepresentable (underlying Ga) :=
  ⟨A1_Spec (CommRingCat.of (Polynomial ℚ)), ⟨yonedaA1IsoGa _⟩⟩

lemma isAlgSpaceRep_Ga : IsAlgSpaceRepresentable (underlying Ga) :=
  isSchemeRep_to_isAlgSpaceRep isSchemeRep_Ga

noncomputable def Q0 : AbSheaf S0 :=
  ((Over.pullback i0).sheafPushforwardContinuous AddCommGrpCat.{0}
    (bigEtale S0) (bigEtale QPt)).obj Ga_Q

noncomputable def tElem (T : Over S0) : Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ T.hom.appTop).hom Polynomial.X

lemma tElem_nat {T U : Over S0} (f : U ⟶ T) :
    f.left.appTop.hom (tElem T) = tElem U := by
  dsimp [tElem]
  rw [← f.w, Scheme.Hom.comp_appTop]
  rfl

noncomputable def tMul : Ga ⟶ Ga :=
  ObjectProperty.homMk
    { app := fun T => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (tElem T.unop))
      naturality := fun {T U} f => by
        ext (x : Γ(T.unop.left, ⊤))
        change tElem U.unop * f.unop.left.appTop.hom x =
          f.unop.left.appTop.hom (tElem T.unop * x)
        rw [map_mul, tElem_nat] }

noncomputable def p0 : Ga ⟶ Q0 :=
  ObjectProperty.homMk
    { app := fun T =>
        AddCommGrpCat.ofHom (pullback.fst T.unop.hom i0).appTop.hom.toAddMonoidHom
      naturality := fun {T U} f => by
        ext (x : Γ(T.unop.left, ⊤))
        have h : pullback.map U.unop.hom i0 T.unop.hom i0 f.unop.left (𝟙 QPt) (𝟙 S0)
            (by simp) (by simp) ≫ pullback.fst T.unop.hom i0 =
            pullback.fst U.unop.hom i0 ≫ f.unop.left := pullback.lift_fst _ _ _
        have h' := congrArg (fun m : pullback U.unop.hom i0 ⟶ T.unop.left => m.appTop.hom x) h
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h'
        exact h'.symm }

lemma tMul_comp_p0 : tMul ≫ p0 = 0 := by
  ext T (x : Γ(T.unop.left, ⊤))
  change (pullback.fst T.unop.hom i0).appTop.hom (tElem T.unop * x) = 0
  rw [map_mul]
  have ht : (pullback.fst T.unop.hom i0).appTop.hom (tElem T.unop) = 0 := by
    have hcond : pullback.fst T.unop.hom i0 ≫ T.unop.hom =
        pullback.snd T.unop.hom i0 ≫ i0 := pullback.condition
    have h2 : (pullback.fst T.unop.hom i0).appTop.hom (tElem T.unop) =
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫
        (pullback.fst T.unop.hom i0 ≫ T.unop.hom).appTop).hom Polynomial.X := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [h2, hcond, Scheme.Hom.comp_appTop, ← Category.assoc]
    change (pullback.snd T.unop.hom i0).appTop.hom
      (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ i0.appTop).hom Polynomial.X) = 0
    rw [i0, ← Scheme.ΓSpecIso_inv_naturality]
    change (pullback.snd T.unop.hom i0).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom
        (Polynomial.evalRingHom (0 : ℚ) Polynomial.X)) = 0
    simp
  rw [ht, zero_mul]

/-- Kernel presheaf `K0(T) = ker(p0_T)`. -/
noncomputable def K0Presheaf : (Over S0)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj T := AddCommGrpCat.of (p0.hom.app T).hom.ker
  map {T U} f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨(Ga.obj.map f).hom x.1, by
        have hnat := congrArg (fun α : Ga.obj.obj T ⟶ Q0.obj.obj U => α.hom x.1)
          (p0.hom.naturality f)
        change (p0.hom.app U).hom ((Ga.obj.map f).hom x.1) =
          (Q0.obj.map f).hom ((p0.hom.app T).hom x.1) at hnat
        change (p0.hom.app U).hom ((Ga.obj.map f).hom x.1) = 0
        rw [hnat, x.2, map_zero]⟩
      map_zero' := by ext; exact map_zero _
      map_add' := fun x y => by ext; exact map_add _ x.1 y.1 }
  map_id T := by
    ext x
    change (Ga.obj.map (𝟙 T)).hom x.1 = x.1
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g := by
    ext x
    change (Ga.obj.map (f ≫ g)).hom x.1 = (Ga.obj.map g).hom ((Ga.obj.map f).hom x.1)
    rw [CategoryTheory.Functor.map_comp]; rfl

lemma isSheaf_K0Presheaf : Presheaf.IsSheaf (bigEtale S0) K0Presheaf := by
  apply isSheaf_addCommGrp_of_forget
  have hGa : Presieve.IsSheaf (bigEtale S0) (underlying Ga) :=
    isSheaf_forget_of_addCommGrp Ga.obj Ga.property
  have hQ0 : Presieve.IsSheaf (bigEtale S0) (underlying Q0) :=
    isSheaf_forget_of_addCommGrp Q0.obj Q0.property
  intro T R hR x hx
  let xGa : Presieve.FamilyOfElements (underlying Ga) R.arrows :=
    fun U f hf => (x f hf).1
  have hxGa : xGa.Compatible := fun U₁ U₂ V g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm =>
    congrArg Subtype.val (hx g₁ g₂ hf₁ hf₂ hcomm)
  obtain ⟨a, ha_amalg, ha_uniq⟩ := hGa R hR xGa hxGa
  have ha_ker : (p0.hom.app (op T)).hom a = 0 := by
    apply (hQ0 R hR).isSeparatedFor (fun U f _ => (0 : (underlying Q0).obj (op U)))
    · intro U f hf
      change (Q0.obj.map f.op).hom ((p0.hom.app (op T)).hom a) = 0
      have hnat := congrArg (fun α => α.hom a) (p0.hom.naturality f.op)
      change (p0.hom.app (op U)).hom ((Ga.obj.map f.op).hom a) =
        (Q0.obj.map f.op).hom ((p0.hom.app (op T)).hom a) at hnat
      rw [← hnat]
      have hfa : (Ga.obj.map f.op).hom a = (x f hf).1 := ha_amalg f hf
      rw [hfa]
      exact (x f hf).2
    · intro U f _
      exact map_zero (Q0.obj.map f.op).hom
  refine ⟨⟨a, ha_ker⟩, ?_, ?_⟩
  · intro U f hf
    apply Subtype.ext
    exact ha_amalg f hf
  · intro b hb
    apply Subtype.ext
    apply ha_uniq
    intro U f hf
    exact congrArg Subtype.val (hb f hf)

noncomputable def K0 : AbSheaf S0 :=
  ⟨K0Presheaf, isSheaf_K0Presheaf⟩

noncomputable def ι0 : K0 ⟶ Ga :=
  ObjectProperty.homMk
    { app := fun T => AddCommGrpCat.ofHom (p0.hom.app T).hom.ker.subtype
      naturality := fun {T U} f => by ext x; rfl }

lemma ι0_comp_p0 : ι0 ≫ p0 = 0 := by
  ext T x
  exact x.2

noncomputable def isLimit_K0 : IsLimit (KernelFork.ofι ι0 ι0_comp_p0) :=
  KernelFork.IsLimit.ofι _ _
    (fun {B} k hk => ObjectProperty.homMk
      { app := fun T => AddCommGrpCat.ofHom
          { toFun := fun b => ⟨(k.hom.app T).hom b, by
              have h := congrArg (fun α : B ⟶ Q0 => (α.hom.app T).hom b) hk
              exact h⟩
            map_zero' := by ext; exact map_zero _
            map_add' := fun b₁ b₂ => by ext; exact map_add _ b₁ b₂ }
        naturality := fun {T U} f => by
          ext b
          apply Subtype.ext
          exact congrArg (fun α => α.hom b) (k.hom.naturality f) })
    (fun k hk => by ext T b; rfl)
    (fun {B} k hk m hm => by
      ext T b
      apply Subtype.ext
      exact congrArg (fun α : B ⟶ Ga => (α.hom.app T).hom b) hm)

/-! ### Part C: Affine characterization of `p0` and cokernel universal property -/

/-- Ring isomorphism `R ⊗_{ℚ[X]} ℚ ≃+* R / (X · R)` when `ℚ[X]` acts on `ℚ` via `eval 0`. -/
noncomputable def tensorEvalZeroEquiv (R : Type 0) [CommRing R] [Algebra (Polynomial ℚ) R] :
    letI : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
    TensorProduct (Polynomial ℚ) R ℚ ≃+*
      R ⧸ Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X} :=
  letI : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
  let I : Ideal R := Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X}
  let toQ : ℚ →+* R ⧸ I :=
    (Ideal.Quotient.mk I).comp ((algebraMap (Polynomial ℚ) R).comp Polynomial.C)
  let hMod : ∀ p : Polynomial ℚ,
      Ideal.Quotient.mk I (algebraMap (Polynomial ℚ) R p) = toQ (p.eval 0) := fun p => by
    change Ideal.Quotient.mk I (algebraMap (Polynomial ℚ) R p) =
      Ideal.Quotient.mk I (algebraMap (Polynomial ℚ) R (Polynomial.C (p.eval 0)))
    rw [Ideal.Quotient.eq, ← map_sub]
    have hdvd : Polynomial.X ∣ p - Polynomial.C (p.eval 0) := by
      rw [Polynomial.X_dvd_iff]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span (Set.mem_singleton _))
  let algQ : ℚ →ₐ[Polynomial ℚ] R ⧸ I :=
    { toQ with
      commutes' := fun p => by
        change toQ (p.eval 0) = Ideal.Quotient.mk I (algebraMap (Polynomial ℚ) R p)
        exact (hMod p).symm }
  let fwd : TensorProduct (Polynomial ℚ) R ℚ →ₐ[Polynomial ℚ] R ⧸ I :=
    Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ (Polynomial ℚ) I) algQ
      (fun _ _ => Commute.all _ _)
  let bwd : R ⧸ I →+* TensorProduct (Polynomial ℚ) R ℚ :=
    Ideal.Quotient.lift I Algebra.TensorProduct.includeLeftRingHom (by
      intro r hr
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨z, rfl⟩
      change (algebraMap (Polynomial ℚ) R Polynomial.X * z) ⊗ₜ[Polynomial ℚ] (1 : ℚ) = 0
      have hsmul : (algebraMap (Polynomial ℚ) R Polynomial.X * z : R) =
          (Polynomial.X : Polynomial ℚ) • z :=
        (Algebra.smul_def (Polynomial.X : Polynomial ℚ) z).symm
      rw [hsmul, TensorProduct.smul_tmul]
      have hX : (Polynomial.X : Polynomial ℚ) • (1 : ℚ) = 0 := by
        change Polynomial.evalRingHom (0 : ℚ) Polynomial.X * 1 = 0
        simp
      rw [hX, TensorProduct.tmul_zero])
  RingEquiv.ofRingHom fwd.toRingHom bwd
    (by
      apply Ideal.Quotient.ringHom_ext
      ext r
      change fwd (r ⊗ₜ[Polynomial ℚ] (1 : ℚ)) = Ideal.Quotient.mk I r
      simp [fwd])
    (by
      apply RingHom.ext
      intro x
      change bwd (fwd x) = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul r q =>
        have h1 : fwd (r ⊗ₜ[Polynomial ℚ] q) =
            Ideal.Quotient.mk I (r * algebraMap (Polynomial ℚ) R (Polynomial.C q)) := by
          change Ideal.Quotient.mk I r * toQ q = _
          simp [toQ]
        rw [h1]
        change (r * algebraMap (Polynomial ℚ) R (Polynomial.C q)) ⊗ₜ[Polynomial ℚ] (1 : ℚ) =
          r ⊗ₜ[Polynomial ℚ] q
        rw [mul_comm, ← @Algebra.smul_def (Polynomial ℚ) R _ _ _ (Polynomial.C q) r,
            TensorProduct.smul_tmul]
        congr 1
        change Polynomial.evalRingHom (0 : ℚ) (Polynomial.C q) * 1 = q
        simp)

lemma tensorEvalZeroEquiv_includeLeft (R : Type 0) [CommRing R] [Algebra (Polynomial ℚ) R]
    (r : R) :
    let _ : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
    (tensorEvalZeroEquiv R) (Algebra.TensorProduct.includeLeftRingHom r) =
      Ideal.Quotient.mk (Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X}) r := by
  let _ : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
  dsimp [tensorEvalZeroEquiv, RingEquiv.ofRingHom]
  change (Algebra.TensorProduct.lift _ _ _) (r ⊗ₜ[Polynomial ℚ] (1 : ℚ)) = _
  simp

lemma p0_spec_surj_and_ker (R : CommRingCat.{0}) (hR : Scheme.Spec.obj (op R) ⟶ S0) :
    Function.Surjective (p0.hom.app (op (Over.mk hR))).hom ∧
      ∀ a : Γ((Over.mk hR).left, ⊤),
        (p0.hom.app (op (Over.mk hR))).hom a = 0 ↔
          ∃ z : Γ((Over.mk hR).left, ⊤), a = tElem (Over.mk hR) * z := by
  let φ : Polynomial ℚ →+* R :=
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ hR.appTop ≫
      (Scheme.ΓSpecIso R).hom).hom
  have hhR : hR = Spec.map (CommRingCat.ofHom φ) := by
    apply hom_to_Spec_ext
    rw [← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ hR.appTop =
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ hR.appTop ≫
        (Scheme.ΓSpecIso R).hom) ≫ (Scheme.ΓSpecIso R).inv
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let _ : Algebra (Polynomial ℚ) R := φ.toAlgebra
  let _ : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (0 : ℚ)).toAlgebra
  have h_algR : hR = Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) R)) := hhR
  have h_algQ : i0 = Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) ℚ)) := rfl
  let pbIso : pullback hR i0 ≅ Spec (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ)) :=
    pullback.congrHom h_algR h_algQ ≪≫ pullbackSpecIso (Polynomial ℚ) R ℚ
  have hpb_fst : pbIso.inv ≫ pullback.fst hR i0 =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    dsimp [pbIso]
    rw [Category.assoc]
    have hc : (pullback.congrHom h_algR h_algQ).inv ≫ pullback.fst hR i0 =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) R)))
          (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) ℚ))) := by
      simp [pullback.congrHom]
      rw [pullback.lift_fst, Category.comp_id]
    rw [hc]
    exact pullbackSpecIso_inv_fst (Polynomial ℚ) R ℚ
  let e_dom : Γ(Scheme.Spec.obj (op R), ⊤) ≃+* R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let e_cod_iso := (Scheme.Γ.mapIso pbIso.op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ))
  let e_cod : Γ(pullback hR i0, ⊤) ≃+*
      R ⧸ Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X} :=
    e_cod_iso.commRingCatIsoToRingEquiv.trans (tensorEvalZeroEquiv R)
  have h_comm : ∀ a : Γ(Scheme.Spec.obj (op R), ⊤),
      e_cod ((p0.hom.app (op (Over.mk hR))).hom a) =
        Ideal.Quotient.mk (Ideal.span {algebraMap (Polynomial ℚ) R Polynomial.X}) (e_dom a) := by
    intro a
    have happ := congrArg (fun m : Spec (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ)) ⟶
        Spec R => (m.appTop ≫ (Scheme.ΓSpecIso _).hom).hom a) hpb_fst
    rw [Scheme.Hom.comp_appTop, Category.assoc] at happ
    have happ2 : ((Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ))).hom).hom a =
        Algebra.TensorProduct.includeLeftRingHom ((Scheme.ΓSpecIso R).hom.hom a) := by
      rw [Scheme.ΓSpecIso_naturality]
      rfl
    have happ3 : (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ))).hom.hom
        (pbIso.inv.appTop.hom ((pullback.fst hR i0).appTop.hom a)) =
        Algebra.TensorProduct.includeLeftRingHom ((Scheme.ΓSpecIso R).hom.hom a) :=
      happ.trans happ2
    change (tensorEvalZeroEquiv R)
      ((Scheme.ΓSpecIso (CommRingCat.of (TensorProduct (Polynomial ℚ) R ℚ))).hom.hom
        (pbIso.inv.appTop.hom ((pullback.fst hR i0).appTop.hom a))) = _
    rw [happ3]
    exact tensorEvalZeroEquiv_includeLeft R _
  constructor
  · intro q
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e_cod q)
    refine ⟨e_dom.symm r, e_cod.injective ?_⟩
    rw [h_comm, e_dom.apply_symm_apply, hr]
  · intro a
    have h_eq : (p0.hom.app (op (Over.mk hR))).hom a = 0 ↔
        e_cod ((p0.hom.app (op (Over.mk hR))).hom a) = 0 :=
      ⟨fun h => (congrArg e_cod h).trans (map_zero e_cod),
        fun h => e_cod.injective (h.trans (map_zero e_cod).symm)⟩
    rw [h_eq, h_comm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have ht_dom : e_dom (tElem (Over.mk hR)) = algebraMap (Polynomial ℚ) R Polynomial.X := rfl
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨e_dom.symm z, e_dom.injective ?_⟩
      rw [map_mul, ht_dom, e_dom.apply_symm_apply, hz]
    · rintro ⟨z, rfl⟩
      refine ⟨e_dom z, ?_⟩
      rw [map_mul, ht_dom]

lemma p0_surj_and_ker_of_isAffine (U : Over S0) [IsAffine U.left] :
    Function.Surjective (p0.hom.app (op U)).hom ∧
      ∀ a : Γ(U.left, ⊤),
        (p0.hom.app (op U)).hom a = 0 ↔ ∃ z : Γ(U.left, ⊤), a = tElem U * z := by
  let e : U.left ≅ Spec Γ(U.left, ⊤) := U.left.isoSpec
  let U' : Over S0 := Over.mk (e.inv ≫ U.hom)
  let eOver : U ≅ U' := Over.isoMk e (by simp [U'])
  have hSpec := p0_spec_surj_and_ker Γ(U.left, ⊤) (e.inv ≫ U.hom)
  have hnat : (Ga.obj.map eOver.hom.op ≫ p0.hom.app (op U)) =
      (p0.hom.app (op U') ≫ Q0.obj.map eOver.hom.op) := p0.hom.naturality eOver.hom.op
  have hnat' : (Ga.obj.map eOver.inv.op ≫ p0.hom.app (op U')) =
      (p0.hom.app (op U) ≫ Q0.obj.map eOver.inv.op) := p0.hom.naturality eOver.inv.op
  let isoGa : Ga.obj.obj (op U') ≅ Ga.obj.obj (op U) := Ga.obj.mapIso eOver.op
  let isoQ0 : Q0.obj.obj (op U') ≅ Q0.obj.obj (op U) := Q0.obj.mapIso eOver.op
  constructor
  · intro q
    obtain ⟨a', ha'⟩ := hSpec.1 (isoQ0.inv.hom q)
    refine ⟨isoGa.hom.hom a', ?_⟩
    have h1 := congrArg (fun α : Ga.obj.obj (op U') ⟶ Q0.obj.obj (op U) => α.hom a') hnat
    change (p0.hom.app (op U)).hom (isoGa.hom.hom a') =
      isoQ0.hom.hom ((p0.hom.app (op U')).hom a') at h1
    rw [h1, ha']
    exact congrArg (fun α : Q0.obj.obj (op U) ⟶ Q0.obj.obj (op U) => α.hom q) isoQ0.inv_hom_id
  · intro a
    have h1 := congrArg (fun α : Ga.obj.obj (op U) ⟶ Q0.obj.obj (op U') => α.hom a) hnat'
    change (p0.hom.app (op U')).hom (isoGa.inv.hom a) =
      isoQ0.inv.hom ((p0.hom.app (op U)).hom a) at h1
    have hiff : (p0.hom.app (op U)).hom a = 0 ↔ (p0.hom.app (op U')).hom (isoGa.inv.hom a) = 0 := by
      rw [h1]
      constructor
      · intro h; rw [h, map_zero]
      · intro h
        have h2 := congrArg isoQ0.hom.hom h
        rw [map_zero] at h2
        have h3 := congrArg (fun α : Q0.obj.obj (op U) ⟶ Q0.obj.obj (op U) => α.hom
          ((p0.hom.app (op U)).hom a)) isoQ0.inv_hom_id
        exact h3.symm.trans h2
    rw [hiff, hSpec.2 (isoGa.inv.hom a)]
    constructor
    · rintro ⟨z', hz'⟩
      let z : Γ(U.left, ⊤) := isoGa.hom.hom z'
      refine ⟨z, ?_⟩
      have h2 := congrArg isoGa.hom.hom hz'
      have ha : isoGa.hom.hom (isoGa.inv.hom a) = a :=
        congrArg (fun α : Ga.obj.obj (op U) ⟶ Ga.obj.obj (op U) => α.hom a) isoGa.inv_hom_id
      rw [ha] at h2
      have hmul : isoGa.hom.hom (tElem U' * z') = tElem U * z := by
        change eOver.hom.left.appTop.hom (tElem U' * z') = tElem U * eOver.hom.left.appTop.hom z'
        rw [map_mul, tElem_nat]
      exact h2.trans hmul
    · rintro ⟨z, rfl⟩
      refine ⟨isoGa.inv.hom z, ?_⟩
      change eOver.inv.left.appTop.hom (tElem U * z) = tElem U' * eOver.inv.left.appTop.hom z
      rw [map_mul, tElem_nat]

/-- Helper: every component of `T.left.affineCover` is an affine `S0`-scheme. -/
noncomputable abbrev affObj (T : Over S0) (i : T.left.affineCover.I₀) : Over S0 :=
  Over.mk (T.left.affineCover.f i ≫ T.hom)

noncomputable abbrev affHom (T : Over S0) (i : T.left.affineCover.I₀) : affObj T i ⟶ T :=
  Over.homMk (T.left.affineCover.f i) rfl

instance instIsAffineAffObj (T : Over S0) (i : T.left.affineCover.I₀) :
    IsAffine (affObj T i).left :=
  show IsAffine (T.left.affineCover.X i) from inferInstance

/-- Any Zariski open cover of `T.left` gives a sheaf-for presieve on `T` in `bigEtale S0`. -/
lemma isSheafFor_openCover (B : AbSheaf S0) (T : Over S0) (𝒰 : T.left.OpenCover) :
    Presieve.IsSheafFor (underlying B)
      (Presieve.ofArrows
        (fun i => (Over.mk (𝒰.f i ≫ T.hom) : Over S0))
        (fun i => (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T))) := by
  rw [Presieve.isSheafFor_iff_generate]
  apply isSheaf_forget_of_addCommGrp B.obj B.property
  rw [GrothendieckTopology.mem_over_iff]
  apply Scheme.zariskiTopology_le_etaleTopology
  have hcov : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.zariskiTopology T.left :=
    Scheme.Cover.mem_grothendieckTopology 𝒰
  have heq : Sieve.overEquiv T
      (Sieve.ofArrows
        (fun i => (Over.mk (𝒰.f i ≫ T.hom) : Over S0))
        (fun i => (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T))) =
      Sieve.ofArrows 𝒰.X 𝒰.f :=
    Sieve.overEquiv_ofArrows _ _
  change Sieve.overEquiv T (Sieve.ofArrows _ _) ∈ Scheme.zariskiTopology T.left
  rw [heq]
  exact hcov

/-- Separation of an étale abelian sheaf on any Zariski open cover of `T`. -/
lemma eq_of_openCover_eq (B : AbSheaf S0) (T : Over S0) (𝒰 : T.left.OpenCover)
    {x y : B.obj.obj (op T)}
    (h : ∀ i : 𝒰.I₀,
      (B.obj.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op).hom x =
      (B.obj.map (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T).op).hom y) :
    x = y := by
  have hSh := (Presieve.isSheafFor_arrows_iff (underlying B)
    (fun i => (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T))).mp
    (isSheafFor_openCover B T 𝒰)
  have hcomp : Presieve.Arrows.Compatible (underlying B)
      (fun i => (Over.homMk (𝒰.f i) rfl : Over.mk (𝒰.f i ≫ T.hom) ⟶ T))
      (fun i => (B.obj.map (Over.homMk (𝒰.f i) rfl).op).hom x) := by
    intro i j W g₁ g₂ hcomm
    have h1 : (B.obj.map g₁.op).hom ((B.obj.map (Over.homMk (𝒰.f i) rfl).op).hom x) =
        (B.obj.map (g₁ ≫ Over.homMk (𝒰.f i) rfl).op).hom x := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have h2 : (B.obj.map g₂.op).hom ((B.obj.map (Over.homMk (𝒰.f j) rfl).op).hom x) =
        (B.obj.map (g₂ ≫ Over.homMk (𝒰.f j) rfl).op).hom x := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    change (B.obj.map g₁.op).hom _ = (B.obj.map g₂.op).hom _
    rw [h1, h2, hcomm]
  obtain ⟨t, _, huniq⟩ := hSh _ hcomp
  exact (huniq x (fun _ => rfl)).trans (huniq y (fun i => (h i).symm)).symm

/-- Separation on `T.left.affineCover`. -/
lemma eq_of_affineCover_eq (B : AbSheaf S0) (T : Over S0) {x y : B.obj.obj (op T)}
    (h : ∀ i : T.left.affineCover.I₀,
      (B.obj.map (affHom T i).op).hom x = (B.obj.map (affHom T i).op).hom y) :
    x = y :=
  eq_of_openCover_eq B T T.left.affineCover h

/-- Explicit descent of `g : Ga ⟶ B` with `tMul ≫ g = 0` to `descQ0 B g hg : Q0 ⟶ B`. -/
lemma exists_desc_Q0 (B : AbSheaf S0) (g : Ga ⟶ B) (hg : tMul ≫ g = 0) :
    ∃! d : Q0 ⟶ B, p0 ≫ d = g := by
  have hAffEx : ∀ (U : Over S0) [IsAffine U.left] (q : Q0.obj.obj (op U)),
      ∃ a : Ga.obj.obj (op U), (p0.hom.app (op U)).hom a = q :=
    fun U _ q => (p0_surj_and_ker_of_isAffine U).1 q
  let descAff : ∀ (U : Over S0) [IsAffine U.left], Q0.obj.obj (op U) → B.obj.obj (op U) :=
    fun U _ q => (g.hom.app (op U)).hom (hAffEx U q).choose
  have hDescAff_spec : ∀ (U : Over S0) [IsAffine U.left] (a : Ga.obj.obj (op U)),
      descAff U ((p0.hom.app (op U)).hom a) = (g.hom.app (op U)).hom a := by
    intro U _ a
    let a' := (hAffEx U ((p0.hom.app (op U)).hom a)).choose
    have ha' : (p0.hom.app (op U)).hom a' = (p0.hom.app (op U)).hom a :=
      (hAffEx U ((p0.hom.app (op U)).hom a)).choose_spec
    have hdiff : (p0.hom.app (op U)).hom (a' - a) = 0 := by
      rw [map_sub, ha', sub_self]
    obtain ⟨z, hz⟩ := ((p0_surj_and_ker_of_isAffine U).2 (a' - a)).mp hdiff
    have hgz : (g.hom.app (op U)).hom (tElem U * z) = 0 :=
      congrArg (fun α : Ga ⟶ B => (α.hom.app (op U)).hom z) hg
    have hsub : (g.hom.app (op U)).hom a' - (g.hom.app (op U)).hom a = 0 := by
      rw [← map_sub, hz, hgz]
    exact sub_eq_zero.mp hsub
  have hDescAff_nat : ∀ (U V : Over S0) [IsAffine U.left] [IsAffine V.left]
      (f : V ⟶ U) (q : Q0.obj.obj (op U)),
      (B.obj.map f.op).hom (descAff U q) = descAff V ((Q0.obj.map f.op).hom q) := by
    intro U V _ _ f q
    obtain ⟨a, rfl⟩ := (p0_surj_and_ker_of_isAffine U).1 q
    rw [hDescAff_spec]
    have hpnat := congrArg (fun α => α.hom a) (p0.hom.naturality f.op)
    change (p0.hom.app (op V)).hom ((Ga.obj.map f.op).hom a) =
      (Q0.obj.map f.op).hom ((p0.hom.app (op U)).hom a) at hpnat
    rw [← hpnat, hDescAff_spec]
    exact (congrArg (fun α => α.hom a) (g.hom.naturality f.op)).symm
  have hGlue : ∀ (T : Over S0) (q : Q0.obj.obj (op T)),
      ∃! b : B.obj.obj (op T), ∀ i : T.left.affineCover.I₀,
        (B.obj.map (affHom T i).op).hom b =
          descAff (affObj T i) ((Q0.obj.map (affHom T i).op).hom q) := by
    intro T q
    have hSh := (Presieve.isSheafFor_arrows_iff (underlying B) (affHom T)).mp
      (isSheafFor_openCover B T T.left.affineCover)
    apply hSh
    intro i j W h₁ h₂ hcomm
    apply eq_of_affineCover_eq B W
    intro k
    have h1 : (B.obj.map (affHom W k).op).hom ((B.obj.map h₁.op).hom
        (descAff (affObj T i) ((Q0.obj.map (affHom T i).op).hom q))) =
        descAff (affObj W k) ((Q0.obj.map (affHom W k ≫ h₁ ≫ affHom T i).op).hom q) := by
      have hcompB : (B.obj.map (affHom W k).op).hom ((B.obj.map h₁.op).hom
          (descAff (affObj T i) ((Q0.obj.map (affHom T i).op).hom q))) =
          (B.obj.map (affHom W k ≫ h₁).op).hom
            (descAff (affObj T i) ((Q0.obj.map (affHom T i).op).hom q)) := by
        rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
      rw [hcompB, hDescAff_nat]
      congr 1
      simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have h2 : (B.obj.map (affHom W k).op).hom ((B.obj.map h₂.op).hom
        (descAff (affObj T j) ((Q0.obj.map (affHom T j).op).hom q))) =
        descAff (affObj W k) ((Q0.obj.map (affHom W k ≫ h₂ ≫ affHom T j).op).hom q) := by
      have hcompB : (B.obj.map (affHom W k).op).hom ((B.obj.map h₂.op).hom
          (descAff (affObj T j) ((Q0.obj.map (affHom T j).op).hom q))) =
          (B.obj.map (affHom W k ≫ h₂).op).hom
            (descAff (affObj T j) ((Q0.obj.map (affHom T j).op).hom q)) := by
        rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
      rw [hcompB, hDescAff_nat]
      congr 1
      simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl
    change (B.obj.map (affHom W k).op).hom ((B.obj.map h₁.op).hom _) =
      (B.obj.map (affHom W k).op).hom ((B.obj.map h₂.op).hom _)
    rw [h1, h2, hcomm]
  let descFun : ∀ (T : Over S0), Q0.obj.obj (op T) → B.obj.obj (op T) :=
    fun T q => (hGlue T q).choose
  have hDesc_restrict_aff : ∀ (T U : Over S0) [IsAffine U.left] (h : U ⟶ T)
      (q : Q0.obj.obj (op T)),
      (B.obj.map h.op).hom (descFun T q) = descAff U ((Q0.obj.map h.op).hom q) := by
    intro T U _ h q
    let covU : U.left.OpenCover := T.left.affineCover.pullback₁ h.left
    apply eq_of_openCover_eq B U covU
    intro (i : T.left.affineCover.I₀)
    let Vi : Over S0 := Over.mk (covU.f i ≫ U.hom)
    let gi : Vi ⟶ U := Over.homMk (covU.f i) rfl
    let pi : Vi ⟶ affObj T i := Over.homMk (pullback.snd h.left (T.left.affineCover.f i)) (by
      change pullback.snd h.left (T.left.affineCover.f i) ≫
          T.left.affineCover.f i ≫ T.hom = covU.f i ≫ U.hom
      rw [← Category.assoc, ← pullback.condition, Category.assoc, h.w]
      rfl)
    have hsq : gi ≫ h = pi ≫ affHom T i := Over.OverMorphism.ext pullback.condition
    apply eq_of_affineCover_eq B Vi
    intro k
    have hL : (B.obj.map (affHom Vi k).op).hom ((B.obj.map gi.op).hom
        ((B.obj.map h.op).hom (descFun T q))) =
        descAff (affObj Vi k) ((Q0.obj.map ((affHom Vi k ≫ gi) ≫ h).op).hom q) := by
      have heq : (affHom Vi k ≫ gi) ≫ h = (affHom Vi k ≫ pi) ≫ affHom T i := by
        rw [Category.assoc, hsq, ← Category.assoc]
      have hcompB : (B.obj.map (affHom Vi k).op).hom ((B.obj.map gi.op).hom
          ((B.obj.map h.op).hom (descFun T q))) =
          (B.obj.map (affHom Vi k ≫ pi).op).hom
            ((B.obj.map (affHom T i).op).hom (descFun T q)) := by
        have h1 : (B.obj.map ((affHom Vi k ≫ gi) ≫ h).op).hom (descFun T q) =
            (B.obj.map ((affHom Vi k ≫ pi) ≫ affHom T i).op).hom (descFun T q) := by rw [heq]
        have hL1 : (B.obj.map ((affHom Vi k ≫ gi) ≫ h).op).hom (descFun T q) =
            (B.obj.map (affHom Vi k).op).hom ((B.obj.map gi.op).hom
              ((B.obj.map h.op).hom (descFun T q))) := by
          simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl
        have hR1 : (B.obj.map ((affHom Vi k ≫ pi) ≫ affHom T i).op).hom (descFun T q) =
            (B.obj.map (affHom Vi k ≫ pi).op).hom
              ((B.obj.map (affHom T i).op).hom (descFun T q)) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        exact hL1.symm.trans (h1.trans hR1)
      rw [hcompB, (hGlue T q).choose_spec.1 i, hDescAff_nat]
      congr 1
      rw [heq]
      simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl
    have hR : (B.obj.map (affHom Vi k).op).hom ((B.obj.map gi.op).hom
        (descAff U ((Q0.obj.map h.op).hom q))) =
        descAff (affObj Vi k) ((Q0.obj.map ((affHom Vi k ≫ gi) ≫ h).op).hom q) := by
      have hcompB : (B.obj.map (affHom Vi k).op).hom ((B.obj.map gi.op).hom
          (descAff U ((Q0.obj.map h.op).hom q))) =
          (B.obj.map (affHom Vi k ≫ gi).op).hom (descAff U ((Q0.obj.map h.op).hom q)) := by
        rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
      rw [hcompB, hDescAff_nat]
      congr 1
      simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl
    exact hL.trans hR.symm
  let d : Q0 ⟶ B := ObjectProperty.homMk
    { app := fun T => AddCommGrpCat.ofHom
        { toFun := fun (q : Q0.obj.obj (op T.unop)) => descFun T.unop q
          map_zero' := by
            apply eq_of_affineCover_eq B T.unop
            intro i
            change (B.obj.map (affHom T.unop i).op).hom
                (descFun T.unop (0 : Q0.obj.obj (op T.unop))) =
              (B.obj.map (affHom T.unop i).op).hom 0
            rw [hDesc_restrict_aff T.unop (affObj T.unop i) (affHom T.unop i) 0, map_zero, map_zero]
            have h0 := hDescAff_spec (affObj T.unop i) 0
            rw [map_zero, map_zero] at h0
            exact h0
          map_add' := fun (q₁ q₂ : Q0.obj.obj (op T.unop)) => by
            apply eq_of_affineCover_eq B T.unop
            intro i
            change (B.obj.map (affHom T.unop i).op).hom (descFun T.unop (q₁ + q₂)) =
              (B.obj.map (affHom T.unop i).op).hom (descFun T.unop q₁ + descFun T.unop q₂)
            rw [hDesc_restrict_aff T.unop (affObj T.unop i) (affHom T.unop i) (q₁ + q₂),
                map_add, map_add,
                hDesc_restrict_aff T.unop (affObj T.unop i) (affHom T.unop i) q₁,
                hDesc_restrict_aff T.unop (affObj T.unop i) (affHom T.unop i) q₂]
            obtain ⟨a₁, ha₁⟩ := (p0_surj_and_ker_of_isAffine (affObj T.unop i)).1
              ((Q0.obj.map (affHom T.unop i).op).hom q₁)
            obtain ⟨a₂, ha₂⟩ := (p0_surj_and_ker_of_isAffine (affObj T.unop i)).1
              ((Q0.obj.map (affHom T.unop i).op).hom q₂)
            rw [← ha₁, ← ha₂, ← map_add, hDescAff_spec, hDescAff_spec, hDescAff_spec, map_add] }
      naturality := fun {T U} f => by
        ext (q : Q0.obj.obj (op T.unop))
        change descFun U.unop ((Q0.obj.map f).hom q) = (B.obj.map f).hom (descFun T.unop q)
        apply eq_of_affineCover_eq B U.unop
        intro i
        have hR : (B.obj.map (affHom U.unop i).op).hom ((B.obj.map f).hom (descFun T.unop q)) =
            (B.obj.map (affHom U.unop i ≫ f.unop).op).hom (descFun T.unop q) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        rw [hR, hDesc_restrict_aff T.unop (affObj U.unop i) (affHom U.unop i ≫ f.unop) q,
            hDesc_restrict_aff U.unop (affObj U.unop i) (affHom U.unop i) ((Q0.obj.map f).hom q)]
        congr 1
        simp only [op_comp, CategoryTheory.Functor.map_comp]; rfl }
  have hd_spec : p0 ≫ d = g := by
    ext T a
    apply eq_of_affineCover_eq B T.unop
    intro i
    change (B.obj.map (affHom T.unop i).op).hom (descFun T.unop ((p0.hom.app T).hom a)) =
      (B.obj.map (affHom T.unop i).op).hom ((g.hom.app T).hom a)
    rw [hDesc_restrict_aff T.unop (affObj T.unop i) (affHom T.unop i) ((p0.hom.app T).hom a)]
    have hpnat := congrArg (fun α => α.hom a) (p0.hom.naturality (affHom T.unop i).op)
    change (p0.hom.app (op (affObj T.unop i))).hom ((Ga.obj.map (affHom T.unop i).op).hom a) =
      (Q0.obj.map (affHom T.unop i).op).hom ((p0.hom.app T).hom a) at hpnat
    rw [← hpnat, hDescAff_spec]
    exact congrArg (fun α => α.hom a) (g.hom.naturality (affHom T.unop i).op)
  refine ⟨d, hd_spec, ?_⟩
  intro m hm
  ext T q
  apply eq_of_affineCover_eq B T.unop
  intro i
  obtain ⟨a, ha⟩ := (p0_surj_and_ker_of_isAffine (affObj T.unop i)).1
    ((Q0.obj.map (affHom T.unop i).op).hom q)
  have hmnat := congrArg (fun α => α.hom q) (m.hom.naturality (affHom T.unop i).op)
  change (m.hom.app (op (affObj T.unop i))).hom ((Q0.obj.map (affHom T.unop i).op).hom q) =
    (B.obj.map (affHom T.unop i).op).hom ((m.hom.app T).hom q) at hmnat
  have hdnat := congrArg (fun α => α.hom q) (d.hom.naturality (affHom T.unop i).op)
  change (d.hom.app (op (affObj T.unop i))).hom ((Q0.obj.map (affHom T.unop i).op).hom q) =
    (B.obj.map (affHom T.unop i).op).hom ((d.hom.app T).hom q) at hdnat
  rw [← hmnat, ← hdnat, ← ha]
  have hm1 := congrArg (fun α : Ga ⟶ B => (α.hom.app (op (affObj T.unop i))).hom a) hm
  have hd1 := congrArg (fun α : Ga ⟶ B => (α.hom.app (op (affObj T.unop i))).hom a) hd_spec
  exact hm1.trans hd1.symm

/-- `Q0` is the cokernel of `tMul : Ga ⟶ Ga` in `AbSheaf S0`. -/
noncomputable def isColimit_Q0_tMul : IsColimit (CokernelCofork.ofπ p0 tMul_comp_p0) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {B} g hg => (exists_desc_Q0 B g hg).choose)
    (fun {B} g hg => (exists_desc_Q0 B g hg).choose_spec.1)
    (fun {B} g hg m hm => (exists_desc_Q0 B g hg).choose_spec.2 m hm)

/-- `tMul : Ga ⟶ Ga` factors through `ι0 : K0 ⟶ Ga`. -/
noncomputable def tMulToK0 : Ga ⟶ K0 :=
  KernelFork.IsLimit.lift' isLimit_K0 tMul tMul_comp_p0 |>.1

lemma tMulToK0_comp_ι0 : tMulToK0 ≫ ι0 = tMul :=
  (KernelFork.IsLimit.lift' isLimit_K0 tMul tMul_comp_p0).2

/-- `Q0` is also the cokernel of `ι0 : K0 ⟶ Ga` in `AbSheaf S0`. -/
noncomputable def isColimit_Q0_ι0 : IsColimit (CokernelCofork.ofπ p0 ι0_comp_p0) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {B} g hg =>
      (exists_desc_Q0 B g (by rw [← tMulToK0_comp_ι0, Category.assoc, hg, comp_zero])).choose)
    (fun {B} g hg =>
      (exists_desc_Q0 B g
        (by rw [← tMulToK0_comp_ι0, Category.assoc, hg, comp_zero])).choose_spec.1)
    (fun {B} g hg m hm =>
      (exists_desc_Q0 B g (by rw [← tMulToK0_comp_ι0, Category.assoc, hg, comp_zero])).choose_spec.2
        m hm)

lemma isShortExact_K0_Ga_Q0 : IsShortExact ι0 p0 :=
  ⟨ι0_comp_p0, ⟨isLimit_K0⟩, ⟨isColimit_Q0_ι0⟩⟩

/-! ### Part D: `K0` is NOT representable by any algebraic space (nor scheme) -/

lemma primeSpectrum_field_subsingleton (L : Type 0) [Field L] :
    Subsingleton (PrimeSpectrum L) := by
  refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
  have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top
  have hq : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
  exact hp.trans hq.symm

lemma primeSpectrum_dualNumber_subsingleton (L : Type 0) [Field L] :
    Subsingleton (PrimeSpectrum (DualNumber L)) := by
  have hmem : ∀ (p : PrimeSpectrum (DualNumber L)) (x : DualNumber L),
      x ∈ p.asIdeal ↔ x.fst = 0 := by
    intro p x
    have hinr : ∀ c : L, (TrivSqZeroExt.inr c : DualNumber L) ∈ p.asIdeal := by
      intro c
      have hsq : (TrivSqZeroExt.inr c : DualNumber L) * TrivSqZeroExt.inr c = 0 :=
        TrivSqZeroExt.inr_mul_inr L c c
      have h0 : (TrivSqZeroExt.inr c : DualNumber L) * TrivSqZeroExt.inr c ∈ p.asIdeal := by
        rw [hsq]; exact p.asIdeal.zero_mem
      exact (p.isPrime.mem_or_mem h0).elim id id
    have hdecomp : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
      ext <;> simp
    constructor
    · intro hx
      by_contra hne
      have hinl : (TrivSqZeroExt.inl x.fst : DualNumber L) ∈ p.asIdeal := by
        have hsub : x - TrivSqZeroExt.inr x.snd = TrivSqZeroExt.inl x.fst := by
          ext <;> simp
        rw [← hsub]
        exact p.asIdeal.sub_mem hx (hinr x.snd)
      have h1 : (1 : DualNumber L) ∈ p.asIdeal := by
        have hmul : (TrivSqZeroExt.inl x.fst⁻¹ : DualNumber L) * TrivSqZeroExt.inl x.fst = 1 := by
          ext <;> simp [hne]
        rw [← hmul]
        exact p.asIdeal.mul_mem_left _ hinl
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 isUnit_one)
    · intro hfst
      have hx_eq : x = TrivSqZeroExt.inr x.snd := by
        ext <;> simp [hfst]
      rw [hx_eq]
      exact hinr x.snd
  refine ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x => (hmem p x).trans (hmem q x).symm)⟩

lemma dualNumber_ker_fst_sq_eq_bot (L : Type 0) [CommRing L] :
    (RingHom.ker (TrivSqZeroExt.fstHom ℕ L L).toRingHom) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hxf : x.fst = 0 := hx
  have hyf : y.fst = 0 := hy
  have hx_eq : x = TrivSqZeroExt.inr x.snd := by ext <;> simp [hxf]
  have hy_eq : y = TrivSqZeroExt.inr y.snd := by ext <;> simp [hyf]
  rw [hx_eq, hy_eq, TrivSqZeroExt.inr_mul_inr]
  exact Submodule.zero_mem ⊥

/-- Purely algebraic formal étaleness lift for an étale algebra `DualNumber L → B`. -/
lemma lift_alg_etale_dualNumber (L : Type 0) [Field L] (B : Type 0) [CommRing B]
    [Algebra (DualNumber L) B] [Algebra.Etale (DualNumber L) B]
    (w : B →+* L)
    (hw : w.comp (algebraMap (DualNumber L) B) = (TrivSqZeroExt.fstHom ℕ L L).toRingHom) :
    ∃ σ : B →+* DualNumber L,
      σ.comp (algebraMap (DualNumber L) B) = RingHom.id (DualNumber L) ∧
        (TrivSqZeroExt.fstHom ℕ L L).toRingHom.comp σ = w := by
  have hFormEt : Algebra.FormallyEtale (DualNumber L) B := Algebra.Etale.formallyEtale
  let fstRing : DualNumber L →+* L := (TrivSqZeroExt.fstHom ℕ L L).toRingHom
  let _ : Algebra (DualNumber L) L := fstRing.toAlgebra
  let fstAlg : DualNumber L →ₐ[DualNumber L] L := Algebra.ofId (DualNumber L) L
  have hfst_surj : Function.Surjective fstAlg := fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  let I : Ideal (DualNumber L) := RingHom.ker fstAlg
  have hI_eq : I = RingHom.ker fstRing := Ideal.ext fun _ => Iff.rfl
  have hI2 : I ^ 2 = ⊥ := by rw [hI_eq]; exact dualNumber_ker_fst_sq_eq_bot L
  let eQ : (DualNumber L ⧸ I) ≃ₐ[DualNumber L] L :=
    Ideal.quotientKerAlgEquivOfSurjective hfst_surj
  let wAlg : B →ₐ[DualNumber L] L :=
    { w with commutes' := fun d => congrArg (fun f : DualNumber L →+* L => f d) hw }
  have hbij := (Algebra.FormallyEtale.iff_comp_bijective.mp hFormEt I hI2).2
  obtain ⟨σ, hσ⟩ := hbij (eQ.symm.toAlgHom.comp wAlg)
  refine ⟨σ.toRingHom, RingHom.ext σ.commutes, RingHom.ext fun b => ?_⟩
  have h1 := congrArg (fun (f : B →ₐ[DualNumber L] DualNumber L ⧸ I) => eQ (f b)) hσ
  have hL : eQ (Ideal.Quotient.mkₐ (DualNumber L) I (σ b)) = fstRing (σ b) :=
    rfl
  have hR : eQ (eQ.symm (wAlg b)) = w b := eQ.apply_symm_apply (wAlg b)
  exact hL.symm.trans (h1.trans hR)

/-- Purely algebraic formal étaleness lift for an étale ring hom `DualNumber L →+* B`. -/
lemma lift_ringHom_etale_dualNumber (L : Type 0) [Field L] (B : Type 0) [CommRing B]
    (φ : DualNumber L →+* B) (hφ : φ.Etale)
    (w : B →+* L) (hw : w.comp φ = (TrivSqZeroExt.fstHom ℕ L L).toRingHom) :
    ∃ σ : B →+* DualNumber L,
      σ.comp φ = RingHom.id (DualNumber L) ∧
        (TrivSqZeroExt.fstHom ℕ L L).toRingHom.comp σ = w := by
  let _ : Algebra (DualNumber L) B := φ.toAlgebra
  have _ : Algebra.Etale (DualNumber L) B :=
    (RingHom.etale_algebraMap (R := DualNumber L) (S := B)).mp hφ
  exact lift_alg_etale_dualNumber L B w hw

/-- Formal étaleness lifting across `Spec L ↪ Spec (DualNumber L)` for an étale morphism from
an affine scheme `W`. -/
lemma lift_etale_dualNumber (L : Type 0) [Field L] (W : Scheme.{0}) [IsAffine W]
    (fW : W ⟶ Scheme.Spec.obj (op (CommRingCat.of (DualNumber L)))) [Etale fW]
    (w' : Scheme.Spec.obj (op (CommRingCat.of L)) ⟶ W)
    (hw' : w' ≫ fW =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℕ L L).toRingHom)) :
    ∃ sec : Scheme.Spec.obj (op (CommRingCat.of (DualNumber L))) ⟶ W,
      sec ≫ fW = 𝟙 _ ∧
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℕ L L).toRingHom) ≫ sec = w' := by
  let φW : DualNumber L →+* Γ(W, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).inv ≫ fW.appTop).hom
  have hisoInv_appTop : W.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(W, ⊤)).inv := by
    have happ := congrArg Scheme.Hom.appTop W.isoSpec.inv_hom_id
    rw [Scheme.Hom.comp_appTop] at happ
    have hto : W.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(W, ⊤)).hom :=
      Scheme.toSpecΓ_appTop W
    rw [hto] at happ
    have h4 : (Scheme.ΓSpecIso Γ(W, ⊤)).hom ≫ W.isoSpec.inv.appTop = 𝟙 _ := by
      simpa [Scheme.Hom.appTop] using happ
    calc W.isoSpec.inv.appTop
        = 𝟙 _ ≫ W.isoSpec.inv.appTop := (Category.id_comp _).symm
      _ = ((Scheme.ΓSpecIso Γ(W, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(W, ⊤)).hom) ≫
            W.isoSpec.inv.appTop := by rw [Iso.inv_hom_id]
      _ = (Scheme.ΓSpecIso Γ(W, ⊤)).inv ≫ ((Scheme.ΓSpecIso Γ(W, ⊤)).hom ≫
            W.isoSpec.inv.appTop) := Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso Γ(W, ⊤)).inv := by rw [h4, Category.comp_id]
  have hfW_eq : W.isoSpec.inv ≫ fW = Spec.map (CommRingCat.ofHom φW) := by
    apply hom_to_Spec_ext
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, hisoInv_appTop]
    rfl
  have hEtSpec : Etale (Spec.map (CommRingCat.ofHom φW)) := by
    rw [← hfW_eq]
    infer_instance
  have hφW_etale : φW.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtSpec
  let wRing : Γ(W, ⊤) →+* L :=
    (w'.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom
  have hwComm : wRing.comp φW = (TrivSqZeroExt.fstHom ℕ L L).toRingHom := by
    apply RingHom.ext
    intro d
    have happ := congrArg (fun m : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (DualNumber L)) =>
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).inv ≫ m.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom d) hw'
    rw [Scheme.Hom.comp_appTop, Category.assoc] at happ
    have hR : ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber L))).inv ≫
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℕ L L).toRingHom)).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom d =
        (TrivSqZeroExt.fstHom ℕ L L).toRingHom d := by
      rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rfl
    exact happ.trans hR
  obtain ⟨σ, hσ_comp, hσ_fst⟩ :=
    lift_ringHom_etale_dualNumber L Γ(W, ⊤) φW hφW_etale wRing hwComm
  refine ⟨Spec.map (CommRingCat.ofHom σ) ≫ W.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, hfW_eq, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom φW ≫ CommRingCat.ofHom σ = 𝟙 _ :=
      CommRingCat.hom_ext hσ_comp
    rw [hcomp, Spec.map_id]
    rfl
  · apply (cancel_mono W.isoSpec.hom).mp
    have hinv : (Spec.map (CommRingCat.ofHom σ) ≫ W.isoSpec.inv) ≫ W.isoSpec.hom =
        Spec.map (CommRingCat.ofHom σ) := by
      rw [Category.assoc, W.isoSpec.inv_hom_id]
      exact Category.comp_id _
    rw [Category.assoc, hinv, ← Spec.map_comp]
    apply hom_to_Spec_ext
    rw [← Scheme.ΓSpecIso_inv_naturality]
    have hR : (Scheme.ΓSpecIso Γ(W, ⊤)).inv ≫ (w' ≫ W.isoSpec.hom).appTop = w'.appTop := by
      rw [Scheme.Hom.comp_appTop, show W.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(W, ⊤)).hom from
        Scheme.toSpecΓ_appTop W, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    refine (?_ : (CommRingCat.ofHom σ ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom ℕ L L).toRingHom) ≫
        (Scheme.ΓSpecIso (CommRingCat.of L)).inv = w'.appTop).trans hR.symm
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of L)).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact CommRingCat.hom_ext hσ_fst

/-- Main geometric obstruction: `K0` is NOT representable by any algebraic space over `S0`. -/
theorem not_isAlgSpaceRep_K0 : ¬ IsAlgSpaceRepresentable (underlying K0) := by
  rintro ⟨_, U, π, hπ⟩
  -- Step 1: Pull back `π : U ⟶ K0` along `0 : Spec ℚ ⟶ K0` to find a nonempty fiber `P0`.
  let TQ : Over S0 := Over.mk i0
  let g0Q : yoneda.obj TQ ⟶ underlying K0 := yonedaEquiv.symm (0 : K0.obj.obj (op TQ))
  obtain ⟨P0, π₁0, π₂0, hpb0, _, hSurj0⟩ := hπ TQ g0Q
  have hQ_ne : Nonempty QPt := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  obtain ⟨xQ⟩ := hQ_ne
  obtain ⟨xP0, _⟩ := hSurj0.surj xQ
  -- Step 2: Pick an affine open `V0` of `P0` around `xP0` and a field point `L = R0 / m0`.
  let iV0 : P0.left.affineCover.I₀ := P0.left.affineCover.idx xP0
  let V0 : Scheme.{0} := P0.left.affineCover.X iV0
  let jV0 : V0 ⟶ P0.left := P0.left.affineCover.f iV0
  obtain ⟨yV0, _⟩ := P0.left.affineCover.covers xP0
  let R0 : Type 0 := Γ(V0, ⊤)
  have hV0_ne : Nonempty (PrimeSpectrum R0) := ⟨V0.isoSpec.hom.base yV0⟩
  have hR0_nt : Nontrivial R0 := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨p⟩ := hV0_ne
    exact p.isPrime.ne_top (Subsingleton.elim p.asIdeal ⊤)
  obtain ⟨m0, hm0⟩ := Ideal.exists_maximal R0
  let L : Type 0 := R0 ⧸ m0
  let _ : Field L := Ideal.Quotient.field m0
  let Lcat : CommRingCat.{0} := CommRingCat.of L
  let qL : Scheme.Spec.obj (op Lcat) ⟶ P0.left :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m0)) ≫ V0.isoSpec.inv ≫ jV0
  let T0 : Over S0 := Over.mk (qL ≫ P0.hom)
  let qLOver : T0 ⟶ P0 := Over.homMk qL rfl
  -- Step 3: `tElem T0 = 0` and `u0 : T0 ⟶ U` satisfies `π(u0) = 0`.
  have hT0_hom : T0.hom = (qL ≫ π₁0.left) ≫ i0 := by
    have hw : π₁0.left ≫ i0 = P0.hom := π₁0.w
    change qL ≫ P0.hom = (qL ≫ π₁0.left) ≫ i0
    rw [← hw]
    simp only [qL, Category.assoc]
  have htT0 : tElem T0 = 0 := by
    have h1 : tElem T0 =
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫
          ((qL ≫ π₁0.left) ≫ i0).appTop).hom Polynomial.X := by
      unfold tElem
      rw [hT0_hom]
    rw [h1, Scheme.Hom.comp_appTop, ← Category.assoc]
    change (qL ≫ π₁0.left).appTop.hom
      (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ i0.appTop).hom Polynomial.X) = 0
    rw [i0, ← Scheme.ΓSpecIso_inv_naturality]
    change (qL ≫ π₁0.left).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom
        (Polynomial.evalRingHom (0 : ℚ) Polynomial.X)) = 0
    simp
  let u0 : T0 ⟶ U := π₂0.app (op T0) qLOver
  have hπ_u0 : π.app (op T0) u0 = 0 := by
    have hw := congrArg (fun α : yoneda.obj P0 ⟶ underlying K0 => α.app (op T0) qLOver) hpb0.w
    change (yoneda.map π₁0 ≫ g0Q).app (op T0) qLOver = π.app (op T0) u0 at hw
    rw [← hw]
    change (K0.obj.map (qLOver ≫ π₁0).op).hom (0 : K0.obj.obj (op TQ)) = 0
    exact map_zero _
  -- Step 4: Pick an affine open `U0 ↪ U` containing `u0(Spec L)` and factor `u0` through `U0`.
  let ptL : Scheme.Spec.obj (op Lcat) := ⟨⊥, Ideal.isPrime_bot⟩
  let u0Pt : U.left := u0.left.base ptL
  let iU0 : U.left.affineCover.I₀ := U.left.affineCover.idx u0Pt
  let jU0 : U.left.affineCover.X iU0 ⟶ U.left := U.left.affineCover.f iU0
  have _ : IsOpenImmersion jU0 := show IsOpenImmersion (U.left.affineCover.f iU0) from inferInstance
  have hu0_range : Set.range u0.left.base ⊆ Set.range jU0.base := by
    rintro _ ⟨p, rfl⟩
    have hp : p = ptL := (primeSpectrum_field_subsingleton L).elim p ptL
    rw [hp]
    exact U.left.affineCover.covers u0Pt
  let U0 : Over S0 := Over.mk (jU0 ≫ U.hom)
  let ιU0 : U0 ⟶ U := Over.homMk jU0 rfl
  have _ : IsAffine U0.left := show IsAffine (U.left.affineCover.X iU0) from inferInstance
  let u0'_sch : T0.left ⟶ U0.left := IsOpenImmersion.lift jU0 u0.left hu0_range
  have hu0'_fac : u0'_sch ≫ jU0 = u0.left := IsOpenImmersion.lift_fac jU0 u0.left hu0_range
  let u0' : T0 ⟶ U0 := Over.homMk u0'_sch (by
    change u0'_sch ≫ jU0 ≫ U.hom = T0.hom
    rw [← Category.assoc, hu0'_fac, u0.w])
  have hu0'_comp : u0' ≫ ιU0 = u0 := Over.OverMorphism.ext hu0'_fac
  -- Step 5: Since `U0` is affine and `π(ιU0) ∈ K0(U0)`, `(π(ιU0)).1 = tElem U0 * z` for some `z`.
  obtain ⟨z, hz⟩ := ((p0_surj_and_ker_of_isAffine U0).2 (π.app (op U0) ιU0).1).mp
    (π.app (op U0) ιU0).2
  -- Step 6: Build `T1 = Spec (DualNumber L)` with `X ↦ eps`, and `j01 : T0 ⟶ T1`.
  let D : CommRingCat.{0} := CommRingCat.of (DualNumber L)
  let ψ0 : Polynomial ℚ →+* L :=
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫ T0.hom.appTop ≫
      (Scheme.ΓSpecIso Lcat).hom).hom
  have hψ0X : ψ0 Polynomial.X = 0 := by
    change (Scheme.ΓSpecIso Lcat).hom.hom (tElem T0) = 0
    rw [htT0, map_zero]
  let inlL : L →+* DualNumber L := TrivSqZeroExt.inlHom L L
  let fstRing : DualNumber L →+* L := (TrivSqZeroExt.fstHom ℕ L L).toRingHom
  let ψ1 : Polynomial ℚ →+* DualNumber L :=
    Polynomial.eval₂RingHom (inlL.comp (ψ0.comp Polynomial.C)) DualNumber.eps
  let T1 : Over S0 := Over.mk (Spec.map (CommRingCat.ofHom ψ1))
  have _ : IsAffine T1.left := show IsAffine (Spec D) from inferInstance
  have hψ1_fst : fstRing.comp ψ1 = ψ0 := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ψ1, inlL, fstRing]
    · simp [ψ1, fstRing, hψ0X]
  let j01_sch : T0.left ⟶ T1.left := Spec.map (CommRingCat.ofHom fstRing)
  have hj01_w : j01_sch ≫ T1.hom = T0.hom := by
    apply hom_to_Spec_ext
    change (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫
      (Spec.map (CommRingCat.ofHom fstRing) ≫ Spec.map (CommRingCat.ofHom ψ1)).appTop = _
    rw [← Spec.map_comp, ← Scheme.ΓSpecIso_inv_naturality]
    apply (cancel_mono (Scheme.ΓSpecIso Lcat).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply CommRingCat.hom_ext
    exact hψ1_fst
  let j01 : T0 ⟶ T1 := Over.homMk j01_sch hj01_w
  have htT1 : (Scheme.ΓSpecIso D).hom.hom (tElem T1) = DualNumber.eps := by
    dsimp [tElem, T1]
    change (((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv ≫
      (Spec.map (CommRingCat.ofHom ψ1)).appTop) ≫ (Scheme.ΓSpecIso D).hom).hom Polynomial.X = _
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id,
        Category.id_comp]
    exact Polynomial.eval₂_X _ _
  -- Step 7: Lifting helper for any `x ∈ K0(T1)` restricting to `0 ∈ K0(T0)`.
  have hLift : ∀ x : K0.obj.obj (op T1), (K0.obj.map j01.op).hom x = 0 →
      ∃ s' : T1 ⟶ U0, j01 ≫ s' = u0' ∧ x.1 = tElem T1 * s'.left.appTop.hom z := by
    intro x hx0
    obtain ⟨P, π₁, π₂, hpb, hEt, _⟩ := hπ T1 (yonedaEquiv.symm x)
    -- Construct `w : T0 ⟶ P` from `(j01, u0)`.
    have hcompat : yoneda.map j01 ≫ yonedaEquiv.symm x = yoneda.map u0 ≫ π := by
      apply yonedaEquiv.injective
      change (K0.obj.map j01.op).hom x = π.app (op T0) u0
      exact hx0.trans hπ_u0.symm
    let wNat : yoneda.obj T0 ⟶ yoneda.obj P := hpb.lift (yoneda.map j01) (yoneda.map u0) hcompat
    let w : T0 ⟶ P := yoneda.preimage wNat
    have hw_fst : w ≫ π₁ = j01 := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage]
      exact hpb.lift_fst _ _ _
    have hw_snd : π₂.app (op T0) w = u0 := by
      have h1 : yoneda.map w ≫ π₂ = yoneda.map u0 := by
        rw [yoneda.map_preimage]
        exact hpb.lift_snd _ _ _
      have h2 := congrArg (fun α : yoneda.obj T0 ⟶ yoneda.obj U => α.app (op T0) (𝟙 T0)) h1
      simpa using h2
    -- Shrink to an affine open `W` of `P.left` containing `w(Spec L)`.
    let wPt : P.left := w.left.base ptL
    let iW : P.left.affineCover.I₀ := P.left.affineCover.idx wPt
    let W : Scheme.{0} := P.left.affineCover.X iW
    let jW : W ⟶ P.left := P.left.affineCover.f iW
    have _ : IsOpenImmersion jW := show IsOpenImmersion (P.left.affineCover.f iW) from inferInstance
    have hw_range : Set.range w.left.base ⊆ Set.range jW.base := by
      rintro _ ⟨p, rfl⟩
      have hp : p = ptL := (primeSpectrum_field_subsingleton L).elim p ptL
      rw [hp]
      exact P.left.affineCover.covers wPt
    let w'_sch : T0.left ⟶ W := IsOpenImmersion.lift jW w.left hw_range
    have hw'_fac : w'_sch ≫ jW = w.left := IsOpenImmersion.lift_fac jW w.left hw_range
    have _ : Etale (jW ≫ π₁.left) := by
      have _ : Etale π₁.left := hEt
      have _ : Etale jW := inferInstance
      infer_instance
    have hw'_comp : w'_sch ≫ (jW ≫ π₁.left) = j01_sch := by
      rw [← Category.assoc, hw'_fac]
      exact congrArg Over.Hom.left hw_fst
    -- Apply formal étaleness lifting across `Spec L ↪ Spec (DualNumber L)`.
    obtain ⟨secW, hsecW_fst, hsecW_pt⟩ :=
      lift_etale_dualNumber L W (jW ≫ π₁.left) w'_sch hw'_comp
    let sec : T1 ⟶ P := Over.homMk (secW ≫ jW) (by
      have h1 : (secW ≫ jW) ≫ π₁.left = 𝟙 T1.left := by
        rw [Category.assoc]; exact hsecW_fst
      have hπw : π₁.left ≫ T1.hom = P.hom := π₁.w
      calc (secW ≫ jW) ≫ P.hom
          = (secW ≫ jW) ≫ (π₁.left ≫ T1.hom) := by rw [← hπw]
        _ = ((secW ≫ jW) ≫ π₁.left) ≫ T1.hom := (Category.assoc _ _ _).symm
        _ = 𝟙 T1.left ≫ T1.hom := by rw [h1]
        _ = T1.hom := Category.id_comp _)
    have hsec_π₁ : sec ≫ π₁ = 𝟙 T1 := Over.OverMorphism.ext (by
      change (secW ≫ jW) ≫ π₁.left = 𝟙 T1.left
      rw [Category.assoc]; exact hsecW_fst)
    have hsec_j01 : j01 ≫ sec = w := Over.OverMorphism.ext (by
      change j01_sch ≫ secW ≫ jW = w.left
      rw [← Category.assoc]
      exact (congrArg (· ≫ jW) hsecW_pt).trans hw'_fac)
    let s : T1 ⟶ U := π₂.app (op T1) sec
    have hs_π : π.app (op T1) s = x := by
      have hw := congrArg (fun α : yoneda.obj P ⟶ underlying K0 => α.app (op T1) sec) hpb.w
      change (yoneda.map π₁ ≫ yonedaEquiv.symm x).app (op T1) sec = π.app (op T1) s at hw
      rw [← hw]
      change (K0.obj.map (sec ≫ π₁).op).hom x = x
      rw [hsec_π₁, op_id, CategoryTheory.Functor.map_id]; rfl
    have hs_j01 : j01 ≫ s = u0 := by
      have hnat := congrArg (fun φ : (yoneda.obj P).obj (op T1) ⟶ (yoneda.obj U).obj (op T0) =>
        φ sec) (π₂.naturality j01.op)
      change π₂.app (op T0) (j01 ≫ sec) = j01 ≫ s at hnat
      rw [← hnat, hsec_j01, hw_snd]
    -- Since `Spec (DualNumber L)` has only one point, `s` factors through `U0 ↪ U`!
    have hs_range : Set.range s.left.base ⊆ Set.range jU0.base := by
      rintro _ ⟨p, rfl⟩
      have hp : p = j01.left.base ptL :=
        (primeSpectrum_dualNumber_subsingleton L).elim p (j01.left.base ptL)
      rw [hp]
      have hpt : s.left.base (j01.left.base ptL) = u0Pt := by
        change (j01.left ≫ s.left).base ptL = u0.left.base ptL
        have hcomp : j01.left ≫ s.left = u0.left := congrArg Over.Hom.left hs_j01
        rw [hcomp]
      rw [hpt]
      exact U.left.affineCover.covers u0Pt
    let s'_sch : T1.left ⟶ U0.left := IsOpenImmersion.lift jU0 s.left hs_range
    have hs'_fac : s'_sch ≫ jU0 = s.left := IsOpenImmersion.lift_fac jU0 s.left hs_range
    let s' : T1 ⟶ U0 := Over.homMk s'_sch (by
      change s'_sch ≫ jU0 ≫ U.hom = T1.hom
      rw [← Category.assoc, hs'_fac, s.w])
    have hs'_comp : s' ≫ ιU0 = s := Over.OverMorphism.ext hs'_fac
    have hs'_j01 : j01 ≫ s' = u0' := by
      apply Over.OverMorphism.ext
      apply (cancel_mono jU0).mp
      change (j01.left ≫ s'_sch) ≫ jU0 = u0'_sch ≫ jU0
      rw [Category.assoc, hs'_fac, hu0'_fac]
      exact congrArg Over.Hom.left hs_j01
    refine ⟨s', hs'_j01, ?_⟩
    have hnatπ := congrArg (fun φ : (yoneda.obj U).obj (op U0) ⟶ (underlying K0).obj (op T1) =>
      φ ιU0) (π.naturality s'.op)
    change π.app (op T1) (s' ≫ ιU0) = (K0.obj.map s'.op).hom (π.app (op U0) ιU0) at hnatπ
    rw [hs'_comp, hs_π] at hnatπ
    have hval := congrArg Subtype.val hnatπ
    change x.1 = s'.left.appTop.hom (π.app (op U0) ιU0).1 at hval
    rw [hval, hz, map_mul, tElem_nat]
  -- Step 8: Apply `hLift` to `x0 = 0` and `x1 = tElem T1` in `K0(T1)` and derive `0 = eps`!
  let x0 : K0.obj.obj (op T1) := 0
  have hx0 : (K0.obj.map j01.op).hom x0 = 0 := map_zero _
  let x1 : K0.obj.obj (op T1) :=
    ⟨tElem T1, ((p0_surj_and_ker_of_isAffine T1).2 (tElem T1)).mpr ⟨1, (mul_one _).symm⟩⟩
  have hx1 : (K0.obj.map j01.op).hom x1 = 0 := by
    apply Subtype.ext
    change j01.left.appTop.hom (tElem T1) = 0
    rw [tElem_nat, htT0]
  obtain ⟨s0', hs0'_j01, hs0'_eq⟩ := hLift x0 hx0
  obtain ⟨s1', hs1'_j01, hs1'_eq⟩ := hLift x1 hx1
  let eD : Γ(T1.left, ⊤) →+* DualNumber L := (Scheme.ΓSpecIso D).hom.hom
  let d0 : DualNumber L := eD (s0'.left.appTop.hom z)
  let d1 : DualNumber L := eD (s1'.left.appTop.hom z)
  have hfst_eq : d0.fst = d1.fst := by
    have hEq : j01.left ≫ s0'.left = j01.left ≫ s1'.left :=
      congrArg Over.Hom.left (hs0'_j01.trans hs1'_j01.symm)
    have happ := congrArg (fun m : T0.left ⟶ U0.left =>
      (m.appTop ≫ (Scheme.ΓSpecIso Lcat).hom).hom z) hEq
    have hFst : ∀ s' : T1 ⟶ U0,
        ((j01.left ≫ s'.left).appTop ≫ (Scheme.ΓSpecIso Lcat).hom).hom z =
          (eD (s'.left.appTop.hom z)).fst := by
      intro s'
      rw [Scheme.Hom.comp_appTop, Category.assoc]
      change ((Spec.map (CommRingCat.ofHom fstRing)).appTop ≫ (Scheme.ΓSpecIso Lcat).hom).hom
        (s'.left.appTop.hom z) = fstRing (eD (s'.left.appTop.hom z))
      rw [Scheme.ΓSpecIso_naturality]
      rfl
    rw [hFst s0', hFst s1'] at happ
    exact happ
  have heps_eq : DualNumber.eps * d0 = DualNumber.eps * d1 := by
    have hdiff : d1 - d0 = TrivSqZeroExt.inr (d1.snd - d0.snd) := by
      ext
      · change d1.fst - d0.fst = 0; exact sub_eq_zero.mpr hfst_eq.symm
      · rfl
    have hmul : DualNumber.eps * (d1 - d0) = 0 := by
      rw [hdiff]
      exact TrivSqZeroExt.inr_mul_inr L (1 : L) (d1.snd - d0.snd)
    rw [mul_sub, sub_eq_zero] at hmul
    exact hmul.symm
  have h0 : DualNumber.eps * d0 = 0 := by
    have h := congrArg eD hs0'_eq
    change eD 0 = eD (tElem T1 * s0'.left.appTop.hom z) at h
    rw [map_zero, map_mul, htT1] at h
    exact h.symm
  have h1 : DualNumber.eps * d1 = DualNumber.eps := by
    have h := congrArg eD hs1'_eq
    change eD (tElem T1) = eD (tElem T1 * s1'.left.appTop.hom z) at h
    rw [map_mul, htT1] at h
    exact h.symm
  have hcontra : (0 : DualNumber L) = DualNumber.eps := h0.symm.trans (heps_eq.trans h1)
  have h01 : (0 : L) = 1 := congrArg TrivSqZeroExt.snd hcontra
  exact zero_ne_one h01

/-! ### Part E: Transfer to `Q0`, `ι0`, `p0`, and all 10 sub-questions in `main` -/

lemma isAlgSpaceRep_of_iso {S : Scheme.{0}} {F G : (Over S)ᵒᵖ ⥤ Type 0}
    (e : F ≅ G) (hF : IsAlgSpaceRepresentable F) : IsAlgSpaceRepresentable G := by
  rcases hF with ⟨hDiag, U, π, hπ⟩
  refine ⟨?_, U, π ≫ e.hom, ?_⟩
  · intro T g
    let e2 : F ⨯ F ≅ G ⨯ G := prod.mapIso e e
    obtain ⟨W, π₁, π₂, hpb, _⟩ := hDiag T (g ≫ e2.inv)
    refine ⟨W, π₁, π₂ ≫ e.hom, ?_, trivial⟩
    have hdiag : prod.lift (𝟙 F) (𝟙 F) ≫ e2.hom = e.hom ≫ prod.lift (𝟙 G) (𝟙 G) := by
      apply prod.hom_ext <;> simp [e2]
    have hdiag' : prod.lift (𝟙 G) (𝟙 G) ≫ e2.inv = e.inv ≫ prod.lift (𝟙 F) (𝟙 F) := by
      apply prod.hom_ext <;> simp [e2]
    have hcond : yoneda.map π₁ ≫ g = (π₂ ≫ e.hom) ≫ prod.lift (𝟙 G) (𝟙 G) := by
      rw [Category.assoc, ← hdiag, ← Category.assoc, ← hpb.w, Category.assoc, Category.assoc,
          e2.inv_hom_id, Category.comp_id]
    refine ⟨⟨hcond⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hpb.lift s.fst (s.snd ≫ e.inv) (by
        rw [← Category.assoc, s.condition, Category.assoc, Category.assoc, hdiag']))
      (fun s => hpb.lift_fst _ _ _)
      (fun s => by
        rw [← Category.assoc, hpb.lift_snd, Category.assoc, e.inv_hom_id, Category.comp_id])
      (fun s m hm1 hm2 => hpb.hom_ext (by rw [hpb.lift_fst]; exact hm1)
        (by
          rw [hpb.lift_snd, ← hm2, Category.assoc, Category.assoc, e.hom_inv_id,
              Category.comp_id]))⟩⟩
  · intro T g
    obtain ⟨W, π₁, π₂, hpb, hP⟩ := hπ T (g ≫ e.inv)
    refine ⟨W, π₁, π₂, ?_, hP⟩
    have hcond : yoneda.map π₁ ≫ g = π₂ ≫ (π ≫ e.hom) := by
      rw [← Category.assoc, ← hpb.w, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    refine ⟨⟨hcond⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hpb.lift s.fst s.snd (by
        rw [← Category.assoc, s.condition, Category.assoc, Category.assoc, e.hom_inv_id,
            Category.comp_id]))
      (fun s => hpb.lift_fst _ _ _)
      (fun s => hpb.lift_snd _ _ _)
      (fun s m hm1 hm2 => hpb.hom_ext (by rw [hpb.lift_fst]; exact hm1)
        (by rw [hpb.lift_snd]; exact hm2))⟩⟩

lemma isRepBySchemes_to_isRepByAlgSpaces {S : Scheme.{0}}
    {F G : (Over S)ᵒᵖ ⥤ Type 0} {φ : F ⟶ G} (hφ : IsRepBySchemes φ) :
    IsRepByAlgSpaces φ := by
  intro T g
  obtain ⟨W, π₁, π₂, hpb, _⟩ := hφ T g
  have e : yoneda.obj W ≅ pullback g φ :=
    IsLimit.conePointUniqueUpToIso hpb.isLimit (limit.isLimit _)
  exact isSchemeRep_to_isAlgSpaceRep ⟨W, ⟨e⟩⟩

/-- `Q0` is NOT representable by any algebraic space (pulling back `Δ_Q0` along `(p0, 0)`
represents `K0` by a scheme!). -/
theorem not_isAlgSpaceRep_Q0 : ¬ IsAlgSpaceRepresentable (underlying Q0) := by
  rintro ⟨hDiag, _⟩
  let A1 : Over S0 := A1_Spec (CommRingCat.of (Polynomial ℚ))
  let eGa : yoneda.obj A1 ≅ underlying Ga := yonedaA1IsoGa (CommRingCat.of (Polynomial ℚ))
  let zeroQ : yoneda.obj A1 ⟶ underlying Q0 := yonedaEquiv.symm (0 : Q0.obj.obj (op A1))
  let g : yoneda.obj A1 ⟶ underlying Q0 ⨯ underlying Q0 :=
    prod.lift (eGa.hom ≫ underlyingMap p0) zeroQ
  obtain ⟨W, π₁, π₂, hpb, _⟩ := hDiag A1 g
  -- Show `yoneda.obj W ≅ underlying K0`, contradicting `not_isAlgSpaceRep_K0`!
  have h1 : yoneda.map π₁ ≫ eGa.hom ≫ underlyingMap p0 = π₂ := by
    have h := congrArg (· ≫ prod.fst) hpb.w
    rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id] at h
    exact h
  have h2 : yoneda.map π₁ ≫ zeroQ = π₂ := by
    have h := congrArg (· ≫ prod.snd) hpb.w
    rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd, Category.comp_id] at h
    exact h
  have hzero_app : ∀ (T : (Over S0)ᵒᵖ) (f : T.unop ⟶ A1), zeroQ.app T f = 0 := by
    intro T f
    change (Q0.obj.map f.op).hom (0 : Q0.obj.obj (op A1)) = 0
    exact map_zero _
  have hK0_iso : IsSchemeRepresentable (underlying K0) := by
    have hcond : ∀ (T : (Over S0)ᵒᵖ) (k : K0.obj.obj T),
        yoneda.map (eGa.inv.app T k.1) ≫ g =
          (yonedaEquiv.symm (0 : Q0.obj.obj T)) ≫
            prod.lift (𝟙 (underlying Q0)) (𝟙 (underlying Q0)) := by
      intro T k
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id]
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change (p0.hom.app T).hom (eGa.hom.app T (𝟙 T.unop ≫ eGa.inv.app T k.1)) = 0
        rw [Category.id_comp]
        have he : eGa.hom.app T (eGa.inv.app T k.1) = k.1 :=
          congrArg (fun α : underlying Ga ⟶ underlying Ga => α.app T k.1) eGa.inv_hom_id
        rw [he]
        exact k.2
      · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.lift_snd, Category.comp_id]
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change zeroQ.app T (𝟙 T.unop ≫ eGa.inv.app T k.1) = 0
        rw [Category.id_comp]
        exact hzero_app T (eGa.inv.app T k.1)
    refine ⟨W, ⟨NatIso.ofComponents (fun T => Equiv.toIso
      { toFun := fun (w : T.unop ⟶ W) =>
          ⟨eGa.hom.app T (w ≫ π₁), by
            have hw1 := congrArg (fun α : yoneda.obj W ⟶ underlying Q0 => α.app T w)
              (h1.trans h2.symm)
            change (p0.hom.app T).hom (eGa.hom.app T (w ≫ π₁)) = zeroQ.app T (w ≫ π₁) at hw1
            exact hw1.trans (hzero_app T (w ≫ π₁))⟩
        invFun := fun (k : K0.obj.obj T) =>
          yoneda.preimage
            (hpb.lift (yoneda.map (eGa.inv.app T k.1)) (yonedaEquiv.symm (0 : Q0.obj.obj T))
              (hcond T k))
        left_inv := fun w => by
          apply yoneda.map_injective
          rw [yoneda.map_preimage]
          apply hpb.hom_ext
          · rw [hpb.lift_fst]
            apply yonedaEquiv.injective
            change 𝟙 T.unop ≫ eGa.inv.app T (eGa.hom.app T (w ≫ π₁)) = 𝟙 T.unop ≫ w ≫ π₁
            rw [Category.id_comp, Category.id_comp]
            exact congrArg (fun α : yoneda.obj A1 ⟶ yoneda.obj A1 => α.app T (w ≫ π₁))
              eGa.hom_inv_id
          · rw [hpb.lift_snd]
            apply yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            change (0 : Q0.obj.obj T) = π₂.app T (𝟙 T.unop ≫ w)
            rw [Category.id_comp]
            have hw2 := congrArg (fun α : yoneda.obj W ⟶ underlying Q0 => α.app T w) h2
            exact (hzero_app T (w ≫ π₁)).symm.trans hw2
        right_inv := fun k => by
          apply Subtype.ext
          dsimp only
          have hfst : yoneda.preimage (hpb.lift (yoneda.map (eGa.inv.app T k.1))
              (yonedaEquiv.symm (0 : Q0.obj.obj T)) (hcond T k)) ≫ π₁ = eGa.inv.app T k.1 := by
            apply yoneda.map_injective
            rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_fst]
          rw [hfst]
          exact congrArg (fun α : underlying Ga ⟶ underlying Ga => α.app T k.1) eGa.inv_hom_id })
      (fun {T U} f => by
        ext w
        apply Subtype.ext
        have hnat := congrArg (fun φ : (yoneda.obj A1).obj T ⟶ (underlying Ga).obj U => φ (w ≫ π₁))
          (eGa.hom.naturality f)
        exact hnat.symm)⟩⟩
  exact not_isAlgSpaceRep_K0 (isSchemeRep_to_isAlgSpaceRep hK0_iso)

/-- `ι0 : K0 ⟶ Ga` is NOT representable by algebraic spaces (nor schemes). -/
theorem not_isRepByAlgSpaces_ι0 : ¬ IsRepByAlgSpaces (underlyingMap ι0) := by
  intro hRep
  let A1 : Over S0 := A1_Spec (CommRingCat.of (Polynomial ℚ))
  let eGa : yoneda.obj A1 ≅ underlying Ga := yonedaA1IsoGa (CommRingCat.of (Polynomial ℚ))
  have hPb : IsAlgSpaceRepresentable (pullback eGa.hom (underlyingMap ι0)) := hRep A1 eGa.hom
  have hIso : pullback eGa.hom (underlyingMap ι0) ≅ underlying K0 :=
    asIso (pullback.snd eGa.hom (underlyingMap ι0))
  exact not_isAlgSpaceRep_K0 (isAlgSpaceRep_of_iso hIso hPb)

/-- `p0 : Ga ⟶ Q0` is NOT representable by algebraic spaces (nor schemes). -/
theorem not_isRepByAlgSpaces_p0 : ¬ IsRepByAlgSpaces (underlyingMap p0) := by
  intro hRep
  let Sterm : Over S0 := Over.mk (𝟙 S0)
  let zeroS : yoneda.obj Sterm ⟶ underlying Q0 := yonedaEquiv.symm (0 : Q0.obj.obj (op Sterm))
  have hPb : IsAlgSpaceRepresentable (pullback zeroS (underlyingMap p0)) := hRep Sterm zeroS
  have hzero_app : ∀ (T : (Over S0)ᵒᵖ) (f : T.unop ⟶ Sterm), zeroS.app T f = 0 := by
    intro T f
    change (Q0.obj.map f.op).hom (0 : Q0.obj.obj (op Sterm)) = 0
    exact map_zero _
  let toSterm : ∀ (T : Over S0), T ⟶ Sterm := fun T => Over.homMk T.hom (Category.comp_id _)
  have hToSterm_uniq : ∀ (T : Over S0) (f : T ⟶ Sterm), f = toSterm T := fun T f =>
    Over.OverMorphism.ext (by
      change f.left = T.hom
      have hw : f.left ≫ 𝟙 S0 = T.hom := f.w
      exact (Category.comp_id f.left).symm.trans hw)
  let toStermNat : underlying K0 ⟶ yoneda.obj Sterm :=
    { app := fun T => TypeCat.ofHom fun _ => toSterm T.unop
      naturality := fun {T U} f => by
        ext _
        exact (hToSterm_uniq U.unop _).symm }
  have hK0_cone : IsPullback toStermNat (underlyingMap ι0) zeroS (underlyingMap p0) := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · ext T k
      change zeroS.app T (toSterm T.unop) = (p0.hom.app T).hom k.1
      exact (hzero_app T (toSterm T.unop)).trans k.2.symm
    · intro s
      refine {
        app := fun T => TypeCat.ofHom fun x =>
          ⟨s.snd.app T x, by
            have h := congrArg (fun α : s.pt ⟶ underlying Q0 => α.app T x) s.condition
            change zeroS.app T (s.fst.app T x) = (p0.hom.app T).hom (s.snd.app T x) at h
            exact h.symm.trans (hzero_app T (s.fst.app T x))⟩
        naturality := fun {T U} f => by
          ext x
          apply Subtype.ext
          exact congrArg (fun φ : s.pt.obj T ⟶ (underlying Ga).obj U => φ x) (s.snd.naturality f) }
    · intro s
      ext T x
      exact (hToSterm_uniq T.unop _).symm
    · intro s
      ext T x
      rfl
    · intro s m _ hm2
      ext T x
      apply Subtype.ext
      exact congrArg (fun α : s.pt ⟶ underlying Ga => α.app T x) hm2
  have hIso : pullback zeroS (underlyingMap p0) ≅ underlying K0 :=
    (IsLimit.conePointUniqueUpToIso hK0_cone.isLimit (limit.isLimit _)).symm
  exact not_isAlgSpaceRep_K0 (isAlgSpaceRep_of_iso hIso hPb)

end OMA.P_mo_290595

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290595.main) := by
  open OMA.S_mo_290595 OMA.P_mo_290595 in
  rintro (h | h | h | h | h | h | h | h | h | h)
  · exact not_isAlgSpaceRep_K0 (isSchemeRep_to_isAlgSpaceRep
      (h S0 K0 Ga Q0 ι0 p0 isSchemeRep_Ga isShortExact_K0_Ga_Q0))
  · exact not_isAlgSpaceRep_Q0 (isSchemeRep_to_isAlgSpaceRep
      (h S0 K0 Ga Q0 ι0 p0 isSchemeRep_Ga isShortExact_K0_Ga_Q0))
  · exact not_isAlgSpaceRep_K0
      (h S0 K0 Ga Q0 ι0 p0 isAlgSpaceRep_Ga isShortExact_K0_Ga_Q0)
  · exact not_isAlgSpaceRep_Q0
      (h S0 K0 Ga Q0 ι0 p0 isAlgSpaceRep_Ga isShortExact_K0_Ga_Q0)
  · exact not_isRepByAlgSpaces_ι0 (isRepBySchemes_to_isRepByAlgSpaces
      (h S0 K0 Ga Q0 ι0 p0 isSchemeRep_Ga isShortExact_K0_Ga_Q0))
  · exact not_isRepByAlgSpaces_p0 (isRepBySchemes_to_isRepByAlgSpaces
      (h S0 K0 Ga Q0 ι0 p0 isSchemeRep_Ga isShortExact_K0_Ga_Q0))
  · exact not_isRepByAlgSpaces_ι0
      (h S0 K0 Ga Q0 ι0 p0 isAlgSpaceRep_Ga isShortExact_K0_Ga_Q0)
  · exact not_isRepByAlgSpaces_p0
      (h S0 K0 Ga Q0 ι0 p0 isAlgSpaceRep_Ga isShortExact_K0_Ga_Q0)
  · exact not_isAlgSpaceRep_Q0 (isSchemeRep_to_isAlgSpaceRep
      (h S0 Ga Ga Q0 tMul p0 tMul_comp_p0 isSchemeRep_Ga isSchemeRep_Ga ⟨isColimit_Q0_tMul⟩))
  · exact not_isAlgSpaceRep_Q0
      (h S0 Ga Ga Q0 tMul p0 tMul_comp_p0 isAlgSpaceRep_Ga isAlgSpaceRep_Ga ⟨isColimit_Q0_tMul⟩)
