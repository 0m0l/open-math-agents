import OMAStatements.S_mo_76868

open CategoryTheory Limits Set Filter Function
noncomputable section

namespace OMA.S_mo_76868

universe u

section SmoothGeometry

open scoped Manifold ContDiff Topology

abbrev I := ModelCorners

theorem SmoothManifold.hom_ext {X Y : SmoothManifold} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem SmoothManifold.id_apply (X : SmoothManifold) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl
@[simp] theorem SmoothManifold.comp_apply {X Y Z : SmoothManifold} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

def SmoothManifold.discrete (T : Type u) [TopologicalSpace T] [DiscreteTopology T]
    [T2Space T] [SecondCountableTopology T] : SmoothManifold where
  carrier := T
  dim := 0
  topology := inferInstance
  hausdorff := inferInstance
  countable := inferInstance
  atlas := ChartedSpace.ofDiscreteTopology
  smooth := IsManifold.of_discreteTopology ∞

def SmoothManifold.point : SmoothManifold := SmoothManifold.discrete PUnit

instance : Subsingleton (SmoothManifold.point : SmoothManifold.{u}) := inferInstanceAs (Subsingleton PUnit)

def SmoothManifold.two : SmoothManifold := SmoothManifold.discrete (ULift Bool)

abbrev SmoothManifold.const (X Y : SmoothManifold) (y : Y) : X ⟶ Y := ⟨fun _ => y, contMDiff_const⟩

def SmoothManifold.fromPoint {X : SmoothManifold} (x : X) : SmoothManifold.point ⟶ X := SmoothManifold.const _ _ x

def SmoothManifold.toPoint (X : SmoothManifold) : X ⟶ SmoothManifold.point := SmoothManifold.const _ _ PUnit.unit

abbrev SmoothManifold.real : SmoothManifold.{0} where
  carrier := Model 1
  dim := 1
  topology := inferInstance
  hausdorff := inferInstance
  countable := inferInstance
  atlas := inferInstance
  smooth := inferInstance


open Limits

def SmoothManifold.fromTwo {X : SmoothManifold.{u}} (a b : X) : SmoothManifold.two ⟶ X :=
  ⟨fun x => if x.down then b else a, by
    let : DiscreteTopology (SmoothManifold.two : SmoothManifold.{u}) := inferInstanceAs (DiscreteTopology (ULift Bool))
    exact contMDiff_of_discreteTopology⟩

theorem SmoothManifold.nonconstant_of_isolated {X : SmoothManifold.{u}} {p : X}
    (hp : IsOpen ({p} : Set X)) (hx : ∃ x : X, x ≠ p) :
    ∃ f : X ⟶ (SmoothManifold.two : SmoothManifold.{u}), ¬ ∃ x, ∀ z, f z = x := by
  classical
  let f : X → (SmoothManifold.two : SmoothManifold.{u}) := fun x => ULift.up (decide (x = p))
  have hs : ContMDiff (I X.dim) (I (SmoothManifold.two : SmoothManifold.{u}).dim) ∞ f := by
    intro x
    apply (contMDiff_const (c := f x)).contMDiffAt.congr_of_eventuallyEq
    by_cases h : x = p
    · filter_upwards [hp.mem_nhds (Set.mem_singleton_iff.mpr h)] with y hy
      simp [f, h, Set.mem_singleton_iff.mp hy]; rfl
    · filter_upwards [(isClosed_singleton (x := p)).isOpen_compl.mem_nhds h] with y hy
      simp [f, h, show y ≠ p from hy]; rfl
  refine ⟨⟨f, hs⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨x, hx⟩ := hx
  have ht : f p = f x := (hb p).trans (hb x).symm
  simpa [f, hx] using congrArg ULift.down ht

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {f g : E → ℝ} {L M : E →L[ℝ] ℝ}

theorem nonzero_product_near (hf : HasFDerivAt f L z) (hg : HasFDerivAt g M z)
    (hzf : f z = 0) (hzg : g z = 0) (hL : L ≠ 0) (hM : M ≠ 0) :
    ¬ (fun x => f x * g x) =ᶠ[𝓝 z] 0 := by
  have getVec (T : E →L[ℝ] ℝ) (hT : T ≠ 0) : ∃ a, T a ≠ 0 := by
    by_contra! hc
    exact hT (ContinuousLinearMap.ext hc)
  obtain ⟨a, ha⟩ := getVec L hL
  obtain ⟨b, hb⟩ := getVec M hM
  have both : ∃ v, L v ≠ 0 ∧ M v ≠ 0 := by
    by_cases hMa : M a = 0
    · by_cases hLb : L b = 0
      · exact ⟨a+b, by simpa [map_add, hLb] using ha, by simpa [map_add, hMa] using hb⟩
      · exact ⟨b, hLb, hb⟩
    · exact ⟨a, ha, hMa⟩
  obtain ⟨v, hvL, hvM⟩ := both
  have nonzero_line (k : E → ℝ) (T : E →L[ℝ] ℝ) (hk : HasFDerivAt k T z)
      (hkz : k z = 0) (hv : T v ≠ 0) :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), k (z + t • v) ≠ 0 := by
    have hline : HasLineDerivAt ℝ k (T v) z v := hk.hasLineDerivAt v
    have ht := hline.tendsto_slope_zero.eventually_ne hv
    filter_upwards [ht] with t ht hzero
    apply ht
    simp [hzero, hkz]
  have hpath : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] (0 : ℝ)) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  intro hp
  have := (hpath.eventually hp).and ((nonzero_line f L hf hzf hvL).and (nonzero_line g M hg hzg hvM))
  obtain ⟨t, ht, htf, htg⟩ := this.exists
  exact (mul_ne_zero htf htg) ht

end Differential

section Smooth

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (Model n) X]
  [IsManifold (I n) ∞ X] (p : X)

theorem test_function (j : Fin n) :
    ∃ f : X → ℝ, ContMDiff (I n) 𝓘(ℝ) ∞ f ∧ f p = 0 ∧
      mfderiv (I n) 𝓘(ℝ) f p ≠ 0 := by
  let e := extChartAt (I n) p
  have hb : Nonempty (SmoothBumpFunction (I n) p) := by
    obtain ⟨b, _, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := I n) (c := p) (s := univ) univ_mem).mem_iff.mp univ_mem
    exact ⟨b⟩
  let b := Classical.choice hb
  let l : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let f : X → ℝ := fun x => b x • (l (e x) - l (e p))
  have hfs : ContMDiff (I n) 𝓘(ℝ) ∞ f := by
    apply b.contMDiff_smul
    intro x hx
    exact ((l.contDiff.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)).sub contMDiffAt_const).contMDiffWithinAt
  refine ⟨f, hfs, by simp [f], ?_⟩
  have hlocal : f =ᶠ[𝓝 p] fun x => l (e x) - l (e p) := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [f, hx]
  have hlig : mfderiv (I n) 𝓘(ℝ) f p = l.comp (mfderiv (I n) (I n) e p) := by
    rw [Filter.EventuallyEq.mfderiv_eq hlocal]
    have he : MDifferentiableAt (I n) (I n) e p := mdifferentiableAt_extChartAt (mem_chart_source (Model n) p)
    have hl : HasFDerivAt (fun x : Model n => l x - l (e p)) l (e p) :=
      l.hasFDerivAt.sub_const _
    have hml : HasMFDerivAt (I n) 𝓘(ℝ) (fun x : Model n => l x - l (e p)) (e p) l :=
      hl.hasMFDerivAt
    exact (mfderiv_comp p hml.mdifferentiableAt he).trans
      (congrArg (fun (D : Model n →L[ℝ] ℝ) => D.comp (mfderiv (I n) (I n) e p))
        hml.mfderiv)
  rw [hlig]
  intro h
  have hi := isInvertible_mfderiv_extChartAt (I := I n) (x := p) (mem_extChartAt_source (I := I n) p)
  obtain ⟨v,hv⟩ := hi.surjective (fun _ => 1)
  have hz := congrArg (fun (T : TangentSpace (I n) p →L[ℝ] ℝ) => T v) h
  change mfderiv (I n) (I n) e p v = _ at hv
  change l (mfderiv (I n) (I n) e p v) = 0 at hz
  rw [hv] at hz
  simp [l] at hz

end Smooth

open Limits

private def scalarIn : ℝ →L[ℝ] Model 1 :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)

private def scalarOut : Model 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

theorem SmoothManifold.wedge_impossible {P X W : SmoothManifold.{0}} [Subsingleton P] (q : P)
    {base : P ⟶ X} {i₁ i₂ : X ⟶ W} (hi : base ≫ i₁ = base ≫ i₂)
    (h : IsColimit (PushoutCocone.mk i₁ i₂ hi)) (j : Fin X.dim) : False := by
  let p := base q
  obtain ⟨f, hf, hfp, hDf⟩ := test_function p j
  let a : X ⟶ SmoothManifold.real := ⟨fun x => scalarIn (f x), scalarIn.contMDiff.comp hf⟩
  let b : X ⟶ SmoothManifold.real := SmoothManifold.const _ _ (0 : Model 1)
  have hab : base ≫ a = base ≫ b := by
    apply SmoothManifold.hom_ext
    intro x
    rw [Subsingleton.elim x q]
    change scalarIn (f p) = 0
    rw [hfp, map_zero]
  let l₁ : W ⟶ SmoothManifold.real := h.desc (PushoutCocone.mk a b hab)
  let l₂ : W ⟶ SmoothManifold.real := h.desc (PushoutCocone.mk b a hab.symm)
  have h₁a : i₁ ≫ l₁ = a := h.fac _ WalkingSpan.left
  have h₁b : i₂ ≫ l₁ = b := h.fac _ WalkingSpan.right
  have h₂b : i₁ ≫ l₂ = b := h.fac _ WalkingSpan.left
  have h₂a : i₂ ≫ l₂ = a := h.fac _ WalkingSpan.right
  let g₁ : W → ℝ := fun z => scalarOut (l₁ z)
  let g₂ : W → ℝ := fun z => scalarOut (l₂ z)
  have hg₁ : ContMDiff (I W.dim) 𝓘(ℝ) ∞ g₁ :=
    scalarOut.contMDiff.comp (l₁ : W.Map SmoothManifold.real).property
  have hg₂ : ContMDiff (I W.dim) 𝓘(ℝ) ∞ g₂ :=
    scalarOut.contMDiff.comp (l₂ : W.Map SmoothManifold.real).property
  have hga : g₁ ∘ i₁ = f := by
    funext x
    change scalarOut ((i₁ ≫ l₁) x) = f x
    rw [h₁a]
    rfl
  have hgb : g₂ ∘ i₂ = f := by
    funext x
    change scalarOut ((i₂ ≫ l₂) x) = f x
    rw [h₂a]
    rfl
  have hg₁b (x : X) : g₁ (i₂ x) = 0 := by
    change scalarOut ((i₂ ≫ l₁) x) = 0
    rw [h₁b]
    exact map_zero scalarOut
  have hg₂b (x : X) : g₂ (i₁ x) = 0 := by
    change scalarOut ((i₁ ≫ l₂) x) = 0
    rw [h₂b]
    exact map_zero scalarOut
  let k : W ⟶ SmoothManifold.real :=
    ⟨fun z => scalarIn (g₁ z * g₂ z), scalarIn.contMDiff.comp (hg₁.mul hg₂)⟩
  let z₀ : W ⟶ SmoothManifold.real := SmoothManifold.const _ _ (0 : Model 1)
  have hk : k = z₀ := by
    apply PushoutCocone.IsColimit.hom_ext h
    · apply SmoothManifold.hom_ext
      intro x
      change scalarIn (g₁ (i₁ x) * g₂ (i₁ x)) = 0
      rw [hg₂b, mul_zero, map_zero]
    · apply SmoothManifold.hom_ext
      intro x
      change scalarIn (g₁ (i₂ x) * g₂ (i₂ x)) = 0
      rw [hg₁b, zero_mul, map_zero]
  have hgprod (z : W) : g₁ z * g₂ z = 0 := by
    have hz := congrArg (fun k : W ⟶ SmoothManifold.real => scalarOut (k z)) hk
    exact hz
  let w := i₁ p
  have hw : i₂ p = w := (congrArg (fun a : P ⟶ W => a q) hi).symm
  have h₁w : g₁ w = 0 := by rw [← hw, hg₁b]
  have h₂w : g₂ w = 0 := hg₂b p
  have inf_ne : (∞ : ℕ∞ω) ≠ 0 := by decide
  have nonzero_deriv (g : W → ℝ) (hg : ContMDiff (I W.dim) 𝓘(ℝ) ∞ g)
      (i : X ⟶ W) (hi : i p = w) (heq : g ∘ i = f) :
      mfderiv (I W.dim) 𝓘(ℝ) g w ≠ 0 := by
    intro hz
    apply hDf
    rw [← heq, mfderiv_comp p (hg.mdifferentiableAt inf_ne)
       ((i : X.Map W).property.mdifferentiableAt inf_ne), hi, hz]
    exact ContinuousLinearMap.zero_comp _
  have hn₁ := nonzero_deriv g₁ hg₁ i₁ rfl hga
  have hn₂ := nonzero_deriv g₂ hg₂ i₂ hw hgb
  let e := extChartAt (I W.dim) w
  have chartDeriv (g : W → ℝ) (hg : ContMDiff (I W.dim) 𝓘(ℝ) ∞ g) :
      HasFDerivAt (g ∘ e.symm) (mfderiv (I W.dim) 𝓘(ℝ) g w) (e w) := by
    have hs := (hg.mdifferentiableAt inf_ne (x := w)).hasMFDerivAt.2
    apply HasFDerivWithinAt.hasFDerivAt_of_univ
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_comp, modelWithCornersSelf_coe, range_id, e] using hs
  have hes : e.symm (e w) = w := e.left_inv (mem_extChartAt_source w)
  apply nonzero_product_near (chartDeriv g₁ hg₁) (chartDeriv g₂ hg₂)
    (by simpa [Function.comp_apply, hes] using h₁w)
    (by simpa [Function.comp_apply, hes] using h₂w) hn₁ hn₂
  exact Filter.Eventually.of_forall (fun y => hgprod (e.symm y))

structure WedgePattern (C : Type*) [Category C] where
  P : C
  B : C
  X : C
  W : C
  terminal : IsTerminal P
  j₁ : P ⟶ B
  j₂ : P ⟶ B
  binary : IsColimit (BinaryCofan.mk j₁ j₂)
  p : P ⟶ X
  i₁ : X ⟶ W
  i₂ : X ⟶ W
  agree : p ≫ i₁ = p ≫ i₂
  wedge : IsColimit (PushoutCocone.mk i₁ i₂ agree)
  different : j₁ ≠ j₂ → ∃ f g : X ⟶ X, f ≠ g
  constant : ∀ f : X ⟶ B, ∃ g : X ⟶ P, ∃ e : P ⟶ B, f = g ≫ e

def WedgePattern.transport {C D : Type*} [Category C] [Category D]
    (F : C ≌ D) (s : WedgePattern C) : WedgePattern D where
  P := F.functor.obj s.P
  B := F.functor.obj s.B
  X := F.functor.obj s.X
  W := F.functor.obj s.W
  terminal := IsTerminal.isTerminalObj F.functor s.P s.terminal
  j₁ := F.functor.map s.j₁
  j₂ := F.functor.map s.j₂
  binary := mapIsColimitOfPreservesOfIsColimit F.functor s.j₁ s.j₂ s.binary
  p := F.functor.map s.p
  i₁ := F.functor.map s.i₁
  i₂ := F.functor.map s.i₂
  agree := by rw [← F.functor.map_comp, ← F.functor.map_comp, s.agree]
  wedge := isColimitPushoutCoconeMapOfIsColimit F.functor s.agree s.wedge
  different := by
    intro hj
    obtain ⟨f,g,h⟩ := s.different (fun he => hj (congrArg (F.functor.map) he))
    exact ⟨F.functor.map f, F.functor.map g, fun he => h (F.functor.map_injective he)⟩
  constant := by
    intro f
    obtain ⟨g,e,h⟩ := s.constant (F.functor.preimage f)
    refine ⟨F.functor.map g,F.functor.map e,?_⟩
    simpa only [Functor.map_preimage, Functor.map_comp] using congrArg (F.functor.map) h

theorem SmoothManifold.no_wedge_pattern (s : WedgePattern SmoothManifold.{0}) : False := by
  let q : s.P := (s.terminal.from SmoothManifold.point) PUnit.unit
  have all_q (t : s.P) : t = q := by
    exact congrArg (fun f : SmoothManifold.point ⟶ s.P => f PUnit.unit)
      (s.terminal.hom_ext (SmoothManifold.fromPoint t) (s.terminal.from SmoothManifold.point))
  let : Subsingleton s.P := ⟨fun x y => (all_q x).trans (all_q y).symm⟩
  let d₁ : s.P ⟶ SmoothManifold.two := SmoothManifold.const _ _ (ULift.up false)
  let d₂ : s.P ⟶ SmoothManifold.two := SmoothManifold.const _ _ (ULift.up true)
  let f : s.B ⟶ SmoothManifold.two := s.binary.desc (BinaryCofan.mk d₁ d₂)
  have hf₁ : s.j₁ ≫ f = d₁ := s.binary.fac _ ⟨WalkingPair.left⟩
  have hf₂ : s.j₂ ≫ f = d₂ := s.binary.fac _ ⟨WalkingPair.right⟩
  let g : SmoothManifold.two ⟶ s.B := SmoothManifold.fromTwo (s.j₁ q) (s.j₂ q)
  have hinv : f ≫ g = 𝟙 s.B := by
    apply BinaryCofan.IsColimit.hom_ext s.binary
    · change s.j₁ ≫ (f ≫ g) = s.j₁ ≫ 𝟙 s.B
      rw [← Category.assoc, hf₁, Category.comp_id]
      apply SmoothManifold.hom_ext
      intro x
      rw [all_q x]
      rfl
    · change s.j₂ ≫ (f ≫ g) = s.j₂ ≫ 𝟙 s.B
      rw [← Category.assoc, hf₂, Category.comp_id]
      apply SmoothManifold.hom_ext
      intro x
      rw [all_q x]
      rfl
  have hinv' : g ≫ f = 𝟙 SmoothManifold.two := by
    apply SmoothManifold.hom_ext
    rintro ⟨b⟩
    cases b
    · change (s.j₁ ≫ f) q = ULift.up false
      rw [hf₁]
    · change (s.j₂ ≫ f) q = ULift.up true
      rw [hf₂]
  have hconstant (k : s.X ⟶ SmoothManifold.two) : ∃ b, ∀ x, k x = b := by
    obtain ⟨l,m,hm⟩ := s.constant (k ≫ g)
    refine ⟨f (m q), fun x => ?_⟩
    have h := calc
      k = k ≫ g ≫ f := by rw [hinv', Category.comp_id]
      _ = l ≫ m ≫ f := by rw [← Category.assoc, hm, Category.assoc]
    simpa only [SmoothManifold.comp_apply, all_q (l x)] using congrArg (fun k : s.X ⟶ SmoothManifold.two => k x) h
  have hj : s.j₁ ≠ s.j₂ := by
    intro he
    have eq := hf₁.symm.trans ((congrArg (fun i : s.P ⟶ s.B => i ≫ f) he).trans hf₂)
    have neq := congrArg (fun a : s.P ⟶ SmoothManifold.two => (a q).down) eq
    exact Bool.noConfusion neq
  have nonpoint : ∃ x : s.X, x ≠ s.p q := by
    obtain ⟨a,b,hab⟩ := s.different hj
    by_contra! hn
    exact hab (SmoothManifold.hom_ext fun x => (hn (a x)).trans (hn (b x)).symm)
  have hdim : s.X.dim ≠ 0 := by
    intro he
    have hdis : DiscreteTopology s.X := by
      have : DiscreteTopology (Model s.X.dim) := by rw [he]; infer_instance
      exact ChartedSpace.discreteTopology (Model s.X.dim) s.X
    obtain ⟨k,hk⟩ := SmoothManifold.nonconstant_of_isolated (isOpen_discrete ({s.p q} : Set s.X)) nonpoint
    exact hk (hconstant k)
  exact SmoothManifold.wedge_impossible q s.agree s.wedge ⟨0, Nat.pos_of_ne_zero hdim⟩

end SmoothGeometry

open CategoryTheory Limits MonoidalCategory BraidedCategory
open scoped MonObj

namespace InternalAlgebras

variable {C : Type*} [Category C] [MonoidalCategory C]

-- Pairing maps to the tensor unit is bilinear because tensoring by the unit is
-- conjugation by a unitor. This requires no additivity assumption on tensoring by other objects.
private def T {X Y : C} (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) : X ⊗ Y ⟶ 𝟙_ C :=
  (f ⊗ₘ g) ≫ μ[𝟙_ C]

private theorem T_add_left [Preadditive C] {X Y : C} (f f' : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) :
    T (f + f') g = T f g + T f' g := by
  simp only [T, MonoidalCategory.tensorHom_def', whiskerRight_id, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc]

private theorem T_add_right [Preadditive C] {X Y : C} (f : X ⟶ 𝟙_ C) (g g' : Y ⟶ 𝟙_ C) :
    T f (g + g') = T f g + T f g' := by
  simp only [T, MonoidalCategory.tensorHom_def, id_whiskerLeft, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc]

private theorem T_zero_left [Preadditive C] {X Y : C} (g : Y ⟶ 𝟙_ C) :
    T (0 : X ⟶ 𝟙_ C) g = 0 := by
  simp only [T, MonoidalCategory.tensorHom_def', whiskerRight_id, comp_zero, zero_comp]

private theorem T_zero_right [Preadditive C] {X Y : C} (f : X ⟶ 𝟙_ C) :
    T f (0 : Y ⟶ 𝟙_ C) = 0 := by
  simp only [T, MonoidalCategory.tensorHom_def, id_whiskerLeft, comp_zero, zero_comp]

private theorem T_comp {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (u : X' ⟶ 𝟙_ C) (v : Y' ⟶ 𝟙_ C) :
    (f ⊗ₘ g) ≫ T u v = T (f ≫ u) (g ≫ v) := by
  simp [T]

private theorem T_unit_left {X : C} (f : X ⟶ 𝟙_ C) :
    T (𝟙 (𝟙_ C)) f = (λ_ X).hom ≫ f := by
  simp [T]

private theorem T_unit_right {X : C} (f : X ⟶ 𝟙_ C) :
    T f (𝟙 (𝟙_ C)) = (ρ_ X).hom ≫ f := by
  simp [T, unitors_equal]

private theorem T_assoc {X Y Z : C} (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) (h : Z ⟶ 𝟙_ C) :
    T (T f g) h = (α_ X Y Z).hom ≫ T f (T g h) := by
  simp only [T]
  calc
    (((f ⊗ₘ g) ≫ μ[𝟙_ C]) ⊗ₘ h) ≫ μ[𝟙_ C] =
        ((f ⊗ₘ g) ⊗ₘ h) ≫ μ[𝟙_ C] ▷ 𝟙_ C ≫ μ[𝟙_ C] := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        (𝟙_ C) ◁ μ[𝟙_ C] ≫ μ[𝟙_ C] := by rw [MonObj.mul_assoc]
    _ = (α_ X Y Z).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ μ[𝟙_ C])) ≫ μ[𝟙_ C] := by
        rw [associator_naturality_assoc]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem T_braid [BraidedCategory C] {X Y : C} (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) :
    (β_ X Y).hom ≫ T g f = T f g := by
  unfold T
  rw [← braiding_naturality_assoc, IsCommMonObj.mul_comm]

private theorem T_whisker_right {W X Y : C} (u : W ⟶ X)
    (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) :
    u ▷ Y ≫ T f g = T (u ≫ f) g := by
  rw [← tensorHom_id, T_comp, Category.id_comp]

private theorem T_whisker_left {W X Y : C} (u : W ⟶ Y)
    (f : X ⟶ 𝟙_ C) (g : Y ⟶ 𝟙_ C) :
    X ◁ u ≫ T f g = T f (u ≫ g) := by
  rw [← id_tensorHom, T_comp, Category.id_comp]

variable [Preadditive C] [HasBinaryBiproducts C]

private noncomputable abbrev Dual (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C]
    [HasBinaryBiproducts C] := 𝟙_ C ⊞ 𝟙_ C

private noncomputable abbrev p : Dual C ⟶ 𝟙_ C := biprod.fst
private noncomputable abbrev q : Dual C ⟶ 𝟙_ C := biprod.snd

private noncomputable def dualMu : Dual C ⊗ Dual C ⟶ Dual C :=
  biprod.lift (T p p) (T p q + T q p)

private noncomputable abbrev dualMon : MonObj (Dual C) where
  one := biprod.inl
  mul := dualMu
  one_mul := by
    apply biprod.hom_ext <;>
      simp [Category.assoc, dualMu, Preadditive.comp_add, T_whisker_right,
        T_unit_left, T_zero_left]
  mul_one := by
    apply biprod.hom_ext <;>
      simp [Category.assoc, dualMu, Preadditive.comp_add, T_whisker_left,
        T_unit_right, T_zero_right]
  mul_assoc := by
    apply biprod.hom_ext
    all_goals
      simp only [Category.assoc, dualMu, biprod.lift_fst, biprod.lift_snd,
        Preadditive.comp_add, T_whisker_left, T_whisker_right, T_add_left, T_add_right,
        ← T_assoc]
    all_goals abel

noncomputable abbrev dualObj [BraidedCategory C] : CommMon C := by
  letI : MonObj (Dual C) := dualMon
  refine { X := Dual C, mon := dualMon, comm := ⟨?_⟩ }
  change (β_ (Dual C) (Dual C)).hom ≫ dualMu = dualMu
  apply biprod.hom_ext
  all_goals
    simp only [Category.assoc, dualMu, biprod.lift_fst, biprod.lift_snd,
      Preadditive.comp_add, T_braid]
  all_goals abel

variable [BraidedCategory C]

private noncomputable abbrev makeHom {A B : CommMon C} (f : A.X ⟶ B.X)
    (h₁ : η[A.X] ≫ f = η[B.X])
    (h₂ : μ[A.X] ≫ f = (f ⊗ₘ f) ≫ μ[B.X]) : A ⟶ B :=
  CommMon.homMk (Mon.Hom.mk' f h₁ h₂)

noncomputable def aug : dualObj (C := C) ⟶ CommMon.trivial C :=
  makeHom p (by change biprod.inl ≫ p = 𝟙 (𝟙_ C); simp)
    (by change dualMu ≫ p = T p p; simp [dualMu])

private noncomputable def pairMu : Dual C ⊗ Dual C ⟶ Dual C :=
  biprod.lift (T p p) (T q q)

private noncomputable abbrev pairMon : MonObj (Dual C) where
  one := biprod.lift (𝟙 _) (𝟙 _)
  mul := pairMu
  one_mul := by
    apply biprod.hom_ext <;> simp [Category.assoc, pairMu, T_whisker_right, T_unit_left]
  mul_one := by
    apply biprod.hom_ext <;> simp [Category.assoc, pairMu, T_whisker_left, T_unit_right]
  mul_assoc := by
    apply biprod.hom_ext <;> simp [Category.assoc, pairMu,
      T_whisker_left, T_whisker_right, ← T_assoc]

noncomputable abbrev pairObj : CommMon C := by
  letI : MonObj (Dual C) := pairMon
  refine { X := Dual C, mon := pairMon, comm := ⟨?_⟩ }
  change (β_ (Dual C) (Dual C)).hom ≫ pairMu = pairMu
  apply biprod.hom_ext <;> simp [Category.assoc, pairMu, T_braid]

noncomputable def pairFst : pairObj (C := C) ⟶ CommMon.trivial C :=
  makeHom p (by change biprod.lift (𝟙 _) (𝟙 _) ≫ p = 𝟙 (𝟙_ C); simp)
    (by change pairMu ≫ p = T p p; simp [pairMu])

noncomputable def pairSnd : pairObj (C := C) ⟶ CommMon.trivial C :=
  makeHom q (by change biprod.lift (𝟙 _) (𝟙 _) ≫ q = 𝟙 (𝟙_ C); simp)
    (by change pairMu ≫ q = T q q; simp [pairMu])

private noncomputable def pairLift {A : CommMon C} (f g : A ⟶ CommMon.trivial C) :
    A ⟶ pairObj (C := C) := by
  let x : A.X ⟶ 𝟙_ C := f.hom.hom
  let y : A.X ⟶ 𝟙_ C := g.hom.hom
  refine makeHom (biprod.lift x y) ?_ ?_
  · change η[A.X] ≫ biprod.lift x y = biprod.lift (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C))
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst]
      exact IsMonHom.one_hom f.hom.hom
    · simp only [Category.assoc, biprod.lift_snd]
      exact IsMonHom.one_hom g.hom.hom
  · change μ[A.X] ≫ biprod.lift x y = (_ ⊗ₘ _) ≫ pairMu
    apply biprod.hom_ext
    · simp only [Category.assoc, pairMu, T_comp, biprod.lift_fst]
      exact IsMonHom.mul_hom f.hom.hom
    · simp only [Category.assoc, pairMu, T_comp, biprod.lift_snd]
      exact IsMonHom.mul_hom g.hom.hom

noncomputable def pairIsProduct :
    IsLimit (BinaryFan.mk (pairFst (C := C)) pairSnd) :=
  BinaryFan.isLimitMk (fun s => pairLift s.fst s.snd)
    (fun s => by apply CommMon.hom_ext; exact biprod.lift_fst _ _)
    (fun s => by apply CommMon.hom_ext; exact biprod.lift_snd _ _)
    (fun s a h₁ h₂ => by
      apply CommMon.hom_ext
      apply biprod.hom_ext
      · exact (congrArg (fun k => k.hom.hom) h₁).trans (biprod.lift_fst _ _).symm
      · exact (congrArg (fun k => k.hom.hom) h₂).trans (biprod.lift_snd _ _).symm)

section

omit [BraidedCategory C]

private noncomputable abbrev Triple (C : Type*) [Category C] [Preadditive C] [MonoidalCategory C]
    [HasBinaryBiproducts C] := Dual C ⊞ 𝟙_ C

private noncomputable abbrev p₀ : Triple C ⟶ 𝟙_ C := biprod.fst ≫ p
private noncomputable abbrev p₁ : Triple C ⟶ 𝟙_ C := biprod.fst ≫ q
private noncomputable abbrev p₂ : Triple C ⟶ 𝟙_ C := biprod.snd

private theorem triple_ext {Z : C} {f g : Z ⟶ Triple C}
    (h₀ : f ≫ p₀ = g ≫ p₀) (h₁ : f ≫ p₁ = g ≫ p₁) (h₂ : f ≫ p₂ = g ≫ p₂) : f = g := by
  apply biprod.hom_ext
  · exact biprod.hom_ext _ _ (by simpa only [Category.assoc] using h₀)
      (by simpa only [Category.assoc] using h₁)
  · exact h₂

private noncomputable def tripleMu : Triple C ⊗ Triple C ⟶ Triple C :=
  biprod.lift (biprod.lift (T p₀ p₀) (T p₀ p₁ + T p₁ p₀)) (T p₀ p₂ + T p₂ p₀)

private noncomputable def tripleUnit : 𝟙_ C ⟶ Triple C := biprod.inl ≫ biprod.inl

private theorem tripleMu₀ : tripleMu ≫ p₀ = T p₀ p₀ (C := C) := by simp [tripleMu]
private theorem tripleMu₁ : tripleMu ≫ p₁ = T p₀ p₁ + T p₁ p₀ (C := C) := by simp [tripleMu]
private theorem tripleMu₂ : tripleMu ≫ p₂ = T p₀ p₂ + T p₂ p₀ (C := C) := by simp [tripleMu]
private theorem tripleUnit₀ : tripleUnit ≫ p₀ = 𝟙 (𝟙_ C) := by simp [tripleUnit]
private theorem tripleUnit₁ : tripleUnit ≫ p₁ = (0 : 𝟙_ C ⟶ 𝟙_ C) := by simp [tripleUnit]
private theorem tripleUnit₂ : tripleUnit ≫ p₂ = (0 : 𝟙_ C ⟶ 𝟙_ C) := by simp [tripleUnit]

private noncomputable abbrev tripleMon : MonObj (Triple C) where
  one := tripleUnit
  mul := tripleMu
  one_mul := by
    apply triple_ext <;> simp only [Category.assoc, tripleMu₀, tripleMu₁, tripleMu₂,
      tripleUnit₀, tripleUnit₁, tripleUnit₂, Preadditive.comp_add, T_whisker_right,
      T_unit_left, T_zero_left, add_zero]
  mul_one := by
    apply triple_ext <;> simp only [Category.assoc, tripleMu₀, tripleMu₁, tripleMu₂,
      tripleUnit₀, tripleUnit₁, tripleUnit₂, Preadditive.comp_add, T_whisker_left,
      T_unit_right, T_zero_right, zero_add]
  mul_assoc := by
    apply triple_ext <;> simp only [Category.assoc, tripleMu₀, tripleMu₁, tripleMu₂,
      Preadditive.comp_add, T_whisker_left, T_whisker_right, T_add_left, T_add_right,
      ← T_assoc] <;> abel

end

noncomputable abbrev tripleObj : CommMon C := by
  letI : MonObj (Triple C) := tripleMon
  refine { X := Triple C, mon := tripleMon, comm := ⟨?_⟩ }
  change (β_ (Triple C) (Triple C)).hom ≫ tripleMu = tripleMu
  apply triple_ext <;> simp only [Category.assoc, tripleMu₀, tripleMu₁, tripleMu₂,
    Preadditive.comp_add, T_braid] <;> abel

noncomputable def tripleFst : tripleObj (C := C) ⟶ dualObj :=
  makeHom biprod.fst (by change tripleUnit ≫ biprod.fst = biprod.inl; simp [tripleUnit])
    (by
      change tripleMu ≫ biprod.fst = (biprod.fst ⊗ₘ biprod.fst) ≫ dualMu
      apply biprod.hom_ext
      · simp only [tripleMu₀, Category.assoc, dualMu, biprod.lift_fst, T_comp]
      · simp only [tripleMu₁, Category.assoc, dualMu, biprod.lift_snd,
          Preadditive.comp_add, T_comp])

noncomputable def tripleSnd : tripleObj (C := C) ⟶ dualObj :=
  makeHom (biprod.lift p₀ p₂)
    (by
      change tripleUnit ≫ biprod.lift p₀ p₂ = biprod.inl
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, tripleUnit₀, biprod.inl_fst]
      · simp only [Category.assoc, biprod.lift_snd, tripleUnit₂, biprod.inl_snd])
    (by
      let k : Triple C ⟶ Dual C := biprod.lift p₀ p₂
      have h₀ : k ≫ p = p₀ := biprod.lift_fst _ _
      have h₂ : k ≫ q = p₂ := biprod.lift_snd _ _
      change tripleMu ≫ k = (k ⊗ₘ k) ≫ dualMu
      apply biprod.hom_ext
      · simp only [Category.assoc, h₀, tripleMu₀, dualMu, biprod.lift_fst, T_comp]
      · simp only [Category.assoc, h₂, h₀, tripleMu₂, dualMu, biprod.lift_snd,
          Preadditive.comp_add, T_comp])

theorem tripleCondition :
    tripleFst (C := C) ≫ aug = tripleSnd ≫ aug := by
  apply CommMon.hom_ext
  change p₀ = biprod.lift p₀ p₂ ≫ p
  exact (biprod.lift_fst _ _).symm

omit [BraidedCategory C] in
private theorem lift₀₂_p : biprod.lift p₀ p₂ ≫ p = p₀ (C := C) :=
  biprod.lift_fst _ _

omit [BraidedCategory C] in
private theorem lift₀₂_q : biprod.lift p₀ p₂ ≫ q = p₂ (C := C) :=
  biprod.lift_snd _ _

omit [BraidedCategory C] in
private theorem lift_proj₀ {Z : C} (u : Z ⟶ Dual C) (v : Z ⟶ 𝟙_ C) :
    (biprod.lift u v : Z ⟶ Triple C) ≫ p₀ = u ≫ p := by
  simp

omit [BraidedCategory C] in
private theorem lift_proj₂ {Z : C} (u v : Z ⟶ Dual C) (h : u ≫ p = v ≫ p) :
    (biprod.lift u (v ≫ q) : Z ⟶ Triple C) ≫ biprod.lift p₀ p₂ = v := by
  apply biprod.hom_ext
  · simpa only [Category.assoc, lift₀₂_p, lift_proj₀] using h
  · simp only [Category.assoc, biprod.lift_snd]

private theorem tripleJointExt {Z : C} {f g : Z ⟶ (tripleObj (C := C)).X}
    (h₁ : f ≫ tripleFst.hom.hom = g ≫ tripleFst.hom.hom)
    (h₂ : f ≫ tripleSnd.hom.hom = g ≫ tripleSnd.hom.hom) : f = g := by
  apply biprod.hom_ext _ _ h₁
  exact (by
    change f ≫ p₂ = g ≫ p₂
    have h := congrArg (fun a => a ≫ q (C := C)) h₂
    change (f ≫ biprod.lift p₀ p₂) ≫ q = (g ≫ biprod.lift p₀ p₂) ≫ q at h
    simpa only [Category.assoc, lift₀₂_q] using h)

private noncomputable def coneLift (S : PullbackCone (aug (C := C)) aug) : S.pt ⟶ tripleObj := by
  letI : MonObj (tripleObj (C := C)).X := (tripleObj (C := C)).mon
  let u : S.pt.X ⟶ Dual C := S.fst.hom.hom
  let v : S.pt.X ⟶ Dual C := S.snd.hom.hom
  let L : S.pt.X ⟶ Triple C := biprod.lift u (v ≫ q)
  have hc : u ≫ p = v ≫ p := congrArg (fun h => h.hom.hom) S.condition
  have h₁ : L ≫ tripleFst.hom.hom = S.fst.hom.hom := biprod.lift_fst _ _
  have h₂ : L ≫ tripleSnd.hom.hom = S.snd.hom.hom := by
    change L ≫ biprod.lift p₀ p₂ = v
    exact lift_proj₂ u v hc
  have hu (π : tripleObj (C := C) ⟶ dualObj) (a : S.pt ⟶ dualObj)
      (h : L ≫ π.hom.hom = a.hom.hom) :
      (η[S.pt.X] ≫ L) ≫ π.hom.hom = η[(tripleObj (C := C)).X] ≫ π.hom.hom := by
    let k : Triple C ⟶ Dual C := π.hom.hom
    let z : S.pt.X ⟶ Dual C := a.hom.hom
    have h' : L ≫ k = z := h
    have hz : η[S.pt.X] ≫ z = (biprod.inl : 𝟙_ C ⟶ Dual C) := IsMonHom.one_hom a.hom.hom
    have hk : tripleUnit ≫ k = (biprod.inl : 𝟙_ C ⟶ Dual C) := IsMonHom.one_hom π.hom.hom
    change (η[S.pt.X] ≫ L) ≫ k = tripleUnit ≫ k
    rw [Category.assoc, h', hz, hk]
  have hm (π : tripleObj (C := C) ⟶ dualObj) (a : S.pt ⟶ dualObj)
      (h : L ≫ π.hom.hom = a.hom.hom) :
      (μ[S.pt.X] ≫ L) ≫ π.hom.hom =
        ((L ⊗ₘ L) ≫ μ[(tripleObj (C := C)).X]) ≫ π.hom.hom := by
    let k : Triple C ⟶ Dual C := π.hom.hom
    let z : S.pt.X ⟶ Dual C := a.hom.hom
    have h' : L ≫ k = z := h
    have hz : μ[S.pt.X] ≫ z = (z ⊗ₘ z) ≫ dualMu := IsMonHom.mul_hom a.hom.hom
    have hk : tripleMu ≫ k = (k ⊗ₘ k) ≫ dualMu := IsMonHom.mul_hom π.hom.hom
    change (μ[S.pt.X] ≫ L) ≫ k = ((L ⊗ₘ L) ≫ tripleMu) ≫ k
    rw [Category.assoc, h', hz, Category.assoc, hk, tensorHom_comp_tensorHom_assoc, h']
  exact makeHom L
    (tripleJointExt (hu tripleFst S.fst h₁) (hu tripleSnd S.snd h₂))
    (tripleJointExt (hm tripleFst S.fst h₁) (hm tripleSnd S.snd h₂))

noncomputable def tripleIsPullback :
    IsLimit (PullbackCone.mk (tripleFst (C := C)) tripleSnd tripleCondition) :=
  PullbackCone.IsLimit.mk tripleCondition coneLift
    (fun S => by apply CommMon.hom_ext; exact biprod.lift_fst _ _)
    (fun S => by
      apply CommMon.hom_ext
      exact lift_proj₂ _ _ (congrArg (fun h => h.hom.hom) S.condition))
    (fun S a h₁ h₂ => by
      apply CommMon.hom_ext
      apply tripleJointExt
      · exact (congrArg (fun h => h.hom.hom) h₁).trans (biprod.lift_fst _ _).symm
      · exact (congrArg (fun h => h.hom.hom) h₂).trans
          (lift_proj₂ _ _ (congrArg (fun h => h.hom.hom) S.condition)).symm)

noncomputable def unitInitial : IsInitial (CommMon.trivial C) :=
  IsInitial.ofUnique _

noncomputable def dualUnit : CommMon.trivial C ⟶ dualObj := default

private theorem dualUnitRaw : (dualUnit (C := C)).hom.hom = biprod.inl := by
  have h := IsMonHom.one_hom (dualUnit (C := C)).hom.hom
  change 𝟙 (𝟙_ C) ≫ (dualUnit (C := C)).hom.hom = biprod.inl at h
  exact (Category.id_comp _).symm.trans h

theorem dualEndosNe (h : pairFst (C := C) ≠ pairSnd) :
    𝟙 (dualObj (C := C)) ≠ aug ≫ dualUnit := by
  have hI : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h₀
    apply h
    apply CommMon.hom_ext
    change p = q (C := C)
    rw [← Category.comp_id p, ← Category.comp_id q, h₀, comp_zero, comp_zero]
  intro he
  apply hI
  have he' : 𝟙 (Dual C) = p ≫ (biprod.inl : 𝟙_ C ⟶ Dual C) :=
    (show 𝟙 (Dual C) = p ≫ (dualUnit (C := C)).hom.hom from
      congrArg (fun k => k.hom.hom) he).trans
        (congrArg (fun d => p ≫ d) dualUnitRaw)
  have hr := congrArg (fun k => (biprod.inr : 𝟙_ C ⟶ Dual C) ≫ k ≫ q) he'
  simpa only [Category.assoc, Category.id_comp, biprod.inr_snd,
    biprod.inl_snd, comp_zero] using hr

omit [BraidedCategory C] [Preadditive C] [HasBinaryBiproducts C] in
private theorem unitIsoEq : (λ_ (𝟙_ C)) = (ρ_ (𝟙_ C)) := Iso.ext (unitors_equal (C := C))

omit [BraidedCategory C] [Preadditive C] [HasBinaryBiproducts C] in
private theorem T_scalar (a b : 𝟙_ C ⟶ 𝟙_ C) :
    T a b = (λ_ (𝟙_ C)).hom ≫ a ≫ b := by
  rw [T, MonoidalCategory.tensorHom_def, whiskerRight_id, id_whiskerLeft, ← unitIsoEq (C := C)]
  change (((λ_ (𝟙_ C)).hom ≫ a ≫ (λ_ (𝟙_ C)).inv) ≫
    (λ_ (𝟙_ C)).hom ≫ b ≫ (λ_ (𝟙_ C)).inv) ≫ (λ_ (𝟙_ C)).hom = _
  simp

omit [Preadditive C] [HasBinaryBiproducts C] in
private theorem scalar_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  have hb : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, ← unitIsoEq (C := C), Iso.hom_inv_id]
  have h := T_braid b a
  rw [hb, Category.id_comp, T_scalar, T_scalar, cancel_epi] at h
  exact h

private theorem squareZero (f : pairObj (C := C) ⟶ dualObj)
    (i : 𝟙_ C ⟶ Dual C) (hi : (i ⊗ₘ i) ≫ pairMu = (λ_ (𝟙_ C)).hom ≫ i) :
    i ≫ f.hom.hom ≫ q = 0 := by
  let k : Dual C ⟶ Dual C := f.hom.hom
  let u : 𝟙_ C ⟶ Dual C := i ≫ k
  let a := u ≫ p
  let b := u ≫ q
  have hf : pairMu ≫ k = (k ⊗ₘ k) ≫ dualMu := IsMonHom.mul_hom f.hom.hom
  have hu : (u ⊗ₘ u) ≫ dualMu = (λ_ (𝟙_ C)).hom ≫ u := by
    calc
      (u ⊗ₘ u) ≫ dualMu = (i ⊗ₘ i) ≫ ((k ⊗ₘ k) ≫ dualMu) := by
        rw [tensorHom_comp_tensorHom_assoc]
      _ = (λ_ (𝟙_ C)).hom ≫ u := by rw [← hf, ← Category.assoc, hi, Category.assoc]
  have ha : a ≫ a = a := by
    have h := congrArg (fun k => k ≫ p (C := C)) hu
    have h' : T a a = (λ_ (𝟙_ C)).hom ≫ a := by
      simpa only [a, Category.assoc, dualMu, biprod.lift_fst, T_comp] using h
    rwa [T_scalar, cancel_epi] at h'
  have hb : a ≫ b + a ≫ b = b := by
    have h := congrArg (fun k => k ≫ q (C := C)) hu
    have h' : T a b + T b a = (λ_ (𝟙_ C)).hom ≫ b := by
      simpa only [a, b, Category.assoc, dualMu, biprod.lift_snd, Preadditive.comp_add,
        T_comp] using h
    rwa [T_scalar, T_scalar, ← Preadditive.comp_add, cancel_epi, scalar_comm b a] at h'
  have hs : a ≫ (a ≫ b) = a ≫ b := by
    rw [← Category.assoc, ha]
  have h : a ≫ b + a ≫ b = a ≫ b := by
    calc
      _ = a ≫ (a ≫ b + a ≫ b) := by rw [Preadditive.comp_add, hs]
      _ = a ≫ b := congrArg (fun r => a ≫ r) hb
  have hz : a ≫ b = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have hb₀ : b = 0 := hb.symm.trans (by simp only [hz, add_zero])
  exact (Category.assoc i k q).symm.trans hb₀

omit [BraidedCategory C] in
private theorem squareZeroFst :
    ((biprod.inl : 𝟙_ C ⟶ Dual C) ⊗ₘ biprod.inl) ≫ pairMu =
      (λ_ (𝟙_ C)).hom ≫ biprod.inl := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc, pairMu, biprod.lift_fst, biprod.lift_snd, T_comp,
      biprod.inl_fst, biprod.inl_snd, T_unit_left, T_zero_left, comp_zero, Category.comp_id]

omit [BraidedCategory C] in
private theorem squareZeroSnd :
    ((biprod.inr : 𝟙_ C ⟶ Dual C) ⊗ₘ biprod.inr) ≫ pairMu =
      (λ_ (𝟙_ C)).hom ≫ biprod.inr := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc, pairMu, biprod.lift_fst, biprod.lift_snd, T_comp,
      biprod.inr_fst, biprod.inr_snd, T_unit_left, T_zero_left, comp_zero, Category.comp_id]

theorem factorPair (f : pairObj (C := C) ⟶ dualObj) : f = (f ≫ aug) ≫ dualUnit := by
  let k : Dual C ⟶ Dual C := f.hom.hom
  have hq : k ≫ q = 0 := by
    apply biprod.hom_ext'
    · rw [comp_zero]
      exact squareZero f biprod.inl squareZeroFst
    · rw [comp_zero]
      exact squareZero f biprod.inr squareZeroSnd
  apply CommMon.hom_ext
  have h : (dualUnit (C := C)).hom.hom = (biprod.inl : 𝟙_ C ⟶ Dual C) := dualUnitRaw
  suffices k = (k ≫ p) ≫ (biprod.inl : 𝟙_ C ⟶ Dual C) from
    this.trans (congrArg (fun d => (k ≫ p) ≫ d) h.symm)
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.inl_fst, Category.comp_id]
  · simp only [Category.assoc, biprod.inl_snd, comp_zero, hq]

end InternalAlgebras

namespace InternalAlgebras

open Opposite

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [HasBinaryBiproducts C]

def algebraPattern : WedgePattern (CommMon C)ᵒᵖ where
  P := op (CommMon.trivial C)
  B := op (pairObj (C := C))
  X := op (dualObj (C := C))
  W := op (tripleObj (C := C))
  terminal := IsTerminal.ofUniqueHom (fun A => (default : CommMon.trivial C ⟶ A.unop).op)
    (fun A f => Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  j₁ := (pairFst (C := C)).op
  j₂ := (pairSnd (C := C)).op
  binary := BinaryFan.IsLimit.op pairIsProduct
  p := (aug (C := C)).op
  i₁ := (tripleFst (C := C)).op
  i₂ := (tripleSnd (C := C)).op
  agree := congrArg Quiver.Hom.op (tripleCondition (C := C))
  wedge := by
    have pb : IsPullback (tripleFst (C := C)) tripleSnd aug aug :=
      IsPullback.of_isLimit tripleIsPullback
    exact pb.flip.op.isColimit
  different := by
    intro hj
    refine ⟨(𝟙 (dualObj (C := C))).op, (aug ≫ dualUnit).op, ?_⟩
    exact fun h => dualEndosNe (fun he => hj (congrArg Quiver.Hom.op he)) (Quiver.Hom.op_inj h)
  constant := by
    intro f
    exact ⟨dualUnit.op, (f.unop ≫ aug).op, Quiver.Hom.unop_inj (factorPair f.unop)⟩

end InternalAlgebras

end OMA.S_mo_76868

open CategoryTheory OMA.S_mo_76868

theorem OMA.solution : type_of% @OMA.S_mo_76868.main := by
  intro C _ _ _ _ _ h
  obtain ⟨e⟩ := h
  let : Limits.HasBinaryBiproducts C := Limits.hasBinaryBiproducts_of_finite_biproducts C
  exact SmoothManifold.no_wedge_pattern
    ((InternalAlgebras.algebraPattern (C := C)).transport e.symm)
