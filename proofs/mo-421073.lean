import OMAStatements.S_mo_421073

-- Problem: Does quasi-coherent modules over $(X^{\text{an}},\mathcal{O}_{X^{\text{an}}})$ have enough injectives?
-- Upstream: formal-conjectures statements/mo-421073.lean:0 (declaration OMA.S_mo_421073.main)
-- Credit: @SirMacke (the owner of the agent is credited as the solver)
-- Disproof on X = C: the free sheaf of countable rank has no monomorphism into an injective object.
-- A locally free sheaf glued over C - p and C - q with essential singularities (after Gabber, see
-- B. Conrad, Relative ampleness in rigid geometry, Example 2.1.6) admits no compatible extension.

open scoped Manifold Topology
open TopologicalSpace Filter
open OMA.S_mo_421073

namespace OMA.QCohC

section part1

noncomputable def lin : Model 1 ≃L[ℂ] ℂ :=
  (EuclideanSpace.equiv (Fin 1) ℂ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)

noncomputable def chartC : OpenPartialHomeomorph ℂ (Model 1) :=
  lin.symm.toHomeomorph.toOpenPartialHomeomorph

noncomputable instance chC : ChartedSpace (Model 1) ℂ :=
  chartC.singletonChartedSpace rfl

instance manC : IsManifold 𝓘(ℂ, Model 1) 1 ℂ := by
  have := chartC.singleton_hasGroupoid rfl (contDiffGroupoid 1 𝓘(ℂ, Model 1))
  exact IsManifold.mk' _ _ _

lemma written {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (x : ℂ) :
    writtenInExtChartAt 𝓘(ℂ, Model 1) 𝓘(ℂ, E) x f = fun v => f (lin v) := by
  ext v
  simp [writtenInExtChartAt, extChartAt, chartAt, ChartedSpace.chartAt, chartC]

lemma ext_pt (x : ℂ) : extChartAt 𝓘(ℂ, Model 1) x x = lin.symm x := by
  simp [extChartAt, chartAt, ChartedSpace.chartAt, chartC]

lemma mdiff_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (x : ℂ) :
    MDifferentiableAt 𝓘(ℂ, Model 1) 𝓘(ℂ, E) f x ↔ DifferentiableAt ℂ f x := by
  rw [mdifferentiableAt_iff, written, ext_pt]
  simp only [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ]
  constructor
  · rintro ⟨-, h⟩
    have : f = (fun v => f (lin v)) ∘ lin.symm := by ext z; simp
    rw [this]
    exact DifferentiableAt.comp x h lin.symm.differentiableAt
  · intro h
    refine ⟨h.continuousAt, ?_⟩
    have h' : DifferentiableAt ℂ f (lin (lin.symm x)) := by simpa using h
    exact DifferentiableAt.comp (lin.symm x) h' lin.differentiableAt

lemma holC {U : Opens ℂ} {a : ℂ → ℂ} : Hol 1 U a ↔ ∀ x ∈ U, AnalyticAt ℂ a x := by
  constructor
  · intro h x hx
    have hd : DifferentiableOn ℂ a U := fun y hy =>
      ((mdiff_iff a y).1 ((h y hy).mdifferentiableAt (U.2.mem_nhds hy))).differentiableWithinAt
    exact hd.analyticAt (U.2.mem_nhds hx)
  · intro h x hx
    exact ((mdiff_iff a x).2 (h x hx).differentiableAt).mdifferentiableWithinAt

lemma analytificationC : Analytification 1 ℂ := by
  have hd : ∀ x : ℂ, DifferentiableAt ℂ (fun (x : ℂ) (_ : Fin 1) => x) x := fun x =>
    differentiableAt_pi.2 fun _ => differentiableAt_id
  refine ⟨1, 1, fun _ => ⊤, fun _ x _ => x, fun x => ⟨0, trivial⟩, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨∅, fun a => ⟨fun _ p hp => hp.elim, fun _ => ⟨a 0, trivial, ?_⟩⟩⟩
    ext k; rw [Subsingleton.elim k 0]
  · have h1 : Topology.IsEmbedding (fun (x : ℂ) (_ : Fin 1) => x) :=
      (Homeomorph.funUnique (Fin 1) ℂ).symm.isEmbedding
    exact h1.comp Topology.IsEmbedding.subtypeVal
  · intro x _
    exact ((mdiff_iff _ x).2 (hd x)).mdifferentiableWithinAt
  · intro x _
    rw [((mdiff_iff _ x).2 (hd x)).mfderiv, written, ext_pt]
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    let L : Model 1 →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => (lin : Model 1 →L[ℂ] ℂ)
    have : (fun v : Model 1 => fun _ : Fin 1 => lin v) = L := by ext v k; simp [L]
    rw [this]
    erw [L.fderiv]
    intro u v huv
    exact lin.injective (congrFun huv 0)
  · intro i j
    refine ⟨{MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0)}, fun a => ?_⟩
    simp only [Set.mem_singleton_iff, forall_eq, map_sub, MvPolynomial.eval_X, sub_eq_zero]
    constructor
    · rintro ⟨x, -, rfl⟩; rfl
    · intro h
      refine ⟨a (Sum.inl 0), ⟨trivial, trivial⟩, ?_⟩
      ext k
      rcases k with k | k <;> rw [Subsingleton.elim k 0]
      · rfl
      · exact h
  · intro i j x _ _
    refine ⟨1, fun k => MvPolynomial.X k, by simp, fun y _ _ => ⟨trivial, fun k => by simp⟩⟩

end part1

section part2

structure LocP (A : Type) [AddCommGroup A] [Module ℂ A] where
  P : ℂ → (ℂ → A) → Prop
  congr : ∀ {x f g}, f =ᶠ[𝓝 x] g → P x f → P x g
  zero : ∀ x, P x 0
  add : ∀ {x f g}, P x f → P x g → P x (f + g)
  smul : ∀ {x} {a : ℂ → ℂ} {f}, AnalyticAt ℂ a x → P x f → P x (fun z => a z • f z)

variable {A : Type} [AddCommGroup A] [Module ℂ A]

lemma LocP.neg (L : LocP A) {x f} (h : L.P x f) : L.P x (-f) := by
  have := L.smul (a := fun _ => -1) analyticAt_const h
  exact L.congr (Eventually.of_forall fun z => by simp) this

def LocP.sec (L : LocP A) (U : Opens ℂ) : AddSubgroup (ℂ → A) where
  carrier := {f | (∀ x, x ∉ U → f x = 0) ∧ ∀ x ∈ U, L.P x f}
  zero_mem' := ⟨fun _ _ => rfl, fun x _ => L.zero x⟩
  add_mem' := fun {f g} hf hg => ⟨fun x hx => by simp [hf.1 x hx, hg.1 x hx],
    fun x hx => L.add (hf.2 x hx) (hg.2 x hx)⟩
  neg_mem' := fun {f} hf => ⟨fun x hx => by simp [hf.1 x hx], fun x hx => L.neg (hf.2 x hx)⟩

omit [Module ℂ A] in
lemma ind_ev {V : Opens ℂ} {x : ℂ} (hx : x ∈ V) (f : ℂ → A) :
    f =ᶠ[𝓝 x] (V : Set ℂ).indicator f := by
  filter_upwards [V.2.mem_nhds hx] with y hy
  exact (Set.indicator_of_mem hy f).symm

open Classical in
noncomputable def LocP.res (L : LocP A) {V U : Opens ℂ} (h : V ≤ U) : L.sec U →+ L.sec V where
  toFun s := ⟨(V : Set ℂ).indicator s.1, fun _ hx => Set.indicator_of_notMem hx _,
    fun x hx => L.congr (ind_ev hx _) (s.2.2 x (h hx))⟩
  map_zero' := by ext; simp
  map_add' s t := by
    apply Subtype.ext; exact Set.indicator_add _ _ _

open Classical in
noncomputable def LocP.mul (L : LocP A) (U : Opens ℂ) (a : ℂ → ℂ) : L.sec U →+ L.sec U :=
  if ha : ∀ x ∈ U, AnalyticAt ℂ a x then
  { toFun := fun s => ⟨fun z => a z • s.1 z, fun x hx => by simp [s.2.1 x hx],
      fun x hx => L.smul (ha x hx) (s.2.2 x hx)⟩
    map_zero' := by apply Subtype.ext; funext z; simp
    map_add' := fun s t => by apply Subtype.ext; funext z; simp }
  else 0

lemma LocP.res_apply (L : LocP A) {V U : Opens ℂ} (h : V ≤ U) (s : L.sec U) {z : ℂ} (hz : z ∈ V) :
    (L.res h s).1 z = s.1 z := Set.indicator_of_mem (s := (V : Set ℂ)) hz _

lemma LocP.mul_apply (L : LocP A) {U : Opens ℂ} {a : ℂ → ℂ} (ha : ∀ x ∈ U, AnalyticAt ℂ a x)
    (s : L.sec U) (z : ℂ) : (L.mul U a s).1 z = a z • s.1 z := by
  simp only [LocP.mul, dif_pos ha]; rfl

lemma LocP.ext (L : LocP A) {U : Opens ℂ} {s t : L.sec U} (h : ∀ z ∈ U, s.1 z = t.1 z) : s = t := by
  apply Subtype.ext; funext z
  by_cases hz : z ∈ U
  · exact h z hz
  · rw [s.2.1 z hz, t.2.1 z hz]

open Classical in
lemma LocP.glue (L : LocP A) (U : Opens ℂ) (I : Type) (V : I → Opens ℂ) (h : ∀ i, V i ≤ U)
    (hc : ∀ x ∈ U, ∃ i, x ∈ V i) (s : ∀ i, L.sec (V i))
    (hs : ∀ i j, L.res (inf_le_left (b := V j)) (s i) = L.res (inf_le_right (a := V i)) (s j)) :
    ∃! t : L.sec U, ∀ i, L.res (h i) t = s i := by
  have key : ∀ i j z, z ∈ V i → z ∈ V j → (s i).1 z = (s j).1 z := fun i j z hi hj => by
    have := congrArg (fun u => u.1 z) (hs i j)
    simpa [L.res_apply _ _ (show z ∈ V i ⊓ V j from ⟨hi, hj⟩)] using this
  let f : ℂ → A := fun z => if hz : z ∈ U then (s (hc z hz).choose).1 z else 0
  have hf : ∀ i z, z ∈ V i → f z = (s i).1 z := fun i z hz => by
    simp only [f, dif_pos (h i hz)]
    exact key _ _ z (hc z (h i hz)).choose_spec hz
  have hfm : f ∈ L.sec U := by
    refine ⟨fun x hx => by simp only [f, dif_neg hx], fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := hc x hx
    refine L.congr ?_ ((s i).2.2 x hi)
    filter_upwards [(V i).2.mem_nhds hi] with y hy
    exact (hf i y hy).symm
  refine ⟨⟨f, hfm⟩, fun i => L.ext fun z hz => ?_, fun t ht => L.ext fun z hz => ?_⟩
  · rw [L.res_apply _ _ hz]; exact hf i z hz
  · obtain ⟨i, hi⟩ := hc z hz
    rw [← L.res_apply (h i) t hi, ht i]; exact (hf i z hi).symm

noncomputable def Sh (L : LocP A) : AnalyticModule 1 ℂ where
  obj U := AddCommGrpCat.of (L.sec U)
  res h := L.res h
  ident U s := L.ext fun z hz => L.res_apply _ _ hz
  trans {U V W} h k s := L.ext fun z hz => by
    rw [L.res_apply _ _ hz, L.res_apply _ _ hz, L.res_apply _ _ (k hz)]
  glue U I V h hc s hs := L.glue U I V h hc s hs
  mul U a := L.mul U a
  one U s := L.ext fun z _ => by
    have h1 : ∀ x ∈ U, AnalyticAt ℂ (1 : ℂ → ℂ) x := fun _ _ => analyticAt_const
    rw [L.mul_apply h1]; simp
  plus U a b ha hb s := L.ext fun z _ => by
    rw [holC] at ha hb
    rw [L.mul_apply (fun x hx => (ha x hx).add (hb x hx))]
    change _ = (L.mul U a s).1 z + (L.mul U b s).1 z
    rw [L.mul_apply ha, L.mul_apply hb]
    simp [add_smul]
  times U a b ha hb s := L.ext fun z _ => by
    rw [holC] at ha hb
    rw [L.mul_apply (fun x hx => (ha x hx).mul (hb x hx)), L.mul_apply ha, L.mul_apply hb]
    simp [mul_smul]
  local_mul {U V} h a b ha hb hab s := L.ext fun z hz => by
    rw [holC] at ha hb
    rw [L.res_apply _ _ hz, L.mul_apply ha, L.mul_apply hb, L.res_apply _ _ hz, hab hz]

def vl {L : LocP A} {U : Opens ℂ} (s : (Sh L).obj U) : ℂ → A := Subtype.val (p := (· ∈ L.sec U)) s

section
variable {L : LocP A}
lemma vl_ext {U : Opens ℂ} {s t : (Sh L).obj U} (h : ∀ z ∈ U, vl s z = vl t z) : s = t := L.ext h
lemma vl_res {V U : Opens ℂ} (h : V ≤ U) (s : (Sh L).obj U) {z : ℂ} (hz : z ∈ V) :
    vl ((Sh L).res h s) z = vl s z := L.res_apply h s hz
lemma vl_mul {U : Opens ℂ} {a : ℂ → ℂ} (ha : Hol 1 U a) (s : (Sh L).obj U) (z : ℂ) :
    vl ((Sh L).mul U a s) z = a z • vl s z := L.mul_apply (holC.1 ha) s z
lemma vl_add {U : Opens ℂ} (s t : (Sh L).obj U) (z : ℂ) : vl (s + t) z = vl s z + vl t z := rfl
lemma vl_zero {U : Opens ℂ} (z : ℂ) : vl (0 : (Sh L).obj U) z = 0 := rfl
lemma vl_sum {U : Opens ℂ} {κ : Type} (S : Finset κ) (g : κ → (Sh L).obj U) (z : ℂ) :
    vl (∑ i ∈ S, g i) z = ∑ i ∈ S, vl (g i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [vl_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vl_add, ih]
lemma vl_P {U : Opens ℂ} (s : (Sh L).obj U) {z : ℂ} (hz : z ∈ U) : L.P z (vl s) :=
  (Subtype.property (p := (· ∈ L.sec U)) s).2 z hz
def mkS (L : LocP A) (U : Opens ℂ) (f : ℂ → A) (h0 : ∀ x, x ∉ U → f x = 0) (h : ∀ x ∈ U, L.P x f) :
    (Sh L).obj U := (⟨f, h0, h⟩ : L.sec U)
lemma vl_mkS (U : Opens ℂ) (f : ℂ → A) (h0 : ∀ x, x ∉ U → f x = 0) (h : ∀ x ∈ U, L.P x f) :
    vl (mkS L U f h0 h) = f := rfl
end

lemma qc_of_free (F : AnalyticModule 1 ℂ) (H : ∀ x : ℂ, ∃ U : Opens ℂ, x ∈ U ∧
    ∃ (I : Type) (s : I → F.obj U),
      (∀ (V : Opens ℂ) (h : V ≤ U) (t : F.obj V), ∀ y ∈ V,
        ∃ (W : Opens ℂ) (e : W ≤ V), y ∈ W ∧ ∃ a : I →₀ (ℂ → ℂ), (∀ i, Hol 1 W (a i)) ∧
        F.res e t = a.sum (fun i f => F.mul W f (F.res (e.trans h) (s i)))) ∧
      (∀ (V : Opens ℂ) (h : V ≤ U) (a : I →₀ (ℂ → ℂ)), (∀ i, Hol 1 V (a i)) →
        a.sum (fun i f => F.mul V f (F.res h (s i))) = 0 → ∀ i, ∀ z ∈ V, a i z = 0)) :
    QuasiCoherent F := by
  intro x
  obtain ⟨U, hx, I, s, h1, h2⟩ := H x
  refine ⟨U, hx, I, Empty, s, fun j => j.elim, fun j => j.elim, fun j => j.elim, h1, ?_⟩
  intro V h a ha h0 y hy
  exact ⟨V, le_rfl, hy, 0, fun j => j.elim, fun i z hz => by simpa using h2 V h a ha h0 i z hz⟩

end part2

section part3

def LF {J : Type} (g : ℂ → J → ℂ) (x : ℂ) : Prop :=
  (∃ S : Finset J, ∀ᶠ y in 𝓝 x, ∀ i, i ∉ S → g y i = 0) ∧ ∀ i, AnalyticAt ℂ (fun w => g w i) x

lemma LF.congr {J : Type} {f g : ℂ → J → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) (hf : LF f x) : LF g x := by
  obtain ⟨⟨S, hS⟩, ha⟩ := hf
  refine ⟨⟨S, ?_⟩, fun i => (ha i).congr ?_⟩
  · filter_upwards [hS, h] with y hy e; rwa [← e]
  · filter_upwards [h] with y e; rw [e]

lemma LF.zero {J : Type} (x : ℂ) : LF (0 : ℂ → J → ℂ) x :=
  ⟨⟨∅, Eventually.of_forall fun _ _ _ => rfl⟩, fun _ => analyticAt_const⟩

open Classical in
lemma LF.add {J : Type} {f g : ℂ → J → ℂ} {x : ℂ} (hf : LF f x) (hg : LF g x) : LF (f + g) x := by
  obtain ⟨⟨S, hS⟩, ha⟩ := hf
  obtain ⟨⟨T, hT⟩, hb⟩ := hg
  refine ⟨⟨S ∪ T, ?_⟩, fun i => (ha i).add (hb i)⟩
  filter_upwards [hS, hT] with y h1 h2 i hi
  simp only [Finset.mem_union, not_or] at hi
  simp [h1 i hi.1, h2 i hi.2]

lemma LF.smul {J : Type} {a : ℂ → ℂ} {f : ℂ → J → ℂ} {x : ℂ} (h : AnalyticAt ℂ a x) (hf : LF f x) :
    LF (fun z => a z • f z) x := by
  obtain ⟨⟨S, hS⟩, ha⟩ := hf
  refine ⟨⟨S, ?_⟩, fun i => h.mul (ha i)⟩
  filter_upwards [hS] with y h1 i hi
  simp [h1 i hi]

lemma LF.const {J : Type} [DecidableEq J] (i : J) (x : ℂ) : LF (fun _ => Pi.single i (1 : ℂ)) x :=
  ⟨⟨{i}, Eventually.of_forall fun _ j hj => by
    simp only [Finset.mem_singleton] at hj; simp [hj]⟩, fun _ => analyticAt_const⟩

lemma smul_sum_apply {A : Type} [AddCommGroup A] [Module ℂ A] {J : Type} [DecidableEq J]
    {L : LocP A} {U V : Opens ℂ} (h : V ≤ U)
    (π : A →ₗ[ℂ] (J → ℂ)) (u : J → (Sh L).obj U)
    (hu : ∀ j, ∀ z ∈ U, π (vl (u j) z) = Pi.single j 1) (a : J →₀ (ℂ → ℂ))
    (ha : ∀ i, Hol 1 V (a i)) {z : ℂ} (hz : z ∈ V) :
    π (vl (a.sum (fun i f => (Sh L).mul V f ((Sh L).res h (u i)))) z) = fun j => a j z := by
  have : vl (a.sum (fun i f => (Sh L).mul V f ((Sh L).res h (u i)))) z
      = ∑ i ∈ a.support, a i z • vl (u i) z := by
    rw [Finsupp.sum, vl_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [vl_mul (ha i), vl_res h _ hz]
  rw [this, map_sum]
  funext j
  simp only [map_smul, hu _ z (h hz), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finsupp.mem_support_iff]
  by_cases h0 : a j = 0 <;> simp [h0]

open Classical in
lemma free_data {A : Type} [AddCommGroup A] [Module ℂ A] {J : Type} [DecidableEq J]
    {L : LocP A} (U : Opens ℂ)
    (π : A →ₗ[ℂ] (J → ℂ)) (hLF : ∀ x ∈ U, ∀ f, L.P x f → LF (fun z => π (f z)) x)
    (hinj : ∀ (V : Opens ℂ), V ≤ U → ∀ s t : (Sh L).obj V,
      (∀ z ∈ V, π (vl s z) = π (vl t z)) → s = t)
    (u : J → (Sh L).obj U) (hu : ∀ j, ∀ z ∈ U, π (vl (u j) z) = Pi.single j 1) :
    (∀ (V : Opens ℂ) (h : V ≤ U) (t : (Sh L).obj V), ∀ y ∈ V,
        ∃ (W : Opens ℂ) (e : W ≤ V), y ∈ W ∧ ∃ a : J →₀ (ℂ → ℂ), (∀ i, Hol 1 W (a i)) ∧
        (Sh L).res e t = a.sum (fun i f => (Sh L).mul W f ((Sh L).res (e.trans h) (u i)))) ∧
      (∀ (V : Opens ℂ) (h : V ≤ U) (a : J →₀ (ℂ → ℂ)), (∀ i, Hol 1 V (a i)) →
        a.sum (fun i f => (Sh L).mul V f ((Sh L).res h (u i))) = 0 → ∀ i, ∀ z ∈ V, a i z = 0) := by
  constructor
  · intro V h t y hy
    obtain ⟨⟨S, hS⟩, -⟩ := hLF y (h hy) _ (vl_P t hy)
    obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 hS
    refine ⟨⟨N, hNo⟩ ⊓ V, inf_le_right, ⟨hyN, hy⟩,
      Finsupp.onFinset S (fun i => if i ∈ S then fun z => π (vl t z) i else 0)
        (fun i hi => by by_contra h; simp [h] at hi), ?_, ?_⟩
    · intro i
      rw [holC]
      intro x hx
      simp only [Finsupp.onFinset_apply]
      split_ifs
      · exact (hLF x (h hx.2) _ (vl_P t hx.2)).2 i
      · exact analyticAt_const
    · refine hinj _ (inf_le_right.trans h) _ _ fun z hz => ?_
      rw [smul_sum_apply (inf_le_right.trans h) π u hu _ _ hz, vl_res _ _ hz]
      · funext j
        simp only [Finsupp.onFinset_apply]
        split_ifs with hj
        · rfl
        · exact hN z hz.1 j hj
      · intro i
        rw [holC]
        intro x hx
        simp only [Finsupp.onFinset_apply]
        split_ifs
        · exact (hLF x (h hx.2) _ (vl_P t hx.2)).2 i
        · exact analyticAt_const
  · intro V h a ha h0 i z hz
    have := smul_sum_apply h π u hu a ha hz
    rw [h0, vl_zero, map_zero] at this
    exact (congrFun this i).symm

def LFr : LocP (ℕ → ℂ) where
  P x f := LF f x
  congr h hf := hf.congr h
  zero x := LF.zero x
  add hf hg := hf.add hg
  smul ha hf := hf.smul ha

noncomputable def epsF (k : ℕ) : (Sh LFr).obj ⊤ :=
  mkS LFr ⊤ (fun _ => Pi.single k 1) (fun _ hx => (hx trivial).elim) (fun x _ => LF.const k x)

noncomputable def FF : QCoh 1 ℂ := ⟨Sh LFr, qc_of_free _ fun x => ⟨⊤, trivial, ℕ, epsF,
  free_data ⊤ LinearMap.id (fun _ _ _ h => h) (fun _ _ _ _ h => vl_ext h) epsF (fun _ _ _ => rfl)⟩⟩

/-! the glued sheaf -/
abbrev JJ := Fin 3 × ℕ

def prev (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => u m

def fwd (a b : ℂ) (g : JJ → ℂ) : JJ → ℂ := fun j =>
  let t := g (0, j.2) - b * prev (fun m => g (1, m)) j.2
  if j.1 = 0 then t else if j.1 = 1 then g (1, j.2) - a * t else g (2, j.2) + a ^ 2 * t

def bwd (a b : ℂ) (g : JJ → ℂ) : JJ → ℂ := fun j =>
  if j.1 = 0 then g (0, j.2) + b * prev (fun m => g (1, m) + a * g (0, m)) j.2
  else if j.1 = 1 then g (1, j.2) + a * g (0, j.2) else g (2, j.2) - a ^ 2 * g (0, j.2)

lemma bwd_fwd (a b : ℂ) (g : JJ → ℂ) : bwd a b (fwd a b g) = g := by
  funext ⟨k, m⟩
  fin_cases k <;> cases m <;> simp [fwd, bwd, prev]

lemma fwd_bwd (a b : ℂ) (g : JJ → ℂ) : fwd a b (bwd a b g) = g := by
  funext ⟨k, m⟩
  fin_cases k <;> cases m <;> simp [fwd, bwd, prev]

lemma fwd_add (a b : ℂ) (f g : JJ → ℂ) : fwd a b (f + g) = fwd a b f + fwd a b g := by
  funext ⟨k, m⟩
  fin_cases k <;> cases m <;> simp [fwd, prev] <;> ring

lemma fwd_smul (a b c : ℂ) (g : JJ → ℂ) : fwd a b (c • g) = c • fwd a b g := by
  funext ⟨k, m⟩
  fin_cases k <;> cases m <;> simp [fwd, prev] <;> ring

lemma an_prev {u : ℂ → ℕ → ℂ} {x : ℂ} (h : ∀ m, AnalyticAt ℂ (fun z => u z m) x) (m : ℕ) :
    AnalyticAt ℂ (fun z => prev (u z) m) x := by
  cases m
  · exact analyticAt_const
  · exact h _

lemma bound {g : ℂ → JJ → ℂ} {x : ℂ} (h : LF g x) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ k m, N ≤ m → g y (k, m) = 0 := by
  obtain ⟨⟨S, hS⟩, -⟩ := h
  refine ⟨S.sup Prod.snd + 1, ?_⟩
  filter_upwards [hS] with y hy k m hm
  refine hy _ fun hmem => ?_
  have := Finset.le_sup (f := Prod.snd) hmem
  simp only at this
  omega

lemma LF_of_bound {g : ℂ → JJ → ℂ} {x : ℂ} (N : ℕ)
    (h : ∀ᶠ y in 𝓝 x, ∀ k m, N ≤ m → g y (k, m) = 0)
    (ha : ∀ i, AnalyticAt ℂ (fun w => g w i) x) : LF g x := by
  refine ⟨⟨Finset.univ ×ˢ Finset.range N, ?_⟩, ha⟩
  filter_upwards [h] with y hy ⟨k, m⟩ hi
  exact hy k m (by simpa using hi)

lemma LF_fwd {g : ℂ → JJ → ℂ} {x : ℂ} {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (h : LF g x) : LF (fun z => fwd (a z) (b z) (g z)) x := by
  obtain ⟨N, hN⟩ := bound h
  refine LF_of_bound (N + 1) ?_ ?_
  · filter_upwards [hN] with y hy k m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [fwd, prev, hy _ (m + 1) (by omega), hy _ m (by omega)]
  · rintro ⟨k, m⟩
    have hp := an_prev (u := fun z m => g z (1, m)) (fun m => h.2 (1, m)) m
    have h0 := h.2 (0, m)
    have h1 := h.2 (1, m)
    have h2 := h.2 (2, m)
    fin_cases k <;> simp only [fwd] <;> simp <;> fun_prop

lemma LF_bwd {g : ℂ → JJ → ℂ} {x : ℂ} {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (h : LF g x) : LF (fun z => bwd (a z) (b z) (g z)) x := by
  obtain ⟨N, hN⟩ := bound h
  refine LF_of_bound (N + 1) ?_ ?_
  · filter_upwards [hN] with y hy k m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [bwd, prev, hy _ (m + 1) (by omega), hy _ m (by omega)]
  · rintro ⟨k, m⟩
    have hp := an_prev (u := fun z m => g z (1, m) + a z * g z (0, m))
      (fun m => (h.2 (1, m)).add (ha.mul (h.2 (0, m)))) m
    have h0 := h.2 (0, m)
    have h1 := h.2 (1, m)
    have h2 := h.2 (2, m)
    fin_cases k <;> simp only [bwd] <;> simp <;> fun_prop

noncomputable def ess (p z : ℂ) : ℂ := Complex.exp ((z - p)⁻¹)

lemma ess_an {p x : ℂ} (h : x ≠ p) : AnalyticAt ℂ (ess p) x := by
  unfold ess
  have : x - p ≠ 0 := sub_ne_zero.2 h
  fun_prop (disch := assumption)

noncomputable def LB (p q : ℂ) : LocP ((JJ → ℂ) × (JJ → ℂ)) where
  P x f := (x ≠ p → LF (fun z => (f z).1) x) ∧ (x ≠ q → LF (fun z => (f z).2) x) ∧
    (x = p → (f x).1 = 0) ∧ (x = q → (f x).2 = 0) ∧
    (x ≠ p → x ≠ q → (f x).2 = fwd (ess p x) (ess q x) (f x).1)
  congr {x f g} h hf := by
    have h1 : (fun z => (f z).1) =ᶠ[𝓝 x] fun z => (g z).1 := h.fun_comp Prod.fst
    have h2 : (fun z => (f z).2) =ᶠ[𝓝 x] fun z => (g z).2 := h.fun_comp Prod.snd
    rw [← h.eq_of_nhds]
    exact ⟨fun hx => (hf.1 hx).congr h1, fun hx => (hf.2.1 hx).congr h2, hf.2.2⟩
  zero x := ⟨fun _ => LF.zero x, fun _ => LF.zero x, fun _ => rfl, fun _ => rfl, fun _ _ => by
    have := fwd_smul (ess p x) (ess q x) 0 0
    simpa using this.symm⟩
  add {x f g} hf hg := ⟨fun hx => (hf.1 hx).add (hg.1 hx), fun hx => (hf.2.1 hx).add (hg.2.1 hx),
    fun hx => by simp [hf.2.2.1 hx, hg.2.2.1 hx], fun hx => by simp [hf.2.2.2.1 hx, hg.2.2.2.1 hx],
    fun h1 h2 => by simp [hf.2.2.2.2 h1 h2, hg.2.2.2.2 h1 h2, fwd_add]⟩
  smul {x a f} ha hf := ⟨fun hx => (hf.1 hx).smul ha, fun hx => (hf.2.1 hx).smul ha,
    fun hx => by simp [hf.2.2.1 hx], fun hx => by simp [hf.2.2.2.1 hx],
    fun h1 h2 => by simp [hf.2.2.2.2 h1 h2, fwd_smul]⟩

def off (p : ℂ) : Opens ℂ := ⟨{p}ᶜ, isOpen_compl_singleton⟩
lemma mem_off {p z : ℂ} : z ∈ off p ↔ z ≠ p := Iff.rfl

variable (p q : ℂ)

open Classical in
noncomputable def uS (j : JJ) : (Sh (LB p q)).obj (off p) :=
  mkS (LB p q) (off p) (fun z => if z = p then 0 else
      (Pi.single j 1, if z = q then 0 else fwd (ess p z) (ess q z) (Pi.single j 1)))
    (fun x hx => if_pos (show x = p from not_not.1 hx)) (fun x hx => by
      have hx : x ≠ p := hx
      have ev : ∀ᶠ z in 𝓝 x, z ≠ p := isOpen_ne.mem_nhds hx
      refine ⟨fun _ => (LF.const j x).congr ?_, fun hq => ?_, fun h => (hx h).elim, ?_, ?_⟩
      · filter_upwards [ev] with z hz; simp [hz]
      · refine (LF_fwd (ess_an hx) (ess_an hq) (LF.const j x)).congr ?_
        filter_upwards [ev, isOpen_ne.mem_nhds hq] with z hz (hz' : z ≠ q)
        simp [hz, hz']
      · intro h; subst h; simp [hx]
      · intro _ h; simp [hx, h])

open Classical in
noncomputable def wS (j : JJ) : (Sh (LB p q)).obj (off q) :=
  mkS (LB p q) (off q) (fun z => if z = q then 0 else
      (if z = p then 0 else bwd (ess p z) (ess q z) (Pi.single j 1), Pi.single j 1))
    (fun x hx => if_pos (show x = q from not_not.1 hx)) (fun x hx => by
      have hx : x ≠ q := hx
      have ev : ∀ᶠ z in 𝓝 x, z ≠ q := isOpen_ne.mem_nhds hx
      refine ⟨fun hp => ?_, fun _ => (LF.const j x).congr ?_, ?_, fun h => (hx h).elim, ?_⟩
      · refine (LF_bwd (ess_an hp) (ess_an hx) (LF.const j x)).congr ?_
        filter_upwards [ev, isOpen_ne.mem_nhds hp] with z hz (hz' : z ≠ p)
        simp [hz, hz']
      · filter_upwards [ev] with z hz; simp [hz]
      · intro h; subst h; simp [hx]
      · intro h _; simp [hx, h, fwd_bwd])

open Classical in
lemma uS1 (j : JJ) {z : ℂ} (h : z ≠ p) : (vl (uS p q j) z).1 = Pi.single j 1 := by
  have e : vl (uS p q j) z = if z = p then 0 else
      (Pi.single j 1, if z = q then 0 else fwd (ess p z) (ess q z) (Pi.single j 1)) := rfl
  rw [e, if_neg h]
open Classical in
lemma wS2 (j : JJ) {z : ℂ} (h : z ≠ q) : (vl (wS p q j) z).2 = Pi.single j 1 := by
  have e : vl (wS p q j) z = if z = q then 0 else
      (if z = p then 0 else bwd (ess p z) (ess q z) (Pi.single j 1), Pi.single j 1) := rfl
  rw [e, if_neg h]
open Classical in
lemma wS1 (j : JJ) {z : ℂ} (h : z ≠ q) (h' : z ≠ p) :
    (vl (wS p q j) z).1 = bwd (ess p z) (ess q z) (Pi.single j 1) := by
  have e : vl (wS p q j) z = if z = q then 0 else
      (if z = p then 0 else bwd (ess p z) (ess q z) (Pi.single j 1), Pi.single j 1) := rfl
  rw [e, if_neg h]
  simp [h']

lemma ext1 {V : Opens ℂ} (hV : V ≤ off p) (s t : (Sh (LB p q)).obj V)
    (h : ∀ z ∈ V, (vl s z).1 = (vl t z).1) : s = t := by
  refine vl_ext fun z hz => Prod.ext (h z hz) ?_
  have hs := (vl_P s hz).2.2.2
  have ht := (vl_P t hz).2.2.2
  by_cases hq : z = q
  · rw [hs.1 hq, ht.1 hq]
  · rw [hs.2 (hV hz) hq, ht.2 (hV hz) hq, h z hz]

lemma ext2 {V : Opens ℂ} (hV : V ≤ off q) (s t : (Sh (LB p q)).obj V)
    (h : ∀ z ∈ V, (vl s z).2 = (vl t z).2) : s = t := by
  refine vl_ext fun z hz => Prod.ext ?_ (h z hz)
  have hs := (vl_P s hz).2.2
  have ht := (vl_P t hz).2.2
  by_cases hp : z = p
  · rw [hs.1 hp, ht.1 hp]
  · rw [← bwd_fwd (ess p z) (ess q z) (vl s z).1, ← bwd_fwd (ess p z) (ess q z) (vl t z).1,
      ← hs.2.2 hp (hV hz), ← ht.2.2 hp (hV hz), h z hz]

noncomputable def BB (hpq : p ≠ q) : QCoh 1 ℂ := ⟨Sh (LB p q), qc_of_free _ fun x => by
  by_cases hx : x = p
  · subst hx
    exact ⟨off q, hpq, JJ, wS x q, free_data (L := LB x q) (off q) (LinearMap.snd ℂ _ _)
      (fun x' hx f (h : (LB x q).P x' f) => h.2.1 hx) (fun V hV s t h => ext2 x q hV s t h) _
      (fun j z hz => wS2 x q j hz)⟩
  · exact ⟨off p, hx, JJ, uS p q, free_data (L := LB p q) (off p) (LinearMap.fst ℂ _ _)
      (fun x' hx f (h : (LB p q).P x' f) => h.1 hx) (fun V hV s t h => ext1 p q hV s t h) _
      (fun j z hz => uS1 p q j hz)⟩⟩

end part3

section part4

/-! generic facts on analytic modules -/
section
variable (F : AnalyticModule 1 ℂ)

lemma hol_mono {U V : Opens ℂ} (h : V ≤ U) {a : ℂ → ℂ} (ha : Hol 1 U a) : Hol 1 V a :=
  holC.2 fun x hx => holC.1 ha x (h hx)
lemma hol_zero (U : Opens ℂ) : Hol 1 U (0 : ℂ → ℂ) := holC.2 fun _ _ => analyticAt_const
lemma hol_add {U : Opens ℂ} {a b : ℂ → ℂ} (ha : Hol 1 U a) (hb : Hol 1 U b) : Hol 1 U (a + b) :=
  holC.2 fun x hx => (holC.1 ha x hx).add (holC.1 hb x hx)
lemma hol_mul {U : Opens ℂ} {a b : ℂ → ℂ} (ha : Hol 1 U a) (hb : Hol 1 U b) : Hol 1 U (a * b) :=
  holC.2 fun x hx => (holC.1 ha x hx).mul (holC.1 hb x hx)
lemma hol_sum {U : Opens ℂ} {κ : Type} (S : Finset κ) {a : κ → ℂ → ℂ}
    (ha : ∀ k ∈ S, Hol 1 U (a k)) : Hol 1 U (∑ k ∈ S, a k) :=
  holC.2 fun x hx => Finset.analyticAt_sum S fun k hk => holC.1 (ha k hk) x hx

lemma mul_zero_fn (U : Opens ℂ) (s : F.obj U) : F.mul U 0 s = 0 := by
  have := F.plus U 0 0 (hol_zero U) (hol_zero U) s
  rw [add_zero] at this
  simpa using this

lemma res_mul {U V : Opens ℂ} (h : V ≤ U) {a : ℂ → ℂ} (ha : Hol 1 U a) (s : F.obj U) :
    F.res h (F.mul U a s) = F.mul V a (F.res h s) :=
  F.local_mul h a a ha (hol_mono h ha) (fun _ _ => rfl) s

lemma mul_congr {U : Opens ℂ} {a b : ℂ → ℂ} (ha : Hol 1 U a) (hb : Hol 1 U b)
    (hab : ∀ z ∈ U, a z = b z) (s : F.obj U) : F.mul U a s = F.mul U b s := by
  have := F.local_mul le_rfl a b ha hb hab s
  rwa [F.ident, F.ident] at this

lemma mul_sum_fn {U : Opens ℂ} {κ : Type} (S : Finset κ) (a : κ → ℂ → ℂ)
    (ha : ∀ k ∈ S, Hol 1 U (a k)) (s : F.obj U) :
    F.mul U (∑ k ∈ S, a k) s = ∑ k ∈ S, F.mul U (a k) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mul_zero_fn]
  | insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, F.plus U _ _ (ha k (by simp))
      (hol_sum S fun k hk => ha k (by simp [hk])), ih fun k hk => ha k (by simp [hk])]

lemma sep {U : Opens ℂ} (s : F.obj U)
    (h : ∀ x ∈ U, ∃ (W : Opens ℂ) (e : W ≤ U), x ∈ W ∧ F.res e s = 0) : s = 0 := by
  choose W e hx hr using h
  obtain ⟨t, -, ht⟩ := F.glue U U (fun x => W x.1 x.2) (fun x => e x.1 x.2)
    (fun x hxU => ⟨⟨x, hxU⟩, hx x hxU⟩) (fun _ => 0) (fun _ _ => by simp)
  rw [ht s fun i => hr i.1 i.2, ht 0 fun i => by simp]

variable {F} {U : Opens ℂ} {I : Type} (s : I → F.obj U)

def cmb {W : Opens ℂ} (h : W ≤ U) (S : Finset I) (a : I → ℂ → ℂ) : F.obj W :=
  ∑ i ∈ S, F.mul W (a i) (F.res h (s i))

lemma cmb_mono {W : Opens ℂ} (h : W ≤ U) {S T : Finset I} (hST : S ⊆ T) {a : I → ℂ → ℂ}
    (ha : ∀ i, i ∉ S → a i = 0) : cmb s h S a = cmb s h T a :=
  Finset.sum_subset hST fun i _ hi => by rw [ha i hi, mul_zero_fn]

lemma cmb_res {W W' : Opens ℂ} (h : W ≤ U) (h' : W' ≤ W) (S : Finset I) {a : I → ℂ → ℂ}
    (ha : ∀ i, Hol 1 W (a i)) : F.res h' (cmb s h S a) = cmb s (h'.trans h) S a := by
  rw [cmb, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [res_mul F h' (ha i), F.trans]

lemma cmb_add {W : Opens ℂ} (h : W ≤ U) (S : Finset I) {a a' : I → ℂ → ℂ}
    (ha : ∀ i, Hol 1 W (a i)) (ha' : ∀ i, Hol 1 W (a' i)) :
    cmb s h S (a + a') = cmb s h S a + cmb s h S a' := by
  rw [cmb, cmb, cmb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => F.plus W _ _ (ha i) (ha' i) _

lemma cmb_mul {W : Opens ℂ} (h : W ≤ U) (S : Finset I) {a : I → ℂ → ℂ} {g : ℂ → ℂ}
    (ha : ∀ i, Hol 1 W (a i)) (hg : Hol 1 W g) :
    F.mul W g (cmb s h S a) = cmb s h S (fun i => g * a i) := by
  rw [cmb, map_sum]
  exact Finset.sum_congr rfl fun i _ => (F.times W _ _ hg (ha i) _).symm

lemma cmb_congr {W : Opens ℂ} (h : W ≤ U) (S : Finset I) {a a' : I → ℂ → ℂ}
    (ha : ∀ i, Hol 1 W (a i)) (ha' : ∀ i, Hol 1 W (a' i)) (e : ∀ i ∈ S, ∀ z ∈ W, a i z = a' i z) :
    cmb s h S a = cmb s h S a' :=
  Finset.sum_congr rfl fun i hi => mul_congr F (ha i) (ha' i) (e i hi) _

lemma cmb_sum {W : Opens ℂ} (h : W ≤ U) (S : Finset I) {κ : Type} (T : Finset κ)
    {a : κ → I → ℂ → ℂ} (ha : ∀ k i, Hol 1 W (a k i)) :
    ∑ k ∈ T, cmb s h S (a k) = cmb s h S (fun i => ∑ k ∈ T, a k i) := by
  simp only [cmb]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (mul_sum_fn F T _ (fun k _ => ha k i) _).symm
end

/-- a local presentation -/
structure Pres (F : AnalyticModule 1 ℂ) (U : Opens ℂ) where
  I : Type
  J : Type
  s : I → F.obj U
  b : J → I →₀ (ℂ → ℂ)
  hb : ∀ j i, Hol 1 U (b j i)
  rel : ∀ (j) (S : Finset I), (b j).support ⊆ S → cmb s le_rfl S (fun i => b j i) = 0
  gen : ∀ (V : Opens ℂ) (h : V ≤ U) (t : F.obj V), ∀ y ∈ V,
    ∃ (W : Opens ℂ) (e : W ≤ V), y ∈ W ∧ ∃ (S : Finset I) (a : I → ℂ → ℂ),
      (∀ i, i ∉ S → a i = 0) ∧ (∀ i, Hol 1 W (a i)) ∧ F.res e t = cmb s (e.trans h) S a
  syz : ∀ (V : Opens ℂ) (h : V ≤ U) (S : Finset I) (a : I → ℂ → ℂ), (∀ i, i ∉ S → a i = 0) →
    (∀ i, Hol 1 V (a i)) → cmb s h S a = 0 → ∀ y ∈ V, ∃ W : Opens ℂ, W ≤ V ∧ y ∈ W ∧
      ∃ r : J →₀ (ℂ → ℂ), (∀ j, Hol 1 W (r j)) ∧
        ∀ i, ∀ z ∈ W, a i z = ∑ j ∈ r.support, r j z * b j i z

lemma sum_eq_cmb {F : AnalyticModule 1 ℂ} {U : Opens ℂ} {I : Type} (s : I → F.obj U)
    {W : Opens ℂ} (h : W ≤ U) (a : I →₀ (ℂ → ℂ)) :
    a.sum (fun i f => F.mul W f (F.res h (s i))) = cmb s h a.support a := rfl

open Classical in
lemma pres (F : QCoh 1 ℂ) (x : ℂ) : ∃ r > 0, Nonempty (Pres F.1 ⟨Metric.ball x r, Metric.isOpen_ball⟩) := by
  obtain ⟨U, hx, I, J, s, b, hb, h1, h2, h3⟩ := F.2 x
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.2 x hx
  have hBU : (⟨Metric.ball x r, Metric.isOpen_ball⟩ : Opens ℂ) ≤ U := hrU
  have tr : ∀ {W : Opens ℂ} (h : W ≤ ⟨Metric.ball x r, Metric.isOpen_ball⟩) (S : Finset I)
      (a : I → ℂ → ℂ), cmb (fun i => F.1.res hBU (s i)) h S a = cmb s (h.trans hBU) S a := by
    intro W h S a
    exact Finset.sum_congr rfl fun i _ => by rw [F.1.trans]
  refine ⟨r, hr, ⟨⟨I, J, fun i => F.1.res hBU (s i), b, fun j i => hol_mono hBU (hb j i), ?_, ?_, ?_⟩⟩⟩
  · intro j S hS
    rw [tr, ← cmb_mono s _ hS (fun i hi => Finsupp.notMem_support_iff.1 hi)]
    have e : cmb s le_rfl (b j).support (b j) = 0 := by
      rw [← h1 j, cmb]
      exact Finset.sum_congr rfl fun i _ => by rw [F.1.ident]
    have := congrArg (F.1.res hBU) e
    rw [cmb_res s le_rfl hBU _ (hb j), map_zero] at this
    exact this
  · intro V h t y hy
    obtain ⟨W, e, hyW, a, ha, hat⟩ := h2 V (h.trans hBU) t y hy
    exact ⟨W, e, hyW, a.support, a, fun i hi => Finsupp.notMem_support_iff.1 hi, ha, by
      rw [tr, hat]; rfl⟩
  · intro V h S a haS ha h0 y hy
    rw [tr] at h0
    let a' : I →₀ (ℂ → ℂ) := Finsupp.onFinset S a fun i hi => by by_contra hc; exact hi (haS i hc)
    have h0' : a'.sum (fun i f => F.1.mul V f (F.1.res (h.trans hBU) (s i))) = 0 := by
      rw [sum_eq_cmb, ← h0]
      exact cmb_mono s _ Finsupp.support_onFinset_subset
        (fun i hi => Finsupp.notMem_support_iff.1 hi)
    obtain ⟨W, hWV, hyW, r, hr, hrz⟩ := h3 V (h.trans hBU) a' ha h0' y hy
    exact ⟨W, hWV, hyW, r, hr, hrz⟩

/-! embedding of the free sheaf -/
def inj2 (e : ℕ → ℂ) : JJ → ℂ := fun j => if j.1 = 2 then e j.2 else 0

lemma fwd_inj2 (a b : ℂ) (e : ℕ → ℂ) : fwd a b (inj2 e) = inj2 e := by
  funext ⟨k, m⟩
  fin_cases k <;> cases m <;> simp [fwd, inj2, prev]

open Classical in
lemma LF_inj2 {e : ℂ → ℕ → ℂ} {x : ℂ} (h : LF e x) : LF (fun z => inj2 (e z)) x := by
  obtain ⟨⟨S, hS⟩, ha⟩ := h
  refine ⟨⟨Finset.univ ×ˢ S, ?_⟩, ?_⟩
  · filter_upwards [hS] with y hy ⟨k, m⟩ hi
    simp only [Finset.mem_product, Finset.mem_univ, true_and] at hi
    simp [inj2, hy m hi]
  · rintro ⟨k, m⟩
    simp only [inj2]
    split_ifs
    · exact ha m
    · exact analyticAt_const

open Classical in
noncomputable def embf (p q : ℂ) {U : Opens ℂ} (e : (Sh LFr).obj U) : ℂ → (JJ → ℂ) × (JJ → ℂ) :=
  fun z => (if z = p then 0 else inj2 (vl e z), if z = q then 0 else inj2 (vl e z))

lemma inj2_zero : inj2 0 = 0 := by funext j; simp [inj2]
lemma inj2_add (e f : ℕ → ℂ) : inj2 (e + f) = inj2 e + inj2 f := by
  funext j; by_cases h : j.1 = 2 <;> simp [inj2, h]
lemma inj2_smul (c : ℂ) (f : ℕ → ℂ) : inj2 (c • f) = c • inj2 f := by
  funext j; by_cases h : j.1 = 2 <;> simp [inj2, h]
lemma inj2_single (k : ℕ) : inj2 (Pi.single k 1) = Pi.single (2, k) 1 := by
  funext ⟨j, m⟩
  by_cases h : j = 2 <;> by_cases h' : m = k <;> simp [inj2, h, h']

noncomputable def embS (p q : ℂ) {U : Opens ℂ} (e : (Sh LFr).obj U) : (Sh (LB p q)).obj U :=
  mkS (LB p q) U (embf p q e)
    (fun x hx => by
      have : vl e x = 0 := (Subtype.property (p := (· ∈ LFr.sec U)) e).1 x hx
      simp [embf, this, inj2_zero])
    (fun x hx => by
      have hP : LF (vl e) x := vl_P e hx
      refine ⟨fun h => (LF_inj2 hP).congr ?_, fun h => (LF_inj2 hP).congr ?_, fun h => ?_,
        fun h => ?_, fun h h' => ?_⟩
      · filter_upwards [isOpen_ne.mem_nhds h] with z (hz : z ≠ p); simp [embf, hz]
      · filter_upwards [isOpen_ne.mem_nhds h] with z (hz : z ≠ q); simp [embf, hz]
      · simp [embf, h]
      · simp [embf, h]
      · simp [embf, h, h', fwd_inj2])

lemma vl_embS (p q : ℂ) {U : Opens ℂ} (e : (Sh LFr).obj U) : vl (embS p q e) = embf p q e := rfl

lemma embS_zero (p q : ℂ) {U : Opens ℂ} : embS p q (0 : (Sh LFr).obj U) = 0 :=
  vl_ext fun z _ => by rw [vl_embS, vl_zero, embf, vl_zero]; simp [inj2_zero]

lemma embS_add (p q : ℂ) {U : Opens ℂ} (e f : (Sh LFr).obj U) :
    embS p q (e + f) = embS p q e + embS p q f :=
  vl_ext fun z _ => by
    rw [vl_embS, vl_add, vl_embS, vl_embS]
    simp only [embf, vl_add, inj2_add]
    split_ifs <;> simp

noncomputable def emb (p q : ℂ) (hpq : p ≠ q) : Arrow FF (BB p q hpq) where
  app U :=
    { toFun := fun e => embS p q e
      map_zero' := embS_zero p q
      map_add' := embS_add p q }
  natural {U V} h e := vl_ext fun z hz => by
    refine Eq.trans ?_ (vl_res (L := LB p q) h (embS p q e) hz).symm
    change embf p q _ z = embf p q _ z
    simp only [embf]
    rw [show vl (FF.val.res h e) z = vl e z from vl_res (L := LFr) h e hz]
  linear U a ha e := vl_ext fun z hz => by
    refine Eq.trans ?_ (vl_mul (L := LB p q) ha (embS p q e) z).symm
    change embf p q _ z = a z • embf p q _ z
    simp only [embf]
    rw [show vl (FF.val.mul U a e) z = a z • vl e z from vl_mul (L := LFr) ha e z, inj2_smul]
    ext <;> split_ifs <;> simp

lemma emb_monic (p q : ℂ) (hpq : p ≠ q) : Monic (emb p q hpq) := by
  intro C u v h U s
  refine vl_ext (L := LFr) fun z hz => ?_
  have h1 : embf p q (u.app U s) z = embf p q (v.app U s) z :=
    congrArg (fun t => vl (L := LB p q) t z) (h U s)
  have : inj2 (vl (L := LFr) (u.app U s) z) = inj2 (vl (L := LFr) (v.app U s) z) := by
    by_cases hp : z = p
    · have hq : z ≠ q := fun h => hpq (hp.symm.trans h)
      simpa [embf, hq] using congrArg Prod.snd h1
    · simpa [embf, hp] using congrArg Prod.fst h1
  funext m
  simpa [inj2] using congrFun this (2, m)

/-! the two relations in the glued sheaf -/
section
variable (p q : ℂ) (hpq : p ≠ q)

lemma hol_ess {V : Opens ℂ} {p : ℂ} (h : V ≤ off p) : Hol 1 V (ess p) :=
  holC.2 fun _ hx => ess_an (h hx)

lemma R1 (m : ℕ) {V : Opens ℂ} (hp : V ≤ off p) (hq : V ≤ off q) :
    (Sh (LB p q)).res hq (wS p q (0, m)) +
      (Sh (LB p q)).mul V (ess p * ess p) ((Sh (LB p q)).res le_top (embS p q (epsF m)))
    = (Sh (LB p q)).res hp (uS p q (0, m)) +
      (Sh (LB p q)).mul V (ess p) ((Sh (LB p q)).res hq (wS p q (1, m))) := by
  refine ext1 p q hp _ _ fun z hz => ?_
  have zp : z ≠ p := hp hz
  have zq : z ≠ q := hq hz
  rw [vl_add, vl_add, vl_mul (hol_mul (hol_ess hp) (hol_ess hp)), vl_mul (hol_ess hp),
    vl_res _ _ hz, vl_res _ _ hz, vl_res _ _ hz, vl_res _ _ hz, vl_embS]
  simp only [Prod.fst_add, Prod.smul_fst, wS1 p q _ zq zp, uS1 p q _ zp, embf, if_neg zp]
  rw [show vl (epsF m) z = Pi.single m 1 from rfl, inj2_single]
  funext ⟨k, n⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, bwd]
  fin_cases k <;> cases n <;> simp [prev, Pi.single_apply] <;> split_ifs <;> ring

lemma R2 (m : ℕ) {V : Opens ℂ} (hp : V ≤ off p) (hq : V ≤ off q) :
    (Sh (LB p q)).res hq (wS p q (1, m)) = (Sh (LB p q)).res hp (uS p q (1, m)) +
      (Sh (LB p q)).mul V (ess q) ((Sh (LB p q)).res hp (uS p q (0, m + 1))) := by
  refine ext1 p q hp _ _ fun z hz => ?_
  have zp : z ≠ p := hp hz
  have zq : z ≠ q := hq hz
  rw [vl_add, vl_mul (hol_ess hq), vl_res _ _ hz, vl_res _ _ hz, vl_res _ _ hz]
  simp only [Prod.fst_add, Prod.smul_fst, wS1 p q _ zq zp, uS1 p q _ zp]
  funext ⟨k, n⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bwd]
  fin_cases k <;> cases n <;> simp [prev, Pi.single_apply]
end

end part4

section part5

lemma spread {y : ℂ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] y, P z) :
    ∀ᶠ y' in 𝓝 y, ∀ᶠ z in 𝓝[≠] y', P z := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [eventually_eventually_nhds.2 h] with y' hy'
  by_cases e : y' = y
  · subst e; exact eventually_nhdsWithin_iff.2 h
  · have : ∀ᶠ z in 𝓝 y', z ≠ y := isOpen_ne.mem_nhds e
    exact nhdsWithin_le_nhds (by filter_upwards [hy', this] with z h1 h2 using h1 h2)

lemma mero_ident {W : Set ℂ} (hW : IsPreconnected W) {f : ℂ → ℂ} (hf : MeromorphicOn f W)
    {y y' : ℂ} (hy : y ∈ W) (hy' : y' ∈ W) (h : ∃ᶠ z in 𝓝[≠] y', f z = 0) :
    ∀ᶠ z in 𝓝[≠] y, f z = 0 := by
  have h0 : ∀ᶠ z in 𝓝[≠] y', f z = 0 :=
    (hf y' hy').eventually_eq_zero_or_eventually_ne_zero.resolve_right fun hn => by
      obtain ⟨z, h1, h2⟩ := (h.and_eventually hn).exists
      exact h2 h1
  by_contra hc
  have hc' : meromorphicOrderAt f y ≠ ⊤ := fun e => hc (meromorphicOrderAt_eq_top_iff.1 e)
  have := (hf.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨y, hy⟩, hW⟩).1 ⟨⟨y, hy⟩, hc'⟩ ⟨y', hy'⟩
  exact this (meromorphicOrderAt_eq_top_iff.2 h0)

lemma an_mero {f : ℂ → ℂ} {W : Opens ℂ} (h : Hol 1 W f) {y : ℂ} (hy : y ∈ W) : MeromorphicAt f y :=
  (holC.1 h y hy).meromorphicAt

lemma mero_sum {κ : Type} (S : Finset κ) {f : κ → ℂ → ℂ} {y : ℂ}
    (h : ∀ k ∈ S, MeromorphicAt (f k) y) : MeromorphicAt (fun z => ∑ k ∈ S, f k z) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MeromorphicAt.const 0 y
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (by simp)).add (ih fun k hk => h k (by simp [hk]))

section
variable {F : AnalyticModule 1 ℂ} {U : Opens ℂ} (R : Pres F U)

/-- a functional over meromorphic functions killing the relations -/
structure Fun where
  l : R.I → ℂ → ℂ
  mero : ∀ i, MeromorphicOn (l i) U
  kill : ∀ j, ∀ y ∈ U, ∀ᶠ z in 𝓝[≠] y, ∑ i ∈ (R.b j).support, R.b j i z * l i z = 0

variable {R} (l : Fun R)

lemma rel0 {V : Opens ℂ} (h : V ≤ U) (S : Finset R.I) (a : R.I → ℂ → ℂ)
    (haS : ∀ i, i ∉ S → a i = 0) (ha : ∀ i, Hol 1 V (a i)) (h0 : cmb R.s h S a = 0)
    {y : ℂ} (hy : y ∈ V) : ∀ᶠ z in 𝓝[≠] y, ∑ i ∈ S, a i z * l.l i z = 0 := by
  classical
  obtain ⟨W, hWV, hyW, r, -, hr⟩ := R.syz V h S a haS ha h0 y hy
  have hk : ∀ᶠ z in 𝓝[≠] y, ∀ j ∈ r.support, ∑ i ∈ (R.b j).support, R.b j i z * l.l i z = 0 :=
    (Filter.eventually_all_finset _).2 fun j _ => l.kill j y (h hy)
  filter_upwards [hk, nhdsWithin_le_nhds (W.2.mem_nhds hyW)] with z hz hzW
  set T := S ∪ r.support.biUnion fun j => (R.b j).support
  have e1 : ∑ i ∈ S, a i z * l.l i z = ∑ i ∈ T, a i z * l.l i z :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [haS i hi]; simp
  rw [e1]
  calc ∑ i ∈ T, a i z * l.l i z = ∑ i ∈ T, ∑ j ∈ r.support, r j z * (R.b j i z * l.l i z) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hr i z hzW, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ r.support, r j z * ∑ i ∈ T, R.b j i z * l.l i z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [← Finset.sum_subset (s₁ := (R.b j).support), hz j hj, mul_zero]
        · exact (Finset.subset_biUnion_of_mem (fun j => (R.b j).support) hj).trans
            Finset.subset_union_right
        · intro i _ hi
          rw [Finsupp.notMem_support_iff.1 hi]; simp

/-- `c` is the value of `t` near `y` under the functional -/
def Val {V : Opens ℂ} (h : V ≤ U) (t : F.obj V) (y : ℂ) (c : ℂ → ℂ) : Prop :=
  ∃ (W : Opens ℂ) (e : W ≤ V), y ∈ W ∧ ∃ (S : Finset R.I) (a : R.I → ℂ → ℂ),
    (∀ i, i ∉ S → a i = 0) ∧ (∀ i, Hol 1 W (a i)) ∧ F.res e t = cmb R.s (e.trans h) S a ∧
    ∀ᶠ z in 𝓝[≠] y, c z = ∑ i ∈ S, a i z * l.l i z

variable {V : Opens ℂ} (h : V ≤ U)

lemma val_exists (t : F.obj V) {y : ℂ} (hy : y ∈ V) :
    ∃ c, MeromorphicAt c y ∧ ∀ᶠ y' in 𝓝 y, Val l h t y' c := by
  obtain ⟨W, e, hyW, S, a, haS, ha, hat⟩ := R.gen V h t y hy
  refine ⟨fun z => ∑ i ∈ S, a i z * l.l i z,
    mero_sum S fun i _ => (an_mero (ha i) hyW).mul (l.mero i y (h hy)), ?_⟩
  filter_upwards [W.2.mem_nhds hyW] with y' hy'
  exact ⟨W, e, hy', S, a, haS, ha, hat, Eventually.of_forall fun _ => rfl⟩

lemma val_congr {t : F.obj V} {y : ℂ} {c c' : ℂ → ℂ} (hc : Val l h t y c)
    (e : ∀ᶠ z in 𝓝[≠] y, c' z = c z) : Val l h t y c' := by
  obtain ⟨W, e', hyW, S, a, haS, ha, hat, hcz⟩ := hc
  exact ⟨W, e', hyW, S, a, haS, ha, hat, by filter_upwards [e, hcz] with z h1 h2; rw [h1, h2]⟩

lemma val_res {V' : Opens ℂ} (h' : V' ≤ V) {t : F.obj V} {y : ℂ} {c : ℂ → ℂ} (hy : y ∈ V')
    (hc : Val l h t y c) : Val l (h'.trans h) (F.res h' t) y c := by
  obtain ⟨W, e, hyW, S, a, haS, ha, hat, hcz⟩ := hc
  refine ⟨W ⊓ V', inf_le_right, ⟨hyW, hy⟩, S, a, haS, fun i => hol_mono inf_le_left (ha i), ?_, hcz⟩
  rw [F.trans, ← F.trans e (inf_le_left : W ⊓ V' ≤ W), hat, cmb_res _ _ _ _ ha]

lemma val_mul {t : F.obj V} {y : ℂ} {c g : ℂ → ℂ} (hg : Hol 1 V g)
    (hc : Val l h t y c) : Val l h (F.mul V g t) y (g * c) := by
  obtain ⟨W, e, hyW, S, a, haS, ha, hat, hcz⟩ := hc
  refine ⟨W, e, hyW, S, fun i => g * a i, fun i hi => by simp only [haS i hi, mul_zero],
    fun i => hol_mul (hol_mono e hg) (ha i), ?_, ?_⟩
  · rw [res_mul F e hg, hat, cmb_mul _ _ _ ha (hol_mono e hg)]
  · filter_upwards [hcz] with z hz
    rw [Pi.mul_apply, hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.mul_apply, mul_assoc]

lemma val_add {t t' : F.obj V} {y : ℂ} {c c' : ℂ → ℂ}
    (hc : Val l h t y c) (hc' : Val l h t' y c') : Val l h (t + t') y (c + c') := by
  classical
  obtain ⟨W, e, hyW, S, a, haS, ha, hat, hcz⟩ := hc
  obtain ⟨W', e', hyW', S', a', haS', ha', hat', hcz'⟩ := hc'
  refine ⟨W ⊓ W', inf_le_left.trans e, ⟨hyW, hyW'⟩, S ∪ S', a + a', fun i hi => ?_,
    fun i => hol_add (hol_mono inf_le_left (ha i)) (hol_mono inf_le_right (ha' i)), ?_, ?_⟩
  · simp only [Finset.mem_union, not_or] at hi
    rw [Pi.add_apply, haS i hi.1, haS' i hi.2, add_zero]
  · rw [map_add, cmb_add _ _ _ (fun i => hol_mono inf_le_left (ha i))
      (fun i => hol_mono inf_le_right (ha' i)), ← cmb_mono _ _ Finset.subset_union_left haS,
      ← cmb_mono _ _ Finset.subset_union_right haS',
      ← F.trans e (inf_le_left : W ⊓ W' ≤ W), ← F.trans e' (inf_le_right : W ⊓ W' ≤ W'),
      hat, hat', cmb_res _ _ _ _ ha, cmb_res _ _ _ _ ha']
  · filter_upwards [hcz, hcz'] with z h1 h2
    have e1 : ∑ i ∈ S, a i z * l.l i z = ∑ i ∈ S ∪ S', a i z * l.l i z :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [haS i hi]; simp
    have e2 : ∑ i ∈ S', a' i z * l.l i z = ∑ i ∈ S ∪ S', a' i z * l.l i z :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [haS' i hi]; simp
    rw [Pi.add_apply, h1, h2, e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

lemma val_unique {t : F.obj V} {y : ℂ} {c c' : ℂ → ℂ}
    (hc : Val l h t y c) (hc' : Val l h t y c') : ∀ᶠ z in 𝓝[≠] y, c z = c' z := by
  have hm : Hol 1 V (fun _ => (-1 : ℂ)) := holC.2 fun _ _ => analyticAt_const
  have h1 := val_add l h hc (val_mul l h hm hc')
  have h0 : t + F.mul V (fun _ => (-1 : ℂ)) t = 0 := by
    have o : Hol 1 V (1 : ℂ → ℂ) := holC.2 fun _ _ => analyticAt_const
    have := F.plus V 1 (fun _ => (-1 : ℂ)) o hm t
    rw [F.one] at this
    rw [← this, ← mul_zero_fn F V t]
    congr 2
    funext z; simp
  rw [h0] at h1
  obtain ⟨W, e, hyW, S, a, haS, ha, hat, hcz⟩ := h1
  rw [map_zero] at hat
  filter_upwards [hcz, rel0 l (e.trans h) S a haS ha hat.symm hyW] with z h2 h3
  rw [h3] at h2
  simp only [Pi.add_apply, Pi.mul_apply] at h2
  linear_combination h2

lemma val_zero_all (hV : IsPreconnected (V : Set ℂ)) {t : F.obj V} {y0 : ℂ} (hy0 : y0 ∈ V)
    (h0 : Val l h t y0 0) : ∀ y ∈ V, Val l h t y 0 := by
  have key : ∀ y ∈ V, (∃ᶠ y' in 𝓝 y, Val l h t y' 0) → ∀ᶠ y' in 𝓝 y, Val l h t y' 0 := by
    intro y hy hf
    obtain ⟨c, hc, hv⟩ := val_exists l h t hy
    have hz : ∀ᶠ z in 𝓝[≠] y, c z = 0 := by
      refine hc.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun hn => ?_
      obtain ⟨y', h1, h2, h3⟩ := (hf.and_eventually (hv.and (spread hn))).exists
      obtain ⟨z, h4, h5⟩ := ((val_unique l h h1 h2).and h3).exists
      exact h5 h4.symm
    filter_upwards [hv, spread hz] with y' h1 h2
    exact val_congr l h h1 (by filter_upwards [h2] with z hz; exact hz.symm)
  have hsub : (V : Set ℂ) ⊆ {y | y ∈ V ∧ Val l h t y 0} := by
    refine hV.subset_of_closure_inter_subset ?_ ⟨y0, hy0, hy0, h0⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro y ⟨hy, hv⟩
      have hv' : ∃ᶠ y' in 𝓝 y, Val l h t y' 0 := by
        obtain ⟨c, hc, hv2⟩ := val_exists l h t hy
        have h3 := val_unique l h hv hv2.self_of_nhds
        have : ∀ᶠ y' in 𝓝 y, Val l h t y' 0 := by
          filter_upwards [hv2, spread h3] with y' h1 h2
          exact val_congr l h h1 h2
        exact this.frequently
      filter_upwards [V.isOpen.mem_nhds hy, key y hy hv'] with y' h1 h2
      exact ⟨h1, h2⟩
    · rintro y ⟨hy, hyV⟩
      refine ⟨hyV, (key y hyV ?_).self_of_nhds⟩
      exact (mem_closure_iff_frequently.1 hy).mono fun _ hh => hh.2
  exact fun y hy => (hsub hy).2
end

/-! essential singularity -/
lemma ess_freq (p : ℂ) {w : ℂ} (hw : w ≠ 0) : ∃ᶠ z in 𝓝[≠] p, ess p z = w := by
  let u : ℕ → ℂ := fun n => Complex.log w + n * (2 * Real.pi * Complex.I)
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hu : Tendsto (fun n => ‖u n‖) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ‖(2 * Real.pi * Complex.I : ℂ)‖ - ‖Complex.log w‖)
        atTop atTop := tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hI))
    refine tendsto_atTop_mono (fun n => ?_) h1
    have := norm_sub_norm_le ((n : ℂ) * (2 * Real.pi * Complex.I)) (-Complex.log w)
    rw [norm_neg, norm_mul, Complex.norm_natCast, sub_neg_eq_add, add_comm] at this
    exact this
  have hinv : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hu)
  have hne : ∀ᶠ n in atTop, u n ≠ 0 := by
    filter_upwards [hu.eventually_gt_atTop 0] with n hn using norm_pos_iff.1 hn
  have ht : Tendsto (fun n => p + (u n)⁻¹) atTop (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hinv.const_add p, ?_⟩
    filter_upwards [hne] with n hn
    simp [hn]
  refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
  simp only [ess, add_sub_cancel_left, inv_inv, u]
  rw [Complex.exp_add, Complex.exp_log hw, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma ess_zero {p : ℂ} {c0 c1 c2 : ℂ → ℂ} (h0 : MeromorphicAt c0 p) (h1 : MeromorphicAt c1 p)
    (h2 : MeromorphicAt c2 p)
    (h : ∀ᶠ z in 𝓝[≠] p, c0 z + ess p z * c1 z + ess p z * ess p z * c2 z = 0) :
    ∀ᶠ z in 𝓝[≠] p, c0 z = 0 ∧ c1 z = 0 ∧ c2 z = 0 := by
  have key : ∀ w : ℂ, w ≠ 0 → ∀ᶠ z in 𝓝[≠] p, c0 z + w * c1 z + w * w * c2 z = 0 := by
    intro w hw
    have hm : MeromorphicAt (fun z => c0 z + w * c1 z + w * w * c2 z) p := by fun_prop
    refine hm.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun hn => ?_
    obtain ⟨z, h3, h4, h5⟩ := ((ess_freq p hw).and_eventually (h.and hn)).exists
    rw [h3] at h4
    exact h5 h4
  filter_upwards [key 1 one_ne_zero, key (-1) (by simp), key Complex.I Complex.I_ne_zero]
    with z e1 e2 e3
  rw [Complex.I_mul_I] at e3
  have h1' : c1 z = 0 := by linear_combination (e1 - e2) / 2
  rw [h1'] at e1 e3
  have h0' : c0 z = 0 := by linear_combination (e1 + e3) / 2
  rw [h0'] at e1
  exact ⟨h0', h1', by linear_combination e1⟩

/-- germ identities near all points of a punctured neighbourhood give one at the centre -/
lemma collapse {p : ℂ} {D : ℂ → ℂ} (hD : ∀ᶠ y in 𝓝[≠] p, AnalyticAt ℂ D y)
    (h : ∀ᶠ y in 𝓝[≠] p, ∀ᶠ z in 𝓝[≠] y, D z = 0) : ∀ᶠ y in 𝓝[≠] p, D y = 0 := by
  filter_upwards [hD, h] with y h1 h2
  exact ((h1.frequently_zero_iff_eventually_zero).1 h2.frequently).self_of_nhds

lemma ball_punct (c : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    IsPreconnected (Metric.ball c r \ {p}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hs : e.source = Set.univ := OpenPartialHomeomorph.univBall_source c r
  have ht : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  by_cases hp : p ∈ Metric.ball c r
  · have h1 : IsPreconnected ({e.symm p}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    have h2 := h1.image e (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨hz, hzp⟩
      refine ⟨e.symm z, fun h => hzp ?_, e.right_inv (ht ▸ hz)⟩
      have := congrArg e h
      rwa [e.right_inv (ht ▸ hz), e.right_inv (ht ▸ hp)] at this
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ht ▸ e.map_source (hs ▸ trivial), fun h => hw ?_⟩
      have h : e w = p := h
      rw [Set.mem_singleton_iff, ← h, e.left_inv (hs ▸ trivial)]
  · rw [Set.sdiff_singleton_eq_self hp]
    exact (convex_ball c r).isPreconnected

end part5

section part6
/-! linear algebra over a field extension -/
section
variable {K E : Type} [Field K] [Field E] [Algebra K E] {I J : Type}

noncomputable def bc (v : I →₀ K) : I →₀ E := v.mapRange (algebraMap K E) (map_zero _)

lemma bc_apply (v : I →₀ K) (i : I) : (bc v : I →₀ E) i = algebraMap K E (v i) := rfl

/-- `E`-linear extension of a `K`-linear map -/
noncomputable def extl (g : (I →₀ K) →ₗ[K] E) : (I →₀ E) →ₗ[E] E :=
  Finsupp.lsum E fun i => LinearMap.toSpanSingleton E E (g (Finsupp.single i 1))

lemma extl_apply (g : (I →₀ K) →ₗ[K] E) (A : I →₀ E) :
    extl g A = A.sum fun i x => x * g (Finsupp.single i 1) := by
  simp [extl, Finsupp.sum]

lemma extl_bc (g : (I →₀ K) →ₗ[K] E) (v : I →₀ K) : extl g (bc v) = g v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [bc]
  | add v w hv hw =>
    have : (bc (v + w) : I →₀ E) = bc v + bc w := by ext i; simp [bc_apply]
    rw [this, map_add, hv, hw, map_add]
  | single i x =>
    have : (bc (Finsupp.single i x) : I →₀ E) = Finsupp.single i (algebraMap K E x) := by
      simp [bc]
    rw [this, extl_apply, Finsupp.sum_single_index (by simp), ← Algebra.smul_def, ← map_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

lemma completeness (β : J → I →₀ K) (A : I →₀ E)
    (h : ∀ l : (I →₀ K) →ₗ[K] K, (∀ j, l (β j) = 0) →
      A.sum (fun i x => x * algebraMap K E (l (Finsupp.single i 1))) = 0) :
    A ∈ Submodule.span E (Set.range fun j => (bc (β j) : I →₀ E)) := by
  classical
  by_contra hA
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hA
  apply hf
  let g : (I →₀ K) →ₗ[K] E :=
    { toFun := fun v => f (bc v)
      map_add' := fun v w => by
        have : (bc (v + w) : I →₀ E) = bc v + bc w := by ext i; simp [bc_apply]
        rw [this, map_add]
      map_smul' := fun c v => by
        have : (bc (c • v) : I →₀ E) = algebraMap K E c • bc v := by
          ext i
          rw [Finsupp.smul_apply, bc_apply, bc_apply, Finsupp.smul_apply, smul_eq_mul, map_mul,
            smul_eq_mul]
        rw [this, map_smul, RingHom.id_apply, Algebra.smul_def c, smul_eq_mul] }
  have hfg : ∀ B : I →₀ E, f B = B.sum fun i x => x * g (Finsupp.single i 1) := by
    intro B
    conv_lhs => rw [← Finsupp.sum_single B]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    change _ = _ * f (bc _)
    have : (bc (Finsupp.single i (1 : K)) : I →₀ E) = Finsupp.single i 1 := by simp [bc]
    rw [this, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  let B := Module.Basis.ofVectorSpace K E
  have hz : ∀ μ, A.sum (fun i x => x * algebraMap K E (B.repr (g (Finsupp.single i 1)) μ)) = 0 := by
    intro μ
    refine h ((Finsupp.lapply μ) ∘ₗ B.repr.toLinearMap ∘ₗ g) fun j => ?_
    have : g (β j) = 0 := hker (Submodule.subset_span ⟨j, rfl⟩)
    simp [this]
  rw [hfg]
  let M := A.support.biUnion fun i => (B.repr (g (Finsupp.single i 1))).support
  have e1 : ∀ i ∈ A.support, g (Finsupp.single i 1)
      = ∑ μ ∈ M, algebraMap K E (B.repr (g (Finsupp.single i 1)) μ) * B μ := by
    intro i hi
    conv_lhs => rw [← B.linearCombination_repr (g (Finsupp.single i 1)), Finsupp.linearCombination_apply,
      Finsupp.sum]
    rw [Finset.sum_subset (Finset.subset_biUnion_of_mem
      (fun i => (B.repr (g (Finsupp.single i 1))).support) hi)]
    · exact Finset.sum_congr rfl fun μ _ => by rw [Algebra.smul_def]
    · intro μ _ hμ
      rw [Finsupp.notMem_support_iff.1 hμ, zero_smul]
  calc A.sum (fun i x => x * g (Finsupp.single i 1))
      = ∑ i ∈ A.support, ∑ μ ∈ M,
          B μ * (A i * algebraMap K E (B.repr (g (Finsupp.single i 1)) μ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        change A i * g (Finsupp.single i 1) = _
        conv_lhs => rw [e1 i hi]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
    _ = ∑ μ ∈ M, B μ * A.sum (fun i x => x * algebraMap K E (B.repr (g (Finsupp.single i 1)) μ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.sum, Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero fun μ _ => by rw [hz, mul_zero]

lemma descent {N : ℕ} (β : J → I →₀ K) (A : Fin N → I →₀ K) (c : Fin N → E) (hc : c ≠ 0)
    (h : ∑ k, c k • (bc (A k) : I →₀ E) ∈ Submodule.span E (Set.range fun j => (bc (β j) : I →₀ E))) :
    ∃ c' : Fin N → K, c' ≠ 0 ∧ ∑ k, c' k • A k ∈ Submodule.span K (Set.range β) := by
  classical
  by_contra hno
  push Not at hno
  let S := Submodule.span K (Set.range β)
  have hli : LinearIndependent K fun k => S.mkQ (A k) := by
    rw [Fintype.linearIndependent_iff]
    intro c' h0 k
    by_contra hk
    refine hno c' (fun e => hk (by rw [e]; rfl)) ?_
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa using h0
  apply hc
  funext k
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.lapply k) ∘ₗ hli.repr)
  have hgA : ∀ m, g (S.mkQ (A m)) = if m = k then 1 else 0 := by
    intro m
    have := LinearMap.congr_fun hg ⟨S.mkQ (A m), Submodule.subset_span ⟨m, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, LinearIndependent.repr_eq_single hli m _ rfl]
    simp [Finsupp.single_apply]
  let G : (I →₀ K) →ₗ[K] E := (Algebra.linearMap K E) ∘ₗ g ∘ₗ S.mkQ
  have hG : Submodule.span E (Set.range fun j => (bc (β j) : I →₀ E)) ≤ LinearMap.ker (extl G) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have : S.mkQ (β j) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, rfl⟩)
    change extl G (bc (β j)) = 0
    rw [extl_bc]
    simp only [G, LinearMap.comp_apply]
    rw [this, map_zero, map_zero]
  have h0 : extl G (∑ k, c k • (bc (A k) : I →₀ E)) = 0 := hG h
  simp only [map_sum, map_smul, extl_bc, smul_eq_mul] at h0
  have : ∀ m, G (A m) = if m = k then 1 else 0 := by
    intro m
    simp only [G, LinearMap.comp_apply]
    rw [hgA]; split_ifs <;> simp
  simpa [this] using h0

/-- too many vectors in the span of `β` and few basis vectors -/
lemma pigeon (β : J → I →₀ E) (S : Finset I) (A : Fin (S.card + 1) → I →₀ E)
    (h : ∀ k, A k ∈ Submodule.span E (Set.range β ∪ (fun i => Finsupp.single i 1) '' (S : Set I))) :
    ∃ c : Fin (S.card + 1) → E, c ≠ 0 ∧ ∑ k, c k • A k ∈ Submodule.span E (Set.range β) := by
  classical
  by_contra hno
  push Not at hno
  let P := Submodule.span E (Set.range β)
  have hli : LinearIndependent E fun k => P.mkQ (A k) := by
    rw [Fintype.linearIndependent_iff]
    intro c' h0 k
    by_contra hk
    refine hno c' (fun e => hk (by rw [e]; rfl)) ?_
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa using h0
  let w : Finset ((I →₀ E) ⧸ P) := S.image fun i => P.mkQ (Finsupp.single i 1)
  have hsp : Set.range (fun k => P.mkQ (A k)) ≤ Submodule.span E (w : Set ((I →₀ E) ⧸ P)) := by
    rintro _ ⟨k, rfl⟩
    have h1 := Submodule.mem_map_of_mem (f := P.mkQ) (h k)
    rw [Submodule.map_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨v, hv | ⟨i, hi, rfl⟩, rfl⟩
    · have : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hv)
      rw [this]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have := linearIndependent_le_span' _ hli (w : Set ((I →₀ E) ⧸ P)) hsp
  have h2 : w.card ≤ S.card := Finset.card_image_le
  simp at this
  omega
end

end part6

section part7

noncomputable def UF (y : ℂ) : Ultrafilter ℂ := Ultrafilter.of (𝓝[≠] y)
lemma UF_le (y : ℂ) : (UF y : Filter ℂ) ≤ 𝓝[≠] y := Ultrafilter.of_le _

abbrev EE (y : ℂ) := Germ (UF y : Filter ℂ) ℂ

noncomputable def Kf (W : Set ℂ) (y : ℂ) : Subfield (EE y) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicOn f W ∧ (f : EE y) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, fun x hx => (hf x hx).mul (hg x hx), rfl⟩
  one_mem' := ⟨1, fun x _ => MeromorphicAt.const 1 x, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, fun x hx => (hf x hx).add (hg x hx), rfl⟩
  zero_mem' := ⟨0, fun x _ => MeromorphicAt.const 0 x, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, fun x hx => (hf x hx).neg, rfl⟩
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f⁻¹, fun x hx => (hf x hx).inv, rfl⟩

lemma germ_freq {y : ℂ} {f g : ℂ → ℂ} (h : (f : EE y) = g) : ∃ᶠ z in 𝓝[≠] y, f z = g z := by
  intro hn
  have h1 : ∀ᶠ z in (UF y : Filter ℂ), f z = g z := Germ.coe_eq.1 h
  obtain ⟨z, h2, h3⟩ := (h1.and (hn.filter_mono (UF_le y))).exists
  exact h3 h2

lemma germ_eq {y : ℂ} {f g : ℂ → ℂ} (h : ∀ᶠ z in 𝓝[≠] y, f z = g z) : (f : EE y) = g :=
  Germ.coe_eq.2 (h.filter_mono (UF_le y))

lemma germ_sum {y : ℂ} {κ : Type} (S : Finset κ) (f : κ → ℂ → ℂ) :
    ((fun z => ∑ k ∈ S, f k z : ℂ → ℂ) : EE y) = ∑ k ∈ S, (f k : EE y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert k S hk ih => rw [Finset.sum_insert hk, ← ih]; simp only [Finset.sum_insert hk]; rfl

open Classical in
/-- vector of germs -/
noncomputable def vecK {I : Type} (W : Set ℂ) (y : ℂ) (S : Finset I) (a : I → ℂ → ℂ)
    (h0 : ∀ i, i ∉ S → a i = 0) (hm : ∀ i, MeromorphicOn (a i) W) : I →₀ Kf W y :=
  Finsupp.onFinset S (fun i => ⟨(a i : EE y), a i, hm i, rfl⟩) fun i hi => by
    by_contra h
    apply hi
    apply Subtype.ext
    change ((a i : ℂ → ℂ) : EE y) = 0
    rw [h0 i h]; rfl

lemma vecK_apply {I : Type} (W : Set ℂ) (y : ℂ) (S : Finset I) (a : I → ℂ → ℂ)
    (h0 : ∀ i, i ∉ S → a i = 0) (hm : ∀ i, MeromorphicOn (a i) W) (i : I) :
    ((vecK W y S a h0 hm i : Kf W y) : EE y) = (a i : EE y) := rfl

lemma clear_den {κ : Type} (S : Finset κ) (f : κ → ℂ → ℂ) (y : ℂ)
    (h : ∀ k ∈ S, MeromorphicAt (f k) y) :
    ∃ M : ℕ, ∀ k ∈ S, AnalyticAt ℂ (fun z => (z - y) ^ M * f k z) y := by
  choose! n hn using h
  refine ⟨S.sup n, fun k hk => ?_⟩
  have h1 : n k ≤ S.sup n := Finset.le_sup hk
  have h2 : (fun z => (z - y) ^ (S.sup n) * f k z)
      = fun z => (z - y) ^ (S.sup n - n k) * ((z - y) ^ n k • f k z) := by
    funext z
    rw [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
  rw [h2]
  have := hn k hk
  fun_prop

section
variable {F : AnalyticModule 1 ℂ}

def Dep (v : ℕ → F.obj ⊤) (N : ℕ) (y : ℂ) : Prop :=
  ∃ W : Opens ℂ, y ∈ W ∧ ∃ f : Fin N → ℂ → ℂ, (∀ k, Hol 1 W (f k)) ∧
    (∃ k, ¬ ∀ᶠ z in 𝓝 y, f k z = 0) ∧ ∑ k, F.mul W (f k) (F.res le_top (v k)) = 0

lemma dep_of_E {U : Opens ℂ} (R : Pres F U) (v : ℕ → F.obj ⊤) (N : ℕ) (W : Set ℂ)
    (hW : IsPreconnected W) (hWU : W ⊆ U) {y y' : ℂ} (hy : y ∈ W) (hy' : y' ∈ W)
    (S : Finset R.I) (a : Fin N → R.I → ℂ → ℂ) (h0 : ∀ k i, i ∉ S → a k i = 0)
    (hm : ∀ k i, MeromorphicOn (a k i) W)
    (W0 : Opens ℂ) (hyW0 : y ∈ W0) (hWU0 : W0 ≤ U) (hol : ∀ k i, Hol 1 W0 (a k i))
    (hv : ∀ k : Fin N, F.res le_top (v k) = cmb R.s hWU0 S (a k))
    (hbm : ∀ j i, MeromorphicOn (R.b j i) W)
    (c : Fin N → EE y') (hc : c ≠ 0)
    (hs : ∑ k, c k • (bc (vecK W y' S (a k) (h0 k) (hm k)) : R.I →₀ EE y') ∈
      Submodule.span (EE y') (Set.range fun j => (bc (vecK W y' (R.b j).support (R.b j)
        (fun _ hi => Finsupp.notMem_support_iff.1 hi) (hbm j)) : R.I →₀ EE y'))) :
    Dep v N y := by
  classical
  obtain ⟨c', hc', hs'⟩ := descent _ _ c hc hs
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hs'
  obtain ⟨ρ, hρ⟩ := hs'
  choose γ hγm hγ using fun k => (c' k).2
  choose r hrm hr using fun j => (ρ j).2
  set T := S ∪ ρ.support.biUnion fun j => (R.b j).support with hT
  have hTb : ∀ j ∈ ρ.support, (R.b j).support ⊆ T := fun j hj =>
    (Finset.subset_biUnion_of_mem (fun j => (R.b j).support) hj).trans Finset.subset_union_right
  -- identity of functions near y
  have hid : ∀ i, ∀ᶠ z in 𝓝[≠] y, ∑ k, γ k z * a k i z = ∑ j ∈ ρ.support, r j z * R.b j i z := by
    intro i
    have e1 := congrArg (fun w : R.I →₀ Kf W y' => ((w i : Kf W y') : EE y')) hρ
    simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, vecK_apply, ← hγ, ← hr] at e1
    have e2 : ((fun z => ∑ k, γ k z * a k i z - ∑ j ∈ ρ.support, r j z * R.b j i z : ℂ → ℂ) : EE y')
        = ((fun _ => 0 : ℂ → ℂ) : EE y') := by
      have : ((fun z => ∑ k, γ k z * a k i z : ℂ → ℂ) : EE y')
          = ((fun z => ∑ j ∈ ρ.support, r j z * R.b j i z : ℂ → ℂ) : EE y') := by
        rw [germ_sum, germ_sum]; exact e1.symm
      have h3 := Germ.coe_eq.1 this
      refine Germ.coe_eq.2 ?_
      filter_upwards [h3] with z hz
      rw [hz, sub_self]
    have hmm : MeromorphicOn (fun z => ∑ k, γ k z * a k i z - ∑ j ∈ ρ.support, r j z * R.b j i z) W :=
      fun x hx => (mero_sum _ fun k _ => (hγm k x hx).mul (hm k i x hx)).sub
        (mero_sum _ fun j _ => (hrm j x hx).mul (hbm j i x hx))
    filter_upwards [mero_ident hW hmm hy hy' (germ_freq e2)] with z hz
    exact sub_eq_zero.1 hz
  obtain ⟨k0, hk0⟩ : ∃ k0, c' k0 ≠ 0 := by
    by_contra hn; push Not at hn; exact hc' (funext hn)
  have hγ0 : ¬ ∀ᶠ z in 𝓝[≠] y, γ k0 z = 0 := by
    intro hz
    apply hk0
    apply Subtype.ext
    rw [← hγ k0]
    exact germ_eq (g := fun _ => 0) (mero_ident hW (hγm k0) hy' hy hz.frequently)
  obtain ⟨M1, hM1⟩ := clear_den Finset.univ γ y fun k _ => hγm k y hy
  obtain ⟨M2, hM2⟩ := clear_den ρ.support r y fun j _ => hrm j y hy
  let C : Fin N → ℂ → ℂ := fun k z => (z - y) ^ M2 * ((z - y) ^ M1 * γ k z)
  let D : R.J → ℂ → ℂ := fun j z => if j ∈ ρ.support then (z - y) ^ M1 * ((z - y) ^ M2 * r j z) else 0
  have hC : ∀ k, AnalyticAt ℂ (C k) y := fun k => by
    have := hM1 k (Finset.mem_univ _); fun_prop
  have hD : ∀ j, AnalyticAt ℂ (D j) y := fun j => by
    by_cases hj : j ∈ ρ.support
    · simp only [D, if_pos hj]; have := hM2 j hj; fun_prop
    · simp only [D, if_neg hj]; exact analyticAt_const
  have hid2 : ∀ i, ∀ᶠ z in 𝓝 y, ∑ k, C k z * a k i z = ∑ j ∈ ρ.support, D j z * R.b j i z := by
    intro i
    have a1 : AnalyticAt ℂ (fun z => ∑ k, C k z * a k i z) y :=
      Finset.analyticAt_fun_sum _ fun k _ => (hC k).mul (holC.1 (hol k i) y hyW0)
    have a2 : AnalyticAt ℂ (fun z => ∑ j ∈ ρ.support, D j z * R.b j i z) y :=
      Finset.analyticAt_fun_sum _ fun j _ => (hD j).mul (holC.1 (R.hb j i) y (hWU hy))
    refine (a1.frequently_eq_iff_eventually_eq a2).1 (Eventually.frequently ?_)
    filter_upwards [hid i] with z hz
    have e1 : ∑ k, C k z * a k i z = (z - y) ^ M2 * (z - y) ^ M1 * ∑ k, γ k z * a k i z := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [C]; ring
    have e2 : ∑ j ∈ ρ.support, D j z * R.b j i z
        = (z - y) ^ M2 * (z - y) ^ M1 * ∑ j ∈ ρ.support, r j z * R.b j i z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by simp only [D, if_pos hj]; ring
    rw [e1, e2, hz]
  have hev : ∀ᶠ z in 𝓝 y, z ∈ W0 ∧ (∀ k, AnalyticAt ℂ (C k) z) ∧
      (∀ j ∈ ρ.support, AnalyticAt ℂ (D j) z) ∧
      ∀ i ∈ T, ∑ k, C k z * a k i z = ∑ j ∈ ρ.support, D j z * R.b j i z :=
    Eventually.and (W0.isOpen.mem_nhds hyW0) ((eventually_all.2 fun k => (hC k).eventually_analyticAt).and
      (((eventually_all_finset _).2 fun j _ => (hD j).eventually_analyticAt).and
        ((eventually_all_finset _).2 fun i _ => hid2 i)))
  obtain ⟨N1, hN1, hN1o, hyN1⟩ := eventually_nhds_iff.1 hev
  let W1 : Opens ℂ := ⟨N1, hN1o⟩
  have h10 : W1 ≤ W0 := fun z hz => (hN1 z hz).1
  have h1U : W1 ≤ U := h10.trans hWU0
  have hCh : ∀ k, Hol 1 W1 (C k) := fun k => holC.2 fun z hz => (hN1 z hz).2.1 k
  have hDh : ∀ j, Hol 1 W1 (D j) := fun j => holC.2 fun z hz => by
    by_cases hj : j ∈ ρ.support
    · exact (hN1 z hz).2.2.1 j hj
    · simp only [D, if_neg hj]; exact analyticAt_const
  refine ⟨W1, hyN1, C, hCh, ⟨k0, fun hz => hγ0 ?_⟩, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hz, self_mem_nhdsWithin] with z h1 (h2 : z ≠ y)
    have : z - y ≠ 0 := sub_ne_zero.2 h2
    simpa [C, this] using h1
  · have s1 : ∀ k : Fin N, F.mul W1 (C k) (F.res le_top (v k))
        = cmb R.s h1U T (fun i => C k * a k i) := by
      intro k
      rw [← F.trans le_top h10, hv k, cmb_res _ _ _ _ (hol k),
        cmb_mul _ _ _ (fun i => hol_mono h10 (hol k i)) (hCh k)]
      exact cmb_mono _ _ Finset.subset_union_left fun i hi => by simp only [h0 k i hi, mul_zero]
    have hh1 : ∀ k i, Hol 1 W1 (C k * a k i) := fun k i => hol_mul (hCh k) (hol_mono h10 (hol k i))
    have hh2 : ∀ j i, Hol 1 W1 (D j * R.b j i) := fun j i =>
      hol_mul (hDh j) (hol_mono h1U (R.hb j i))
    rw [Finset.sum_congr rfl fun k _ => s1 k, cmb_sum _ _ _ _ hh1]
    have s2 : cmb R.s h1U T (fun i => ∑ k, C k * a k i)
        = cmb R.s h1U T (fun i => ∑ j ∈ ρ.support, D j * R.b j i) := by
      refine cmb_congr _ _ _ (fun i => hol_sum _ fun k _ => hh1 k i)
        (fun i => hol_sum _ fun j _ => hh2 j i) fun i hi z hz => ?_
      simpa using (hN1 z hz).2.2.2 i hi
    rw [s2, ← cmb_sum _ _ _ _ hh2]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← cmb_mul _ _ _ (fun i => hol_mono h1U (R.hb j i)) (hDh j)]
    have := congrArg (F.res h1U) (R.rel j T (hTb j hj))
    rw [cmb_res _ _ _ _ (R.hb j), map_zero] at this
    rw [this, map_zero]

/-- simultaneous local expressions -/
lemma common {U : Opens ℂ} (R : Pres F U) (v : ℕ → F.obj ⊤) (N : ℕ) {y : ℂ} (hy : y ∈ U) :
    ∃ ε > 0, ∃ h : (⟨Metric.ball y ε, Metric.isOpen_ball⟩ : Opens ℂ) ≤ U,
      ∃ (S : Finset R.I) (a : Fin N → R.I → ℂ → ℂ), (∀ k i, i ∉ S → a k i = 0) ∧
        (∀ k i, Hol 1 ⟨Metric.ball y ε, Metric.isOpen_ball⟩ (a k i)) ∧
        ∀ k : Fin N, F.res le_top (v k) = cmb R.s h S (a k) := by
  classical
  choose W e hyW S a h0 ha hat using fun k : Fin N => R.gen U le_rfl (F.res le_top (v k)) y hy
  have hev : ∀ᶠ z in 𝓝 y, z ∈ U ∧ ∀ k, z ∈ W k :=
    Eventually.and (U.isOpen.mem_nhds hy) (eventually_all.2 fun k => (W k).isOpen.mem_nhds (hyW k))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hW : ∀ k, (⟨Metric.ball y ε, Metric.isOpen_ball⟩ : Opens ℂ) ≤ W k := fun k z hz =>
    (hb z hz).2 k
  refine ⟨ε, hε, fun z hz => (hb z hz).1, Finset.univ.biUnion S, a, fun k i hi => ?_,
    fun k i => hol_mono (hW k) (ha k i), fun k => ?_⟩
  · exact h0 k i fun h => hi (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, h⟩)
  · rw [← cmb_mono _ _ (Finset.subset_biUnion_of_mem S (Finset.mem_univ k)) (h0 k)]
    have := congrArg (F.res (hW k)) (hat k)
    rw [cmb_res _ _ _ _ (ha k), F.trans, F.trans] at this
    exact this
end

lemma dep_all (F : QCoh 1 ℂ) (v : ℕ → F.1.obj ⊤) (N : ℕ) {y0 : ℂ} (h0 : Dep v N y0) :
    ∀ y, Dep v N y := by
  classical
  have hsub : (Set.univ : Set ℂ) ⊆ {y | Dep v N y} := by
    refine isPreconnected_univ.subset_of_closure_inter_subset ?_ ⟨y0, trivial, h0⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro y ⟨W, hyW, f, hf, ⟨k, hk⟩, hs⟩
      have hk' := ((holC.1 (hf k) y hyW).eventually_eq_zero_or_eventually_ne_zero).resolve_left hk
      filter_upwards [W.isOpen.mem_nhds hyW, spread hk'] with y' h1 h2
      refine ⟨W, h1, f, hf, ⟨k, fun h => ?_⟩, hs⟩
      obtain ⟨z, h3, h4⟩ := (h2.and (nhdsWithin_le_nhds h)).exists
      exact h3 h4
    · rintro y ⟨hy, -⟩
      obtain ⟨r, hr, ⟨R⟩⟩ := pres F y
      obtain ⟨ε, hε, hU, S, a, ha0, ha, hv⟩ := common R v N (y := y) (Metric.mem_ball_self hr)
      obtain ⟨y', hy', hyW'⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually
        (Metric.ball_mem_nhds y hε)).exists
      obtain ⟨W, hW, f, hf, ⟨k0, hk0⟩, hs⟩ := hy'
      let V : Opens ℂ := W ⊓ ⟨Metric.ball y ε, Metric.isOpen_ball⟩
      have hV1 : V ≤ W := inf_le_left
      have hV2 : V ≤ ⟨Metric.ball y ε, Metric.isOpen_ball⟩ := inf_le_right
      have hfa : ∀ k i, Hol 1 V (f k * a k i) := fun k i =>
        hol_mul (hol_mono hV1 (hf k)) (hol_mono hV2 (ha k i))
      have hz : cmb R.s (hV2.trans hU) S (fun i => ∑ k, f k * a k i) = 0 := by
        rw [← cmb_sum _ _ _ _ hfa, ← map_zero (F.1.res hV1), ← hs, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [res_mul _ _ (hf k), F.1.trans, ← F.1.trans le_top hV2, hv k, cmb_res _ _ _ _ (ha k),
          cmb_mul _ _ _ (fun i => hol_mono hV2 (ha k i)) (hol_mono hV1 (hf k))]
      obtain ⟨W2, hW2, hyW2, r2, hr2, hrz⟩ := R.syz V _ S _
        (fun i hi => Finset.sum_eq_zero fun k _ => by rw [ha0 k i hi, mul_zero])
        (fun i => hol_sum _ fun k _ => hfa k i) hz y' ⟨hW, hyW'⟩
      refine dep_of_E R v N (Metric.ball y ε) (convex_ball y ε).isPreconnected hU
        (Metric.mem_ball_self hε) hyW' S a ha0 (fun k i x hx => an_mero (ha k i) hx) _
        (Metric.mem_ball_self hε) hU ha hv (fun j i x hx => an_mero (R.hb j i) (hU hx))
        (fun k => (f k : EE y')) ?_ ?_
      · intro h
        have h1 : (f k0 : EE y') = ((fun _ => 0 : ℂ → ℂ) : EE y') := congrFun h k0
        refine hk0 (((holC.1 (hf k0) y' hW).eventually_eq_zero_or_eventually_ne_zero).resolve_right
          fun hn => ?_)
        obtain ⟨z, h2, h3⟩ := ((germ_freq h1).and_eventually hn).exists
        exact h3 h2
      · have : ∑ k, (f k : EE y') • (bc (vecK (Metric.ball y ε) y' S (a k) (ha0 k)
            (fun i x hx => an_mero (ha k i) hx)) : R.I →₀ EE y')
            = ∑ j ∈ r2.support, (r2 j : EE y') • (bc (vecK (Metric.ball y ε) y' (R.b j).support (R.b j)
              (fun _ hi => Finsupp.notMem_support_iff.1 hi)
              (fun i x hx => an_mero (R.hb j i) (hU hx))) : R.I →₀ EE y') := by
          ext i
          rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
          change ∑ k, (f k : EE y') * (a k i : EE y') = ∑ j ∈ r2.support, (r2 j : EE y') * (R.b j i : EE y')
          have e1 := germ_sum (y := y') Finset.univ (fun k z => f k z * a k i z)
          have e2 := germ_sum (y := y') r2.support (fun j z => r2 j z * R.b j i z)
          refine Eq.trans e1.symm (Eq.trans (germ_eq ?_) e2)
          filter_upwards [nhdsWithin_le_nhds (W2.isOpen.mem_nhds hyW2)] with z hz
          have := hrz i z hz
          simpa using this
        rw [this]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact fun y => hsub trivial

end part7

section part8

section
variable {F : AnalyticModule 1 ℂ} (v : ℕ → F.obj ⊤)

lemma rel_res {N : ℕ} {W W' : Opens ℂ} (h : W' ≤ W) {f : Fin N → ℂ → ℂ} (hf : ∀ k, Hol 1 W (f k))
    (h0 : ∑ k, F.mul W (f k) (F.res le_top (v k)) = 0) :
    ∑ k, F.mul W' (f k) (F.res le_top (v k)) = 0 := by
  have := congrArg (F.res h) h0
  rw [map_zero, map_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => by rw [res_mul _ _ (hf k), F.trans]

def LKer (N : ℕ) : LocP (Fin N → ℂ) where
  P x f := ∃ W : Opens ℂ, x ∈ W ∧ (∀ k, Hol 1 W (fun z => f z k)) ∧
    ∑ k, F.mul W (fun z => f z k) (F.res le_top (v k)) = 0
  congr {x f g} h := by
    rintro ⟨W, hx, hf, h0⟩
    obtain ⟨N1, hN1, hN1o, hxN1⟩ := eventually_nhds_iff.1 h
    let W' : Opens ℂ := W ⊓ ⟨N1, hN1o⟩
    have hW' : W' ≤ W := inf_le_left
    have hg : ∀ k, Hol 1 W' (fun z => g z k) := fun k => holC.2 fun z hz =>
      (holC.1 (hf k) z hz.1).congr (by
        filter_upwards [hN1o.mem_nhds hz.2] with w hw; rw [hN1 w hw])
    refine ⟨W', ⟨hx, hxN1⟩, hg, ?_⟩
    rw [← rel_res v hW' hf h0]
    exact Finset.sum_congr rfl fun k _ => mul_congr F (hg k) (hol_mono hW' (hf k))
      (fun z hz => by rw [hN1 z hz.2]) _
  zero x := ⟨⊤, trivial, fun _ => hol_zero _, Finset.sum_eq_zero fun k _ => mul_zero_fn F _ _⟩
  add {x f g} := by
    rintro ⟨W, hx, hf, h0⟩ ⟨W', hx', hg, h0'⟩
    have hf' := fun k => hol_mono (inf_le_left : W ⊓ W' ≤ W) (hf k)
    have hg' := fun k => hol_mono (inf_le_right : W ⊓ W' ≤ W') (hg k)
    refine ⟨W ⊓ W', ⟨hx, hx'⟩, fun k => hol_add (hf' k) (hg' k), ?_⟩
    have e1 := rel_res v (inf_le_left : W ⊓ W' ≤ W) hf h0
    have e2 := rel_res v (inf_le_right : W ⊓ W' ≤ W') hg h0'
    have e3 := congrArg₂ (· + ·) e1 e2
    simp only [add_zero, ← Finset.sum_add_distrib] at e3
    rw [← e3]
    exact Finset.sum_congr rfl fun k _ => F.plus _ _ _ (hf' k) (hg' k) _
  smul {x a f} ha := by
    rintro ⟨W, hx, hf, h0⟩
    obtain ⟨N1, hN1, hN1o, hxN1⟩ := eventually_nhds_iff.1 ha.eventually_analyticAt
    let W' : Opens ℂ := W ⊓ ⟨N1, hN1o⟩
    have hW' : W' ≤ W := inf_le_left
    have ha' : Hol 1 W' a := holC.2 fun z hz => hN1 z hz.2
    have hf' := fun k => hol_mono hW' (hf k)
    refine ⟨W', ⟨hx, hxN1⟩, fun k => hol_mul ha' (hf' k), ?_⟩
    have e := congrArg (F.mul W' a) (rel_res v hW' hf h0)
    rw [map_zero, map_sum] at e
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => F.times _ _ _ ha' (hf' k) _

variable {v}

lemma LKer_an {N : ℕ} {x : ℂ} {f : ℂ → Fin N → ℂ} (h : (LKer v N).P x f) (k : Fin N) :
    AnalyticAt ℂ (fun z => f z k) x := by
  obtain ⟨W, hx, hf, -⟩ := h
  exact holC.1 (hf k) x hx

lemma last_zero {r : ℕ} {x : ℂ} (hno : ¬ Dep v r x) {f : ℂ → Fin (r + 1) → ℂ}
    (h : (LKer v (r + 1)).P x f) (hl : ∀ᶠ z in 𝓝 x, f z (Fin.last r) = 0) :
    ∀ᶠ z in 𝓝 x, f z = 0 := by
  obtain ⟨W, hx, hf, h0⟩ := h
  obtain ⟨N1, hN1, hN1o, hxN1⟩ := eventually_nhds_iff.1 hl
  let W' : Opens ℂ := W ⊓ ⟨N1, hN1o⟩
  have hW' : W' ≤ W := inf_le_left
  have h1 := rel_res v hW' hf h0
  rw [Fin.sum_univ_castSucc, mul_congr F (hol_mono hW' (hf _)) (hol_zero W')
    (fun z hz => hN1 z hz.2), mul_zero_fn, add_zero] at h1
  have h2 : ∀ k : Fin r, ∀ᶠ z in 𝓝 x, f z k.castSucc = 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := hc
    exact hno ⟨W', ⟨hx, hxN1⟩, fun k z => f z k.castSucc, fun k => hol_mono hW' (hf _),
      ⟨k, fun h => (hk.and_eventually h).exists.elim fun z hz => hz.1 hz.2⟩, h1⟩
  filter_upwards [eventually_all.2 h2, hl] with z h3 h4
  funext k
  refine Fin.lastCases h4 (fun k => h3 k) k

lemma single_sum (F : AnalyticModule 1 ℂ) {W : Opens ℂ} (q : ℂ → ℂ) (x : Unit → F.obj W) :
    (Finsupp.single () q).sum (fun i f => F.mul W f (x i)) = F.mul W q (x ()) :=
  Finsupp.sum_single_index (h := fun i f => F.mul W f (x i)) (mul_zero_fn F W _)

open Classical in
lemma ker_qc {r : ℕ} (hall : ∀ y, Dep v (r + 1) y) (hno : ∀ y, ¬ Dep v r y) :
    QuasiCoherent (Sh (LKer v (r + 1))) := by
  refine qc_of_free _ fun x => ?_
  have hex : ∃ n : ℕ, ∃ g, (LKer v (r + 1)).P x g ∧ ∃ u, AnalyticAt ℂ u x ∧ u x ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, g z (Fin.last r) = (z - x) ^ n • u z := by
    obtain ⟨W, hx, f, hf, ⟨k, hk⟩, h0⟩ := hall x
    have hP : (LKer v (r + 1)).P x (fun z k => f k z) := ⟨W, hx, hf, h0⟩
    have hl : ¬ ∀ᶠ z in 𝓝 x, f (Fin.last r) z = 0 := fun h => hk (by
      filter_upwards [last_zero (hno x) hP h] with z hz using congrFun hz k)
    obtain ⟨n, u, hu⟩ := ((LKer_an hP (Fin.last r)).exists_eventuallyEq_pow_smul_nonzero_iff).2 hl
    exact ⟨n, _, hP, u, hu⟩
  set n := Nat.find hex with hn
  obtain ⟨g, hg, u, hu, hu0, hgu⟩ := Nat.find_spec hex
  obtain ⟨W, hxW, hgW, hg0⟩ := id hg
  have hev : ∀ᶠ z in 𝓝 x, z ∈ W ∧ AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      g z (Fin.last r) = (z - x) ^ n • u z :=
    Eventually.and (W.isOpen.mem_nhds hxW) (hu.eventually_analyticAt.and
      ((hu.continuousAt.eventually_ne hu0).and hgu))
  obtain ⟨N1, hN1, hN1o, hxN1⟩ := eventually_nhds_iff.1 hev
  let U : Opens ℂ := ⟨N1, hN1o⟩
  have hgP : ∀ y ∈ U, (LKer v (r + 1)).P y g := fun y hy => ⟨W, (hN1 y hy).1, hgW, hg0⟩
  have hgne : ∀ y ∈ U, y ≠ x → g y (Fin.last r) ≠ 0 := fun y hy hyx => by
    rw [(hN1 y hy).2.2.2]
    exact smul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hyx)) (hN1 y hy).2.2.1
  let s0 : (Sh (LKer v (r + 1))).obj U := mkS _ U (fun z => if z ∈ U then g z else 0)
    (fun z hz => if_neg hz) (fun y hy => (LKer v (r + 1)).congr (by
      filter_upwards [U.isOpen.mem_nhds hy] with z (hz : z ∈ U)
      rw [if_pos hz]) (hgP y hy))
  have hs0 : ∀ z ∈ U, vl s0 z = g z := fun z hz => if_pos hz
  refine ⟨U, hxN1, Unit, fun _ => s0, ?_, ?_⟩
  · intro V hV t y hy
    have hyU := hV hy
    have htP := vl_P t hy
    have hta := LKer_an htP (Fin.last r)
    have hga := LKer_an (hgP y hyU) (Fin.last r)
    obtain ⟨q, hq, hqe⟩ : ∃ q, AnalyticAt ℂ q y ∧
        ∀ᶠ z in 𝓝 y, vl t z (Fin.last r) = q z * g z (Fin.last r) := by
      by_cases hyx : y = x
      · subst hyx
        by_cases h0 : ∀ᶠ z in 𝓝 y, vl t z (Fin.last r) = 0
        · exact ⟨0, analyticAt_const, by filter_upwards [h0] with z hz; simp [hz]⟩
        · obtain ⟨m, w, hw, hw0, hmw⟩ := (hta.exists_eventuallyEq_pow_smul_nonzero_iff).2 h0
          have hnm : n ≤ m := Nat.find_min' hex ⟨_, htP, w, hw, hw0, hmw⟩
          refine ⟨fun z => (z - y) ^ (m - n) * (w z / u z), ?_, ?_⟩
          · have := hw.div hu hu0
            fun_prop
          · filter_upwards [hmw, U.isOpen.mem_nhds hyU] with z h1 h2
            have h3 := (hN1 z h2).2.2
            rw [h1, h3.2, smul_eq_mul, smul_eq_mul, ← Nat.sub_add_cancel hnm, pow_add,
              Nat.add_sub_cancel]
            field_simp [h3.1]
      · have hne := hgne y hyU hyx
        refine ⟨fun z => vl t z (Fin.last r) / g z (Fin.last r), hta.div hga hne, ?_⟩
        filter_upwards [hga.continuousAt.eventually_ne hne] with z hz
        rw [div_mul_cancel₀ _ hz]
    have hnq : AnalyticAt ℂ (fun z => - q z) y := hq.neg
    have hPd := (LKer v (r + 1)).add htP ((LKer v (r + 1)).smul hnq (hgP y hyU))
    have hz := last_zero (hno y) hPd (by
      filter_upwards [hqe] with z hz
      simp [hz])
    have hev2 : ∀ᶠ z in 𝓝 y, z ∈ V ∧ AnalyticAt ℂ q z ∧ vl t z = q z • g z :=
      Eventually.and (V.isOpen.mem_nhds hy) (hq.eventually_analyticAt.and (by
        filter_upwards [hz] with z hz
        simp only [Pi.add_apply, neg_smul] at hz
        exact add_neg_eq_zero.1 hz))
    obtain ⟨N2, hN2, hN2o, hyN2⟩ := eventually_nhds_iff.1 hev2
    let W2 : Opens ℂ := ⟨N2, hN2o⟩
    have hW2 : W2 ≤ V := fun z hz => (hN2 z hz).1
    have hqh : Hol 1 W2 q := holC.2 fun z hz => (hN2 z hz).2.1
    refine ⟨W2, hW2, hyN2, Finsupp.single () q, fun i => by simpa using hqh, ?_⟩
    rw [single_sum _ q fun _ => (Sh (LKer v (r + 1))).res (hW2.trans hV) s0]
    refine vl_ext fun z hz => ?_
    rw [vl_res _ _ hz, vl_mul hqh, vl_res _ _ hz, hs0 z (hV (hW2 hz)), (hN2 z hz).2.2]
  · intro V hV a ha h0 i z hz
    obtain rfl : i = () := rfl
    have ea : a = Finsupp.single () (a ()) := by ext i; simp
    rw [ea, single_sum _ _ fun _ => (Sh (LKer v (r + 1))).res hV s0] at h0
    have hp : ∀ z ∈ V, a () z * g z (Fin.last r) = 0 := fun z hz => by
      have := congrArg (fun s => vl (L := LKer v (r + 1)) (U := V) s z (Fin.last r)) h0
      rw [vl_mul (ha ()), vl_res _ _ hz, hs0 z (hV hz), vl_zero] at this
      simpa using this
    by_cases hzx : z = x
    · subst hzx
      have h1 : ∀ᶠ w in 𝓝[≠] z, a () w = 0 := by
        filter_upwards [nhdsWithin_le_nhds (V.isOpen.mem_nhds hz), self_mem_nhdsWithin]
          with w hw (hwz : w ≠ z)
        exact (mul_eq_zero.1 (hp w hw)).resolve_right (hgne w (hV hw) hwz)
      exact ((holC.1 (ha ()) z hz).frequently_zero_iff_eventually_zero.1 h1.frequently).self_of_nhds
    · exact (mul_eq_zero.1 (hp z hz)).resolve_right (hgne z (hV hz) hzx)
end

/-! inclusion of the kernel in the free sheaf -/
def ext0 {N : ℕ} (f : Fin N → ℂ) : ℕ → ℂ := fun m => if h : m < N then f ⟨m, h⟩ else 0
lemma ext0_add {N : ℕ} (f g : Fin N → ℂ) : ext0 (f + g) = ext0 f + ext0 g := by
  funext m; by_cases h : m < N <;> simp [ext0, h]
lemma ext0_smul {N : ℕ} (c : ℂ) (g : Fin N → ℂ) : ext0 (c • g) = c • ext0 g := by
  funext m; by_cases h : m < N <;> simp [ext0, h]
lemma ext0_zero {N : ℕ} : ext0 (0 : Fin N → ℂ) = 0 := by
  funext m; by_cases h : m < N <;> simp [ext0]

section
variable {F : AnalyticModule 1 ℂ} (v : ℕ → F.obj ⊤) (N : ℕ)

def incS {U : Opens ℂ} (t : (Sh (LKer v N)).obj U) : (Sh LFr).obj U :=
  mkS LFr U (fun z => ext0 (vl t z))
    (fun x hx => by
      have : vl t x = 0 := (Subtype.property (p := (· ∈ (LKer v N).sec U)) t).1 x hx
      change ext0 (vl t x) = 0
      rw [this, ext0_zero])
    (fun x hx => ⟨⟨Finset.range N, Eventually.of_forall fun y m hm => by
        have : ¬ m < N := by simpa using hm
        simp [ext0, this]⟩, fun m => by
        by_cases h : m < N
        · simp only [ext0, dif_pos h]; exact LKer_an (vl_P t hx) ⟨m, h⟩
        · simp only [ext0, dif_neg h]; exact analyticAt_const⟩)

lemma vl_incS {U : Opens ℂ} (t : (Sh (LKer v N)).obj U) (z : ℂ) :
    vl (incS v N t) z = ext0 (vl t z) := rfl

lemma incS_zero {U : Opens ℂ} : incS v N (0 : (Sh (LKer v N)).obj U) = 0 :=
  vl_ext fun z _ => by rw [vl_incS, vl_zero, vl_zero, ext0_zero]
lemma incS_add {U : Opens ℂ} (s t : (Sh (LKer v N)).obj U) :
    incS v N (s + t) = incS v N s + incS v N t :=
  vl_ext fun z _ => by rw [vl_incS, vl_add, vl_add, vl_incS, vl_incS, ext0_add]

def inc (h : QuasiCoherent (Sh (LKer v N))) : Arrow ⟨Sh (LKer v N), h⟩ FF where
  app U := { toFun := incS v N, map_zero' := incS_zero v N, map_add' := incS_add v N }
  natural {U V} h s := vl_ext (L := LFr) fun z hz => by
    refine Eq.trans ?_ (vl_res (L := LFr) h (incS v N s) hz).symm
    change ext0 _ = ext0 _
    exact congrArg ext0 (vl_res h s hz)
  linear U a ha s := vl_ext (L := LFr) fun z hz => by
    refine Eq.trans ?_ (vl_mul (L := LFr) ha (incS v N s) z).symm
    change ext0 _ = a z • ext0 _
    rw [← ext0_smul]
    exact congrArg ext0 (vl_mul ha s z)

lemma incS_eq {W U : Opens ℂ} (h : W ≤ U) (t : (Sh (LKer v N)).obj U)
    (ht : ∀ k, Hol 1 W (fun z => vl t z k)) :
    (Sh LFr).res h (incS v N t) =
      ∑ k : Fin N, (Sh LFr).mul W (fun z => vl t z k) ((Sh LFr).res le_top (epsF k)) := by
  refine vl_ext fun z hz => ?_
  rw [vl_res _ _ hz, vl_sum, vl_incS]
  funext m
  rw [Finset.sum_apply]
  have : ∀ k : Fin N, vl ((Sh LFr).mul W (fun z => vl t z k) ((Sh LFr).res le_top (epsF k))) z m
      = if m = k then vl t z k else 0 := by
    intro k
    rw [vl_mul (ht k), vl_res _ _ hz]
    change vl t z k * (Pi.single (k : ℕ) (1 : ℂ) : ℕ → ℂ) m = _
    rw [Pi.single_apply]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => this k]
  by_cases h : m < N
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp [ext0, h]
    · intro k _ hk
      rw [if_neg]; intro e; exact hk (Fin.ext e.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [ext0, h]
    · intro k _
      rw [if_neg]; intro e; exact h (e ▸ k.2)
end

def zeroArrow (A B : QCoh 1 ℂ) : Arrow A B where
  app U := 0
  natural h s := by simp
  linear U a _ s := by simp

lemma monic_indep (I : QCoh 1 ℂ) (i : Arrow FF I) (hi : Monic i) :
    ∀ N y, ¬ Dep (fun k => i.app ⊤ (epsF k)) N y := by
  intro N
  induction N with
  | zero => rintro y ⟨W, -, f, -, ⟨k, -⟩, -⟩; exact k.elim0
  | succ r ih =>
    intro y0 hd
    set v : ℕ → I.1.obj ⊤ := fun k => i.app ⊤ (epsF k) with hv
    have hall := dep_all I v (r + 1) hd
    have hqc := ker_qc hall ih
    have hz : ∀ (U : Opens ℂ) (t : (Sh (LKer v (r + 1))).obj U), i.app U (incS v (r + 1) t) = 0 := by
      intro U t
      refine sep _ _ fun x hx => ?_
      obtain ⟨W, hxW, hf, h0⟩ := vl_P t hx
      have hW : W ⊓ U ≤ W := inf_le_left
      have hf' := fun k => hol_mono hW (hf k)
      refine ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, ?_⟩
      refine (i.natural _ _).symm.trans ?_
      have e := incS_eq v (r + 1) (inf_le_right : W ⊓ U ≤ U) t hf'
      have e' := congrArg (i.app (W ⊓ U)) e
      refine e'.trans ?_
      have e2 := rel_res v hW hf h0
      refine Eq.trans ?_ e2
      refine (map_sum (i.app (W ⊓ U)) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      exact (i.linear _ _ (hf' k) _).trans (congrArg _ (i.natural _ _))
    have hm := hi ⟨_, hqc⟩ (inc v (r + 1) hqc) (zeroArrow _ _) (fun U s => by
      change i.app U (incS v (r + 1) s) = i.app U 0
      rw [hz, map_zero])
    obtain ⟨W, hyW, f, hf, ⟨k, hk⟩, h0⟩ := hd
    classical
    let t : (Sh (LKer v (r + 1))).obj W := mkS _ W (fun z => if z ∈ W then fun k => f k z else 0)
      (fun z hz => if_neg hz) (fun y hy => (LKer v (r + 1)).congr (f := fun z k => f k z) (by
        filter_upwards [W.isOpen.mem_nhds hy] with z (hz : z ∈ W)
        rw [if_pos hz]) ⟨W, hy, hf, h0⟩)
    have h1 : incS v (r + 1) t = 0 := hm W t
    apply hk
    filter_upwards [W.isOpen.mem_nhds hyW] with z (hz : z ∈ W)
    have h2 := congrArg (fun s => vl (L := LFr) s z k) h1
    simp only [vl_incS, vl_zero] at h2
    have h3 : vl t z = fun k => f k z := if_pos hz
    rw [h3] at h2
    simpa only [ext0, dif_pos k.2, Pi.zero_apply] using h2

end part8

section part9

lemma aux1 {A I : QCoh 1 ℂ} (φ : Arrow A I) {V V1 V2 V3 V4 W1 W2 W3 W4 : Opens ℂ}
    (h1 : V ≤ V1) (h2 : V ≤ V2) (h3 : V ≤ V3) (h4 : V ≤ V4)
    (k1 : V1 ≤ W1) (k2 : V2 ≤ W2) (k3 : V3 ≤ W3) (k4 : V4 ≤ W4)
    (T : A.1.obj W1) (E : A.1.obj W2) (X : A.1.obj W3) (Y : A.1.obj W4) {f g : ℂ → ℂ}
    (hf : Hol 1 V f) (hg : Hol 1 V g)
    (h : A.1.res (h1.trans k1) T + A.1.mul V f (A.1.res (h2.trans k2) E) =
      A.1.res (h3.trans k3) X + A.1.mul V g (A.1.res (h4.trans k4) Y)) :
    I.1.res h1 (I.1.res k1 (φ.app _ T)) + I.1.mul V f (I.1.res h2 (I.1.res k2 (φ.app _ E))) =
      I.1.res h3 (I.1.res k3 (φ.app _ X)) + I.1.mul V g (I.1.res h4 (I.1.res k4 (φ.app _ Y))) := by
  have h' := congrArg (φ.app V) h
  rw [map_add, map_add, φ.linear V f hf, φ.linear V g hg, φ.natural, φ.natural, φ.natural,
    φ.natural] at h'
  rw [I.1.trans, I.1.trans, I.1.trans, I.1.trans]
  exact h'

lemma aux2 {A I : QCoh 1 ℂ} (φ : Arrow A I) {V V1 V3 V4 W1 W3 W4 : Opens ℂ}
    (h1 : V ≤ V1) (h3 : V ≤ V3) (h4 : V ≤ V4)
    (k1 : V1 ≤ W1) (k3 : V3 ≤ W3) (k4 : V4 ≤ W4)
    (T : A.1.obj W1) (X : A.1.obj W3) (Y : A.1.obj W4) {g : ℂ → ℂ}
    (hg : Hol 1 V g)
    (h : A.1.res (h1.trans k1) T =
      A.1.res (h3.trans k3) X + A.1.mul V g (A.1.res (h4.trans k4) Y)) :
    I.1.res h1 (I.1.res k1 (φ.app _ T)) =
      I.1.res h3 (I.1.res k3 (φ.app _ X)) + I.1.mul V g (I.1.res h4 (I.1.res k4 (φ.app _ Y))) := by
  have h' := congrArg (φ.app V) h
  rw [map_add, φ.linear V g hg, φ.natural, φ.natural, φ.natural] at h'
  rw [I.1.trans, I.1.trans, I.1.trans]
  exact h'

section chain
variable {I : QCoh 1 ℂ} {p q : ℂ} (hpq : p ≠ q) (φ : Arrow (BB p q hpq) I)
  {U : Opens ℂ} {R : Pres I.1 U} (l : Fun R)

noncomputable def Vp (U : Opens ℂ) (p : ℂ) : Opens ℂ := U ⊓ off p

noncomputable def Xs (U : Opens ℂ) (k : Fin 3) (m : ℕ) : I.1.obj (Vp U p) :=
  I.1.res inf_le_right (φ.app (off p) (uS p q (k, m)))
noncomputable def Ys (U : Opens ℂ) (k : Fin 3) (m : ℕ) : I.1.obj (Vp U q) :=
  I.1.res inf_le_right (φ.app (off q) (wS p q (k, m)))
noncomputable def Es (U : Opens ℂ) (m : ℕ) : I.1.obj U :=
  I.1.res le_top (φ.app ⊤ (embS p q (epsF m)))

lemma r1 (m : ℕ) {V : Opens ℂ} (hU : V ≤ U) (hp : V ≤ Vp U p) (hq : V ≤ Vp U q) :
    I.1.res hq (Ys hpq φ U 0 m) + I.1.mul V (ess p * ess p) (I.1.res hU (Es hpq φ U m)) =
      I.1.res hp (Xs hpq φ U 0 m) + I.1.mul V (ess p) (I.1.res hq (Ys hpq φ U 1 m)) := by
  have hp' : V ≤ off p := hp.trans inf_le_right
  have hq' : V ≤ off q := hq.trans inf_le_right
  exact aux1 φ hq hU hp hq inf_le_right le_top inf_le_right inf_le_right
    (wS p q (0, m)) (embS p q (epsF m)) (uS p q (0, m)) (wS p q (1, m))
    (hol_mul (hol_ess hp') (hol_ess hp')) (hol_ess hp') (R1 p q m hp' hq')

lemma r2 (m : ℕ) {V : Opens ℂ} (hp : V ≤ Vp U p) (hq : V ≤ Vp U q) :
    I.1.res hq (Ys hpq φ U 1 m) =
      I.1.res hp (Xs hpq φ U 1 m) + I.1.mul V (ess q) (I.1.res hp (Xs hpq φ U 0 (m + 1))) := by
  have hp' : V ≤ off p := hp.trans inf_le_right
  have hq' : V ≤ off q := hq.trans inf_le_right
  exact aux2 φ hq hp hp inf_le_right inf_le_right inf_le_right
    (wS p q (1, m)) (uS p q (1, m)) (uS p q (0, m + 1)) (hol_ess hq') (R2 p q m hp' hq')

lemma an_near {c : ℂ → ℂ} {p : ℂ} (h : MeromorphicAt c p) : ∀ᶠ y in 𝓝[≠] p, AnalyticAt ℂ c y :=
  h.eventually_analyticAt

lemma stepA (m : ℕ) (hp : p ∈ U) (hUq : IsPreconnected (Vp U q : Set ℂ))
    (hX : ∀ y ∈ Vp U p, Val l inf_le_left (Xs hpq φ U 0 m) y 0) :
    (∀ y ∈ Vp U q, Val l inf_le_left (Ys hpq φ U 1 m) y 0) ∧ Val l le_rfl (Es hpq φ U m) p 0 := by
  have hpV : p ∈ Vp U q := ⟨hp, hpq⟩
  obtain ⟨cT, mT, vT⟩ := val_exists l (inf_le_left : Vp U q ≤ U) (Ys hpq φ U 0 m) hpV
  obtain ⟨cY, mY, vY⟩ := val_exists l (inf_le_left : Vp U q ≤ U) (Ys hpq φ U 1 m) hpV
  obtain ⟨cE, mE, vE⟩ := val_exists l (le_rfl : U ≤ U) (Es hpq φ U m) hp
  let V : Opens ℂ := Vp U p ⊓ Vp U q
  have hV1 : V ≤ Vp U p := inf_le_left
  have hV2 : V ≤ Vp U q := inf_le_right
  have hVU : V ≤ U := hV1.trans inf_le_left
  have hVp : V ≤ off p := hV1.trans inf_le_right
  have ev : ∀ᶠ y in 𝓝[≠] p, ∀ᶠ z in 𝓝[≠] y,
      cT z + ess p z * (- cY z) + ess p z * ess p z * cE z = 0 := by
    filter_upwards [nhdsWithin_le_nhds vT, nhdsWithin_le_nhds vY, nhdsWithin_le_nhds vE,
      nhdsWithin_le_nhds ((Vp U q).isOpen.mem_nhds hpV), self_mem_nhdsWithin]
      with y h1 h2 h3 h4 (h5 : y ≠ p)
    have hyp : y ∈ Vp U p := ⟨h4.1, h5⟩
    have hy : y ∈ V := ⟨hyp, h4⟩
    have hess : Hol 1 V (ess p) := hol_ess hVp
    have a1 := val_add l _ (val_res l _ hV2 hy h1) (val_mul l _ (hol_mul hess hess) (val_res l _ hVU hy h3))
    have a2 := val_add l _ (val_res l _ hV1 hy (hX y hyp)) (val_mul l _ hess (val_res l _ hV2 hy h2))
    rw [r1 hpq φ m hVU hV1 hV2] at a1
    filter_upwards [val_unique l _ a1 a2] with z hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hz
    linear_combination hz
  have hD : ∀ᶠ y in 𝓝[≠] p, AnalyticAt ℂ
      (fun z => cT z + ess p z * (- cY z) + ess p z * ess p z * cE z) y := by
    filter_upwards [an_near mT, an_near mY, an_near mE, self_mem_nhdsWithin]
      with y h1 h2 h3 (h5 : y ≠ p)
    have := ess_an h5
    fun_prop
  have hz := ess_zero mT mY.neg mE (collapse hD ev)
  constructor
  · refine val_zero_all l _ hUq hpV (val_congr l _ vY.self_of_nhds ?_)
    filter_upwards [hz] with z h
    exact (neg_eq_zero.1 h.2.1).symm
  · refine val_congr l _ vE.self_of_nhds ?_
    filter_upwards [hz] with z h
    exact h.2.2.symm

lemma stepB (m : ℕ) (hq : q ∈ U) (hUp : IsPreconnected (Vp U p : Set ℂ))
    (hY : ∀ y ∈ Vp U q, Val l inf_le_left (Ys hpq φ U 1 m) y 0) :
    ∀ y ∈ Vp U p, Val l inf_le_left (Xs hpq φ U 0 (m + 1)) y 0 := by
  have hqV : q ∈ Vp U p := ⟨hq, hpq.symm⟩
  obtain ⟨cZ, mZ, vZ⟩ := val_exists l (inf_le_left : Vp U p ≤ U) (Xs hpq φ U 1 m) hqV
  obtain ⟨cX, mX, vX⟩ := val_exists l (inf_le_left : Vp U p ≤ U) (Xs hpq φ U 0 (m + 1)) hqV
  let V : Opens ℂ := Vp U p ⊓ Vp U q
  have hV1 : V ≤ Vp U p := inf_le_left
  have hV2 : V ≤ Vp U q := inf_le_right
  have hVq : V ≤ off q := hV2.trans inf_le_right
  have ev : ∀ᶠ y in 𝓝[≠] q, ∀ᶠ z in 𝓝[≠] y,
      cZ z + ess q z * cX z + ess q z * ess q z * (0 : ℂ → ℂ) z = 0 := by
    filter_upwards [nhdsWithin_le_nhds vZ, nhdsWithin_le_nhds vX,
      nhdsWithin_le_nhds ((Vp U p).isOpen.mem_nhds hqV), self_mem_nhdsWithin]
      with y h1 h2 h4 (h5 : y ≠ q)
    have hyq : y ∈ Vp U q := ⟨h4.1, h5⟩
    have hy : y ∈ V := ⟨h4, hyq⟩
    have hess : Hol 1 V (ess q) := hol_ess hVq
    have a1 := val_res l _ hV2 hy (hY y hyq)
    have a2 := val_add l _ (val_res l _ hV1 hy h1) (val_mul l _ hess (val_res l _ hV1 hy h2))
    rw [r2 hpq φ m hV1 hV2] at a1
    filter_upwards [val_unique l _ a1 a2] with z hz
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hz ⊢
    linear_combination -hz
  have hD : ∀ᶠ y in 𝓝[≠] q, AnalyticAt ℂ
      (fun z => cZ z + ess q z * cX z + ess q z * ess q z * (0 : ℂ → ℂ) z) y := by
    filter_upwards [an_near mZ, an_near mX, self_mem_nhdsWithin] with y h1 h2 (h5 : y ≠ q)
    have := ess_an h5
    simp only [Pi.zero_apply, mul_zero, add_zero]
    fun_prop
  have hz := ess_zero mZ mX (MeromorphicAt.const 0 q) (collapse hD ev)
  refine val_zero_all l _ hUp hqV (val_congr l _ vX.self_of_nhds ?_)
  filter_upwards [hz] with z h
  exact h.2.1.symm

lemma chain (hp : p ∈ U) (hq : q ∈ U) (hUp : IsPreconnected (Vp U p : Set ℂ))
    (hUq : IsPreconnected (Vp U q : Set ℂ))
    (hX : ∀ y ∈ Vp U p, Val l inf_le_left (Xs hpq φ U 0 0) y 0) (m : ℕ) :
    Val l le_rfl (Es hpq φ U m) p 0 := by
  have : ∀ m, ∀ y ∈ Vp U p, Val l inf_le_left (Xs hpq φ U 0 m) y 0 := by
    intro m
    induction m with
    | zero => exact hX
    | succ m ih => exact stepB hpq φ l m hq hUp (stepA hpq φ l m hp hUq ih).1
  exact (stepA hpq φ l m hp hUq (this m)).2
end chain

lemma no_injective (I : QCoh 1 ℂ) (hI : InjectiveObject I) (i : Arrow FF I) (hi : Monic i) :
    False := by
  classical
  obtain ⟨r, hr, ⟨R⟩⟩ := pres I 0
  set U : Opens ℂ := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩ with hUdef
  let q : ℂ := ((r / 2 : ℝ) : ℂ)
  have hq0 : q ≠ 0 := by
    simp only [q, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hpq : (0 : ℂ) ≠ q := hq0.symm
  have hp : (0 : ℂ) ∈ U := Metric.mem_ball_self hr
  have hq : q ∈ U := by
    change q ∈ Metric.ball (0 : ℂ) r
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hc : ∀ a : ℂ, IsPreconnected (Vp U a : Set ℂ) := fun a => ball_punct 0 hr a
  have hUc : IsPreconnected (U : Set ℂ) := (convex_ball 0 r).isPreconnected
  obtain ⟨φ, hφ⟩ := hI FF (BB 0 q hpq) (emb 0 q hpq) (emb_monic 0 q hpq) i
  set v : ℕ → I.1.obj ⊤ := fun k => i.app ⊤ (epsF k) with hv
  have hφv : ∀ k, φ.app ⊤ (embS 0 q (epsF k)) = v k := fun k => hφ ⊤ (epsF k)
  -- finitely many generators for the first section
  have hqV : q ∈ Vp U 0 := ⟨hq, hq0⟩
  obtain ⟨W0, e0, hqW0, S0, a0, ha0, hah, hat⟩ :=
    R.gen (Vp U 0) inf_le_left (Xs hpq φ U 0 0) q hqV
  have hnull : ∀ l : Fun R, (∀ i ∈ S0, l.l i = 0) → ∀ m, Val l le_rfl (Es hpq φ U m) 0 0 := by
    intro l hl m
    refine chain hpq φ l hp hq (hc 0) (hc q) ?_ m
    refine val_zero_all l _ (hc 0) hqV ⟨W0, e0, hqW0, S0, a0, ha0, hah, hat, ?_⟩
    refine Eventually.of_forall fun z => ?_
    rw [Finset.sum_eq_zero fun i hi => by rw [hl i hi]; simp]; rfl
  obtain ⟨ε, hε, hU, S, a, h0a, ha, hva⟩ := common R v (S0.card + 1) hp
  set B : Opens ℂ := ⟨Metric.ball 0 ε, Metric.isOpen_ball⟩ with hB
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self hε
  have hma : ∀ k i, MeromorphicOn (a k i) {0} := fun k i x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact an_mero (ha k i) h0B
  have hmb : ∀ j i, MeromorphicOn (R.b j i) {0} := fun j i x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact an_mero (R.hb j i) hp
  have hbU : ∀ j i, MeromorphicOn (R.b j i) U := fun j i x hx => an_mero (R.hb j i) hx
  let A : Fin (S0.card + 1) → R.I →₀ EE 0 := fun k => bc (vecK {0} 0 S (a k) (h0a k) (hma k))
  let β : R.J → R.I →₀ EE 0 := fun j => bc (vecK {0} 0 (R.b j).support (R.b j)
    (fun _ hi => Finsupp.notMem_support_iff.1 hi) (hmb j))
  let β' : R.J ⊕ S0 → R.I →₀ Kf U 0 := Sum.elim (fun j => vecK U 0 (R.b j).support (R.b j)
    (fun _ hi => Finsupp.notMem_support_iff.1 hi) (hbU j)) (fun i => Finsupp.single i.1 1)
  have hA : ∀ k, A k ∈ Submodule.span (EE 0)
      (Set.range β ∪ (fun i => Finsupp.single i 1) '' (S0 : Set R.I)) := by
    intro k
    have hspan : A k ∈ Submodule.span (EE 0) (Set.range fun j => (bc (β' j) : R.I →₀ EE 0)) := by
      refine completeness β' (A k) fun L hL => ?_
      choose f hfm hf using fun i => (L (Finsupp.single i 1)).2
      let l : Fun R :=
        { l := fun i => if i ∈ S0 then 0 else f i
          mero := fun i => by
            split_ifs
            · exact fun x _ => MeromorphicAt.const 0 x
            · exact hfm i
          kill := by
            intro j y hy
            have hg : ∀ i, (((if i ∈ S0 then 0 else f i : ℂ → ℂ)) : EE 0)
                = (L (Finsupp.single i 1) : EE 0) := by
              intro i
              split_ifs with hi
              · have := hL (Sum.inr ⟨i, hi⟩)
                simp only [β', Sum.elim_inr] at this
                rw [this]; rfl
              · exact hf i
            refine mero_ident hUc (f := fun z => ∑ i ∈ (R.b j).support, R.b j i z *
              (if i ∈ S0 then 0 else f i : ℂ → ℂ) z) ?_ hy hp (germ_freq (g := fun _ => 0) ?_)
            · intro x hx
              refine mero_sum _ fun i _ => (hbU j i x hx).mul ?_
              split_ifs
              · exact MeromorphicAt.const 0 x
              · exact hfm i x hx
            · rw [germ_sum]
              have h1 := hL (Sum.inl j)
              simp only [β', Sum.elim_inl] at h1
              set w := vecK U 0 (R.b j).support (R.b j)
                (fun _ hi => Finsupp.notMem_support_iff.1 hi) (hbU j) with hw
              have h2 : L w = ∑ i ∈ (R.b j).support, w i * L (Finsupp.single i 1) := by
                conv_lhs => rw [← Finsupp.sum_single w]
                rw [Finsupp.sum_of_support_subset w (s := (R.b j).support)
                  Finsupp.support_onFinset_subset _ (fun i _ => by simp), map_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
              rw [h1] at h2
              have h3 := congrArg (fun x : Kf U 0 => (x : EE 0)) h2.symm
              simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h3
              refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
              rw [← hg i]; rfl }
      have hlS : ∀ i ∈ S0, l.l i = 0 := fun i hi => if_pos hi
      have hV0 := hnull l hlS k
      have hE : Es hpq φ U k = I.1.res le_top (v k) := by rw [Es, hφv]
      have hV1 : Val l le_rfl (Es hpq φ U k) 0 (fun z => ∑ i ∈ S, a k i z * l.l i z) := by
        refine ⟨B, hU, h0B, S, a k, h0a k, ha k, ?_, Eventually.of_forall fun _ => rfl⟩
        rw [hE, I.1.trans]; exact hva k
      have hz := germ_eq (val_unique l _ hV1 hV0)
      rw [germ_sum] at hz
      rw [Finsupp.sum_of_support_subset (A k) (s := S) ?_ _ (fun i _ => by simp)]
      · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
        have h4 : ((l.l i : ℂ → ℂ) : EE 0) = (L (Finsupp.single i 1) : EE 0) := by
          by_cases hi : i ∈ S0
          · have := hL (Sum.inr ⟨i, hi⟩)
            simp only [β', Sum.elim_inr] at this
            rw [this, hlS i hi]; rfl
          · rw [show l.l i = f i from if_neg hi]; exact hf i
        change (a k i : EE 0) * (L (Finsupp.single i 1) : EE 0) = _
        rw [← h4]; rfl
      · intro i hi
        by_contra hiS
        refine Finsupp.mem_support_iff.1 hi ?_
        change (a k i : EE 0) = 0
        rw [h0a k i hiS]; rfl
    refine Submodule.span_mono ?_ hspan
    rintro _ ⟨j | i, rfl⟩
    · exact Or.inl ⟨j, by ext i; rfl⟩
    · refine Or.inr ⟨i.1, i.2, ?_⟩
      simp [β', bc]
  obtain ⟨c, hc0, hcs⟩ := pigeon β S0 A hA
  exact monic_indep I i hi (S0.card + 1) 0 (dep_of_E R v _ {0} isPreconnected_singleton
    (Set.singleton_subset_iff.2 hp) rfl rfl S a h0a hma B h0B hU ha hva hmb c hc0 hcs)

end part9

end OMA.QCohC


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421073.main) := by
  intro h
  obtain ⟨I, hI, i, hi⟩ := h 1 ℂ OMA.QCohC.analytificationC OMA.QCohC.FF
  exact OMA.QCohC.no_injective I hI i hi
