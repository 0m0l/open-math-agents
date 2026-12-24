import OMAStatements.S_mo_474352
import Mathlib

namespace Sk

open OMA.S_mo_474352 Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

universe u

abbrev E := Fin 7 → ℝ

abbrev R3 := Fin 3 → ℝ

abbrev Fm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) := V [⋀^Fin k]→L[ℝ] ℝ

def N1 (z : E) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

def N2 (z : E) : ℝ := z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2

def W : Set E := {z | 0 < N1 z ∧ 0 < N2 z}

section Forms

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

def cv (q : V →L[ℝ] ℝ) : Fm V 1 := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) q

def wdg (p q : V →L[ℝ] ℝ) : Fm V 2 :=
  ContinuousAlternatingMap.alternatizeUncurryFin (p.smulRight (cv q))

def pl {k : ℕ} (G : V → V') (b : V' → Fm V' k) : V → Fm V k :=
  fun z => (b (G z)).compContinuousLinearMap (fderiv ℝ G z)

end Forms

def dx {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

def om3 (p : R3) : Fm R3 2 :=
  ((√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3) •
    (p 0 • wdg (dx 1) (dx 2) + p 1 • wdg (dx 2) (dx 0) + p 2 • wdg (dx 0) (dx 1))

def P (z : E) : R3 := ![z 0, z 1, z 2]

def om : E → Fm E 2 := pl P om3

def th0 (z : E) : E →L[ℝ] ℝ := z 3 • dx 4 - z 4 • dx 3 - z 5 • dx 6 + z 6 • dx 5

def th1 (z : E) : E →L[ℝ] ℝ := z 3 • dx 5 - z 5 • dx 3 - z 6 • dx 4 + z 4 • dx 6

def th2 (z : E) : E →L[ℝ] ℝ := z 3 • dx 6 - z 6 • dx 3 - z 4 • dx 5 + z 5 • dx 4

def sig0 (z : E) : Fm E 1 :=
  cv ((-2 * (√(N1 z))⁻¹ * (N2 z)⁻¹) • (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z))

def rot (u : R3) (v : Fin 4 → ℝ) : R3 :=
  ![(v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) * u 0 + 2 * (v 1 * v 2 - v 0 * v 3) * u 1
      + 2 * (v 1 * v 3 + v 0 * v 2) * u 2,
    2 * (v 1 * v 2 + v 0 * v 3) * u 0 + (v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2) * u 1
      + 2 * (v 2 * v 3 - v 0 * v 1) * u 2,
    2 * (v 1 * v 3 - v 0 * v 2) * u 0 + 2 * (v 2 * v 3 + v 0 * v 1) * u 1
      + (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 + v 3 ^ 2) * u 2]

def F (z : E) : E :=
  let r := rot (P z) ![z 3, z 4, z 5, z 6]
  ![r 0 / N2 z, r 1 / N2 z, r 2 / N2 z, z 3, z 4, z 5, z 6]

def nrm (z : E) : E :=
  ![z 0 / √(N1 z), z 1 / √(N1 z), z 2 / √(N1 z),
    z 3 / √(N2 z), z 4 / √(N2 z), z 5 / √(N2 z), z 6 / √(N2 z)]

abbrev Sm {k : ℕ} (b : E → Fm E k) : Prop := ContDiffOn ℝ ∞ b W

def Cl {k : ℕ} (b : E → Fm E k) : Prop := Sm b ∧ ∀ z ∈ W, extDeriv b z = 0

def Ex {k : ℕ} (a : E → Fm E (k + 1)) : Prop :=
  ∃ ρ : E → Fm E k, Sm ρ ∧ ∀ z ∈ W, extDeriv ρ z = a z

structure Gd (G : E → E) : Prop where
  sm : ContDiffOn ℝ ∞ G W
  n1 : ∀ z ∈ W, N1 (G z) = N1 z
  n2 : ∀ z ∈ W, N2 (G z) = N2 z

structure Df (G : E → E) : Prop extends Gd G where
  inv : ∃ G' : E → E, Gd G' ∧ (∀ z ∈ W, G' (G z) = z) ∧ ∀ z ∈ W, G (G' z) = z

def ee (i : Fin 7) : E := Pi.single i 1

def Tp (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    (σ ![ee (π 0)] * a ![ee (π 1), ee (π 2)] * b ![ee (π 3), ee (π 4)] * l (ee (π 5)) *
      m (ee (π 6)))

def psi : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def wt (z : E) : ℝ := psi (N1 z) * psi (N2 z)

def dens (σ : E → Fm E 1) (a b : E → Fm E 2) (z : E) : ℝ :=
  wt z * Tp (σ z) (a z) (b z) (fderiv ℝ N1 z) (fderiv ℝ N2 z)

def T (σ : E → Fm E 1) (a b : E → Fm E 2) : ℝ := ∫ z, dens σ a b z

theorem two_le : (2 : ℕ∞ω) ≤ ∞ :=
  show ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) from WithTop.coe_le_coe.2 le_top

theorem cont_N1 : Continuous N1 := by unfold N1; fun_prop

theorem cont_N2 : Continuous N2 := by unfold N2; fun_prop

theorem W_open : IsOpen W :=
  (isOpen_lt continuous_const cont_N1).inter (isOpen_lt continuous_const cont_N2)

theorem Gd.mem {G : E → E} (h : Gd G) {z : E} (hz : z ∈ W) : G z ∈ W := by
  refine ⟨?_, ?_⟩
  · rw [h.n1 z hz]; exact hz.1
  · rw [h.n2 z hz]; exact hz.2

theorem Gd.comp {G H : E → E} (hG : Gd G) (hH : Gd H) : Gd (G ∘ H) where
  sm := hG.sm.comp hH.sm fun _ hz => hH.mem hz
  n1 z hz := (hG.n1 _ (hH.mem hz)).trans (hH.n1 z hz)
  n2 z hz := (hG.n2 _ (hH.mem hz)).trans (hH.n2 z hz)

theorem cv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : V →L[ℝ] ℝ)
    (v : Fin 1 → V) : cv q v = q (v 0) := rfl

theorem wdg_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p q : V →L[ℝ] ℝ)
    (v : Fin 2 → V) : wdg p q v = p (v 0) * q (v 1) - p (v 1) * q (v 0) := by
  rw [wdg, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have e0 : (Fin.removeNth 0 v : Fin 1 → V) = ![v 1] := by ext i; fin_cases i; rfl
  have e1 : (Fin.removeNth 1 v : Fin 1 → V) = ![v 0] := by ext i; fin_cases i; rfl
  rw [e0, e1]
  simp [cv_apply]
  ring

section Tools

variable {X V V' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {k : ℕ} {U : Set X} {n : ℕ∞ω}

theorem cd_eval {f : X → Fm V k} (hf : ContDiffOn ℝ n f U) (v : Fin k → V) :
    ContDiffOn ℝ n (fun x => f x v) U :=
  (ContinuousAlternatingMap.apply ℝ V ℝ v).contDiff.comp_contDiffOn hf

theorem cd_of_eval [FiniteDimensional ℝ V] {f : X → Fm V k}
    (hf : ∀ v : Fin k → V, ContDiffOn ℝ n (fun x => f x v) U) : ContDiffOn ℝ n f U := by
  classical
  let e := Module.finBasis ℝ V
  let ev : Fm V k →ₗ[ℝ] ((Fin k → Fin (Module.finrank ℝ V)) → ℝ) :=
    { toFun := fun a i => a fun j => e (i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun a ha => ?_
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine e.ext_alternating fun i _ => ?_
    exact congrFun ha i
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective hinj
  have h1 : ContDiffOn ℝ n (fun x => ev (f x)) U := contDiffOn_pi.2 fun i => hf fun j => e (i j)
  have h2 := (LinearMap.toContinuousLinearMap g).contDiff.comp_contDiffOn h1
  refine h2.congr fun x _ => ?_
  exact (LinearMap.congr_fun hg (f x)).symm

theorem cd_comp [FiniteDimensional ℝ V'] {b : X → Fm V k} {L : X → V' →L[ℝ] V}
    (hb : ContDiffOn ℝ n b U) (hL : ContDiffOn ℝ n L U) :
    ContDiffOn ℝ n (fun x => (b x).compContinuousLinearMap (L x)) U := by
  refine cd_of_eval fun v => ?_
  have h1 : ContDiffOn ℝ n (fun x => (b x).toContinuousMultilinearMap) U :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM (𝕜 := ℝ) (E := V) (F := ℝ)
      (ι := Fin k) ℝ).contDiff.comp_contDiffOn hb
  have h2 : ContDiffOn ℝ n (fun x => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin k => V') (fun _ : Fin k => V) ℝ fun _ => L x) U :=
    (ContinuousMultilinearMap.contDiff _).comp_contDiffOn (contDiffOn_pi.2 fun _ => hL)
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V') ℝ v).contDiff.comp_contDiffOn
    (h2.clm_apply h1)
  exact h3

end Tools

theorem extDeriv_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (σ : V → Fm V 1) (z : V)
    (x y : V) : extDeriv σ z ![x, y] = fderiv ℝ σ z x ![y] - fderiv ℝ σ z y ![x] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have e0 : (Fin.removeNth 0 ![x, y] : Fin 1 → V) = ![y] := by ext i; fin_cases i; rfl
  have e1 : (Fin.removeNth 1 ![x, y] : Fin 1 → V) = ![x] := by ext i; fin_cases i; rfl
  rw [e0, e1]
  simp
  ring

theorem extDeriv_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {b b' : V → Fm V k} {U : Set V} (hU : IsOpen U) (h : EqOn b b' U) :
    EqOn (extDeriv b) (extDeriv b') U := fun _ hz =>
  (h.eventuallyEq_of_mem (hU.mem_nhds hz)).extDeriv_eq

theorem pl_congr {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G H : E → V}
    {b : V → Fm V k} (h : EqOn G H W) : EqOn (pl G b) (pl H b) W := by
  intro z hz
  simp only [pl]
  rw [h hz, (h.eventuallyEq_of_mem (W_open.mem_nhds hz)).fderiv_eq]

theorem pl_comp {k : ℕ} {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V'']
    {G : V → V'} {H : V' → V''} (b : V'' → Fm V'' k) {z : V}
    (hH : DifferentiableAt ℝ H (G z)) (hG : DifferentiableAt ℝ G z) :
    pl (H ∘ G) b z = pl G (pl H b) z := by
  simp only [pl]
  rw [fderiv_comp z hH hG]
  rfl

theorem dAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V}
    (hg : ContDiffOn ℝ ∞ g W) {z : E} (hz : z ∈ W) : DifferentiableAt ℝ g z :=
  (hg.contDiffAt (W_open.mem_nhds hz)).differentiableAt (by simp)

theorem wt_off {z : E} (hz : z ∉ W) : wt z = 0 := by
  have h0 : ∀ x : ℝ, ¬ 0 < x → psi x = 0 := fun x hx => by
    apply psi.zero_of_le_dist
    rw [Real.dist_eq]
    have : psi.rOut = 1 / 2 := rfl
    rw [this, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rcases not_and_or.1 hz with h | h <;> simp [wt, h0 _ h]

theorem T_congr {σ σ' : E → Fm E 1} {a a' b b' : E → Fm E 2} (h1 : EqOn σ σ' W) (h2 : EqOn a a' W)
    (h3 : EqOn b b' W) : T σ a b = T σ' a' b' := by
  unfold T
  congr 1
  ext z
  by_cases hz : z ∈ W
  · simp only [dens, h1 hz, h2 hz, h3 hz]
  · simp [dens, wt_off hz]

theorem P_smooth : ContDiff ℝ ∞ P := by
  unfold P
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem P_ne {z : E} (hz : z ∈ W) : P z ≠ 0 := by
  intro h
  have h1 := hz.1
  have e0 : z 0 = 0 := congrFun h 0
  have e1 : z 1 = 0 := congrFun h 1
  have e2 : z 2 = 0 := congrFun h 2
  simp [N1, e0, e1, e2] at h1

instance fact3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 3))) = 2 + 1) :=
  ⟨by simp⟩

instance fact4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 4))) = 3 + 1) :=
  ⟨by simp⟩

abbrev Sa : Type u := Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 3))) 1

abbrev Sb : Type u := Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 4))) 1

def Mf : Type u := Sa.{u} × Sb.{u}

instance : TopologicalSpace Mf.{u} := inferInstanceAs (TopologicalSpace (Sa.{u} × Sb.{u}))

instance : T2Space Mf.{u} := inferInstanceAs (T2Space (Sa.{u} × Sb.{u}))

instance : SecondCountableTopology Mf.{u} :=
  inferInstanceAs (SecondCountableTopology (Sa.{u} × Sb.{u}))

instance : CompactSpace Mf.{u} := inferInstanceAs (CompactSpace (Sa.{u} × Sb.{u}))

def e5 : ModelProd (Model 2) (Model 3) ≃ₜ Model 5 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 3)).symm.toHomeomorph

instance : ChartedSpace (Model 5) Mf.{u} where
  atlas := (fun c : OpenPartialHomeomorph (Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3)) =>
    c.trans e5.toOpenPartialHomeomorph) '' atlas (ModelProd (Model 2) (Model 3)) (Sa.{u} × Sb.{u})
  chartAt x := (chartAt (M := Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3)) x).trans
    e5.toOpenPartialHomeomorph
  mem_chart_source x := by
    exact
    ⟨mem_chart_source (M := Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3)) x, mem_univ _⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ _)

def iota (m : Mf.{u}) : E :=
  ![m.1.1 ⟨0⟩, m.1.1 ⟨1⟩, m.1.1 ⟨2⟩, m.2.1 ⟨0⟩, m.2.1 ⟨1⟩, m.2.1 ⟨2⟩, m.2.1 ⟨3⟩]

def retA (z : E) : EuclideanSpace ℝ (ULift.{u} (Fin 3)) :=
  if 0 < N1 z then WithLp.toLp 2 fun i => P z i.down / √(N1 z) else EuclideanSpace.single ⟨0⟩ 1

def retB (z : E) : EuclideanSpace ℝ (ULift.{u} (Fin 4)) :=
  if 0 < N2 z then WithLp.toLp 2 fun i => (![z 3, z 4, z 5, z 6] : Fin 4 → ℝ) i.down / √(N2 z)
  else EuclideanSpace.single ⟨0⟩ 1

theorem sum3 (f : ULift.{u} (Fin 3) → ℝ) : ∑ i, f i = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← Equiv.sum_comp Equiv.ulift.symm f, Fin.sum_univ_three]
  rfl

theorem sum4 (f : ULift.{u} (Fin 4) → ℝ) : ∑ i, f i = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ + f ⟨3⟩ := by
  rw [← Equiv.sum_comp Equiv.ulift.symm f, Fin.sum_univ_four]
  rfl

theorem retA_mem (z : E) :
    retA.{u} z ∈ Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 3))) 1 := by
  rw [mem_sphere_zero_iff_norm, retA]
  split_ifs with h
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum3]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h.le]
    simp only [P, Matrix.cons_val]
    rw [← add_div, ← add_div]
    exact div_self h.ne'
  · simp

theorem retB_mem (z : E) :
    retB.{u} z ∈ Metric.sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 4))) 1 := by
  rw [mem_sphere_zero_iff_norm, retB]
  split_ifs with h
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum4]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h.le]
    simp only [Matrix.cons_val]
    rw [← add_div, ← add_div, ← add_div]
    exact div_self h.ne'
  · simp

def ret (z : E) : Mf.{u} := (⟨retA z, retA_mem z⟩, ⟨retB z, retB_mem z⟩)

theorem b1_e5 : ContDiff (E := Model 2 × Model 3) (F := Model 5) ℝ ∞ e5 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 3)).symm.contDiff

theorem b1_e5s : ContDiff (E := Model 5) (F := Model 2 × Model 3) ℝ ∞ e5.symm :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 3)).contDiff

theorem b1_trans {c c' : OpenPartialHomeomorph (Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3))}
    (hc : c ∈ atlas (ModelProd (Model 2) (Model 3)) (Sa.{u} × Sb.{u}))
    (hc' : c' ∈ atlas (ModelProd (Model 2) (Model 3)) (Sa.{u} × Sb.{u})) :
    ContDiffOn (E := Model 2 × Model 3) (F := Model 2 × Model 3) ℝ ∞ (fun p => c' (c.symm p))
      (c.symm.trans c').source := by
  have h := (contDiffGroupoid ∞ (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 3))).compatible hc hc'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  exact h.1.mono fun p hp => ⟨hp, by rw [ModelWithCorners.range_eq_univ]; trivial⟩

instance Mf_mfd : IsManifold 𝓘(ℝ, Model 5) ∞ Mf.{u} := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  exact b1_e5.comp_contDiffOn ((b1_trans hc hc').comp b1_e5s.contDiffOn
    fun x hx => ⟨hx.1.1.2, hx.1.2.1⟩)

theorem b1_J : ContMDiff 𝓘(ℝ, Model 5) (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 3)) ∞
    (fun m : Mf.{u} => ((m.1, m.2) : Sa.{u} × Sb.{u})) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_id.continuousAt, ?_⟩
  refine (b1_e5s.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(chartAt (Model 5) x).open_target.mem_nhds (mem_chart_target _ x)] with p hp
  exact (chartAt (M := Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3)) x).right_inv hp.2

theorem b1_K : ContMDiff (M := Sa.{u} × Sb.{u}) (M' := Mf.{u})
    (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 3)) 𝓘(ℝ, Model 5) ∞ (fun m => (m.1, m.2)) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_id.continuousAt, ?_⟩
  refine (b1_e5.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(chartAt (ModelProd (Model 2) (Model 3)) x).open_target.mem_nhds
    (mem_chart_target _ x)] with p hp
  exact congrArg e5
    ((chartAt (M := Sa.{u} × Sb.{u}) (ModelProd (Model 2) (Model 3)) x).right_inv hp)

theorem b1_ca (i : ULift.{u} (Fin 3)) :
    ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, ℝ) ∞ (fun m : Mf.{u} => m.1.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (n := 2)).comp (contMDiff_fst.comp b1_J))

theorem b1_cb (i : ULift.{u} (Fin 4)) :
    ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, ℝ) ∞ (fun m : Mf.{u} => m.2.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
    ((contMDiff_coe_sphere (n := 3)).comp (contMDiff_snd.comp b1_J))

theorem iota_smooth : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, E) ∞ iota.{u} := by
  rw [contMDiff_pi_space]
  intro i
  fin_cases i
  · exact b1_ca ⟨0⟩
  · exact b1_ca ⟨1⟩
  · exact b1_ca ⟨2⟩
  · exact b1_cb ⟨0⟩
  · exact b1_cb ⟨1⟩
  · exact b1_cb ⟨2⟩
  · exact b1_cb ⟨3⟩

theorem b1_retract {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U) :
    ∃ κ : E → E, ContDiff ℝ ∞ κ ∧ (∀ z, κ z ∈ U) ∧ κ =ᶠ[𝓝 z₀] id := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  refine ⟨fun z => z₀ + χ z • (z - z₀),
    contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const)), fun z => hb ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge (dist z z₀) (ε / 2) with h | h
    · rw [dist_eq_norm] at h
      calc χ z * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ :=
            mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ < ε := by linarith
    · rw [χ.zero_of_le_dist h, zero_mul]
      exact hε
  · filter_upwards [χ.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_smul, add_sub_cancel, id]

theorem b1_sphere {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    [Fact (Module.finrank ℝ H = n + 1)] {U : Set E} (hU : IsOpen U) {f : E → H}
    (hf : ContDiffOn ℝ ∞ f U) (hs : ∀ z, f z ∈ Metric.sphere (0 : H) 1) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model n) ∞
      (fun z => (⟨f z, hs z⟩ : Metric.sphere (0 : H) 1)) U := by
  intro z₀ hz₀
  obtain ⟨κ, h1, h2, h3⟩ := b1_retract hU hz₀
  have h4 := ContMDiff.codRestrict_sphere (n := n) (hf.comp_contDiff h1 h2).contMDiff
    fun z => hs (κ z)
  refine ((h4 z₀).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h3] with z hz
  exact Subtype.ext (congrArg f hz.symm)

theorem b1_retA : ContDiffOn ℝ ∞ retA.{u} W := by
  have h : ContDiffOn ℝ ∞ (fun z : E =>
      (WithLp.toLp 2 fun i => P z i.down / √(N1 z) : EuclideanSpace ℝ (ULift.{u} (Fin 3)))) W := by
    rw [contDiffOn_euclidean]
    intro i
    have hN : ContDiff ℝ ∞ N1 := by unfold N1; fun_prop
    exact ((contDiff_pi.1 P_smooth i.down).contDiffOn).div
      (hN.contDiffOn.sqrt fun z hz => hz.1.ne') fun z hz => (Real.sqrt_pos.2 hz.1).ne'
  exact h.congr fun z hz => if_pos hz.1

theorem b1_retB : ContDiffOn ℝ ∞ retB.{u} W := by
  have h : ContDiffOn ℝ ∞ (fun z : E =>
      (WithLp.toLp 2 fun i => (![z 3, z 4, z 5, z 6] : Fin 4 → ℝ) i.down / √(N2 z) :
        EuclideanSpace ℝ (ULift.{u} (Fin 4)))) W := by
    rw [contDiffOn_euclidean]
    rintro ⟨i⟩
    have hN : ContDiff ℝ ∞ N2 := by unfold N2; fun_prop
    have hi : ContDiff ℝ ∞ fun z : E => (![z 3, z 4, z 5, z 6] : Fin 4 → ℝ) i := by
      fin_cases i
      · exact contDiff_apply ℝ ℝ 3
      · exact contDiff_apply ℝ ℝ 4
      · exact contDiff_apply ℝ ℝ 5
      · exact contDiff_apply ℝ ℝ 6
    exact hi.contDiffOn.div
      (hN.contDiffOn.sqrt fun z hz => hz.2.ne') fun z hz => (Real.sqrt_pos.2 hz.2).ne'
  exact h.congr fun z hz => if_pos hz.2

theorem ret_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model 5) ∞ ret.{u} W :=
  b1_K.comp_contMDiffOn ((b1_sphere (n := 2) W_open b1_retA retA_mem).prodMk
    (b1_sphere (n := 3) W_open b1_retB retB_mem))

theorem iota_N (m : Mf.{u}) : N1 (iota m) = 1 ∧ N2 (iota m) = 1 := by
  have h1 := mem_sphere_zero_iff_norm.1 m.1.2
  have h2 := mem_sphere_zero_iff_norm.1 m.2.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum3] at h1
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum4] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  exact ⟨h1, h2⟩

theorem ret_iota (m : Mf.{u}) : ret (iota m) = m := by
  obtain ⟨h1, h2⟩ := iota_N m
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change retA (iota m) = _
    rw [retA, if_pos (h1 ▸ one_pos), h1]
    ext ⟨i⟩
    fin_cases i <;> simp [P, iota]
  · change retB (iota m) = _
    rw [retB, if_pos (h2 ▸ one_pos), h2]
    ext ⟨i⟩
    fin_cases i <;> simp [iota]

theorem iota_ret {z : E} (hz : z ∈ W) : iota (ret.{u} z) = nrm z := by
  have h1 : (ret.{u} z).1.1 = WithLp.toLp 2 fun i => P z i.down / √(N1 z) := if_pos hz.1
  have h2 : (ret.{u} z).2.1 =
      WithLp.toLp 2 fun i => (![z 3, z 4, z 5, z 6] : Fin 4 → ℝ) i.down / √(N2 z) := if_pos hz.2
  simp only [iota, h1, h2]
  rfl

theorem iota_mem (m : Mf.{u}) : iota m ∈ W := by
  constructor
  · rw [(iota_N m).1]; exact one_pos
  · rw [(iota_N m).2]; exact one_pos

def up {k : ℕ} (α : Form 5 Mf.{u} k) : E → Fm E k := fun z =>
  (α (ret z)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model 5) ret.{u} z)

theorem fm_tr {k : ℕ} (α : Form 5 Mf.{u} k) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m m' : Mf.{u}} (h : m' = m) {L L' : V →L[ℝ] Model 5} (hL : L = L') (v : Fin k → V) :
    α m' (fun i => L (v i)) = α m (fun i => L' (v i)) := by
  subst h
  subst hL
  rfl

theorem iota_md (m : Mf.{u}) : MDifferentiableAt 𝓘(ℝ, Model 5) 𝓘(ℝ, E) iota.{u} m :=
  iota_smooth.contMDiffAt.mdifferentiableAt (by simp)

theorem ret_md {z : E} (hz : z ∈ W) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model 5) ret.{u} z :=
  (ret_smooth.contMDiffAt (W_open.mem_nhds hz)).mdifferentiableAt (by simp)

theorem up_local {z₀ : E} (hz₀ : z₀ ∈ W) : ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ W ∧
    ∃ c : E → Model 5, ContDiffOn ℝ ∞ c U ∧
      MapsTo c U (extChartAt 𝓘(ℝ, Model 5) (ret.{u} z₀)).target ∧
      ∀ (k : ℕ) (α : Form 5 Mf.{u} k), EqOn (up α) (pl c (formInChart α (ret z₀))) U := by
  set x : Mf.{u} := ret z₀ with hx
  have hU : IsOpen (W ∩ ret.{u} ⁻¹' (extChartAt 𝓘(ℝ, Model 5) x).source) :=
    ret_smooth.continuousOn.isOpen_inter_preimage W_open (isOpen_extChartAt_source x)
  have hcs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Model 5) ∞ (extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u})
      (W ∩ ret.{u} ⁻¹' (extChartAt 𝓘(ℝ, Model 5) x).source) := by
    refine (contMDiffOn_extChartAt (n := ∞)).comp (ret_smooth.mono inter_subset_left) fun z hz => ?_
    rw [← extChartAt_source 𝓘(ℝ, Model 5)]
    exact hz.2
  refine ⟨_, hU, ⟨hz₀, mem_extChartAt_source x⟩, inter_subset_left,
    extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}, hcs.contDiffOn,
    fun z hz => (extChartAt 𝓘(ℝ, Model 5) x).map_source hz.2, fun k α z hz => ?_⟩
  ext v
  have ht := (isOpen_extChartAt_target (I := 𝓘(ℝ, Model 5)) x).mem_nhds
    ((extChartAt 𝓘(ℝ, Model 5) x).map_source hz.2)
  have h1 : MDifferentiableAt 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) (extChartAt 𝓘(ℝ, Model 5) x).symm
      ((extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}) z) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt ht).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Model 5) (extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}) z :=
    (hcs.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z h1 h2
  have he : (extChartAt 𝓘(ℝ, Model 5) x).symm ∘ (extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}) =ᶠ[𝓝 z] ret :=
    eventually_of_mem (hU.mem_nhds hz) fun z hz => (extChartAt 𝓘(ℝ, Model 5) x).left_inv hz.2
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hc
  have hw : mfderivWithin 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) (extChartAt 𝓘(ℝ, Model 5) x).symm
      (extChartAt 𝓘(ℝ, Model 5) x).target ((extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}) z) =
      mfderiv 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) (extChartAt 𝓘(ℝ, Model 5) x).symm
        ((extChartAt 𝓘(ℝ, Model 5) x ∘ ret.{u}) z) := mfderivWithin_of_mem_nhds ht
  refine (fm_tr α ((extChartAt 𝓘(ℝ, Model 5) x).left_inv hz.2).symm hc v).trans ?_
  simp only [pl, formInChart, hw]
  rfl

theorem up_smooth {k : ℕ} {α : Form 5 Mf.{u} k} (hα : IsSmoothForm α) : Sm (up α) := by
  intro z hz
  obtain ⟨U, hU, hzU, -, c, hc, hm, he⟩ := up_local.{u} hz
  have h : ContDiffOn ℝ ∞ (pl c (formInChart α (ret z))) U :=
    cd_comp ((hα (ret z)).comp hc hm) (hc.fderiv_of_isOpen hU (by simp))
  exact ((h.congr (he k α)).contDiffAt (hU.mem_nhds hzU)).contDiffWithinAt

theorem up_d {k : ℕ} {β : Form 5 Mf.{u} k} (hβ : IsSmoothForm β) {η : Form 5 Mf.{u} (k + 1)}
    (h : ∀ x : Mf.{u}, ∀ y ∈ (extChartAt 𝓘(ℝ, Model 5) x).target,
      formInChart η x y = extDeriv (formInChart β x) y) :
    ∀ z ∈ W, up η z = extDeriv (up β) z := by
  intro z hz
  obtain ⟨U, hU, hzU, -, c, hc, hm, he⟩ := up_local.{u} hz
  rw [he _ η hzU, extDeriv_congr hU (he _ β) hzU]
  have h1 : extDeriv (pl c (formInChart β (ret z))) z = pl c (extDeriv (formInChart β (ret z))) z :=
    extDeriv_pullback (r := ∞)
    (((hβ (ret z)).contDiffAt ((isOpen_extChartAt_target _).mem_nhds (hm hzU))).differentiableAt
      (by simp)) (hc.contDiffAt (hU.mem_nhds hzU))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)
  refine Eq.trans ?_ h1.symm
  simp only [pl, h _ _ (hm hzU)]

theorem fic_zero {k : ℕ} (x : Mf.{u}) (y : Model 5) :
    formInChart (0 : Form 5 Mf.{u} k) x y = 0 := by
  ext v
  rfl

theorem up_closed {k : ℕ} {α : Form 5 Mf.{u} k} (hα : IsClosedForm α) : Cl (up α) := by
  refine ⟨up_smooth hα.1, fun z hz => ?_⟩
  rw [← up_d hα.1 (η := 0) (fun x y hy => by rw [fic_zero, hα.2 x y hy]) z hz]
  ext v
  rfl

def down {k : ℕ} (b : E → Fm E k) : Form 5 Mf.{u} k := fun m =>
  (b (iota m)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Model 5) 𝓘(ℝ, E) iota.{u} m)

theorem down_local (x : Mf.{u}) :
    ContDiffOn ℝ ∞ (iota ∘ (extChartAt 𝓘(ℝ, Model 5) x).symm) (extChartAt 𝓘(ℝ, Model 5) x).target ∧
    ∀ (k : ℕ) (b : E → Fm E k), EqOn (formInChart (down b) x)
      (pl (iota ∘ (extChartAt 𝓘(ℝ, Model 5) x).symm) b) (extChartAt 𝓘(ℝ, Model 5) x).target := by
  refine ⟨(iota_smooth.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn,
    fun k b y hy => ?_⟩
  ext v
  have ht := (isOpen_extChartAt_target (I := 𝓘(ℝ, Model 5)) x).mem_nhds hy
  have h1 : MDifferentiableAt 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) (extChartAt 𝓘(ℝ, Model 5) x).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt ht).mdifferentiableAt (by simp)
  have hc := mfderiv_comp y (iota_md _) h1
  rw [mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds ht] at hc
  change b _ _ = b _ _
  congr 1
  funext i
  exact (congrArg (fun L : Model 5 →L[ℝ] E => L (v i)) hc).symm

theorem down_smooth {k : ℕ} {b : E → Fm E k} (hb : Sm b) : IsSmoothForm (down.{u} b) := by
  intro x
  obtain ⟨hs, he⟩ := down_local x
  exact (cd_comp (hb.comp hs fun y _ => iota_mem _)
    (hs.fderiv_of_isOpen (isOpen_extChartAt_target x) (by simp))).congr (he k b)

theorem down_d {k : ℕ} {b : E → Fm E k} (hb : Sm b) (x : Mf.{u}) :
    ∀ y ∈ (extChartAt 𝓘(ℝ, Model 5) x).target,
      formInChart (down (extDeriv b)) x y = extDeriv (formInChart (down b) x) y := by
  intro y hy
  obtain ⟨hs, he⟩ := down_local x
  have ho := isOpen_extChartAt_target (I := 𝓘(ℝ, Model 5)) x
  rw [he _ _ hy, extDeriv_congr ho (he _ b) hy]
  have h1 : extDeriv (pl (iota ∘ (extChartAt 𝓘(ℝ, Model 5) x).symm) b) y =
      pl (iota ∘ (extChartAt 𝓘(ℝ, Model 5) x).symm) (extDeriv b) y :=
    extDeriv_pullback (r := ∞) (dAt hb (iota_mem _)) (hs.contDiffAt (ho.mem_nhds hy))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)
  exact h1.symm

theorem down_up {k : ℕ} (α : Form 5 Mf.{u} k) : down (up α) = α := by
  funext m
  ext v
  have hc := mfderiv_comp m (ret_md.{u} (iota_mem m)) (iota_md m)
  have hi : ret.{u} ∘ iota = id := funext ret_iota
  rw [hi, mfderiv_id] at hc
  exact fm_tr α (ret_iota m) (L' := ContinuousLinearMap.id ℝ (Model 5)) hc.symm v

theorem up_down {k : ℕ} (b : E → Fm E k) {z : E} (hz : z ∈ W) :
    up (down.{u} b) z = pl nrm b z := by
  ext v
  have hc := mfderiv_comp z (iota_md.{u} (ret z)) (ret_md hz)
  have he : iota.{u} ∘ ret =ᶠ[𝓝 z] nrm :=
    eventually_of_mem (W_open.mem_nhds hz) fun z hz => iota_ret hz
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hc
  change b (iota (ret.{u} z)) _ = b (nrm z) _
  rw [iota_ret hz]
  congr 1
  funext i
  exact (congrArg (fun L : E →L[ℝ] E => L (v i)) hc).symm

theorem down_congr {k : ℕ} {b b' : E → Fm E k} (h : EqOn b b' W) : down.{u} b = down b' := by
  funext m
  simp only [down, h (iota_mem m)]

theorem up_pullback {k : ℕ} (α : Form 5 Mf.{u} k) {g : Mf.{u} → Mf.{u}}
    (hg : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g) {G : E → E} (hG : Gd G)
    (h : ∀ z ∈ W, ret (G z) = g (ret z)) {z : E} (hz : z ∈ W) :
    up (pullback g α) z = pl G (up α) z := by
  ext v
  have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G z := (dAt hG.sm hz).mdifferentiableAt
  have hc1 := mfderiv_comp z (ret_md.{u} (hG.mem hz)) hGd
  have hc2 := mfderiv_comp z ((hg.contMDiffAt (x := ret z)).mdifferentiableAt (by simp)) (ret_md hz)
  have he : ret.{u} ∘ G =ᶠ[𝓝 z] g ∘ ret :=
    eventually_of_mem (W_open.mem_nhds hz) fun z hz => h z hz
  rw [he.mfderiv_eq, hc2, mfderiv_eq_fderiv] at hc1
  exact (fm_tr α (h z hz) hc1.symm v).symm

theorem pullback_down {k : ℕ} (b : E → Fm E k) {g : Mf.{u} → Mf.{u}}
    (hg : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g) {G : E → E} (hG : Gd G)
    (h : ∀ m, iota (g m) = G (iota m)) :
    pullback g (down b) = down (pl G b) := by
  funext m
  ext v
  have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) G (iota m) :=
    (dAt hG.sm (iota_mem m)).mdifferentiableAt
  have hc1 := mfderiv_comp m hGd (iota_md m)
  have hc2 := mfderiv_comp m (iota_md (g m)) (hg.contMDiffAt.mdifferentiableAt (by simp))
  have he : iota.{u} ∘ g = G ∘ iota := funext h
  rw [he, hc1, mfderiv_eq_fderiv] at hc2
  change b (iota (g m)) _ = b (G (iota m)) _
  rw [h]
  congr 1
  funext i
  exact (congrArg (fun L : Model 5 →L[ℝ] E => L (v i)) hc2).symm

theorem to_diffeo {G : E → E} (hG : Df G) :
    ∃ g : Mf.{u} ≃ₘ⟮𝓘(ℝ, Model 5), 𝓘(ℝ, Model 5)⟯ Mf.{u}, ∀ m, iota (g m) = G (iota m) := by
  obtain ⟨G', hG', h1, h2⟩ := hG.inv
  have key : ∀ {H : E → E}, Gd H → ∀ m : Mf.{u}, iota (ret.{u} (H (iota m))) = H (iota m) := by
    intro H hH m
    have hm := iota_mem m
    rw [iota_ret (hH.mem hm)]
    have e1 : N1 (H (iota m)) = 1 := (hH.n1 _ hm).trans (iota_N m).1
    have e2 : N2 (H (iota m)) = 1 := (hH.n2 _ hm).trans (iota_N m).2
    funext i
    fin_cases i <;> simp [nrm, e1, e2]
  have sm : ∀ {H : E → E}, Gd H →
      ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ fun m : Mf.{u} => ret.{u} (H (iota m)) := by
    intro H hH
    exact ret_smooth.comp_contMDiff ((hH.sm.contMDiffOn).comp_contMDiff iota_smooth iota_mem)
      fun m => hH.mem (iota_mem m)
  refine ⟨⟨⟨fun m => ret (G (iota m)), fun m => ret (G' (iota m)), fun m => ?_, fun m => ?_⟩,
    sm hG.toGd, sm hG'⟩, key hG.toGd⟩
  · change ret (G' (iota (ret (G (iota m))))) = m
    rw [key hG.toGd, h1 _ (iota_mem m), ret_iota]
  · change ret (G (iota (ret (G' (iota m))))) = m
    rw [key hG', h2 _ (iota_mem m), ret_iota]

theorem of_diffeo (g : Mf.{u} ≃ₘ⟮𝓘(ℝ, Model 5), 𝓘(ℝ, Model 5)⟯ Mf.{u}) :
    ∃ G : E → E, Df G ∧ ∀ z ∈ W, ret (G z) = g (ret z) := by
  let H : (Mf.{u} → Mf.{u}) → E → E := fun g z =>
    ![√(N1 z) * iota (g (ret z)) 0, √(N1 z) * iota (g (ret z)) 1, √(N1 z) * iota (g (ret z)) 2,
      √(N2 z) * iota (g (ret z)) 3, √(N2 z) * iota (g (ret z)) 4, √(N2 z) * iota (g (ret z)) 5,
      √(N2 z) * iota (g (ret z)) 6]
  have n1 : ∀ (g : Mf.{u} → Mf.{u}), ∀ z ∈ W, N1 (H g z) = N1 z := by
    intro g z hz
    have h := (iota_N (g (ret z))).1
    have e : N1 (H g z) = √(N1 z) ^ 2 * N1 (iota (g (ret z))) := by simp [N1, H]; ring
    rw [e, h, Real.sq_sqrt hz.1.le, mul_one]
  have n2 : ∀ (g : Mf.{u} → Mf.{u}), ∀ z ∈ W, N2 (H g z) = N2 z := by
    intro g z hz
    have h := (iota_N (g (ret z))).2
    have e : N2 (H g z) = √(N2 z) ^ 2 * N2 (iota (g (ret z))) := by simp [N2, H]; ring
    rw [e, h, Real.sq_sqrt hz.2.le, mul_one]
  have hr : ∀ (g : Mf.{u} → Mf.{u}), ∀ z ∈ W, ret (H g z) = g (ret z) := by
    intro g z hz
    have hW : H g z ∈ W := ⟨by rw [n1 g z hz]; exact hz.1, by rw [n2 g z hz]; exact hz.2⟩
    have h1 := (Real.sqrt_pos.2 hz.1).ne'
    have h2 := (Real.sqrt_pos.2 hz.2).ne'
    rw [← ret_iota (ret (H g z)), iota_ret hW, ← ret_iota (g (ret z))]
    congr 1
    funext i
    fin_cases i <;> simp [nrm, n1 g z hz, n2 g z hz, H, h1, h2]
  have gd : ∀ {g : Mf.{u} → Mf.{u}}, ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g → Gd (H g) := by
    intro g hg
    refine ⟨?_, n1 g, n2 g⟩
    have hs : ContDiffOn ℝ ∞ (fun z => iota (g (ret z))) W :=
      (iota_smooth.comp_contMDiffOn (hg.comp_contMDiffOn ret_smooth)).contDiffOn
    have c : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun z => iota (g (ret z)) i) W := contDiffOn_pi.1 hs
    have h1 : ContDiffOn ℝ ∞ (fun z : E => √(N1 z)) W :=
      ContDiff.contDiffOn (by unfold N1; fun_prop) |>.sqrt fun z hz => hz.1.ne'
    have h2 : ContDiffOn ℝ ∞ (fun z : E => √(N2 z)) W :=
      ContDiff.contDiffOn (by unfold N2; fun_prop) |>.sqrt fun z hz => hz.2.ne'
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact h1.mul (c 0)
    · exact h1.mul (c 1)
    · exact h1.mul (c 2)
    · exact h2.mul (c 3)
    · exact h2.mul (c 4)
    · exact h2.mul (c 5)
    · exact h2.mul (c 6)
  have inv : ∀ (g g' : Mf.{u} → Mf.{u}), (∀ m, g' (g m) = m) → ∀ z ∈ W, H g' (H g z) = z := by
    intro g g' hgg z hz
    have h1 := (Real.sqrt_pos.2 hz.1).ne'
    have h2 := (Real.sqrt_pos.2 hz.2).ne'
    have e : iota (g' (ret (H g z))) = nrm z := by rw [hr g z hz, hgg, iota_ret hz]
    have k1 : ∀ x : ℝ, √(N1 z) * (x / √(N1 z)) = x := fun x => by field_simp
    have k2 : ∀ x : ℝ, √(N2 z) * (x / √(N2 z)) = x := fun x => by field_simp
    funext i
    fin_cases i
    · change √(N1 (H g z)) * iota (g' (ret (H g z))) 0 = z 0
      rw [e, n1 g z hz]; exact k1 _
    · change √(N1 (H g z)) * iota (g' (ret (H g z))) 1 = z 1
      rw [e, n1 g z hz]; exact k1 _
    · change √(N1 (H g z)) * iota (g' (ret (H g z))) 2 = z 2
      rw [e, n1 g z hz]; exact k1 _
    · change √(N2 (H g z)) * iota (g' (ret (H g z))) 3 = z 3
      rw [e, n2 g z hz]; exact k2 _
    · change √(N2 (H g z)) * iota (g' (ret (H g z))) 4 = z 4
      rw [e, n2 g z hz]; exact k2 _
    · change √(N2 (H g z)) * iota (g' (ret (H g z))) 5 = z 5
      rw [e, n2 g z hz]; exact k2 _
    · change √(N2 (H g z)) * iota (g' (ret (H g z))) 6 = z 6
      rw [e, n2 g z hz]; exact k2 _
  exact ⟨H g, ⟨gd g.contMDiff, H g.symm, gd g.symm.contMDiff, inv _ _ g.symm_apply_apply,
    inv _ _ g.apply_symm_apply⟩, hr g⟩

theorem b2_ne {m : Mf.{u}} {y : R3} (h : dist y (P (iota m)) < 1 / 2) : y ≠ 0 := by
  rintro rfl
  rw [dist_zero_left, pi_norm_lt_iff (by norm_num)] at h
  have hi : ∀ i, P (iota m) i ^ 2 ≤ 1 / 4 := fun i => by
    have h1 := h i
    rw [Real.norm_eq_abs, abs_lt] at h1
    nlinarith [h1.1, h1.2]
  have h0 : iota m 0 ^ 2 ≤ 1 / 4 := hi 0
  have h1 : iota m 1 ^ 2 ≤ 1 / 4 := hi 1
  have h2 : iota m 2 ^ 2 ≤ 1 / 4 := hi 2
  have h3 : iota m 0 ^ 2 + iota m 1 ^ 2 + iota m 2 ^ 2 = 1 := (iota_N m).1
  linarith

theorem b2_piece {g : Mf.{u} → Mf.{u}} (hg : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model 5)) 𝓘(ℝ, R3) ∞
      fun p : ℝ × Mf.{u} => P (iota (g p.2)) :=
  P_smooth.contMDiff.comp (iota_smooth.comp (hg.comp contMDiff_snd))

theorem smooth_homotopy (g₀ g₁ : C(Mf.{u}, Mf.{u}))
    (h₀ : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g₀)
    (h₁ : ContMDiff 𝓘(ℝ, Model 5) 𝓘(ℝ, Model 5) ∞ g₁) (h : ContinuousMap.Homotopic g₀ g₁) :
    ∃ Φ : ℝ × E → R3, ContDiffOn ℝ ∞ Φ (univ ×ˢ W) ∧ (∀ p ∈ univ ×ˢ W, Φ p ≠ 0) ∧
      (∀ z ∈ W, Φ (0, z) = P (iota (g₀ (ret z)))) ∧ ∀ z ∈ W, Φ (1, z) = P (iota (g₁ (ret z))) := by
  obtain ⟨H⟩ := h
  let K : ℝ × Mf.{u} → R3 := fun p =>
    P (iota (H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.1 - 1), p.2)))
  have K0 : ∀ p : ℝ × Mf.{u}, p.1 ≤ 1 / 3 → K p = P (iota (g₀ p.2)) := fun p hp => by
    change P (iota (H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.1 - 1), p.2))) = _
    rw [projIcc_of_le_left zero_le_one (by linarith)]
    exact congrArg (fun m => P (iota m)) (H.apply_zero p.2)
  have K1 : ∀ p : ℝ × Mf.{u}, 2 / 3 ≤ p.1 → K p = P (iota (g₁ p.2)) := fun p hp => by
    change P (iota (H (projIcc (0 : ℝ) 1 zero_le_one (3 * p.1 - 1), p.2))) = _
    rw [projIcc_of_right_le zero_le_one (by linarith)]
    exact congrArg (fun m => P (iota m)) (H.apply_one p.2)
  have Kc : Continuous K :=
    P_smooth.continuous.comp (iota_smooth.continuous.comp (H.continuous.comp
      ((continuous_projIcc.comp ((continuous_const.mul continuous_fst).sub
        continuous_const)).prodMk continuous_snd)))
  have o0 : IsOpen {p : ℝ × Mf.{u} | p.1 < 1 / 3} := isOpen_lt continuous_fst continuous_const
  have o1 : IsOpen {p : ℝ × Mf.{u} | 2 / 3 < p.1} := isOpen_lt continuous_const continuous_fst
  have Ks : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model 5)) 𝓘(ℝ, R3) ∞ K
      ({p : ℝ × Mf.{u} | p.1 < 1 / 3} ∪ {p : ℝ × Mf.{u} | 2 / 3 < p.1}) :=
    ContMDiffOn.union_of_isOpen
      ((b2_piece h₀).contMDiffOn.congr fun p hp => K0 p (le_of_lt hp))
      ((b2_piece h₁).contMDiffOn.congr fun p hp => K1 p (le_of_lt hp)) o0 o1
  have hS : IsClosed ({p : ℝ × Mf.{u} | p.1 ≤ 0} ∪ {p : ℝ × Mf.{u} | 1 ≤ p.1}) :=
    (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)
  have hU : ({p : ℝ × Mf.{u} | p.1 < 1 / 3} ∪ {p : ℝ × Mf.{u} | 2 / 3 < p.1}) ∈
      𝓝ˢ ({p : ℝ × Mf.{u} | p.1 ≤ 0} ∪ {p : ℝ × Mf.{u} | 1 ≤ p.1}) :=
    (o0.union o1).mem_nhdsSet.2 (union_subset_union
      (fun p (hp : p.1 ≤ 0) => lt_of_le_of_lt hp (by norm_num))
      fun p (hp : 1 ≤ p.1) => lt_of_lt_of_le (by norm_num) hp)
  obtain ⟨L, hL, hLS, -⟩ := Kc.exists_contMDiff_approx_and_eqOn
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model 5)) ⊤ (ε := fun _ => 1 / 2) continuous_const
    (fun _ => by norm_num) hS hU Ks
  have hr : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Model 5)) ∞
      (fun p : ℝ × E => ((p.1, ret.{u} p.2) : ℝ × Mf.{u})) (univ ×ˢ W) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (ret_smooth.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  refine ⟨fun p => L (p.1, ret p.2), (L.contMDiff.comp_contMDiffOn hr).contDiffOn,
    fun p _ => b2_ne (hL (p.1, ret p.2)), fun z _ => ?_, fun z _ => ?_⟩
  · exact (hLS (Or.inl (le_refl (0 : ℝ)))).trans (K0 (0, ret z) (by norm_num))
  · exact (hLS (Or.inr (le_refl (1 : ℝ)))).trans (K1 (1, ret z) (by norm_num))

theorem b3_slice {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set (ℝ × X)} (hO : IsOpen O) {f : ℝ × X → Y}
    (hf : ContDiffOn ℝ ∞ f O) {t : ℝ} {x : X} (h : (t, x) ∈ O) :
    HasFDerivAt (fun x => f (t, x)) ((fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x :=
  ((hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds h)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)

theorem b3_smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set (ℝ × X)} (hO : IsOpen O) {f : ℝ × X → Y}
    (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ X)) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_comp contDiffOn_const

theorem b3_cont {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] {O : Set (ℝ × X)}
    {f : ℝ × X → Y} (hf : ContinuousOn f O) {x : X} (hx : ∀ t ∈ Icc (0:ℝ) 1, (t, x) ∈ O) :
    ContinuousOn (fun t => f (t, x)) (Icc 0 1) :=
  hf.comp (by fun_prop) hx

theorem b3_cont_fderiv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set (ℝ × X)} (hO : IsOpen O) {f : ℝ × X → Y}
    (hf : ContDiffOn ℝ ∞ f O) {x : X} (hx : ∀ t ∈ Icc (0:ℝ) 1, (t, x) ∈ O) :
    ContinuousOn (fun t => fderiv ℝ (fun x => f (t, x)) x) (Icc 0 1) :=
  (b3_cont (b3_smooth hO hf).continuousOn hx).congr fun t ht => (b3_slice hO hf (hx t ht)).fderiv

theorem b3_deriv {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set (ℝ × X)} {U : Set X}
    (hO : IsOpen O) (hU : IsOpen U) (hOU : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (t, x) ∈ O) {f : ℝ × X → Y}
    (hf : ContDiffOn ℝ ∞ f O) {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ t in (0:ℝ)..1, f (t, x))
      (∫ t in (0:ℝ)..1, (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
  have : ProperSpace X := FiniteDimensional.proper_real X
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  have hsub : Icc (0:ℝ) 1 ×ˢ K ⊆ O := fun p hp => hOU p.1 hp.1 p.2 (hKU hp.2)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((b3_smooth hO hf).continuousOn.mono hsub)
  have hI : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => f (t, x))
    (F' := fun x t => (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X))
    (bound := fun _ => C) (mem_interior_iff_mem_nhds.1 hxK) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact ((b3_cont hf.continuousOn fun t ht => hOU t ht y hy).mono hI).aestronglyMeasurable
      measurableSet_uIoc
  · exact (b3_cont hf.continuousOn fun t ht => hOU t ht x hx).intervalIntegrable_of_Icc zero_le_one
  · exact ((b3_cont (b3_smooth hO hf).continuousOn fun t ht => hOU t ht x hx).mono
      hI).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht y hy => hC (t, y) ⟨hI ht, hy⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht y hy => b3_slice hO hf (hOU t (hI ht) y (hKU hy))

theorem b3_nat {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {O : Set (ℝ × X)} {U : Set X} (hO : IsOpen O) (hU : IsOpen U)
    (hOU : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (t, x) ∈ O) (n : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × X → Y}, ContDiffOn ℝ ∞ f O →
      ContDiffOn ℝ n (fun x => ∫ t in (0:ℝ)..1, f (t, x)) U := by
  induction n with
  | zero =>
    intro Y _ _ f hf
    exact contDiffOn_zero.2 fun x hx =>
      (b3_deriv hO hU hOU hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro Y _ _ f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (b3_deriv hO hU hOU hf hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact (ih (b3_smooth hO hf)).congr fun x hx => (b3_deriv hO hU hOU hf hx).fderiv

theorem param_smooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {O : Set (ℝ × X)} {U : Set X}
    (hO : IsOpen O) (hU : IsOpen U) (hOU : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (t, x) ∈ O) {f : ℝ × X → Y}
    (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, f (t, x)) U ∧
      ∀ x ∈ U, HasFDerivAt (fun x => ∫ t in (0:ℝ)..1, f (t, x))
        (∫ t in (0:ℝ)..1, fderiv ℝ (fun x => f (t, x)) x) x := by
  refine ⟨contDiffOn_infty.2 fun n => b3_nat hO hU hOU n hf, fun x hx => ?_⟩
  have h : ∫ t in (0:ℝ)..1, fderiv ℝ (fun x => f (t, x)) x =
      ∫ t in (0:ℝ)..1, (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (b3_slice hO hf (hOU t ht x hx)).fderiv
  rw [h]
  exact b3_deriv hO hU hOU hf hx

def ExOn (k : ℕ) (U : Set E) : Prop :=
  ∀ a : E → Fm E (k + 1), ContDiffOn ℝ ∞ a U → (∀ z ∈ U, extDeriv a z = 0) →
    ∃ ρ : E → Fm E k, ContDiffOn ℝ ∞ ρ U ∧ ∀ z ∈ U, extDeriv ρ z = a z

def b4_cur (k : ℕ) : Fm E (k + 1) →L[ℝ] E →L[ℝ] Fm E k :=
  ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem b4_flip {k : ℕ} (D : E →L[ℝ] Fm E (k + 1))
    (h : ContinuousAlternatingMap.alternatizeUncurryFin D = 0) (x : E) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (((b4_cur k).comp D).flip x) = D x := by
  ext V
  have h1 := congrArg (fun q : Fm E (k + 2) => q (Matrix.vecCons x V)) h
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h1
  rw [Fin.sum_univ_succ] at h1
  have h2 : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons x V) =
      Matrix.vecCons x (Fin.removeNth i V) := fun i => by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]
  have h3 : Fin.removeNth 0 (Matrix.vecCons x V) = V := by
    funext j
    simp [Fin.removeNth]
  rw [h3] at h1
  simp only [h2, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at h1
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1)).symm

theorem b4_app {X V Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : V →L[ℝ] X →L[ℝ] Y)
    {g : X → V} {g' : X →L[ℝ] V} {u : X → X} {u' : X →L[ℝ] X} {z : X} (hg : HasFDerivAt g g' z)
    (hu : HasFDerivAt u u' z) :
    HasFDerivAt (fun z => L (g z) (u z)) ((L (g z)).comp u' + (L.comp g').flip (u z)) z :=
  (L.hasFDerivAt.comp z hg).clm_apply hu

theorem b4_slice {k : ℕ} {a : E → Fm E (k + 1)} {p z : E} {t : ℝ}
    (ha : DifferentiableAt ℝ a (p + t • (z - p))) (h : extDeriv a (p + t • (z - p)) = 0) :
    extDeriv (fun z => t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z =
      t ^ (k + 1) • fderiv ℝ a (p + t • (z - p)) (z - p) +
        ((k + 1 : ℝ) * t ^ k) • a (p + t • (z - p)) := by
  have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).sub_const p
  have h2 : HasFDerivAt (fun z : E => p + t • (z - p)) (t • ContinuousLinearMap.id ℝ E) z :=
    (h1.const_smul t).const_add p
  have h3 := ha.hasFDerivAt.comp z h2
  have h4 := (b4_app (b4_cur k) h3 h1).const_smul (t ^ k)
  have h5 : extDeriv (fun z => t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z =
      ContinuousAlternatingMap.alternatizeUncurryFin (t ^ k •
        ((a (p + t • (z - p))).curryLeft +
          t • ((b4_cur k).comp (fderiv ℝ a (p + t • (z - p)))).flip (z - p))) := by
    refine congrArg ContinuousAlternatingMap.alternatizeUncurryFin (h4.fderiv.trans ?_)
    ext w v
    simp [b4_cur]
  rw [h5, ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul,
    ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft, b4_flip _ h]
  module

theorem b4_smooth {k : ℕ} {U : Set E} {p : E} {a : E → Fm E (k + 1)} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => q.1 ^ k • (a (p + q.1 • (q.2 - p))).curryLeft (q.2 - p))
      {q : ℝ × E | p + q.1 • (q.2 - p) ∈ U} := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × E => q.2 - p) := contDiff_snd.sub contDiff_const
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × E => p + q.1 • (q.2 - p)) :=
    contDiff_const.add (contDiff_fst.smul h1)
  have h3 := (ContinuousLinearMap.contDiff (F := E →L[ℝ] Fm E k) (b4_cur k)).comp_contDiffOn
    (ha.comp h2.contDiffOn fun q (hq : q ∈ {q : ℝ × E | p + q.1 • (q.2 - p) ∈ U}) => hq)
  exact (contDiff_fst.pow k).contDiffOn.smul (h3.clm_apply h1.contDiffOn)

theorem star_ex {k : ℕ} {U : Set E} {p : E} (hU : IsOpen U) (hs : StarConvex ℝ p U) :
    ExOn k U := by
  intro a ha hd
  have hO : IsOpen {q : ℝ × E | p + q.1 • (q.2 - p) ∈ U} :=
    hU.preimage (f := fun q : ℝ × E => p + q.1 • (q.2 - p)) (by fun_prop)
  have hOU : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ U, (t, z) ∈ {q : ℝ × E | p + q.1 • (q.2 - p) ∈ U} :=
    fun t ht z hz => hs.add_smul_sub_mem hz ht.1 ht.2
  have hf := b4_smooth (p := p) ha
  obtain ⟨h1, h2⟩ := param_smooth hO hU hOU hf
  refine ⟨_, h1, fun z hz => ?_⟩
  have hc := b3_cont_fderiv hO hf fun t ht => hOU t ht z hz
  have h3 : extDeriv (fun z => ∫ t in (0:ℝ)..1,
      t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z =
      ∫ t in (0:ℝ)..1, extDeriv (fun z => t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z := by
    refine (congrArg ContinuousAlternatingMap.alternatizeUncurryFin (h2 z hz).fderiv).trans ?_
    exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).intervalIntegral_comp_comm
      (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)).symm
  refine h3.trans ?_
  have h4 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (k + 1) • a (p + t • (z - p)))
      (extDeriv (fun z => t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hy := hOU t ht z hz
    have hda : DifferentiableAt ℝ a (p + t • (z - p)) :=
      (ha.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    rw [b4_slice hda (hd _ hy)]
    have h5 : HasDerivAt (fun t : ℝ => p + t • (z - p)) (z - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - p)).const_add p
    have h6 := (hasDerivAt_pow (k + 1) t).fun_smul (hda.hasFDerivAt.comp_hasDerivAt t h5)
    exact h6.congr_deriv (by
      simp only [Function.comp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one])
  have h7 : IntervalIntegrable
      (fun t : ℝ => extDeriv (fun z => t ^ k • (a (p + t • (z - p))).curryLeft (z - p)) z)
      volume 0 1 :=
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp_continuousOn
      hc).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h4 h7]
  simp

theorem b5_cut {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) :
    ∃ θ : E → ℝ, ContDiffOn ℝ ∞ θ (U ∪ V) ∧ (∀ z ∈ U, z ∉ V → ∀ᶠ y in 𝓝 z, θ y = 0) ∧
      ∀ z ∈ V, z ∉ U → ∀ᶠ y in 𝓝 z, θ y = 1 := by
  obtain ⟨f, hf, sf, rf⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, hg, sg, rg⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  have f0 : ∀ z, 0 ≤ f z := fun z => (rf (mem_range_self z)).1
  have g0 : ∀ z, 0 ≤ g z := fun z => (rg (mem_range_self z)).1
  have f1 : ∀ z ∈ U, 0 < f z := fun z hz =>
    (f0 z).lt_of_ne' (Function.mem_support.1 (hf.symm ▸ hz))
  have g1 : ∀ z ∈ V, 0 < g z := fun z hz =>
    (g0 z).lt_of_ne' (Function.mem_support.1 (hg.symm ▸ hz))
  have f2 : ∀ z, z ∉ U → f z = 0 := fun z hz => by
    by_contra h
    exact hz (hf ▸ Function.mem_support.2 h)
  have g2 : ∀ z, z ∉ V → g z = 0 := fun z hz => by
    by_contra h
    exact hz (hg ▸ Function.mem_support.2 h)
  have hs : ∀ z ∈ U ∪ V, 0 < f z + g z := by
    rintro z (hz | hz)
    · exact add_pos_of_pos_of_nonneg (f1 z hz) (g0 z)
    · exact add_pos_of_nonneg_of_pos (f0 z) (g1 z hz)
  have hq : ContDiffOn ℝ ∞ (fun z => 3 * (g z / (f z + g z)) - 1) (U ∪ V) :=
    (contDiffOn_const.mul (sg.contDiffOn.div (sf.add sg).contDiffOn fun z hz =>
      (hs z hz).ne')).sub contDiffOn_const
  have hc : ∀ z ∈ U ∪ V, ContinuousAt (fun z => 3 * (g z / (f z + g z)) - 1) z := fun z hz =>
    hq.continuousOn.continuousAt ((hU.union hV).mem_nhds hz)
  refine ⟨fun z => Real.smoothTransition (3 * (g z / (f z + g z)) - 1),
    Real.smoothTransition.contDiff.comp_contDiffOn hq, fun z hz hn => ?_, fun z hz hn => ?_⟩
  · have e : 3 * (g z / (f z + g z)) - 1 < 0 := by
      rw [g2 z hn, zero_div]
      norm_num
    exact ((hc z (Or.inl hz)).eventually_lt continuousAt_const e).mono fun y hy =>
      Real.smoothTransition.zero_of_nonpos hy.le
  · have e : 1 < 3 * (g z / (f z + g z)) - 1 := by
      rw [f2 z hn, zero_add, div_self (g1 z hz).ne']
      norm_num
    exact (continuousAt_const.eventually_lt (hc z (Or.inr hz)) e).mono fun y hy =>
      Real.smoothTransition.one_of_one_le hy.le

theorem b5_ext {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {θ : E → ℝ} {h : E → Fm E 0}
    (ht : ContDiffOn ℝ ∞ θ (U ∩ V)) (hh : ContDiffOn ℝ ∞ h (U ∩ V))
    (h0 : ∀ z ∈ U, z ∉ V → ∀ᶠ y in 𝓝 z, θ y = 0) :
    ∃ g : E → Fm E 0, ContDiffOn ℝ ∞ g U ∧ ∀ z ∈ U ∩ V, g z = θ z • h z := by
  classical
  refine ⟨fun z => if z ∈ V then θ z • h z else 0, fun z hz => ?_, fun z hz => if_pos hz.2⟩
  by_cases hv : z ∈ V
  · have h1 : ContDiffAt ℝ ∞ (fun z => θ z • h z) z :=
      (ht.smul hh).contDiffAt ((hU.inter hV).mem_nhds ⟨hz, hv⟩)
    exact (h1.congr_of_eventuallyEq
      (Filter.mem_of_superset (hV.mem_nhds hv) fun y hy => if_pos hy)).contDiffWithinAt
  · have h1 : ContDiffAt ℝ ∞ (fun _ : E => (0 : Fm E 0)) z := contDiffAt_const
    refine (h1.congr_of_eventuallyEq ((h0 z hz hv).mono fun y hy => ?_)).contDiffWithinAt
    simp only [hy, zero_smul, ite_self]

theorem b5_dd {U : Set E} (hU : IsOpen U) {g : E → Fm E 0} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (extDeriv g) U ∧ ∀ z ∈ U, extDeriv (extDeriv g) z = 0 := by
  refine ⟨?_, fun z hz => extDeriv_extDeriv_apply (hg.contDiffAt (hU.mem_nhds hz))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)⟩
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn h1

theorem b5_sub {k : ℕ} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {ρ₁ ρ₂ : E → Fm E k}
    (h1 : ContDiffOn ℝ ∞ ρ₁ U) (h2 : ContDiffOn ℝ ∞ ρ₂ V) {z : E} (hz : z ∈ U) (hz' : z ∈ V) :
    extDeriv (fun z => ρ₁ z - ρ₂ z) z = extDeriv ρ₁ z - extDeriv ρ₂ z := by
  have e1 : DifferentiableAt ℝ ρ₁ z :=
    (h1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have e2 : DifferentiableAt ℝ ρ₂ z :=
    (h2.contDiffAt (hV.mem_nhds hz')).differentiableAt (by simp)
  have e := extDeriv_fun_add (ω₁ := fun z => ρ₁ z - ρ₂ z) (ω₂ := ρ₂) (e1.sub e2) e2
  simp only [sub_add_cancel] at e
  exact (sub_eq_iff_eq_add.2 e).symm

theorem glue {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {a : E → Fm E 2} {ρ₁ ρ₂ : E → Fm E 1}
    {h : E → Fm E 0} (h1 : ContDiffOn ℝ ∞ ρ₁ U) (h2 : ContDiffOn ℝ ∞ ρ₂ V)
    (hh : ContDiffOn ℝ ∞ h (U ∩ V)) (d1 : ∀ z ∈ U, extDeriv ρ₁ z = a z)
    (d2 : ∀ z ∈ V, extDeriv ρ₂ z = a z) (dh : ∀ z ∈ U ∩ V, extDeriv h z = ρ₁ z - ρ₂ z) :
    ∃ ρ : E → Fm E 1, ContDiffOn ℝ ∞ ρ (U ∪ V) ∧ ∀ z ∈ U ∪ V, extDeriv ρ z = a z := by
  classical
  obtain ⟨θ, st, t0, t1⟩ := b5_cut hU hV
  obtain ⟨g₁, s1, e1⟩ := b5_ext hU hV (st.mono fun _ hz => Or.inl hz.1) hh t0
  obtain ⟨g₂, s2, e2⟩ := b5_ext (θ := fun z => θ z - 1) hV hU
    ((st.mono fun _ hz => Or.inl hz.2).sub contDiffOn_const) (hh.mono fun _ hz => ⟨hz.2, hz.1⟩)
    fun z hz hn => (t1 z hz hn).mono fun _ hy => sub_eq_zero.2 hy
  obtain ⟨c1, z1⟩ := b5_dd hU s1
  obtain ⟨c2, z2⟩ := b5_dd hV s2
  have key : ∀ z ∈ U ∩ V, ρ₁ z - extDeriv g₁ z = ρ₂ z - extDeriv g₂ z := fun z hz => by
    have d : extDeriv h z = extDeriv g₁ z - extDeriv g₂ z := by
      rw [← b5_sub hU hV s1 s2 hz.1 hz.2]
      refine extDeriv_congr (hU.inter hV) (fun y hy => ?_) hz
      ext v
      show h y v = g₁ y v - g₂ y v
      rw [e1 y hy, e2 y ⟨hy.2, hy.1⟩]
      show h y v = θ y * h y v - (θ y - 1) * h y v
      ring
    rw [dh z hz] at d
    exact sub_eq_sub_iff_sub_eq_sub.2 d
  let ρ : E → Fm E 1 := fun z => if z ∈ U then ρ₁ z - extDeriv g₁ z else ρ₂ z - extDeriv g₂ z
  have r1 : EqOn ρ (fun z => ρ₁ z - extDeriv g₁ z) U := fun z hz => if_pos hz
  have r2 : EqOn ρ (fun z => ρ₂ z - extDeriv g₂ z) V := fun z hz => by
    by_cases hu : z ∈ U
    · exact (if_pos hu).trans (key z ⟨hu, hz⟩)
    · exact if_neg hu
  refine ⟨ρ, ((h1.sub c1).congr r1).union_of_isOpen ((h2.sub c2).congr r2) hU hV, ?_⟩
  rintro z (hz | hz)
  · rw [extDeriv_congr hU r1 hz, b5_sub hU hU h1 c1 hz hz, z1 z hz, sub_zero, d1 z hz]
  · rw [extDeriv_congr hV r2 hz, b5_sub hV hV h2 c2 hz hz, z2 z hz, sub_zero, d2 z hz]

theorem const_of_d {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U) {h₁ h₂ : E → Fm E 0}
    (s1 : ContDiffOn ℝ ∞ h₁ U) (s2 : ContDiffOn ℝ ∞ h₂ U)
    (hd : ∀ z ∈ U, extDeriv h₁ z = extDeriv h₂ z) : ∃ c : Fm E 0, ∀ z ∈ U, h₁ z = h₂ z + c := by
  refine hU.exists_eq_add_of_fderiv_eq hc (s1.differentiableOn (by simp))
    (s2.differentiableOn (by simp)) fun z hz => ?_
  ext v w
  have h := congrArg (fun a => a ![v]) (hd z hz)
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
  have e : w = Fin.removeNth 0 ![v] := Subsingleton.elim _ _
  rw [e]
  simpa using h

theorem glue0 {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {a : E → Fm E 1} {h₁ h₂ : E → Fm E 0}
    {c : Fm E 0} (s1 : ContDiffOn ℝ ∞ h₁ U) (s2 : ContDiffOn ℝ ∞ h₂ V)
    (d1 : ∀ z ∈ U, extDeriv h₁ z = a z) (d2 : ∀ z ∈ V, extDeriv h₂ z = a z)
    (hc : ∀ z ∈ U ∩ V, h₁ z = h₂ z + c) :
    ∃ h : E → Fm E 0, ContDiffOn ℝ ∞ h (U ∪ V) ∧ ∀ z ∈ U ∪ V, extDeriv h z = a z := by
  classical
  let h : E → Fm E 0 := fun z => if z ∈ U then h₁ z else h₂ z + c
  have e1 : EqOn h h₁ U := fun z hz => if_pos hz
  have e2 : EqOn h (fun z => h₂ z + c) V := fun z hz => by
    by_cases hu : z ∈ U
    · exact (if_pos hu).trans (hc z ⟨hu, hz⟩)
    · exact if_neg hu
  have s2' : ContDiffOn ℝ ∞ (fun z => h₂ z + c) V := s2.add contDiffOn_const
  refine ⟨h, ?_, ?_⟩
  · exact (s1.congr e1).union_of_isOpen (s2'.congr e2) hU hV
  · rintro z (hz | hz)
    · rw [extDeriv_congr hU e1 hz, d1 z hz]
    · rw [extDeriv_congr hV e2 hz, ← d2 z hz, extDeriv, extDeriv, fderiv_add_const]

theorem mv0 {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (eU : ExOn 0 U) (eV : ExOn 0 V)
    (hc : IsPreconnected (U ∩ V)) : ExOn 0 (U ∪ V) := by
  intro a ha hd
  obtain ⟨h₁, s1, d1⟩ := eU a (ha.mono subset_union_left) fun z hz => hd z (Or.inl hz)
  obtain ⟨h₂, s2, d2⟩ := eV a (ha.mono subset_union_right) fun z hz => hd z (Or.inr hz)
  obtain ⟨c, hc⟩ := const_of_d (hU.inter hV) hc (s1.mono inter_subset_left)
    (s2.mono inter_subset_right) fun z hz => (d1 z hz.1).trans (d2 z hz.2).symm
  exact glue0 hU hV s1 s2 d1 d2 hc

theorem extDeriv_sub' {k : ℕ} {ρ₁ ρ₂ : E → Fm E k} {z : E} (h1 : DifferentiableAt ℝ ρ₁ z)
    (h2 : DifferentiableAt ℝ ρ₂ z) :
    extDeriv (fun z => ρ₁ z - ρ₂ z) z = extDeriv ρ₁ z - extDeriv ρ₂ z := by
  have e := extDeriv_fun_add (ω₁ := fun z => ρ₁ z - ρ₂ z) (ω₂ := ρ₂) (h1.sub h2) h2
  simp only [sub_add_cancel] at e
  exact (sub_eq_iff_eq_add.2 e).symm

theorem mv1 {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (eU : ExOn 1 U) (eV : ExOn 1 V)
    (hc : ExOn 0 (U ∩ V)) : ExOn 1 (U ∪ V) := by
  intro a ha hd
  obtain ⟨ρ₁, s1, d1⟩ := eU a (ha.mono subset_union_left) fun z hz => hd z (Or.inl hz)
  obtain ⟨ρ₂, s2, d2⟩ := eV a (ha.mono subset_union_right) fun z hz => hd z (Or.inr hz)
  obtain ⟨h, sh, dh⟩ := hc (fun z => ρ₁ z - ρ₂ z)
    ((s1.mono inter_subset_left).sub (s2.mono inter_subset_right)) fun z hz => by
      rw [extDeriv_sub' ((s1.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp))
        ((s2.contDiffAt (hV.mem_nhds hz.2)).differentiableAt (by simp)), d1 z hz.1, d2 z hz.2,
        sub_self]
  exact glue hU hV s1 s2 sh d1 d2 dh

def Cyl (A : Set E) : Prop :=
  IsOpen A ∧ ∃ q : E, ∀ p : E, p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → StarConvex ℝ p A

def B : Set E := {z | 0 < N2 z}

def b5_C (I : Set (Fin 7)) : Set E := {z | ∃ i ∈ I, z i ≠ 0}

def b5_S (I : Set (Fin 7)) (j : Fin 7) (s : ℝ) : Set E := b5_C I ∪ {z | 0 < s * z j}

theorem b5_S_open (I : Set (Fin 7)) (j : Fin 7) (s : ℝ) : IsOpen (b5_S I j s) := by
  have e : b5_C I = ⋃ i ∈ I, {z : E | z i ≠ 0} := by
    ext z
    simp only [mem_iUnion, exists_prop]
    exact Iff.rfl
  have h : IsOpen (b5_C I) := by
    rw [e]
    exact isOpen_biUnion fun i _ => isOpen_ne_fun (continuous_apply i) continuous_const
  exact h.union (isOpen_lt continuous_const (continuous_const.mul (continuous_apply j)))

theorem b5_S_star {I : Set (Fin 7)} {j : Fin 7} {s : ℝ} {p : E} (h0 : ∀ i ∈ I, p i = 0)
    (hj : 0 < s * p j) : StarConvex ℝ p (b5_S I j s) := by
  intro y hy a b ha hb hab
  have e : ∀ i, (a • p + b • y) i = a * p i + b * y i := fun i => rfl
  rcases hb.eq_or_lt with hb' | hb'
  · right
    show 0 < s * (a • p + b • y) j
    rw [e, ← hb', show a = 1 by linarith, zero_mul, one_mul, add_zero]
    exact hj
  · rcases hy with ⟨i, hi, hy⟩ | hy
    · left
      refine ⟨i, hi, ?_⟩
      rw [e, h0 i hi, mul_zero, zero_add]
      exact mul_ne_zero hb'.ne' hy
    · right
      show 0 < s * (a • p + b • y) j
      rw [e, show s * (a * p j + b * y j) = a * (s * p j) + b * (s * y j) by ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hj.le) (mul_pos hb' hy)

theorem b5_union (I : Set (Fin 7)) (j : Fin 7) :
    b5_C (insert j I) = b5_S I j 1 ∪ b5_S I j (-1) := by
  have h0 : ∀ (s : ℝ) (z : E), 0 < s * z j → z ∈ b5_C (insert j I) := fun s z h =>
    ⟨j, Or.inl rfl, fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h⟩
  have h1 : b5_C I ⊆ b5_C (insert j I) := fun z ⟨i, hi, hz⟩ => ⟨i, Or.inr hi, hz⟩
  ext z
  constructor
  · rintro ⟨i, rfl | hi, hz⟩
    · rcases lt_or_gt_of_ne hz with h | h
      · exact Or.inr (Or.inr (show 0 < -1 * z i by linarith))
      · exact Or.inl (Or.inr (show 0 < 1 * z i by linarith))
    · exact Or.inl (Or.inl ⟨i, hi, hz⟩)
  · rintro ((h | h) | (h | h))
    · exact h1 h
    · exact h0 _ z h
    · exact h1 h
    · exact h0 _ z h

theorem b5_inter (I : Set (Fin 7)) (j : Fin 7) : b5_S I j 1 ∩ b5_S I j (-1) = b5_C I := by
  ext z
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact h
    · exact h
    · exact h'
    · have e : 0 < 1 * z j := h
      have e' : 0 < -1 * z j := h'
      linarith
  · exact fun h => ⟨Or.inl h, Or.inl h⟩

theorem b5_pt {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) (s : ℝ) :
    ∃ p : E, StarConvex ℝ p A ∧ (∀ i ∈ I, p i = 0) ∧ p j = s := by
  obtain ⟨-, q, hq⟩ := hA
  have h3 : ∀ i : Fin 7, i < 3 →
      Function.update (fun i : Fin 7 => if i < 3 then q i else 0) j s i = q i := fun i hi => by
    rw [Function.update_of_ne (hi.trans_le hj).ne]
    exact if_pos hi
  refine ⟨Function.update (fun i : Fin 7 => if i < 3 then q i else 0) j s,
    hq _ (h3 0 (by decide)) (h3 1 (by decide)) (h3 2 (by decide)), fun i hi => ?_,
    Function.update_self _ _ _⟩
  have hij : i ≠ j := fun e => hn (e ▸ hi)
  rw [Function.update_of_ne hij]
  exact if_neg (not_lt.2 (hI i hi))

theorem b5_half {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) {s : ℝ} (hs : 0 < s * s) :
    ∃ p : E, StarConvex ℝ p (A ∩ b5_S I j s) := by
  obtain ⟨p, h1, h2, h3⟩ := b5_pt hA hj hI hn s
  exact ⟨p, h1.inter (b5_S_star h2 (by rw [h3]; exact hs))⟩

theorem b5_star_conn {S : Set E} {p : E} (h : StarConvex ℝ p S) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · exact isPreconnected_empty
  · exact (h.isPathConnected (h.mem hn)).isConnected.isPreconnected

theorem b5_split (A : Set E) (I : Set (Fin 7)) (j : Fin 7) :
    A ∩ b5_C (insert j I) = A ∩ b5_S I j 1 ∪ A ∩ b5_S I j (-1) := by
  rw [b5_union, inter_union_distrib_left]

theorem b5_meet (A : Set E) (I : Set (Fin 7)) (j : Fin 7) :
    A ∩ b5_S I j 1 ∩ (A ∩ b5_S I j (-1)) = A ∩ b5_C I := by
  rw [← inter_inter_distrib_left, b5_inter]

theorem b5_conn {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) (hne : I.Nonempty) :
    IsPreconnected (A ∩ b5_C (insert j I)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · rw [empty_inter]
    exact isPreconnected_empty
  · obtain ⟨p, hp⟩ := b5_half hA hj hI hn (s := 1) (by norm_num)
    obtain ⟨p', hp'⟩ := b5_half hA hj hI hn (s := -1) (by norm_num)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨r, hr, -, hr'⟩ := b5_pt hA (I := ∅) (hI i hi) (fun _ h => h.elim) (fun h => h.elim) 1
    have hrC : r ∈ b5_C I := ⟨i, hi, by rw [hr']; exact one_ne_zero⟩
    rw [b5_split]
    exact (b5_star_conn hp).union r ⟨hr.mem hAn, Or.inl hrC⟩ ⟨hr.mem hAn, Or.inl hrC⟩
      (b5_star_conn hp')

theorem b5_ex {k : ℕ} {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) {s : ℝ} (hs : 0 < s * s) : ExOn k (A ∩ b5_S I j s) := by
  obtain ⟨p, hp⟩ := b5_half hA hj hI hn hs
  exact star_ex (hA.1.inter (b5_S_open I j s)) hp

theorem b5_ex0 {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) (hc : IsPreconnected (A ∩ b5_C I)) :
    ExOn 0 (A ∩ b5_C (insert j I)) := by
  rw [b5_split]
  exact mv0 (hA.1.inter (b5_S_open I j 1)) (hA.1.inter (b5_S_open I j (-1)))
    (b5_ex hA hj hI hn (by norm_num)) (b5_ex hA hj hI hn (by norm_num))
    (by rw [b5_meet]; exact hc)

theorem b5_ex1 {A : Set E} (hA : Cyl A) {I : Set (Fin 7)} {j : Fin 7} (hj : 3 ≤ j)
    (hI : ∀ i ∈ I, 3 ≤ i) (hn : j ∉ I) (hc : ExOn 0 (A ∩ b5_C I)) :
    ExOn 1 (A ∩ b5_C (insert j I)) := by
  rw [b5_split]
  exact mv1 (hA.1.inter (b5_S_open I j 1)) (hA.1.inter (b5_S_open I j (-1)))
    (b5_ex hA hj hI hn (by norm_num)) (b5_ex hA hj hI hn (by norm_num))
    (by rw [b5_meet]; exact hc)

theorem b5_B : B = b5_C {6, 5, 4, 3} := by
  ext z
  constructor
  · intro h
    by_contra hn
    have h0 : ∀ i ∈ ({6, 5, 4, 3} : Set (Fin 7)), z i = 0 := fun i hi =>
      by_contra fun e => hn ⟨i, hi, e⟩
    have h' : 0 < z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2 := h
    rw [h0 3 (by simp), h0 4 (by simp), h0 5 (by simp), h0 6 (by simp)] at h'
    norm_num at h'
  · rintro ⟨i, hi, hz⟩
    have h : 0 < z i ^ 2 := by positivity
    show 0 < z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 + z 6 ^ 2
    rcases hi with rfl | rfl | rfl | rfl <;>
      linarith [sq_nonneg (z 3), sq_nonneg (z 4), sq_nonneg (z 5), sq_nonneg (z 6)]

theorem b5_W : W = b5_C {2, 0, 1} ∩ B := by
  ext z
  refine and_congr_left fun _ => ⟨fun h => ?_, ?_⟩
  · by_contra hn
    have h0 : ∀ i ∈ ({2, 0, 1} : Set (Fin 7)), z i = 0 := fun i hi =>
      by_contra fun e => hn ⟨i, hi, e⟩
    have h' : 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := h
    rw [h0 0 (by simp), h0 1 (by simp), h0 2 (by simp)] at h'
    norm_num at h'
  · rintro ⟨i, hi, hz⟩
    have h : 0 < z i ^ 2 := by positivity
    show 0 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
    rcases hi with rfl | rfl | rfl <;>
      linarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

theorem b5_I2 : (∀ i ∈ ({4, 3} : Set (Fin 7)), 3 ≤ i) ∧ (5 : Fin 7) ∉ ({4, 3} : Set (Fin 7)) := by
  refine ⟨?_, ?_⟩
  · rintro i (rfl | rfl) <;> decide
  · rintro (h | h) <;> exact absurd h (by decide)

theorem b5_I3 : (∀ i ∈ ({5, 4, 3} : Set (Fin 7)), 3 ≤ i) ∧
    (6 : Fin 7) ∉ ({5, 4, 3} : Set (Fin 7)) := by
  refine ⟨?_, ?_⟩
  · rintro i (rfl | rfl | rfl) <;> decide
  · rintro (h | h | h) <;> exact absurd h (by decide)

theorem cyl_conn {A : Set E} (hA : Cyl A) : IsPreconnected (A ∩ B) := by
  rw [b5_B]
  exact b5_conn hA (by decide) b5_I3.1 b5_I3.2 ⟨5, Or.inl rfl⟩

theorem cyl_ex0 {A : Set E} (hA : Cyl A) : ExOn 0 (A ∩ B) := by
  rw [b5_B]
  exact b5_ex0 hA (by decide) b5_I3.1 b5_I3.2
    (b5_conn hA (by decide) b5_I2.1 b5_I2.2 ⟨4, Or.inl rfl⟩)

theorem cyl_ex1 {A : Set E} (hA : Cyl A) : ExOn 1 (A ∩ B) := by
  rw [b5_B]
  refine b5_ex1 hA (by decide) b5_I3.1 b5_I3.2 (b5_ex0 hA (by decide) b5_I2.1 b5_I2.2
    (b5_conn hA (by decide) ?_ ?_ ⟨3, rfl⟩))
  · rintro i rfl
    exact le_rfl
  · exact fun h => absurd h (by decide)

theorem W_conn : IsPreconnected W := by
  have hc : ∀ s : ℝ, 0 < s * s → Cyl (b5_S {0, 1} 2 s) := fun s hs => by
    refine ⟨b5_S_open _ _ _, ![0, 0, s, 0, 0, 0, 0], fun p h0 h1 h2 => b5_S_star ?_ ?_⟩
    · rintro i (rfl | rfl)
      · exact h0
      · exact h1
    · rw [h2]
      exact hs
  have hr : ∀ s : ℝ, (![1, 0, 0, 1, 0, 0, 0] : E) ∈ b5_S {0, 1} 2 s ∩ B := fun s => by
    refine ⟨Or.inl ⟨0, Or.inl rfl, one_ne_zero⟩, ?_⟩
    show (0 : ℝ) < 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2
    norm_num
  rw [b5_W, b5_union, union_inter_distrib_right]
  exact (cyl_conn (hc 1 (by norm_num))).union _ (hr 1) (hr (-1)) (cyl_conn (hc (-1) (by norm_num)))

def b6_A (ε : ℝ) : Set E := {z | z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ 0 < ε * z 2}

def b6_S (ε : ℝ) : Set E := {z | z 0 ≠ 0 ∨ 0 < ε * z 1}

def b6_H (ε : ℝ) : Set E := {z | 0 < ε * z 0}

theorem b6_pos {ε x y a b : ℝ} (hε : ε ≠ 0) (hx : x = ε) (hy : 0 < ε * y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < ε * (a * x + b * y) := by
  have h2 : 0 < ε * ε := mul_self_pos.2 hε
  have e : ε * (a * x + b * y) = a * (ε * ε) + b * (ε * y) := by rw [hx]; ring
  rw [e]
  rcases hb.eq_or_lt with h | h
  · have h1 : a = 1 := by linarith
    rw [h1, ← h, zero_mul, add_zero, one_mul]
    exact h2
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha h2.le) (mul_pos h hy)

theorem b6_ne {x y a b : ℝ} (hx : x = 0) (hy : y ≠ 0) (hb : b ≠ 0) : a * x + b * y ≠ 0 := by
  rw [hx, mul_zero, zero_add]
  exact mul_ne_zero hb hy

theorem b6_open_ne (i : Fin 7) : IsOpen {z : E | z i ≠ 0} :=
  isOpen_ne_fun (continuous_apply i) continuous_const

theorem b6_open_pos (ε : ℝ) (i : Fin 7) : IsOpen {z : E | 0 < ε * z i} :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_apply i))

theorem b6_cylA {ε : ℝ} (hε : ε ≠ 0) : Cyl (b6_A ε) := by
  refine ⟨(b6_open_ne 0).union ((b6_open_ne 1).union (b6_open_pos ε 2)), ![0, 0, ε, 0, 0, 0, 0],
    fun p h0 h1 h2 z hz a b ha hb hab => ?_⟩
  have h0' : p 0 = 0 := h0
  have h1' : p 1 = 0 := h1
  have h2' : p 2 = ε := h2
  by_cases hb0 : b = 0
  · refine Or.inr (Or.inr ?_)
    have e : a = 1 := by linarith
    rw [hb0, e, one_smul, zero_smul, add_zero, h2']
    exact mul_self_pos.2 hε
  · rcases hz with h | h | h
    · exact Or.inl (b6_ne h0' h hb0)
    · exact Or.inr (Or.inl (b6_ne h1' h hb0))
    · exact Or.inr (Or.inr (b6_pos hε h2' h ha hb hab))

theorem b6_cylS {ε : ℝ} (hε : ε ≠ 0) : Cyl (b6_S ε) := by
  refine ⟨(b6_open_ne 0).union (b6_open_pos ε 1), ![0, ε, 0, 0, 0, 0, 0],
    fun p h0 h1 _ z hz a b ha hb hab => ?_⟩
  have h0' : p 0 = 0 := h0
  have h1' : p 1 = ε := h1
  by_cases hb0 : b = 0
  · refine Or.inr ?_
    have e : a = 1 := by linarith
    rw [hb0, e, one_smul, zero_smul, add_zero, h1']
    exact mul_self_pos.2 hε
  · rcases hz with h | h
    · exact Or.inl (b6_ne h0' h hb0)
    · exact Or.inr (b6_pos hε h1' h ha hb hab)

theorem b6_cylH {ε : ℝ} (hε : ε ≠ 0) : Cyl (b6_H ε) :=
  ⟨b6_open_pos ε 0, ![ε, 0, 0, 0, 0, 0, 0],
    fun _ h0 _ _ _ hz _ _ ha hb hab => b6_pos hε h0 hz ha hb hab⟩

theorem b6_open {A : Set E} (hA : Cyl A) : IsOpen (A ∩ B) :=
  hA.1.inter (isOpen_lt continuous_const cont_N2)

theorem b6_sign {x : ℝ} (hx : x ≠ 0) : 0 < (1 : ℝ) * x ∨ 0 < (-1 : ℝ) * x := by
  rcases hx.lt_or_gt with h | h
  · right; linarith
  · left; linarith

theorem b6_ne_of_pos {ε x : ℝ} (h : 0 < ε * x) : x ≠ 0 := fun e => by
  rw [e, mul_zero] at h
  exact lt_irrefl _ h

theorem b6_AW (ε : ℝ) : b6_A ε ∩ B ⊆ W := by
  rintro z ⟨h, hB⟩
  refine ⟨?_, hB⟩
  have p0 := sq_nonneg (z 0)
  have p1 := sq_nonneg (z 1)
  have p2 := sq_nonneg (z 2)
  unfold N1
  rcases h with h | h | h
  · have := sq_pos_of_ne_zero h
    linarith
  · have := sq_pos_of_ne_zero h
    linarith
  · have := sq_pos_of_ne_zero (b6_ne_of_pos h)
    linarith

theorem b6_WA : W ⊆ (b6_A 1 ∩ B) ∪ (b6_A (-1) ∩ B) := by
  rintro z ⟨h, hB⟩
  by_cases h0 : z 0 = 0
  · by_cases h1 : z 1 = 0
    · have h2 : z 2 ≠ 0 := by
        intro h2
        have e : N1 z = 0 := by unfold N1; rw [h0, h1, h2]; norm_num
        rw [e] at h
        exact lt_irrefl _ h
      rcases b6_sign h2 with h | h
      · exact Or.inl ⟨Or.inr (Or.inr h), hB⟩
      · exact Or.inr ⟨Or.inr (Or.inr h), hB⟩
    · exact Or.inl ⟨Or.inr (Or.inl h1), hB⟩
  · exact Or.inl ⟨Or.inl h0, hB⟩

theorem b6_SA {ε : ℝ} (δ : ℝ) : b6_S ε ∩ B ⊆ b6_A δ ∩ B := by
  rintro z ⟨h | h, hB⟩
  · exact ⟨Or.inl h, hB⟩
  · exact ⟨Or.inr (Or.inl (b6_ne_of_pos h)), hB⟩

theorem b6_AS : (b6_A 1 ∩ B) ∩ (b6_A (-1) ∩ B) ⊆ (b6_S 1 ∩ B) ∪ (b6_S (-1) ∩ B) := by
  rintro z ⟨⟨h, hB⟩, h', -⟩
  by_cases h0 : z 0 = 0
  · by_cases h1 : z 1 = 0
    · exfalso
      rcases h with h | h | h
      · exact h h0
      · exact h h1
      · rcases h' with h' | h' | h'
        · exact h' h0
        · exact h' h1
        · linarith
    · rcases b6_sign h1 with h | h
      · exact Or.inl ⟨Or.inr h, hB⟩
      · exact Or.inr ⟨Or.inr h, hB⟩
  · exact Or.inl ⟨Or.inl h0, hB⟩

theorem b6_HS {ε : ℝ} (δ : ℝ) : b6_H ε ∩ B ⊆ b6_S δ ∩ B := fun _ hz =>
  ⟨Or.inl (b6_ne_of_pos hz.1), hz.2⟩

theorem b6_SH : (b6_S 1 ∩ B) ∩ (b6_S (-1) ∩ B) ⊆ (b6_H 1 ∩ B) ∪ (b6_H (-1) ∩ B) := by
  rintro z ⟨⟨h, hB⟩, h', -⟩
  have h0 : z 0 ≠ 0 := by
    intro h0
    rcases h with h | h
    · exact h h0
    · rcases h' with h' | h'
      · exact h' h0
      · linarith
  rcases b6_sign h0 with h | h
  · exact Or.inl ⟨h, hB⟩
  · exact Or.inr ⟨h, hB⟩

structure b6_D (a : E → Fm E 2) (ρ₁ ρ₂ : E → Fm E 1) (h₁ h₂ : E → Fm E 0) (c d : Fm E 0) :
    Prop where
  r1 : ContDiffOn ℝ ∞ ρ₁ (b6_A 1 ∩ B)
  r2 : ContDiffOn ℝ ∞ ρ₂ (b6_A (-1) ∩ B)
  dr1 : ∀ z ∈ b6_A 1 ∩ B, extDeriv ρ₁ z = a z
  dr2 : ∀ z ∈ b6_A (-1) ∩ B, extDeriv ρ₂ z = a z
  s1 : ContDiffOn ℝ ∞ h₁ (b6_S 1 ∩ B)
  s2 : ContDiffOn ℝ ∞ h₂ (b6_S (-1) ∩ B)
  ds1 : ∀ z ∈ b6_S 1 ∩ B, extDeriv h₁ z = ρ₁ z - ρ₂ z
  ds2 : ∀ z ∈ b6_S (-1) ∩ B, extDeriv h₂ z = ρ₁ z - ρ₂ z
  k1 : ∀ z ∈ b6_H 1 ∩ B, h₁ z = h₂ z + c
  k2 : ∀ z ∈ b6_H (-1) ∩ B, h₁ z = h₂ z + d

theorem b6_diff {k : ℕ} {f : E → Fm E k} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {z : E} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

theorem b6_n1 : (1 : ℝ) ≠ 0 := one_ne_zero

theorem b6_n2 : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero

theorem b6_exists {a : E → Fm E 2} (ha : Cl a) :
    ∃ (ρ₁ ρ₂ : E → Fm E 1) (h₁ h₂ : E → Fm E 0) (c d : Fm E 0), b6_D a ρ₁ ρ₂ h₁ h₂ c d := by
  have oA := b6_open (b6_cylA b6_n1)
  have oA' := b6_open (b6_cylA b6_n2)
  obtain ⟨ρ₁, r1, dr1⟩ := cyl_ex1 (b6_cylA b6_n1) a (ha.1.mono (b6_AW 1)) fun z hz =>
    ha.2 z (b6_AW 1 hz)
  obtain ⟨ρ₂, r2, dr2⟩ := cyl_ex1 (b6_cylA b6_n2) a (ha.1.mono (b6_AW (-1))) fun z hz =>
    ha.2 z (b6_AW (-1) hz)
  have cs : ∀ ε : ℝ, ContDiffOn ℝ ∞ (fun z => ρ₁ z - ρ₂ z) (b6_S ε ∩ B) := fun ε =>
    (r1.mono (b6_SA 1)).sub (r2.mono (b6_SA (-1)))
  have cd : ∀ ε : ℝ, ∀ z ∈ b6_S ε ∩ B, extDeriv (fun z => ρ₁ z - ρ₂ z) z = 0 := fun ε z hz => by
    rw [extDeriv_sub' (b6_diff oA r1 (b6_SA 1 hz)) (b6_diff oA' r2 (b6_SA (-1) hz)),
      dr1 z (b6_SA 1 hz), dr2 z (b6_SA (-1) hz), sub_self]
  obtain ⟨h₁, s1, ds1⟩ := cyl_ex0 (b6_cylS b6_n1) _ (cs 1) (cd 1)
  obtain ⟨h₂, s2, ds2⟩ := cyl_ex0 (b6_cylS b6_n2) _ (cs (-1)) (cd (-1))
  obtain ⟨c, hc⟩ := const_of_d (b6_open (b6_cylH b6_n1)) (cyl_conn (b6_cylH b6_n1))
    (s1.mono (b6_HS 1)) (s2.mono (b6_HS (-1))) fun z hz =>
      (ds1 z (b6_HS 1 hz)).trans (ds2 z (b6_HS (-1) hz)).symm
  obtain ⟨d, hd⟩ := const_of_d (b6_open (b6_cylH b6_n2)) (cyl_conn (b6_cylH b6_n2))
    (s1.mono (b6_HS 1)) (s2.mono (b6_HS (-1))) fun z hz =>
      (ds1 z (b6_HS 1 hz)).trans (ds2 z (b6_HS (-1) hz)).symm
  exact ⟨ρ₁, ρ₂, h₁, h₂, c, d, r1, r2, dr1, dr2, s1, s2, ds1, ds2, hc, hd⟩

theorem b6_lin {k : ℕ} {f g : E → Fm E k} {z : E} (s t : ℝ) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    extDeriv (fun z => s • f z + t • g z) z = s • extDeriv f z + t • extDeriv g z := by
  have e := extDeriv_add (ω₁ := s • f) (ω₂ := t • g) (hf.const_smul s) (hg.const_smul t)
  rw [extDeriv_smul, extDeriv_smul] at e
  exact e

theorem b6_smooth {k : ℕ} {f g : E → Fm E k} {U : Set E} (s t : ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun z => s • f z + t • g z) U :=
  (hf.const_smul s).add (hg.const_smul t)

theorem b6_comb {a b : E → Fm E 2} {ρ₁ ρ₂ ρ₁' ρ₂' : E → Fm E 1} {h₁ h₂ h₁' h₂' : E → Fm E 0}
    {c d c' d' : Fm E 0} (x : b6_D a ρ₁ ρ₂ h₁ h₂ c d) (y : b6_D b ρ₁' ρ₂' h₁' h₂' c' d') (s t : ℝ) :
    b6_D (fun z => s • a z + t • b z) (fun z => s • ρ₁ z + t • ρ₁' z)
      (fun z => s • ρ₂ z + t • ρ₂' z) (fun z => s • h₁ z + t • h₁' z)
      (fun z => s • h₂ z + t • h₂' z) (s • c + t • c') (s • d + t • d') := by
  have oA := b6_open (b6_cylA b6_n1)
  have oA' := b6_open (b6_cylA b6_n2)
  have oS := b6_open (b6_cylS b6_n1)
  have oS' := b6_open (b6_cylS b6_n2)
  refine ⟨b6_smooth s t x.r1 y.r1, b6_smooth s t x.r2 y.r2, fun z hz => ?_, fun z hz => ?_,
    b6_smooth s t x.s1 y.s1, b6_smooth s t x.s2 y.s2, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [b6_lin s t (b6_diff oA x.r1 hz) (b6_diff oA y.r1 hz), x.dr1 z hz, y.dr1 z hz]
  · rw [b6_lin s t (b6_diff oA' x.r2 hz) (b6_diff oA' y.r2 hz), x.dr2 z hz, y.dr2 z hz]
  · rw [b6_lin s t (b6_diff oS x.s1 hz) (b6_diff oS y.s1 hz), x.ds1 z hz, y.ds1 z hz, smul_sub,
      smul_sub, sub_add_sub_comm]
  · rw [b6_lin s t (b6_diff oS' x.s2 hz) (b6_diff oS' y.s2 hz), x.ds2 z hz, y.ds2 z hz, smul_sub,
      smul_sub, sub_add_sub_comm]
  · simp only [x.k1 z hz, y.k1 z hz]
    rw [smul_add, smul_add, add_add_add_comm]
  · simp only [x.k2 z hz, y.k2 z hz]
    rw [smul_add, smul_add, add_add_add_comm]

theorem b6_glue {a : E → Fm E 2} {ρ₁ ρ₂ : E → Fm E 1} {h₁ h₂ : E → Fm E 0} {c : Fm E 0}
    (x : b6_D a ρ₁ ρ₂ h₁ h₂ c c) : ∃ ρ : E → Fm E 1, Sm ρ ∧ ∀ z ∈ W, extDeriv ρ z = a z := by
  obtain ⟨h, sh, dh⟩ := glue0 (a := fun z => ρ₁ z - ρ₂ z) (c := c) (b6_open (b6_cylS b6_n1))
    (b6_open (b6_cylS b6_n2)) x.s1 x.s2 x.ds1 x.ds2 fun z hz => (b6_SH hz).elim (x.k1 z) (x.k2 z)
  obtain ⟨ρ, sρ, dρ⟩ := glue (b6_open (b6_cylA b6_n1)) (b6_open (b6_cylA b6_n2)) x.r1 x.r2
    (sh.mono b6_AS) x.dr1 x.dr2 fun z hz => dh z (b6_AS hz)
  exact ⟨ρ, sρ.mono b6_WA, fun z hz => dρ z (b6_WA hz)⟩

theorem b6_coef (c d c' d' : Fm E 0) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • c + t • c' = s • d + t • d' := by
  by_cases h : c ![] - d ![] = 0 ∧ c' ![] - d' ![] = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have e : c = d := by
      ext v
      rw [Subsingleton.elim v ![]]
      exact sub_eq_zero.1 h.1
    rw [e, zero_smul, zero_smul]
  · refine ⟨c' ![] - d' ![], -(c ![] - d ![]), ?_, ?_⟩
    · by_contra hn
      rw [not_or, not_not, not_not] at hn
      exact h ⟨neg_eq_zero.1 hn.2, hn.1⟩
    · ext v
      rw [Subsingleton.elim v ![]]
      change (c' ![] - d' ![]) * c ![] + -(c ![] - d ![]) * c' ![] =
        (c' ![] - d' ![]) * d ![] + -(c ![] - d ![]) * d' ![]
      ring

theorem decomp {a b : E → Fm E 2} (ha : Cl a) (hb : Cl b) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ ρ : E → Fm E 1, Sm ρ ∧
      ∀ z ∈ W, extDeriv ρ z = s • a z + t • b z := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, c, d, x⟩ := b6_exists ha
  obtain ⟨ρ₁', ρ₂', h₁', h₂', c', d', y⟩ := b6_exists hb
  obtain ⟨s, t, hst, e⟩ := b6_coef c d c' d'
  have z := b6_comb x y s t
  rw [e] at z
  exact ⟨s, t, hst, b6_glue z⟩

theorem perm_sum (τ : Equiv.Perm (Fin 7)) (f : Equiv.Perm (Fin 7) → ℝ) :
    ∑ π, f π = ∑ π, f (π * τ) := (Equiv.sum_comp (Equiv.mulRight τ) f).symm

theorem Tp_symm (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) : Tp σ a b l m = Tp σ b a l m := by
  unfold Tp
  rw [perm_sum (Equiv.swap (1 : Fin 7) 3 * Equiv.swap 2 4)]
  refine Finset.sum_congr rfl fun π _ => ?_
  generalize hτ : (Equiv.swap (1 : Fin 7) 3 * Equiv.swap 2 4 : Equiv.Perm (Fin 7)) = τ
  have h : Equiv.Perm.sign τ = 1 := by subst hτ; decide
  have e0 : τ 0 = 0 := by subst hτ; decide
  have e1 : τ 1 = 3 := by subst hτ; decide
  have e2 : τ 2 = 4 := by subst hτ; decide
  have e3 : τ 3 = 1 := by subst hτ; decide
  have e4 : τ 4 = 2 := by subst hτ; decide
  have e5 : τ 5 = 5 := by subst hτ; decide
  have e6 : τ 6 = 6 := by subst hτ; decide
  simp only [map_mul, h, mul_one, Equiv.Perm.mul_apply, e0, e1, e2, e3, e4, e5, e6]
  ring

theorem b7_sub (τ : Equiv.Perm (Fin 7)) (f : Equiv.Perm (Fin 7) → ℝ) :
    ∑ π, ((Equiv.Perm.sign π : ℤ) : ℝ) * f π =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∑ π, ((Equiv.Perm.sign π : ℤ) : ℝ) * f (π * τ) := by
  rw [perm_sum τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  ring

theorem b7_det (p q r s t l m : E →L[ℝ] ℝ) :
    ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (p (ee (π 0)) * q (ee (π 1)) * r (ee (π 2)) * s (ee (π 3)) * t (ee (π 4)) * l (ee (π 5)) *
        m (ee (π 6))) =
      Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fin.prod_univ_seven]
  rfl

theorem b7_sw12 (p q r s t l m : E →L[ℝ] ℝ) :
    ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (p (ee (π 0)) * q (ee (π 2)) * r (ee (π 1)) * s (ee (π 3)) * t (ee (π 4)) * l (ee (π 5)) *
        m (ee (π 6))) =
      -Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) := by
  rw [b7_sub (Equiv.swap (1 : Fin 7) 2), ← b7_det p q r s t l m]
  generalize hτ : (Equiv.swap (1 : Fin 7) 2 : Equiv.Perm (Fin 7)) = τ
  have h : Equiv.Perm.sign τ = -1 := by subst hτ; decide
  have e0 : τ 0 = 0 := by subst hτ; decide
  have e1 : τ 1 = 2 := by subst hτ; decide
  have e2 : τ 2 = 1 := by subst hτ; decide
  have e3 : τ 3 = 3 := by subst hτ; decide
  have e4 : τ 4 = 4 := by subst hτ; decide
  have e5 : τ 5 = 5 := by subst hτ; decide
  have e6 : τ 6 = 6 := by subst hτ; decide
  simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul]

theorem b7_sw34 (p q r s t l m : E →L[ℝ] ℝ) :
    ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (p (ee (π 0)) * q (ee (π 1)) * r (ee (π 2)) * s (ee (π 4)) * t (ee (π 3)) * l (ee (π 5)) *
        m (ee (π 6))) =
      -Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) := by
  rw [b7_sub (Equiv.swap (3 : Fin 7) 4), ← b7_det p q r s t l m]
  generalize hτ : (Equiv.swap (3 : Fin 7) 4 : Equiv.Perm (Fin 7)) = τ
  have h : Equiv.Perm.sign τ = -1 := by subst hτ; decide
  have e0 : τ 0 = 0 := by subst hτ; decide
  have e1 : τ 1 = 1 := by subst hτ; decide
  have e2 : τ 2 = 2 := by subst hτ; decide
  have e3 : τ 3 = 4 := by subst hτ; decide
  have e4 : τ 4 = 3 := by subst hτ; decide
  have e5 : τ 5 = 5 := by subst hτ; decide
  have e6 : τ 6 = 6 := by subst hτ; decide
  simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul]

theorem b7_sw (p q r s t l m : E →L[ℝ] ℝ) :
    ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (p (ee (π 0)) * q (ee (π 2)) * r (ee (π 1)) * s (ee (π 4)) * t (ee (π 3)) * l (ee (π 5)) *
        m (ee (π 6))) =
      Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) := by
  rw [← neg_neg (Matrix.det _), ← b7_sw34 p q r s t l m, b7_sub (Equiv.swap (1 : Fin 7) 2)]
  generalize hτ : (Equiv.swap (1 : Fin 7) 2 : Equiv.Perm (Fin 7)) = τ
  have h : Equiv.Perm.sign τ = -1 := by subst hτ; decide
  have e0 : τ 0 = 0 := by subst hτ; decide
  have e1 : τ 1 = 2 := by subst hτ; decide
  have e2 : τ 2 = 1 := by subst hτ; decide
  have e3 : τ 3 = 3 := by subst hτ; decide
  have e4 : τ 4 = 4 := by subst hτ; decide
  have e5 : τ 5 = 5 := by subst hτ; decide
  have e6 : τ 6 = 6 := by subst hτ; decide
  simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul]

theorem Tp_det (p q r s t l m : E →L[ℝ] ℝ) : Tp (cv p) (wdg q r) (wdg s t) l m =
    4 * Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) := by
  have h : ∀ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      (cv p ![ee (π 0)] * wdg q r ![ee (π 1), ee (π 2)] * wdg s t ![ee (π 3), ee (π 4)] *
        l (ee (π 5)) * m (ee (π 6))) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (p (ee (π 0)) * q (ee (π 1)) * r (ee (π 2)) *
        s (ee (π 3)) * t (ee (π 4)) * l (ee (π 5)) * m (ee (π 6))) -
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (p (ee (π 0)) * q (ee (π 2)) * r (ee (π 1)) *
        s (ee (π 3)) * t (ee (π 4)) * l (ee (π 5)) * m (ee (π 6))) -
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (p (ee (π 0)) * q (ee (π 1)) * r (ee (π 2)) *
        s (ee (π 4)) * t (ee (π 3)) * l (ee (π 5)) * m (ee (π 6))) +
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (p (ee (π 0)) * q (ee (π 2)) * r (ee (π 1)) *
        s (ee (π 4)) * t (ee (π 3)) * l (ee (π 5)) * m (ee (π 6))) := by
    intro π
    rw [cv_apply, wdg_apply, wdg_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  unfold Tp
  rw [Finset.sum_congr rfl fun π _ => h π, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, b7_det, b7_sw12, b7_sw34, b7_sw]
  ring

theorem b7_add0 (σ : Fm E 1) (x y : E) : σ ![x + y] = σ ![x] + σ ![y] :=
  AlternatingMap.map_vecCons_add σ.toAlternatingMap ![] x y

theorem b7_smul0 (σ : Fm E 1) (c : ℝ) (x : E) : σ ![c • x] = c * σ ![x] :=
  AlternatingMap.map_vecCons_smul σ.toAlternatingMap ![] c x

theorem b7_add1 (a : Fm E 2) (x y w : E) : a ![x + y, w] = a ![x, w] + a ![y, w] :=
  AlternatingMap.map_vecCons_add a.toAlternatingMap ![w] x y

theorem b7_smul1 (a : Fm E 2) (c : ℝ) (x w : E) : a ![c • x, w] = c * a ![x, w] :=
  AlternatingMap.map_vecCons_smul a.toAlternatingMap ![w] c x

theorem b7_upd (w x : E) : Function.update ![w, 0] 1 x = ![w, x] := by
  ext i
  fin_cases i <;> rfl

theorem b7_add2 (a : Fm E 2) (x y w : E) : a ![w, x + y] = a ![w, x] + a ![w, y] := by
  have h := AlternatingMap.map_update_add a.toAlternatingMap ![w, 0] 1 x y
  rw [b7_upd, b7_upd, b7_upd] at h
  exact h

theorem b7_smul2 (a : Fm E 2) (c : ℝ) (x w : E) : a ![w, c • x] = c * a ![w, x] := by
  have h := AlternatingMap.map_update_smul a.toAlternatingMap ![w, 0] 1 c x
  rw [b7_upd, b7_upd] at h
  exact h

def b7_g (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    MultilinearMap ℝ (fun _ : Fin 7 => E) ℝ where
  toFun v := σ ![v 0] * a ![v 1, v 2] * b ![v 3, v 4] * l (v 5) * m (v 6)
  map_update_add' := by
    intro inst v i x y
    obtain rfl : inst = instDecidableEqFin 7 := Subsingleton.elim _ _
    simp only [Function.update_apply]
    fin_cases i <;> simp [b7_add0, b7_add1, b7_add2] <;> ring
  map_update_smul' := by
    intro inst v i c x
    obtain rfl : inst = instDecidableEqFin 7 := Subsingleton.elim _ _
    simp only [Function.update_apply]
    fin_cases i <;> simp [b7_smul0, b7_smul1, b7_smul2] <;> ring

theorem b7_alt (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) (v : Fin 7 → E) :
    MultilinearMap.alternatization (b7_g σ a b l m) v =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![v (π 0)] * a ![v (π 1), v (π 2)] * b ![v (π 3), v (π 4)] * l (v (π 5)) *
          m (v (π 6))) := by
  rw [MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem b7_c1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V) (σ : Fm V 1)
    (x : E) : σ.compContinuousLinearMap L ![x] = σ ![L x] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i
  rfl

theorem b7_c2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V) (a : Fm V 2)
    (x y : E) : a.compContinuousLinearMap L ![x, y] = a ![L x, L y] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem b7_vol (A : E [⋀^Fin 7]→ₗ[ℝ] ℝ) (L : E →L[ℝ] E) :
    A (⇑(L : E →ₗ[ℝ] E) ∘ ⇑(Pi.basisFun ℝ (Fin 7))) = L.det * A ⇑(Pi.basisFun ℝ (Fin 7)) := by
  have h : ∀ v : Fin 7 → E, A v = A ⇑(Pi.basisFun ℝ (Fin 7)) * (Pi.basisFun ℝ (Fin 7)).det v :=
    fun v => congrArg (fun B : E [⋀^Fin 7]→ₗ[ℝ] ℝ => B v)
      (AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 7)) A)
  rw [h (⇑(L : E →ₗ[ℝ] E) ∘ ⇑(Pi.basisFun ℝ (Fin 7))), Module.Basis.det_comp,
    Module.Basis.det_self, mul_one, mul_comm]

theorem Tp_comp (L : E →L[ℝ] E) (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp (σ.compContinuousLinearMap L) (a.compContinuousLinearMap L) (b.compContinuousLinearMap L)
      (l.comp L) (m.comp L) = L.det * Tp σ a b l m := by
  have he : ⇑(Pi.basisFun ℝ (Fin 7)) = ee := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  have h1 : Tp (σ.compContinuousLinearMap L) (a.compContinuousLinearMap L)
      (b.compContinuousLinearMap L) (l.comp L) (m.comp L) =
      MultilinearMap.alternatization (b7_g σ a b l m)
        (⇑(L : E →ₗ[ℝ] E) ∘ ⇑(Pi.basisFun ℝ (Fin 7))) := by
    rw [he, b7_alt]
    unfold Tp
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [b7_c1, b7_c2, b7_c2]
    rfl
  have h2 : Tp σ a b l m =
      MultilinearMap.alternatization (b7_g σ a b l m) ⇑(Pi.basisFun ℝ (Fin 7)) := by
    rw [he, b7_alt]
    unfold Tp
    rfl
  rw [h1, h2]
  exact b7_vol _ L

theorem b7_om3 (p x y : R3) : om3 p ![x, y] =
    (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3 * (p 0 * (x 1 * y 2 - y 1 * x 2) +
      p 1 * (x 2 * y 0 - y 2 * x 0) + p 2 * (x 0 * y 1 - y 0 * x 1)) := by
  unfold om3
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, wdg_apply, wdg_apply,
    wdg_apply]
  rfl

theorem b7_om3_sq (p x y z w : R3) : om3 p ![x, y] * om3 p ![z, w] -
    om3 p ![x, z] * om3 p ![y, w] + om3 p ![x, w] * om3 p ![y, z] = 0 := by
  simp only [b7_om3]
  generalize (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3 = k
  ring

theorem b7_om3_contract (p ξ x y z : R3) : om3 p ![ξ, x] * om3 p ![y, z] +
    om3 p ![ξ, y] * om3 p ![z, x] + om3 p ![ξ, z] * om3 p ![x, y] = 0 := by
  simp only [b7_om3]
  generalize (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3 = k
  ring

theorem Tp_sq (p : R3) (L : E →L[ℝ] R3) (σ : Fm E 1) (l m : E →L[ℝ] ℝ) :
    Tp σ ((om3 p).compContinuousLinearMap L) ((om3 p).compContinuousLinearMap L) l m = 0 := by
  have h1 : Tp σ ((om3 p).compContinuousLinearMap L) ((om3 p).compContinuousLinearMap L) l m =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          om3 p ![L (ee (π 3)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) := by
    unfold Tp
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [b7_c2, b7_c2]
  have h2 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          om3 p ![L (ee (π 3)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) =
      -∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 3))] *
          om3 p ![L (ee (π 2)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) := by
    rw [b7_sub (Equiv.swap (2 : Fin 7) 3)]
    generalize hτ : (Equiv.swap (2 : Fin 7) 3 : Equiv.Perm (Fin 7)) = τ
    have h : Equiv.Perm.sign τ = -1 := by subst hτ; decide
    have e0 : τ 0 = 0 := by subst hτ; decide
    have e1 : τ 1 = 1 := by subst hτ; decide
    have e2 : τ 2 = 3 := by subst hτ; decide
    have e3 : τ 3 = 2 := by subst hτ; decide
    have e4 : τ 4 = 4 := by subst hτ; decide
    have e5 : τ 5 = 5 := by subst hτ; decide
    have e6 : τ 6 = 6 := by subst hτ; decide
    simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul]
  have h3 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          om3 p ![L (ee (π 3)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 4))] *
          om3 p ![L (ee (π 2)), L (ee (π 3))] * l (ee (π 5)) * m (ee (π 6))) := by
    rw [b7_sub (Equiv.swap (2 : Fin 7) 4 * Equiv.swap 3 4)]
    generalize hτ : (Equiv.swap (2 : Fin 7) 4 * Equiv.swap 3 4 : Equiv.Perm (Fin 7)) = τ
    have h : Equiv.Perm.sign τ = 1 := by subst hτ; decide
    have e0 : τ 0 = 0 := by subst hτ; decide
    have e1 : τ 1 = 1 := by subst hτ; decide
    have e2 : τ 2 = 4 := by subst hτ; decide
    have e3 : τ 3 = 2 := by subst hτ; decide
    have e4 : τ 4 = 3 := by subst hτ; decide
    have e5 : τ 5 = 5 := by subst hτ; decide
    have e6 : τ 6 = 6 := by subst hτ; decide
    simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_one,
      Int.cast_one, one_mul]
  have h4 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          om3 p ![L (ee (π 3)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) -
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 3))] *
          om3 p ![L (ee (π 2)), L (ee (π 4))] * l (ee (π 5)) * m (ee (π 6))) +
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (σ ![ee (π 0)] * om3 p ![L (ee (π 1)), L (ee (π 4))] *
          om3 p ![L (ee (π 2)), L (ee (π 3))] * l (ee (π 5)) * m (ee (π 6))) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun π _ => ?_
    linear_combination ((Equiv.Perm.sign π : ℤ) : ℝ) * σ ![ee (π 0)] * l (ee (π 5)) *
      m (ee (π 6)) * b7_om3_sq p (L (ee (π 1))) (L (ee (π 2))) (L (ee (π 3))) (L (ee (π 4)))
  rw [h1]
  linarith

theorem Tp_contract (p ξ : R3) (L : E →L[ℝ] R3) (β : Fm E 1)
    (hβ : ∀ v : E, β ![v] = om3 p ![ξ, L v]) (b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp β ((om3 p).compContinuousLinearMap L) b l m = 0 := by
  have h1 : Tp β ((om3 p).compContinuousLinearMap L) b l m =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 0))] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) := by
    unfold Tp
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [b7_c2, hβ]
  have h2 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 0))] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 1))] * om3 p ![L (ee (π 2)), L (ee (π 0))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) := by
    rw [b7_sub (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2)]
    generalize hτ : (Equiv.swap (0 : Fin 7) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 7)) = τ
    have h : Equiv.Perm.sign τ = 1 := by subst hτ; decide
    have e0 : τ 0 = 1 := by subst hτ; decide
    have e1 : τ 1 = 2 := by subst hτ; decide
    have e2 : τ 2 = 0 := by subst hτ; decide
    have e3 : τ 3 = 3 := by subst hτ; decide
    have e4 : τ 4 = 4 := by subst hτ; decide
    have e5 : τ 5 = 5 := by subst hτ; decide
    have e6 : τ 6 = 6 := by subst hτ; decide
    simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_one,
      Int.cast_one, one_mul]
  have h3 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 0))] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) =
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 2))] * om3 p ![L (ee (π 0)), L (ee (π 1))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) := by
    rw [b7_sub (Equiv.swap (0 : Fin 7) 2 * Equiv.swap 1 2)]
    generalize hτ : (Equiv.swap (0 : Fin 7) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 7)) = τ
    have h : Equiv.Perm.sign τ = 1 := by subst hτ; decide
    have e0 : τ 0 = 2 := by subst hτ; decide
    have e1 : τ 1 = 0 := by subst hτ; decide
    have e2 : τ 2 = 1 := by subst hτ; decide
    have e3 : τ 3 = 3 := by subst hτ; decide
    have e4 : τ 4 = 4 := by subst hτ; decide
    have e5 : τ 5 = 5 := by subst hτ; decide
    have e6 : τ 6 = 6 := by subst hτ; decide
    simp only [Equiv.Perm.mul_apply, h, e0, e1, e2, e3, e4, e5, e6, Units.val_one,
      Int.cast_one, one_mul]
  have h4 : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 0))] * om3 p ![L (ee (π 1)), L (ee (π 2))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) +
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 1))] * om3 p ![L (ee (π 2)), L (ee (π 0))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) +
      ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (om3 p ![ξ, L (ee (π 2))] * om3 p ![L (ee (π 0)), L (ee (π 1))] *
          b ![ee (π 3), ee (π 4)] * l (ee (π 5)) * m (ee (π 6))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun π _ => ?_
    linear_combination ((Equiv.Perm.sign π : ℤ) : ℝ) * b ![ee (π 3), ee (π 4)] * l (ee (π 5)) *
      m (ee (π 6)) * b7_om3_contract p ξ (L (ee (π 0))) (L (ee (π 1))) (L (ee (π 2)))
  rw [h1]
  linarith

def b8_S (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    g (π 0) (π 1) (π 2) (π 3) (π 4) (π 5) (π 6)

theorem b8_S_perm (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (τ : Equiv.Perm (Fin 7)) (c : ℤˣ) (i0 i1 i2 i3 i4 i5 i6 : Fin 7)
    (hc : Equiv.Perm.sign τ = c) (h0 : τ 0 = i0) (h1 : τ 1 = i1) (h2 : τ 2 = i2) (h3 : τ 3 = i3)
    (h4 : τ 4 = i4) (h5 : τ 5 = i5) (h6 : τ 6 = i6) :
    b8_S g = ((c : ℤ) : ℝ) * ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      g (π i0) (π i1) (π i2) (π i3) (π i4) (π i5) (π i6) := by
  unfold b8_S
  rw [perm_sum τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [map_mul, hc, Equiv.Perm.mul_apply, h0, h1, h2, h3, h4, h5, h6, Units.val_mul,
    Int.cast_mul]
  ring

theorem b8_neg (x : ℝ) : (((-1 : ℤˣ) : ℤ) : ℝ) * x = -x := by
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]

theorem b8_S02 (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    b8_S g = -b8_S fun a b c d e f h => g c b a d e f h := by
  rw [b8_S_perm g (Equiv.swap 0 2) (-1) 2 1 0 3 4 5 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), b8_neg]
  rfl

theorem b8_S12 (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    b8_S g = -b8_S fun a b c d e f h => g a c b d e f h := by
  rw [b8_S_perm g (Equiv.swap 1 2) (-1) 0 2 1 3 4 5 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), b8_neg]
  rfl

theorem b8_S15 (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    b8_S g = -b8_S fun a b c d e f h => g a f c d e b h := by
  rw [b8_S_perm g (Equiv.swap 1 5) (-1) 0 5 2 3 4 1 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), b8_neg]
  rfl

theorem b8_S16 (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    b8_S g = -b8_S fun a b c d e f h => g a h c d e f b := by
  rw [b8_S_perm g (Equiv.swap 1 6) (-1) 0 6 2 3 4 5 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide), b8_neg]
  rfl

theorem b8_Scyc (g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ) :
    b8_S g = b8_S fun a b c d e f h => g a d c e b f h := by
  rw [b8_S_perm g (Equiv.swap 1 3 * Equiv.swap 3 4) 1 0 3 2 4 1 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), Units.val_one,
    Int.cast_one, one_mul]
  rfl

theorem b8_S15_zero {g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ}
    (h : ∀ i j k p q r s, g i r k p q j s = g i j k p q r s) : b8_S g = 0 := by
  have h1 := b8_S15 g
  simp only [h] at h1
  exact self_eq_neg.1 h1

theorem b8_S16_zero {g : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ}
    (h : ∀ i j k p q r s, g i s k p q r j = g i j k p q r s) : b8_S g = 0 := by
  have h1 := b8_S16 g
  simp only [h] at h1
  exact self_eq_neg.1 h1

theorem b8_alg_d (w : ℝ) (s l m : Fin 7 → ℝ) (D B : Fin 7 → Fin 7 → ℝ) :
    w * b8_S (fun a b c d e f h => s a * (D b c - D c b) * B d e * l f * m h) =
      2 * (w * b8_S fun a b c d e f h => s a * D b c * B d e * l f * m h) := by
  have h1 := b8_S12 fun a b c d e f h => s a * D c b * B d e * l f * m h
  have h2 : b8_S (fun a b c d e f h => s a * (D b c - D c b) * B d e * l f * m h) =
      b8_S (fun a b c d e f h => s a * D b c * B d e * l f * m h) -
        b8_S fun a b c d e f h => s a * D c b * B d e * l f * m h := by
    unfold b8_S
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, h1]
  ring

theorem b8_alg_b (s t l m : Fin 7 → ℝ) (D : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hD : ∀ i j k, D i j k + D j k i + D k i j = 0) :
    b8_S (fun a b c d e f h => s a * t c * D b d e * l f * m h) = 0 := by
  have h1 := b8_Scyc fun a b c d e f h => s a * t c * D b d e * l f * m h
  have h2 := b8_Scyc fun a b c d e f h => s a * t c * D d e b * l f * m h
  have h3 : b8_S (fun a b c d e f h => s a * t c * D b d e * l f * m h) +
      b8_S (fun a b c d e f h => s a * t c * D d e b * l f * m h) +
        b8_S (fun a b c d e f h => s a * t c * D e b d * l f * m h) = 0 := by
    unfold b8_S
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun π _ => ?_
    linear_combination (((Equiv.Perm.sign π : ℤ) : ℝ) * s (π 0) * t (π 2) * l (π 5) * m (π 6)) *
      hD (π 1) (π 3) (π 4)
  linarith

theorem b8_alg (w α β : ℝ) (s t l m : Fin 7 → ℝ) (Ds Dt B Hl Hm : Fin 7 → Fin 7 → ℝ)
    (DB : Fin 7 → Fin 7 → Fin 7 → ℝ) (hl : ∀ i j, Hl i j = Hl j i) (hm : ∀ i j, Hm i j = Hm j i)
    (hD : ∀ i j k, DB i j k + DB j k i + DB k i j = 0) :
    2 * b8_S (fun a b c d e f h => (α * l b + β * m b) * s a * t c * B d e * l f * m h +
        w * Ds b a * t c * B d e * l f * m h + w * s a * Dt b c * B d e * l f * m h +
        w * s a * t c * DB b d e * l f * m h + w * s a * t c * B d e * Hl b f * m h +
        w * s a * t c * B d e * l f * Hm b h) =
      w * b8_S (fun a b c d e f h => s a * (Dt b c - Dt c b) * B d e * l f * m h) -
        w * b8_S (fun a b c d e f h => t a * (Ds b c - Ds c b) * B d e * l f * m h) := by
  have h1 : b8_S (fun a b c d e f h => l b * s a * t c * B d e * l f * m h) = 0 :=
    b8_S15_zero fun _ _ _ _ _ _ _ => by ring
  have h2 : b8_S (fun a b c d e f h => m b * s a * t c * B d e * l f * m h) = 0 :=
    b8_S16_zero fun _ _ _ _ _ _ _ => by ring
  have h3 := b8_alg_b s t l m DB hD
  have h4 : b8_S (fun a b c d e f h => s a * t c * B d e * Hl b f * m h) = 0 :=
    b8_S15_zero fun _ j _ _ _ r _ => by rw [hl r j]
  have h5 : b8_S (fun a b c d e f h => s a * t c * B d e * l f * Hm b h) = 0 :=
    b8_S16_zero fun _ j _ _ _ _ s => by rw [hm s j]
  have h6 := b8_S02 fun a b c d e f h => t a * Ds b c * B d e * l f * m h
  have h7 : b8_S (fun a b c d e f h => (α * l b + β * m b) * s a * t c * B d e * l f * m h +
        w * Ds b a * t c * B d e * l f * m h + w * s a * Dt b c * B d e * l f * m h +
        w * s a * t c * DB b d e * l f * m h + w * s a * t c * B d e * Hl b f * m h +
        w * s a * t c * B d e * l f * Hm b h) =
      α * b8_S (fun a b c d e f h => l b * s a * t c * B d e * l f * m h) +
      β * b8_S (fun a b c d e f h => m b * s a * t c * B d e * l f * m h) +
      w * b8_S (fun a b c d e f h => t c * Ds b a * B d e * l f * m h) +
      w * b8_S (fun a b c d e f h => s a * Dt b c * B d e * l f * m h) +
      w * b8_S (fun a b c d e f h => s a * t c * DB b d e * l f * m h) +
      w * b8_S (fun a b c d e f h => s a * t c * B d e * Hl b f * m h) +
      w * b8_S (fun a b c d e f h => s a * t c * B d e * l f * Hm b h) := by
    unfold b8_S
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [b8_alg_d, b8_alg_d, h7, h1, h2, h3, h4, h5, h6]
  ring

theorem b8_psi_off {x : ℝ} (hx : ¬(1 / 2 ≤ x ∧ x ≤ 3 / 2)) : psi x = 0 := by
  apply psi.zero_of_le_dist
  have h : psi.rOut = 1 / 2 := rfl
  rw [h, Real.dist_eq]
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact hx ⟨by linarith [hc.1], by linarith [hc.2]⟩

def b8_K : Set E := {z | (1 / 2 ≤ N1 z ∧ N1 z ≤ 3 / 2) ∧ (1 / 2 ≤ N2 z ∧ N2 z ≤ 3 / 2)}

theorem b8_K_W : b8_K ⊆ W := fun z hz =>
  ⟨lt_of_lt_of_le (by norm_num) hz.1.1, lt_of_lt_of_le (by norm_num) hz.2.1⟩

theorem b8_K_compact : IsCompact b8_K := by
  have hc : IsClosed b8_K :=
    ((isClosed_le continuous_const cont_N1).inter (isClosed_le cont_N1 continuous_const)).inter
      ((isClosed_le continuous_const cont_N2).inter (isClosed_le cont_N2 continuous_const))
  refine (isCompact_closedBall (0 : E) 2).of_isClosed_subset hc fun z hz => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have h1 : N1 z + N2 z = ∑ j, z j ^ 2 := by
    rw [Fin.sum_univ_seven, N1, N2]
    ring
  have h2 : z i ^ 2 ≤ ∑ j, z j ^ 2 :=
    Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have h3 : N1 z ≤ 3 / 2 := hz.1.2
  have h4 : N2 z ≤ 3 / 2 := hz.2.2
  linarith

theorem b8_wt_off {z : E} (hz : z ∉ b8_K) : wt z = 0 := by
  rcases not_and_or.1 hz with h | h
  · rw [wt, b8_psi_off h, zero_mul]
  · rw [wt, b8_psi_off h, mul_zero]

theorem b8_ext {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f W) (h0 : ∀ z, z ∉ b8_K → f z = 0) :
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.intro b8_K_compact h0⟩
  by_cases hz : z ∈ W
  · exact hf.contDiffAt (W_open.mem_nhds hz)
  · have hk : z ∈ b8_Kᶜ := fun h => hz (b8_K_W h)
    have he : f =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (b8_K_compact.isClosed.isOpen_compl.mem_nhds hk) h0
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem N1_smooth : ContDiff ℝ ∞ N1 := by unfold N1; fun_prop

theorem N2_smooth : ContDiff ℝ ∞ N2 := by unfold N2; fun_prop

theorem b8_wt : ContDiff ℝ ∞ wt := (psi.contDiff.comp N1_smooth).mul (psi.contDiff.comp N2_smooth)

theorem b8_df {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ fun z => fderiv ℝ f z v :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem b8_dens {σ : E → Fm E 1} {a b : E → Fm E 2} (hσ : Sm σ) (ha : Sm a) (hb : Sm b) :
    ContDiffOn ℝ ∞ (dens σ a b) W := by
  have h : dens σ a b = fun z => wt z * Tp (σ z) (a z) (b z) (fderiv ℝ N1 z) (fderiv ℝ N2 z) := rfl
  rw [h]
  unfold Tp
  refine b8_wt.contDiffOn.mul (ContDiffOn.sum fun π _ => contDiffOn_const.mul ?_)
  exact ((((cd_eval hσ _).mul (cd_eval ha _)).mul (cd_eval hb _)).mul
    (b8_df N1_smooth _).contDiffOn).mul (b8_df N2_smooth _).contDiffOn

theorem T_int {σ : E → Fm E 1} {a b : E → Fm E 2} (hσ : Sm σ) (ha : Sm a) (hb : Sm b) :
    Integrable (dens σ a b) := by
  have h := b8_ext (b8_dens hσ ha hb) fun z hz => by rw [dens, b8_wt_off hz, zero_mul]
  exact h.1.continuous.integrable_of_hasCompactSupport h.2

theorem b8_int0 {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : E) :
    Integrable (fun z => fderiv ℝ g z v) ∧ ∫ z, fderiv ℝ g z v = 0 := by
  have h1 : Integrable (fun z => fderiv ℝ g z v) :=
    (b8_df hg v).continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h2 : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  refine ⟨h1, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using h1)
    (by simpa using h2) (fun _ _ => differentiableAt_const _)
    (fun x _ => hg.differentiable (by simp) x)
  simpa using h

theorem b8_hess {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y u) z v = fderiv ℝ (fun y => fderiv ℝ f y v) z u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have e : ∀ u v : E, fderiv ℝ (fun y => fderiv ℝ f y u) z v = fderiv ℝ (fderiv ℝ f) z v u :=
    fun u v => by
      rw [fderiv_clm_apply hd (differentiableAt_const u)]
      simp
  rw [e, e]
  exact hf.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le) v u

theorem b8_wt_d (z : E) : ∃ α β : ℝ, ∀ v : E,
    fderiv ℝ wt z v = α * fderiv ℝ N1 z v + β * fderiv ℝ N2 z v := by
  have hp : ∀ x : ℝ, HasDerivAt psi (deriv psi x) x := fun x =>
    ((psi.contDiff (n := ⊤)).differentiable (by simp) x).hasDerivAt
  have h1 : HasFDerivAt N1 (fderiv ℝ N1 z) z :=
    (N1_smooth.differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt N2 (fderiv ℝ N2 z) z :=
    (N2_smooth.differentiable (by simp) z).hasFDerivAt
  have H : HasFDerivAt wt (psi (N1 z) • deriv psi (N2 z) • fderiv ℝ N2 z +
      psi (N2 z) • deriv psi (N1 z) • fderiv ℝ N1 z) z :=
    ((hp (N1 z)).comp_hasFDerivAt z h1).mul ((hp (N2 z)).comp_hasFDerivAt z h2)
  refine ⟨psi (N2 z) * deriv psi (N1 z), psi (N1 z) * deriv psi (N2 z), fun v => ?_⟩
  rw [H.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem b8_anti (A : Fm E 2) (x y : E) : A ![x, y] = -A ![y, x] := by
  have h := A.toAlternatingMap.map_swap ![y, x] (show (0 : Fin 2) ≠ 1 by decide)
  have e : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1 : Fin 2 → E) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem b8_two (b : E → Fm E 2) (z x y w : E) : extDeriv b z ![x, y, w] =
    fderiv ℝ b z x ![y, w] - fderiv ℝ b z y ![x, w] + fderiv ℝ b z w ![x, y] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have e0 : (Fin.removeNth 0 ![x, y, w] : Fin 2 → E) = ![y, w] := by
    ext i
    fin_cases i <;> rfl
  have e1 : (Fin.removeNth 1 ![x, y, w] : Fin 2 → E) = ![x, w] := by
    ext i
    fin_cases i <;> rfl
  have e2 : (Fin.removeNth 2 ![x, y, w] : Fin 2 → E) = ![x, y] := by
    ext i
    fin_cases i <;> rfl
  rw [e0, e1, e2]
  simp
  ring

def b8_w (σ τ : E → Fm E 1) (b : E → Fm E 2) (i j k p q r : Fin 7) (z : E) : ℝ :=
  wt z * σ z ![ee i] * τ z ![ee j] * b z ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
    fderiv ℝ N2 z (ee r)

theorem b8_w_ext {σ τ : E → Fm E 1} {b : E → Fm E 2} (hσ : Sm σ) (hτ : Sm τ) (hb : Sm b)
    (i j k p q r : Fin 7) :
    ContDiff ℝ ∞ (b8_w σ τ b i j k p q r) ∧ HasCompactSupport (b8_w σ τ b i j k p q r) := by
  refine b8_ext ?_ fun z hz => ?_
  · exact ((((b8_wt.contDiffOn.mul (cd_eval hσ _)).mul (cd_eval hτ _)).mul (cd_eval hb _)).mul
      (b8_df N1_smooth _).contDiffOn).mul (b8_df N2_smooth _).contDiffOn
  · simp only [b8_w, b8_wt_off hz, zero_mul]

theorem b8_w_off (σ τ : E → Fm E 1) (b : E → Fm E 2) (i j k p q r : Fin 7) {z : E} (hz : z ∉ W) :
    fderiv ℝ (b8_w σ τ b i j k p q r) z = 0 := by
  have hk : z ∈ b8_Kᶜ := fun h => hz (b8_K_W h)
  have he : b8_w σ τ b i j k p q r =ᶠ[𝓝 z] fun _ => 0 :=
    Filter.eventuallyEq_of_mem (b8_K_compact.isClosed.isOpen_compl.mem_nhds hk) fun y hy => by
      simp only [b8_w, b8_wt_off hy, zero_mul]
  rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

theorem b8_w_d {σ τ : E → Fm E 1} {b : E → Fm E 2} (hσ : Sm σ) (hτ : Sm τ) (hb : Sm b)
    (i j k p q r : Fin 7) {z : E} (hz : z ∈ W) (v : E) :
    fderiv ℝ (b8_w σ τ b i j k p q r) z v =
      fderiv ℝ wt z v * σ z ![ee i] * τ z ![ee j] * b z ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
        fderiv ℝ N2 z (ee r) +
      wt z * fderiv ℝ σ z v ![ee i] * τ z ![ee j] * b z ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
        fderiv ℝ N2 z (ee r) +
      wt z * σ z ![ee i] * fderiv ℝ τ z v ![ee j] * b z ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
        fderiv ℝ N2 z (ee r) +
      wt z * σ z ![ee i] * τ z ![ee j] * fderiv ℝ b z v ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
        fderiv ℝ N2 z (ee r) +
      wt z * σ z ![ee i] * τ z ![ee j] * b z ![ee k, ee p] *
        fderiv ℝ (fun y => fderiv ℝ N1 y (ee q)) z v * fderiv ℝ N2 z (ee r) +
      wt z * σ z ![ee i] * τ z ![ee j] * b z ![ee k, ee p] * fderiv ℝ N1 z (ee q) *
        fderiv ℝ (fun y => fderiv ℝ N2 y (ee r)) z v := by
  have h0 := (b8_wt.differentiable (by simp) z).hasFDerivAt
  have h1 := (dAt (cd_eval hσ ![ee i]) hz).hasFDerivAt
  have h2 := (dAt (cd_eval hτ ![ee j]) hz).hasFDerivAt
  have h3 := (dAt (cd_eval hb ![ee k, ee p]) hz).hasFDerivAt
  have h4 := ((b8_df N1_smooth (ee q)).differentiable (by simp) z).hasFDerivAt
  have h5 := ((b8_df N2_smooth (ee r)).differentiable (by simp) z).hasFDerivAt
  have H : HasFDerivAt (b8_w σ τ b i j k p q r) _ z :=
    ((((h0.mul h1).mul h2).mul h3).mul h4).mul h5
  have e1 : fderiv ℝ (fun y => σ y ![ee i]) z v = fderiv ℝ σ z v ![ee i] :=
    fderiv_continuousAlternatingMap_apply_const_apply (dAt hσ hz) _ _
  have e2 : fderiv ℝ (fun y => τ y ![ee j]) z v = fderiv ℝ τ z v ![ee j] :=
    fderiv_continuousAlternatingMap_apply_const_apply (dAt hτ hz) _ _
  have e3 : fderiv ℝ (fun y => b y ![ee k, ee p]) z v = fderiv ℝ b z v ![ee k, ee p] :=
    fderiv_continuousAlternatingMap_apply_const_apply (dAt hb hz) _ _
  rw [H.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Pi.mul_apply, e1, e2, e3]
  ring

theorem b8_dens_S (σ τ : E → Fm E 1) (b : E → Fm E 2) (z : E) : dens σ (extDeriv τ) b z =
    wt z * b8_S (fun i j k p q r s => σ z ![ee i] *
      (fderiv ℝ τ z (ee j) ![ee k] - fderiv ℝ τ z (ee k) ![ee j]) * b z ![ee p, ee q] *
        fderiv ℝ N1 z (ee r) * fderiv ℝ N2 z (ee s)) := by
  unfold dens Tp b8_S
  congr 1
  exact Finset.sum_congr rfl fun π _ => by rw [extDeriv_one]

theorem b8_pt {σ τ : E → Fm E 1} {b : E → Fm E 2} (hσ : Sm σ) (hτ : Sm τ) (hb : Cl b) (z : E) :
    2 * ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      fderiv ℝ (b8_w σ τ b (π 0) (π 2) (π 3) (π 4) (π 5) (π 6)) z (ee (π 1)) =
        dens σ (extDeriv τ) b z - dens τ (extDeriv σ) b z := by
  by_cases hz : z ∈ W
  · obtain ⟨α, β, hw⟩ := b8_wt_d z
    have key := b8_alg (wt z) α β (fun i => σ z ![ee i]) (fun i => τ z ![ee i])
      (fun i => fderiv ℝ N1 z (ee i)) (fun i => fderiv ℝ N2 z (ee i))
      (fun i j => fderiv ℝ σ z (ee i) ![ee j]) (fun i j => fderiv ℝ τ z (ee i) ![ee j])
      (fun i j => b z ![ee i, ee j]) (fun i j => fderiv ℝ (fun y => fderiv ℝ N1 y (ee j)) z (ee i))
      (fun i j => fderiv ℝ (fun y => fderiv ℝ N2 y (ee j)) z (ee i))
      (fun i j k => fderiv ℝ b z (ee i) ![ee j, ee k]) (fun i j => b8_hess N1_smooth z _ _)
      (fun i j => b8_hess N2_smooth z _ _) fun i j k => by
        have h := b8_two b z (ee i) (ee j) (ee k)
        have h0 : (0 : Fm E 3) ![ee i, ee j, ee k] = 0 := rfl
        rw [hb.2 z hz, h0, b8_anti (fderiv ℝ b z (ee j)) (ee i) (ee k)] at h
        linarith
    rw [b8_dens_S, b8_dens_S, ← key]
    unfold b8_S
    congr 1
    exact Finset.sum_congr rfl fun π _ => by rw [b8_w_d hσ hτ hb.1 _ _ _ _ _ _ hz, hw]
  · have h : ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        fderiv ℝ (b8_w σ τ b (π 0) (π 2) (π 3) (π 4) (π 5) (π 6)) z (ee (π 1)) = 0 :=
      Finset.sum_eq_zero fun π _ => by
        rw [b8_w_off σ τ b _ _ _ _ _ _ hz, _root_.zero_apply, mul_zero]
    rw [h, dens, dens, wt_off hz, zero_mul, zero_mul, mul_zero, sub_zero]

theorem b8_dsm {σ : E → Fm E 1} (hσ : Sm σ) : Sm (extDeriv σ) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn
    (hσ.fderiv_of_isOpen W_open (by simp))

theorem T_stokes {σ τ : E → Fm E 1} {b : E → Fm E 2} (hσ : Sm σ) (hτ : Sm τ) (hb : Cl b) :
    T σ (extDeriv τ) b = T τ (extDeriv σ) b := by
  have hw := fun π : Equiv.Perm (Fin 7) =>
    b8_int0 (b8_w_ext hσ hτ hb.1 (π 0) (π 2) (π 3) (π 4) (π 5) (π 6)).1
      (b8_w_ext hσ hτ hb.1 (π 0) (π 2) (π 3) (π 4) (π 5) (π 6)).2 (ee (π 1))
  have h0 : ∫ z, ∑ π : Equiv.Perm (Fin 7), ((Equiv.Perm.sign π : ℤ) : ℝ) *
      fderiv ℝ (b8_w σ τ b (π 0) (π 2) (π 3) (π 4) (π 5) (π 6)) z (ee (π 1)) = 0 := by
    rw [integral_finsetSum _ fun π _ => (hw π).1.const_mul _]
    exact Finset.sum_eq_zero fun π _ => by rw [integral_const_mul, (hw π).2, mul_zero]
  have h1 : ∫ z, (dens σ (extDeriv τ) b z - dens τ (extDeriv σ) b z) = 0 := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall (b8_pt hσ hτ hb)), integral_const_mul, h0,
      mul_zero]
  rw [integral_sub (T_int hσ (b8_dsm hτ) hb.1) (T_int hτ (b8_dsm hσ) hb.1)] at h1
  exact sub_eq_zero.1 h1

theorem T_symm (σ : E → Fm E 1) (a b : E → Fm E 2) : T σ a b = T σ b a := by
  unfold T dens
  congr 1
  ext z
  rw [Tp_symm]

theorem T_add1 {σ τ : E → Fm E 1} {a b : E → Fm E 2} (hσ : Sm σ) (hτ : Sm τ) (ha : Sm a)
    (hb : Sm b) : T (fun z => σ z + τ z) a b = T σ a b + T τ a b := by
  unfold T
  rw [← integral_add (T_int hσ ha hb) (T_int hτ ha hb)]
  congr 1
  ext z
  simp only [dens, Tp, ContinuousAlternatingMap.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem T_add2 {σ : E → Fm E 1} {a a' b : E → Fm E 2} (hσ : Sm σ) (ha : Sm a) (ha' : Sm a')
    (hb : Sm b) : T σ (fun z => a z + a' z) b = T σ a b + T σ a' b := by
  unfold T
  rw [← integral_add (T_int hσ ha hb) (T_int hσ ha' hb)]
  congr 1
  ext z
  simp only [dens, Tp, ContinuousAlternatingMap.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem T_sq (Φ : E → R3) (σ : E → Fm E 1) : T σ (pl Φ om3) (pl Φ om3) = 0 := by
  unfold T dens pl
  simp only [Tp_sq, mul_zero, integral_zero]

theorem T_om (σ : E → Fm E 1) : T σ om om = 0 := T_sq P σ

theorem b9_dN1 : Differentiable ℝ N1 := by unfold N1; fun_prop

theorem b9_dN2 : Differentiable ℝ N2 := by unfold N2; fun_prop

theorem b9_det_ne {G G' : E → E} (hG : Gd G) (hG' : Gd G') (h : ∀ z ∈ W, G' (G z) = z) {z : E}
    (hz : z ∈ W) : (fderiv ℝ G z).det ≠ 0 := by
  have h1 : G' ∘ G =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem (W_open.mem_nhds hz) h
  have h2 : (fderiv ℝ G' (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp z (dAt hG'.sm (hG.mem hz)) (dAt hG.sm hz), h1.fderiv_eq, fderiv_id]
  have h3 : LinearMap.det (fderiv ℝ G' (G z) : E →ₗ[ℝ] E) *
      LinearMap.det (fderiv ℝ G z : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    exact (congrArg (fun A : E →L[ℝ] E => LinearMap.det (A : E →ₗ[ℝ] E)) h2).trans LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one h3

theorem b9_sign {f : E → ℝ} (hf : ContinuousOn f W) (h0 : ∀ z ∈ W, f z ≠ 0) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ z ∈ W, 0 < ε * f z := by
  by_cases h : ∀ z ∈ W, 0 < f z
  · exact ⟨1, one_mul 1, fun z hz => by rw [one_mul]; exact h z hz⟩
  · push Not at h
    obtain ⟨x, hx, hfx⟩ := h
    refine ⟨-1, by norm_num, fun z hz => ?_⟩
    have h1 : f z < 0 := by
      by_contra hc
      obtain ⟨y, hy, hy0⟩ := W_conn.intermediate_value hx hz hf ⟨hfx, not_lt.1 hc⟩
      exact h0 y hy hy0
    linarith

theorem b9_abs {ε d : ℝ} (h1 : ε * ε = 1) (h2 : 0 < ε * d) : d = ε * |d| := by
  have h3 : |ε| = 1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h <;> rw [h] <;> norm_num
  have h4 : |d| = ε * d := by rw [← abs_of_pos h2, abs_mul, h3, one_mul]
  rw [h4, ← mul_assoc, h1, one_mul]

theorem b9_image {G : E → E} (hG : Df G) : G '' W = W := by
  obtain ⟨G', hG', -, h2⟩ := hG.inv
  refine Subset.antisymm ?_ fun z hz => ⟨G' z, hG'.mem hz, h2 z hz⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hG.toGd.mem hz

theorem b9_inj {G : E → E} (hG : Df G) : InjOn G W := by
  obtain ⟨G', -, h1, -⟩ := hG.inv
  intro x hx y hy hxy
  rw [← h1 x hx, hxy, h1 y hy]

theorem b9_dN {G : E → E} (hG : Gd G) {N : E → ℝ} (hN : Differentiable ℝ N)
    (h : ∀ z ∈ W, N (G z) = N z) {z : E} (hz : z ∈ W) :
    fderiv ℝ N z = (fderiv ℝ N (G z)).comp (fderiv ℝ G z) := by
  have h1 : N ∘ G =ᶠ[𝓝 z] N := Filter.eventuallyEq_of_mem (W_open.mem_nhds hz) h
  rw [← fderiv_comp z (hN (G z)) (dAt hG.sm hz), h1.fderiv_eq]

theorem b9_dens {G : E → E} (hG : Gd G) (σ : E → Fm E 1) (a b : E → Fm E 2) {z : E}
    (hz : z ∈ W) : dens (pl G σ) (pl G a) (pl G b) z = (fderiv ℝ G z).det * dens σ a b (G z) := by
  have h1 : wt (G z) = wt z := by rw [wt, wt, hG.n1 z hz, hG.n2 z hz]
  rw [dens, dens, h1, b9_dN hG b9_dN1 hG.n1 hz, b9_dN hG b9_dN2 hG.n2 hz]
  simp only [pl]
  rw [Tp_comp]
  ring

theorem b9_T (σ : E → Fm E 1) (a b : E → Fm E 2) : T σ a b = ∫ z in W, dens σ a b z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    rw [dens, wt_off hz, zero_mul]).symm

theorem T_D {G : E → E} (hG : Df G) :
    ∃ ε : ℝ, ε * ε = 1 ∧ (∀ z ∈ W, 0 < ε * (fderiv ℝ G z).det) ∧
      ∀ (σ : E → Fm E 1) (a b : E → Fm E 2), T (pl G σ) (pl G a) (pl G b) = ε * T σ a b := by
  obtain ⟨G', hG', h1, -⟩ := hG.inv
  have hc : ContinuousOn (fun z => (fderiv ℝ G z).det) W :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hG.sm.continuousOn_fderiv_of_isOpen W_open (by simp))
  obtain ⟨ε, h2, h3⟩ := b9_sign hc fun z hz => b9_det_ne hG.toGd hG' h1 hz
  refine ⟨ε, h2, h3, fun σ a b => ?_⟩
  have h4 := integral_image_eq_integral_abs_det_fderiv_smul volume W_open.measurableSet
    (fun z hz => (dAt hG.sm hz).hasFDerivAt.hasFDerivWithinAt) (b9_inj hG) (dens σ a b)
  rw [b9_image hG] at h4
  rw [b9_T, b9_T, h4, ← integral_const_mul]
  refine setIntegral_congr_fun W_open.measurableSet fun z hz => ?_
  change dens (pl G σ) (pl G a) (pl G b) z = ε * (|(fderiv ℝ G z).det| * dens σ a b (G z))
  rw [b9_dens hG.toGd σ a b hz, ← mul_assoc, ← b9_abs h2 (h3 z hz)]

theorem b10_U : IsOpen ((univ : Set ℝ) ×ˢ W) := isOpen_univ.prod W_open

section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y}

theorem b10_at (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) :
    ContDiffAt ℝ ∞ f (s, z) :=
  hf.contDiffAt (b10_U.mem_nhds ⟨mem_univ s, hz⟩)

theorem b10_fd (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) :
    HasFDerivAt f (fderiv ℝ f (s, z)) (s, z) :=
  ((b10_at hf s hz).differentiableAt (by simp)).hasFDerivAt

theorem b10_ds (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) :
    HasDerivAt (fun s => f (s, z)) (fderiv ℝ f (s, z) (1, 0)) s :=
  (b10_fd hf s hz).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))

theorem b10_dz (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) :
    HasFDerivAt (fun z => f (s, z)) ((fderiv ℝ f (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
  (b10_fd hf s hz).comp z (hasFDerivAt_prodMk_right s z)

theorem b10_dz_apply (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) (x : E) :
    fderiv ℝ (fun z => f (s, z)) z x = fderiv ℝ f (s, z) (0, x) := by
  rw [(b10_dz hf s hz).fderiv]
  rfl

theorem b10_sm (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) (univ ×ˢ W) :=
  hf.fderiv_of_isOpen b10_U (by simp)

theorem b10_slice (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun z => f (s, z)) W :=
  hf.comp (contDiff_prodMk_right s).contDiffOn fun _ hz => ⟨mem_univ s, hz⟩

theorem b10_sl (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun z => deriv (fun s => f (s, z)) s) W :=
  ((b10_slice (b10_sm hf) s).clm_apply contDiffOn_const).congr fun _ hz => (b10_ds hf s hz).deriv

theorem b10_swap (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) (s : ℝ) {z : E} (hz : z ∈ W) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (fun z => f (s, z)) z x)
      (fderiv ℝ (fun z => deriv (fun s => f (s, z)) s) z x) s := by
  have h1 := (b10_ds (b10_sm hf) s hz).clm_apply (hasDerivAt_const s ((0 : ℝ), x))
  have h2 := (b10_dz (b10_sm hf) s hz).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
  have h3 : (fun z => deriv (fun s => f (s, z)) s) =ᶠ[𝓝 z] fun z => fderiv ℝ f (s, z) (1, 0) :=
    Filter.eventuallyEq_of_mem (W_open.mem_nhds hz) fun _ hz' => (b10_ds hf s hz').deriv
  have h4 : (fun s => fderiv ℝ (fun z => f (s, z)) z x) = fun s => fderiv ℝ f (s, z) (0, x) :=
    funext fun s => b10_dz_apply hf s hz x
  have h5 : IsSymmSndFDerivAt ℝ f (s, z) := (b10_at hf s hz).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)
  rw [h4]
  refine h1.congr_deriv ?_
  rw [h3.fderiv_eq, h2.fderiv, map_zero, add_zero, ContinuousLinearMap.comp_zero, zero_add]
  exact h5 (1, 0) (0, x)

end

theorem b10_ext {S : ℝ × E → Fm E 1} (hS : ContDiffOn ℝ ∞ S (univ ×ˢ W)) (s : ℝ) {z : E}
    (hz : z ∈ W) (x y : E) : HasDerivAt (fun s => extDeriv (fun z => S (s, z)) z ![x, y])
      (extDeriv (fun z => deriv (fun s => S (s, z)) s) z ![x, y]) s := by
  have ev : ∀ {g : ℝ → Fm E 1} {g' : Fm E 1} (v : Fin 1 → E), HasDerivAt g g' s →
      HasDerivAt (fun s => g s v) (g' v) s := fun v h =>
    (ContinuousAlternatingMap.apply ℝ E ℝ v).hasFDerivAt.comp_hasDerivAt s h
  have h := (ev ![y] (b10_swap hS s hz x)).sub (ev ![x] (b10_swap hS s hz y))
  rw [extDeriv_one]
  have e : (fun s => extDeriv (fun z => S (s, z)) z ![x, y]) = fun s =>
      fderiv ℝ (fun z => S (s, z)) z x ![y] - fderiv ℝ (fun z => S (s, z)) z y ![x] :=
    funext fun s => extDeriv_one _ _ _ _
  rw [e]
  exact h

theorem b10_Tp {σ : ℝ → Fm E 1} {a : ℝ → Fm E 2} {σ' : Fm E 1} {a' : Fm E 2} (b : Fm E 2)
    (l m : E →L[ℝ] ℝ) {s : ℝ} (hσ : ∀ v, HasDerivAt (fun s => σ s v) (σ' v) s)
    (ha : ∀ x y, HasDerivAt (fun s => a s ![x, y]) (a' ![x, y]) s) :
    HasDerivAt (fun s => Tp (σ s) (a s) b l m) (Tp σ' (a s) b l m + Tp (σ s) a' b l m) s := by
  unfold Tp
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun π _ => ?_
  have h := (((((hσ ![ee (π 0)]).mul (ha (ee (π 1)) (ee (π 2)))).mul_const
    (b ![ee (π 3), ee (π 4)])).mul_const (l (ee (π 5)))).mul_const (m (ee (π 6)))).const_mul
    ((Equiv.Perm.sign π : ℤ) : ℝ)
  refine h.congr_deriv ?_
  ring

def b10_g (S : ℝ × E → Fm E 1) (b : E → Fm E 2) (p : ℝ × E) : ℝ :=
  dens (fun z => S (p.1, z)) (extDeriv fun z => S (p.1, z)) b p.2

theorem b10_g_off (S : ℝ × E → Fm E 1) (b : E → Fm E 2) (s : ℝ) {z : E} (hz : z ∉ b8_K) :
    b10_g S b (s, z) = 0 := by
  rw [b10_g, dens, b8_wt_off hz, zero_mul]

theorem b10_g_on {S : ℝ × E → Fm E 1} (hS : ContDiffOn ℝ ∞ S (univ ×ˢ W)) {b : E → Fm E 2}
    (hb : Sm b) : ContDiffOn ℝ ∞ (b10_g S b) (univ ×ˢ W) := by
  have hsnd : ∀ {g : E → ℝ}, ContDiffOn ℝ ∞ g W →
      ContDiffOn ℝ ∞ (fun p : ℝ × E => g p.2) (univ ×ˢ W) := fun hg =>
    hg.comp contDiff_snd.contDiffOn fun _ hp => hp.2
  have hd : ∀ x y : E, ContDiffOn ℝ ∞
      (fun p : ℝ × E => extDeriv (fun z => S (p.1, z)) p.2 ![x, y]) (univ ×ˢ W) := fun x y => by
    have h : ∀ v w : E, ContDiffOn ℝ ∞ (fun p => fderiv ℝ S p (0, v) ![w]) (univ ×ˢ W) :=
      fun v w => cd_eval ((b10_sm hS).clm_apply contDiffOn_const) ![w]
    refine ((h x y).sub (h y x)).congr fun p hp => ?_
    rw [extDeriv_one, b10_dz_apply hS p.1 hp.2, b10_dz_apply hS p.1 hp.2]
  have e : b10_g S b = fun p => wt p.2 * Tp (S p) (extDeriv (fun z => S (p.1, z)) p.2) (b p.2)
      (fderiv ℝ N1 p.2) (fderiv ℝ N2 p.2) := rfl
  rw [e]
  unfold Tp
  refine (hsnd b8_wt.contDiffOn).mul (ContDiffOn.sum fun π _ => contDiffOn_const.mul ?_)
  exact ((((cd_eval hS _).mul (hd _ _)).mul (hsnd (cd_eval hb _))).mul
    (hsnd (b8_df N1_smooth _).contDiffOn)).mul (hsnd (b8_df N2_smooth _).contDiffOn)

theorem b10_g_sm {S : ℝ × E → Fm E 1} (hS : ContDiffOn ℝ ∞ S (univ ×ˢ W)) {b : E → Fm E 2}
    (hb : Sm b) : ContDiff ℝ ∞ (b10_g S b) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hz : p.2 ∈ W
  · exact b10_at (b10_g_on hS hb) p.1 hz
  · have hk : p.2 ∈ b8_Kᶜ := fun h => hz (b8_K_W h)
    have hn : {q : ℝ × E | q.2 ∈ b8_Kᶜ} ∈ 𝓝 p :=
      (b8_K_compact.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hk
    have he : b10_g S b =ᶠ[𝓝 p] fun _ => 0 :=
      Filter.eventuallyEq_of_mem hn fun q hq => b10_g_off S b q.1 hq
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem b10_param {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) {K : Set E} (hK : IsCompact K)
    (h0 : ∀ s z, z ∉ K → g (s, z) = 0) (s : ℝ) :
    HasDerivAt (fun s => ∫ z, g (s, z)) (∫ z, deriv (fun s => g (s, z)) s) s := by
  have hd : ∀ x z, HasDerivAt (fun s => g (s, z)) (fderiv ℝ g (x, z) (1, 0)) x := fun x z =>
    (hg.differentiable (by simp) (x, z)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))
  have hc : Continuous fun p => fderiv ℝ g p (1, 0) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (s := Icc (s - 1) (s + 1) ×ˢ K) hc.continuousOn
  have hs : ∀ x, Continuous fun z => g (x, z) := fun x =>
    hg.continuous.comp (Continuous.prodMk_right x)
  have hoff : ∀ x z, z ∉ K → fderiv ℝ g (x, z) (1, 0) = 0 := fun x z hz => by
    have e : (fun s => g (s, z)) = fun _ => 0 := funext fun s => h0 s z hz
    have h := hd x z
    rw [e] at h
    exact h.unique (hasDerivAt_const x 0)
  have e : (fun z => deriv (fun s => g (s, z)) s) = fun z => fderiv ℝ g (s, z) (1, 0) :=
    funext fun z => (hd s z).deriv
  rw [e]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x z => g (x, z)) (F' := fun x z => fderiv ℝ g (x, z) (1, 0))
    (bound := K.indicator fun _ => C) (Icc_mem_nhds (sub_one_lt s) (lt_add_one s))
    (Filter.Eventually.of_forall fun x => (hs x).aestronglyMeasurable)
    ((hs s).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z => h0 s z))
    (hc.comp (Continuous.prodMk_right s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z x hx => ?_)
    ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun z x _ => hd x z)).2
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
    exact hC (x, z) ⟨hx, hz⟩
  · rw [indicator_of_notMem hz, hoff x z hz, norm_zero]

theorem T_deriv {S : ℝ × E → Fm E 1} (hS : ContDiffOn ℝ ∞ S (univ ×ˢ W)) {b : E → Fm E 2}
    (hb : Sm b) (s : ℝ) :
    Sm (fun z => deriv (fun s => S (s, z)) s) ∧
    HasDerivAt (fun s => T (fun z => S (s, z)) (extDeriv fun z => S (s, z)) b)
      (T (fun z => deriv (fun s => S (s, z)) s) (extDeriv fun z => S (s, z)) b
        + T (fun z => S (s, z)) (extDeriv fun z => deriv (fun s => S (s, z)) s) b) s := by
  have h1 : Sm (fun z => deriv (fun s => S (s, z)) s) := b10_sl hS s
  have h2 : Sm (fun z => S (s, z)) := b10_slice hS s
  refine ⟨h1, (b10_param (b10_g_sm hS hb) b8_K_compact
    (fun s _ hz => b10_g_off S b s hz) s).congr_deriv ?_⟩
  unfold T
  rw [← integral_add (T_int h1 (b8_dsm h2) hb) (T_int h2 (b8_dsm h1) hb)]
  congr 1
  funext z
  by_cases hz : z ∈ W
  · have h3 : ∀ v, HasDerivAt (fun s => S (s, z) v) (deriv (fun s => S (s, z)) s v) s := fun v => by
      rw [(b10_ds hS s hz).deriv]
      exact (ContinuousAlternatingMap.apply ℝ E ℝ v).hasFDerivAt.comp_hasDerivAt s (b10_ds hS s hz)
    have h4 := (b10_Tp (b z) (fderiv ℝ N1 z) (fderiv ℝ N2 z) h3 (b10_ext hS s hz)).const_mul (wt z)
    exact (h4.congr_deriv (mul_add _ _ _)).deriv
  · have e : (fun s => b10_g S b (s, z)) = fun _ => 0 :=
      funext fun s => b10_g_off S b s fun h => hz (b8_K_W h)
    rw [e, deriv_const, dens, dens, wt_off hz, zero_mul, zero_mul, add_zero]

theorem b11_pos {p : R3} (hp : p ≠ 0) : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  by_contra h
  refine hp (funext fun i => ?_)
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

theorem om3_smooth : ContDiffOn ℝ ∞ om3 {p | p ≠ 0} := by
  have c : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : R3 => p i := fun i => contDiff_apply ℝ ℝ i
  have h1 : ContDiffOn ℝ ∞ (fun p : R3 => √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) {p | p ≠ 0} :=
    ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).contDiffOn.sqrt
      fun p h => (b11_pos h).ne'
  have h2 := (h1.inv fun p h => (Real.sqrt_pos.2 (b11_pos h)).ne').pow 3
  exact h2.smul (((((c 0).smul contDiff_const).add ((c 1).smul contDiff_const)).add
    ((c 2).smul contDiff_const)).contDiffOn)

theorem b11_om3_d {p : R3} (hp : p ≠ 0) (u a b : R3) : fderiv ℝ om3 p u ![a, b] =
    (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3 *
        (u 0 * (a 1 * b 2 - b 1 * a 2) + u 1 * (a 2 * b 0 - b 2 * a 0)
          + u 2 * (a 0 * b 1 - b 0 * a 1))
      - 3 * (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 5 * (p 0 * u 0 + p 1 * u 1 + p 2 * u 2) *
        (p 0 * (a 1 * b 2 - b 1 * a 2) + p 1 * (a 2 * b 0 - b 2 * a 0)
          + p 2 * (a 0 * b 1 - b 0 * a 1)) := by
  have ho : IsOpen {p : R3 | p ≠ 0} := isOpen_ne
  have hD : DifferentiableAt ℝ om3 p :=
    (om3_smooth.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have c : ∀ i : Fin 3, HasFDerivAt (fun p : R3 => p i) (dx i) p := fun i => hasFDerivAt_apply i p
  have hq := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  have h0 := b11_pos hp
  have hg := ((Real.hasDerivAt_sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne').pow 3
  have hw := hg.comp_hasFDerivAt p hq
  have hl := (((c 0).mul_const (a 1 * b 2 - b 1 * a 2)).add
    ((c 1).mul_const (a 2 * b 0 - b 2 * a 0))).add ((c 2).mul_const (a 0 * b 1 - b 0 * a 1))
  have hF := hw.mul hl
  have e : (fun y => om3 y ![a, b]) = _ := funext fun y => b7_om3 y a b
  rw [← fderiv_continuousAlternatingMap_apply_const_apply hD, e]
  refine (DFunLike.congr_fun hF.fderiv u).trans ?_
  simp [dx]
  ring

theorem b11_d2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (β : V → Fm V 2)
    (z x y w : V) : extDeriv β z ![x, y, w] =
      fderiv ℝ β z x ![y, w] - fderiv ℝ β z y ![x, w] + fderiv ℝ β z w ![x, y] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have e0 : (Fin.removeNth 0 ![x, y, w] : Fin 2 → V) = ![y, w] := by
    funext i; fin_cases i <;> rfl
  have e1 : (Fin.removeNth 1 ![x, y, w] : Fin 2 → V) = ![x, w] := by
    funext i; fin_cases i <;> rfl
  have e2 : (Fin.removeNth 2 ![x, y, w] : Fin 2 → V) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  rw [e0, e1, e2]
  simp
  ring

theorem om3_closed {p : R3} (hp : p ≠ 0) : extDeriv om3 p = 0 := by
  ext v
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  have h0 := b11_pos hp
  have hi : (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  rw [hv, b11_d2, b11_om3_d hp, b11_om3_d hp, b11_om3_d hp]
  generalize (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ = i at hi ⊢
  change _ = (0 : ℝ)
  linear_combination (-3 * i ^ 3 * (v 0 0 * (v 1 1 * v 2 2 - v 2 1 * v 1 2)
    + v 0 1 * (v 1 2 * v 2 0 - v 2 2 * v 1 0) + v 0 2 * (v 1 0 * v 2 1 - v 2 0 * v 1 1))) * hi

def b11_c (B : ℝ × E → Fm (ℝ × E) 2) (p : ℝ × E) : Fm E 1 :=
  ((B p).curryLeft (1, 0)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E)

theorem b11_c_apply (B : ℝ × E → Fm (ℝ × E) 2) (p : ℝ × E) (v : E) :
    b11_c B p ![v] = B p ![(1, 0), (0, v)] := by
  change B p (Matrix.vecCons (1, 0) fun i => (0, ![v] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem b11_c_smooth {B : ℝ × E → Fm (ℝ × E) 2} (hB : ContDiffOn ℝ ∞ B (univ ×ˢ W)) :
    ContDiffOn ℝ ∞ (b11_c B) (univ ×ˢ W) := by
  refine cd_of_eval fun v => ?_
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  exact (cd_eval hB ![(1, 0), (0, v 0)]).congr fun p _ => b11_c_apply B p (v 0)

theorem b11_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ × E → Y}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ W)) {z : E} (hz : z ∈ W) (r : ℝ) :
    HasDerivAt (fun r => f (r, z)) (fderiv ℝ f (r, z) (1, 0)) r ∧
      HasFDerivAt (fun z => f (r, z))
        ((fderiv ℝ f (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
  have h : HasFDerivAt f (fderiv ℝ f (r, z)) (r, z) :=
    ((hf.contDiffAt (b10_U.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)).hasFDerivAt
  exact ⟨h.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r z)),
    h.comp z (hasFDerivAt_prodMk_right r z)⟩

theorem b11_closed {B : ℝ × E → Fm (ℝ × E) 2} (hB : ContDiffOn ℝ ∞ B (univ ×ˢ W))
    (hc : ∀ p ∈ univ ×ˢ W, extDeriv B p = 0) {z : E} (hz : z ∈ W) (r : ℝ) (x y : E) :
    HasDerivAt (fun r => B (r, z) ![(0, x), (0, y)])
      (fderiv ℝ (b11_c B) (r, z) (0, x) ![y] - fderiv ℝ (b11_c B) (r, z) (0, y) ![x]) r := by
  have hp : (r, z) ∈ (univ : Set ℝ) ×ˢ W := ⟨mem_univ _, hz⟩
  have hBd : DifferentiableAt ℝ B (r, z) :=
    (hB.contDiffAt (b10_U.mem_nhds hp)).differentiableAt (by simp)
  have hbd : DifferentiableAt ℝ (b11_c B) (r, z) :=
    ((b11_c_smooth hB).contDiffAt (b10_U.mem_nhds hp)).differentiableAt (by simp)
  have e : ∀ x y : E, fderiv ℝ (b11_c B) (r, z) (0, x) ![y] =
      fderiv ℝ B (r, z) (0, x) ![(1, 0), (0, y)] := by
    intro x y
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hbd,
      ← fderiv_continuousAlternatingMap_apply_const_apply hBd]
    rw [funext fun p => b11_c_apply B p y]
  have h1 := b11_d2 B (r, z) (1, 0) (0, x) (0, y)
  rw [hc _ hp] at h1
  have h2 : (0 : ℝ) = fderiv ℝ B (r, z) (1, 0) ![(0, x), (0, y)]
      - fderiv ℝ B (r, z) (0, x) ![(1, 0), (0, y)]
      + fderiv ℝ B (r, z) (0, y) ![(1, 0), (0, x)] := h1
  have h3 := (ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ
    ![(0, x), (0, y)]).hasFDerivAt.comp_hasDerivAt r (b11_line hB hz r).1
  refine h3.congr_deriv ?_
  change fderiv ℝ B (r, z) (1, 0) ![(0, x), (0, y)] = _
  rw [e, e]
  linarith

theorem b11_scale {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ℝ → Y) (s : ℝ) :
    ∫ t in (0:ℝ)..1, s • g (s * t) = ∫ r in (0:ℝ)..s, g r := by
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    mul_one]

theorem b11_param {b : ℝ × E → Fm E 1} (hb : ContDiffOn ℝ ∞ b (univ ×ˢ W)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => ∫ t in (0:ℝ)..1, p.1 • b (p.1 * t, p.2)) (univ ×ˢ W) := by
  have hO : IsOpen {q : ℝ × (ℝ × E) | q.2.2 ∈ W} :=
    W_open.preimage (continuous_snd.comp continuous_snd)
  have c1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × E) => q.2.1 := contDiff_fst.comp contDiff_snd
  have c2 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × E) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × E) => q.2.1 • b (q.2.1 * q.1, q.2.2))
      {q | q.2.2 ∈ W} :=
    c1.contDiffOn.smul (hb.comp ((c1.mul contDiff_fst).prodMk c2).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩)
  exact (param_smooth hO b10_U (fun t _ x hx => hx.2) hf).1

theorem b11_fd {b : ℝ × E → Fm E 1} (hb : ContDiffOn ℝ ∞ b (univ ×ˢ W)) (s : ℝ) {z : E}
    (hz : z ∈ W) :
    HasFDerivAt (fun z => ∫ t in (0:ℝ)..1, s • b (s * t, z))
      (∫ r in (0:ℝ)..s, (fderiv ℝ b (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z := by
  have hO : IsOpen {q : ℝ × E | q.2 ∈ W} := W_open.preimage continuous_snd
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × E => s • b (s * q.1, q.2)) {q | q.2 ∈ W} :=
    (hb.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩).const_smul s
  have h := (param_smooth hO W_open (fun t _ x hx => hx) hf).2 z hz
  refine h.congr_fderiv ?_
  rw [← b11_scale (fun r => (fderiv ℝ b (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) s]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact ((b11_line hb hz (s * t)).2.const_smul s).fderiv

theorem b11_prim {B : ℝ × E → Fm (ℝ × E) 2} (hB : ContDiffOn ℝ ∞ B (univ ×ˢ W))
    (hc : ∀ p ∈ univ ×ˢ W, extDeriv B p = 0) {σ₀ : E → Fm E 1} (hσ : Sm σ₀) (s : ℝ) {z : E}
    (hz : z ∈ W) (x y : E) :
    extDeriv (fun z => σ₀ z + ∫ t in (0:ℝ)..1, s • b11_c B (s * t, z)) z ![x, y] =
      extDeriv σ₀ z ![x, y] + (B (s, z) ![(0, x), (0, y)] - B (0, z) ![(0, x), (0, y)]) := by
  have hb := b11_c_smooth hB
  have hD : Continuous fun r : ℝ =>
      (fderiv ℝ (b11_c B) (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (b11_c B)) (univ ×ˢ W) :=
      hb.fderiv_of_isOpen b10_U (by simp)
    exact (h1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun r => ⟨mem_univ _, hz⟩).clm_comp continuous_const
  have hDi := Continuous.intervalIntegrable (E := E →L[ℝ] Fm E 1) (μ := volume) hD 0 s
  have hv : ∀ x y : E, (∫ r in (0:ℝ)..s, (fderiv ℝ (b11_c B) (r, z)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)) x ![y] =
        ∫ r in (0:ℝ)..s, fderiv ℝ (b11_c B) (r, z) (0, x) ![y] := by
    intro x y
    exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] Fm E 1) (F := ℝ)
      ((ContinuousAlternatingMap.apply ℝ E ℝ ![y]).comp
        (ContinuousLinearMap.apply ℝ (Fm E 1) x)) hDi).symm
  have hi : ∀ x y : E, Continuous fun r : ℝ => fderiv ℝ (b11_c B) (r, z) (0, x) ![y] :=
    fun x y => ((ContinuousAlternatingMap.apply ℝ E ℝ ![y]).comp
      (ContinuousLinearMap.apply ℝ (Fm E 1) x)).continuous.comp hD
  have hS := (dAt hσ hz).hasFDerivAt.add (b11_fd hb s hz)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => b11_closed hB hc hz r x y)
    (((hi x y).sub (hi y x)).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_sub ((hi x y).intervalIntegrable 0 s)
    ((hi y x).intervalIntegrable 0 s), ← hv, ← hv] at hI
  rw [extDeriv_one, extDeriv_one, ← hI]
  have e : fderiv ℝ (fun z => σ₀ z + ∫ t in (0:ℝ)..1, s • b11_c B (s * t, z)) z = _ := hS.fderiv
  rw [e]
  simp only [_root_.add_apply, ContinuousAlternatingMap.add_apply]
  ring

theorem b11_slice {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W)) {z : E} (hz : z ∈ W)
    (s : ℝ) (x y : E) : pl (fun z => Φ (s, z)) om3 z ![x, y] =
      pl Φ om3 (s, z) ![(0, x), (0, y)] := by
  simp only [pl]
  rw [(b11_line hΦ hz s).2.fderiv]
  change om3 (Φ (s, z)) _ = om3 (Φ (s, z)) _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem b11_pl {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W))
    (h0 : ∀ p ∈ univ ×ˢ W, Φ p ≠ 0) : ContDiffOn ℝ ∞ (pl Φ om3) (univ ×ˢ W) ∧
      ∀ p ∈ univ ×ˢ W, extDeriv (pl Φ om3) p = 0 := by
  have ho : IsOpen {p : R3 | p ≠ 0} := isOpen_ne
  refine ⟨cd_comp (om3_smooth.comp hΦ h0) (hΦ.fderiv_of_isOpen b10_U (by simp)),
    fun p hp => ?_⟩
  refine (extDeriv_pullback
    ((om3_smooth.contDiffAt (ho.mem_nhds (h0 p hp))).differentiableAt (by simp))
    (hΦ.contDiffAt (b10_U.mem_nhds hp))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)).trans ?_
  rw [om3_closed (h0 p hp)]
  rfl

theorem leg_path {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W))
    (h0 : ∀ p ∈ univ ×ˢ W, Φ p ≠ 0) {σ₀ : E → Fm E 1} (hσ : Sm σ₀)
    (hd : ∀ z ∈ W, pl (fun z => Φ (0, z)) om3 z = om z + extDeriv σ₀ z) :
    ∃ S : ℝ × E → Fm E 1, ContDiffOn ℝ ∞ S (univ ×ˢ W) ∧ (∀ z ∈ W, S (0, z) = σ₀ z) ∧
      (∀ s : ℝ, ∀ z ∈ W, pl (fun z => Φ (s, z)) om3 z = om z + extDeriv (fun z => S (s, z)) z) ∧
      ∀ s : ℝ, ∀ z ∈ W, ∃ ξ : R3, ∀ v : E,
        deriv (fun s => S (s, z)) s ![v] = om3 (Φ (s, z)) ![ξ, fderiv ℝ (fun z => Φ (s, z)) z v] := by
  obtain ⟨hB, hc⟩ := b11_pl hΦ h0
  have hb := b11_c_smooth hB
  refine ⟨fun p => σ₀ p.2 + ∫ t in (0:ℝ)..1, p.1 • b11_c (pl Φ om3) (p.1 * t, p.2),
    (hσ.comp contDiff_snd.contDiffOn fun p hp => hp.2).add (b11_param hb), ?_, ?_, ?_⟩
  · intro z _
    simp only [zero_smul, intervalIntegral.integral_zero, add_zero]
  · intro s z hz
    ext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    have h1 := b11_prim hB hc hσ s hz (v 0) (v 1)
    have h2 : pl (fun z => Φ (0, z)) om3 z ![v 0, v 1] =
        om z ![v 0, v 1] + extDeriv σ₀ z ![v 0, v 1] := by rw [hd z hz]; rfl
    rw [b11_slice hΦ hz] at h2
    rw [b11_slice hΦ hz, ContinuousAlternatingMap.add_apply]
    linarith
  · intro s z hz
    refine ⟨fderiv ℝ Φ (s, z) (1, 0), fun v => ?_⟩
    have hr : Continuous fun r : ℝ => b11_c (pl Φ om3) (r, z) :=
      hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun r => ⟨mem_univ _, hz⟩
    have h1 := (hr.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (σ₀ z)
    have h2 : (fun s => σ₀ z + ∫ t in (0:ℝ)..1, s • b11_c (pl Φ om3) (s * t, z)) =
        fun s => σ₀ z + ∫ r in (0:ℝ)..s, b11_c (pl Φ om3) (r, z) :=
      funext fun s => congrArg _ (b11_scale (fun r => b11_c (pl Φ om3) (r, z)) s)
    change deriv (fun s => σ₀ z + ∫ t in (0:ℝ)..1, s • b11_c (pl Φ om3) (s * t, z)) s ![v] = _
    rw [h2, h1.deriv, b11_c_apply, (b11_line hΦ hz s).2.fderiv]
    simp only [pl]
    change om3 (Φ (s, z)) _ = om3 (Φ (s, z)) _
    congr 1
    funext i
    fin_cases i <;> rfl

theorem b12_scale {a : ℝ} (ha : 0 < a) {p : R3} (hp : p ≠ 0) (x y : R3) (s t : ℝ) :
    om3 (a • p) ![a • x + s • p, a • y + t • p] = om3 p ![x, y] := by
  have hq := (Real.sqrt_pos.2 (b11_pos hp)).ne'
  have e : √((a • p) 0 ^ 2 + (a • p) 1 ^ 2 + (a • p) 2 ^ 2) =
      a * √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    have e1 : (a • p) 0 ^ 2 + (a • p) 1 ^ 2 + (a • p) 2 ^ 2 =
        a ^ 2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [b7_om3, b7_om3, e, mul_inv]
  generalize √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = q at hq
  have h1 : a⁻¹ ^ 3 * a ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (q⁻¹ ^ 3 * (p 0 * (x 1 * y 2 - y 1 * x 2) + p 1 * (x 2 * y 0 - y 2 * x 0)
    + p 2 * (x 0 * y 1 - y 0 * x 1))) * h1

theorem om_scale {Φ : E → R3} (hΦ : ContDiffOn ℝ ∞ Φ W) (h0 : ∀ z ∈ W, Φ z ≠ 0) {h : E → ℝ}
    (hh : ContDiffOn ℝ ∞ h W) (hp : ∀ z ∈ W, 0 < h z) :
    ∀ z ∈ W, pl (fun z => h z • Φ z) om3 z = pl Φ om3 z := by
  intro z hz
  have hd : fderiv ℝ (fun z => h z • Φ z) z = _ :=
    ((dAt hh hz).hasFDerivAt.smul (dAt hΦ hz).hasFDerivAt).fderiv
  simp only [pl]
  rw [hd]
  ext v
  have e : ∀ L : E →L[ℝ] R3, (fun i => L (v i)) = ![L (v 0), L (v 1)] := fun L => by
    funext i
    fin_cases i <;> rfl
  refine (congrArg (om3 (h z • Φ z)) (e _)).trans
    (Eq.trans ?_ (congrArg (om3 (Φ z)) (e (fderiv ℝ Φ z))).symm)
  exact b12_scale (hp z hz) (h0 z hz) _ _ _ _

theorem sm_pl {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E → V} {U : Set V}
    {b : V → Fm V k} (hG : ContDiffOn ℝ ∞ G W) (hm : MapsTo G W U) (hb : ContDiffOn ℝ ∞ b U) :
    Sm (pl G b) :=
  cd_comp (hb.comp hG hm) (hG.fderiv_of_isOpen W_open (by simp))

theorem pl_d {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E → V} {U : Set V}
    (hU : IsOpen U) {b : V → Fm V k} (hG : ContDiffOn ℝ ∞ G W) (hm : MapsTo G W U)
    (hb : ContDiffOn ℝ ∞ b U) {z : E} (hz : z ∈ W) :
    extDeriv (pl G b) z = pl G (extDeriv b) z :=
  extDeriv_pullback ((hb.contDiffAt (hU.mem_nhds (hm hz))).differentiableAt (by simp))
    (hG.contDiffAt (W_open.mem_nhds hz)) (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)

theorem cl_d {k : ℕ} {σ : E → Fm E k} (hσ : Sm σ) : Cl (extDeriv σ) := by
  refine ⟨?_, fun z hz => extDeriv_extDeriv_apply (hσ.contDiffAt (W_open.mem_nhds hz))
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le)⟩
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ σ) W := hσ.fderiv_of_isOpen W_open (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn h1

theorem cl_om {Φ : E → R3} (hΦ : ContDiffOn ℝ ∞ Φ W) (h0 : ∀ z ∈ W, Φ z ≠ 0) :
    Cl (pl Φ om3) := by
  have ho : IsOpen {p : R3 | p ≠ 0} := isOpen_ne
  have hm : MapsTo Φ W {p : R3 | p ≠ 0} := h0
  refine ⟨sm_pl hΦ hm om3_smooth, fun z hz => ?_⟩
  rw [pl_d ho hΦ hm om3_smooth hz, pl, om3_closed (h0 z hz)]
  rfl

theorem b12_rot_nn (u : R3) (v : Fin 4 → ℝ) :
    rot u v 0 ^ 2 + rot u v 1 ^ 2 + rot u v 2 ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  simp only [rot, Matrix.cons_val]
  ring

theorem b12_rot_inv (u w : R3) (a b c d n : ℝ) (hn : n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (h0 : n ≠ 0) (hw : ∀ i, w i = rot u ![a, b, c, d] i / n) (i : Fin 3) :
    rot w ![a, -b, -c, -d] i / n = u i := by
  have h3 : ∀ i, n * w i = rot u ![a, b, c, d] i := fun i => by
    rw [hw, mul_div_cancel₀ _ h0]
  have r0 := h3 0
  have r1 := h3 1
  have r2 := h3 2
  have h2 : n * rot w ![a, -b, -c, -d] i = n * (n * u i) := by
    simp only [rot, Matrix.cons_val] at r0 r1 r2
    subst hn
    fin_cases i <;> simp only [rot, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * r0
        + 2 * (b * c + a * d) * r1 + 2 * (b * d - a * c) * r2
    · linear_combination 2 * (b * c - a * d) * r0
        + (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * r1 + 2 * (c * d + a * b) * r2
    · linear_combination 2 * (b * d + a * c) * r0
        + 2 * (c * d - a * b) * r1 + (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * r2
  rw [mul_left_cancel₀ h0 h2, mul_div_cancel_left₀ _ h0]

def b12_K (e : ℝ) (z : E) : E :=
  let r := rot (P z) ![z 3, e * z 4, e * z 5, e * z 6]
  ![r 0 / N2 z, r 1 / N2 z, r 2 / N2 z, z 3, z 4, z 5, z 6]

theorem b12_F : F = b12_K 1 := by
  funext z
  simp only [F, b12_K, one_mul]

theorem b12_sq {e : ℝ} (he : e ^ 2 = 1) (z : E) :
    N2 z = z 3 ^ 2 + (e * z 4) ^ 2 + (e * z 5) ^ 2 + (e * z 6) ^ 2 := by
  simp only [mul_pow, he, one_mul]
  rfl

theorem b12_sm (e : ℝ) : ContDiffOn ℝ ∞ (b12_K e) W := by
  have c : ∀ i : Fin 7, ContDiff ℝ ∞ fun z : E => z i := fun i => contDiff_apply ℝ ℝ i
  have hN : ContDiff ℝ ∞ N2 := by unfold N2; fun_prop
  have hr : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : E =>
      rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] i := by
    intro i
    fin_cases i <;> simp only [rot, P, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> fun_prop
  have hq : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z : E =>
      rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] i / N2 z) W :=
    fun i => (hr i).contDiffOn.div hN.contDiffOn fun z hz => hz.2.ne'
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact hq 0
  · exact hq 1
  · exact hq 2
  · exact (c 3).contDiffOn
  · exact (c 4).contDiffOn
  · exact (c 5).contDiffOn
  · exact (c 6).contDiffOn

theorem b12_gd {e : ℝ} (he : e ^ 2 = 1) : Gd (b12_K e) where
  sm := b12_sm e
  n1 z hz := by
    have h := b12_rot_nn (P z) ![z 3, e * z 4, e * z 5, e * z 6]
    have hs := b12_sq he z
    have h0 : N2 z ≠ 0 := hz.2.ne'
    change (rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] 0 / N2 z) ^ 2
      + (rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] 1 / N2 z) ^ 2
      + (rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] 2 / N2 z) ^ 2 = N1 z
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, h]
    change (z 3 ^ 2 + (e * z 4) ^ 2 + (e * z 5) ^ 2 + (e * z 6) ^ 2) ^ 2 * N1 z / N2 z ^ 2 = N1 z
    rw [← hs, mul_div_cancel_left₀ _ (pow_ne_zero 2 h0)]
  n2 _ _ := rfl

theorem b12_inv {e : ℝ} (he : e ^ 2 = 1) {z : E} (hz : z ∈ W) : b12_K (-e) (b12_K e z) = z := by
  have hw : ∀ i : Fin 3, P (b12_K e z) i =
      rot (P z) ![z 3, e * z 4, e * z 5, e * z 6] i / N2 z := by
    intro i
    fin_cases i <;> rfl
  have h := b12_rot_inv (P z) (P (b12_K e z)) (z 3) (e * z 4) (e * z 5) (e * z 6) (N2 z)
    (b12_sq he z) hz.2.ne' hw
  simp only [← neg_mul] at h
  funext i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  all_goals rfl

theorem F_df : Df F := by
  rw [b12_F]
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℝ) ^ 2 = 1 := neg_one_sq
  refine ⟨b12_gd h1, b12_K (-1), b12_gd h2, fun z hz => b12_inv h1 hz, fun z hz => ?_⟩
  have h := b12_inv h2 hz
  rwa [neg_neg] at h

theorem b12_rot_sc (u : R3) (v : Fin 4 → ℝ) (a b : ℝ) (i : Fin 3) :
    rot ![u 0 / a, u 1 / a, u 2 / a] ![v 0 / b, v 1 / b, v 2 / b, v 3 / b] i =
      rot u v i / b ^ 2 / a := by
  fin_cases i <;> simp only [rot, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

theorem F_nrm : ∀ z ∈ W, F (nrm z) = nrm (F z) := by
  intro z hz
  have h2 : √(N2 z) ^ 2 = N2 z := Real.sq_sqrt hz.2.le
  have hn : N2 (nrm z) = 1 := by
    change (z 3 / √(N2 z)) ^ 2 + (z 4 / √(N2 z)) ^ 2 + (z 5 / √(N2 z)) ^ 2
      + (z 6 / √(N2 z)) ^ 2 = 1
    rw [div_pow, div_pow, div_pow, div_pow, h2, ← add_div, ← add_div, ← add_div]
    exact div_self hz.2.ne'
  have hr : ∀ i : Fin 3, rot (P (nrm z)) ![nrm z 3, nrm z 4, nrm z 5, nrm z 6] i / N2 (nrm z) =
      rot (P z) ![z 3, z 4, z 5, z 6] i / N2 z / √(N1 (F z)) := by
    intro i
    have h := b12_rot_sc (P z) ![z 3, z 4, z 5, z 6] (√(N1 z)) (√(N2 z)) i
    rw [h2] at h
    rw [hn, div_one, F_df.n1 z hz]
    exact h
  funext i
  fin_cases i
  · exact hr 0
  · exact hr 1
  · exact hr 2
  all_goals rfl

theorem F_smooth : ContDiffOn ℝ ∞ F W := F_df.sm

def b12_z : E := ![1, 0, 0, 1, 0, 0, 0]

def b12_S (c : ℝ) : E →ₗ[ℝ] E where
  toFun w := ![w 0, w 1 + c * w 6, w 2 - c * w 5, w 3, w 4, w 5, w 6]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp <;> ring

theorem b12_SS (c d : ℝ) : b12_S c * b12_S d = b12_S (c + d) := by
  refine LinearMap.ext fun w => funext fun i => ?_
  change b12_S c (b12_S d w) i = b12_S (c + d) w i
  fin_cases i <;> simp [b12_S] <;> ring

theorem b12_det : 0 < LinearMap.det (b12_S 2) := by
  have h0 : b12_S 0 = 1 := by
    refine LinearMap.ext fun w => funext fun i => ?_
    fin_cases i <;> simp [b12_S]
  have h1 : LinearMap.det (b12_S 1) * LinearMap.det (b12_S (-1)) = 1 := by
    rw [← map_mul, b12_SS, add_neg_cancel, h0, map_one]
  have h2 : LinearMap.det (b12_S 1) * LinearMap.det (b12_S 1) = LinearMap.det (b12_S 2) := by
    rw [← map_mul, b12_SS, one_add_one_eq_two]
  rw [← h2]
  exact mul_self_pos.2 (left_ne_zero_of_mul_eq_one h1)

theorem b12_quot {u : Fin 3 → ℝ → ℝ} {v : Fin 4 → ℝ → ℝ} {u' : Fin 3 → ℝ} {v' : Fin 4 → ℝ}
    (hu : ∀ i, HasDerivAt (u i) (u' i) 0) (hv : ∀ i, HasDerivAt (v i) (v' i) 0)
    (u0 : u 0 0 = 1) (u1 : u 1 0 = 0) (u2 : u 2 0 = 0)
    (v0 : v 0 0 = 1) (v1 : v 1 0 = 0) (v2 : v 2 0 = 0) (v3 : v 3 0 = 0) (i : Fin 3) :
    HasDerivAt (fun t => rot (fun i => u i t) (fun i => v i t) i /
      (v 0 t ^ 2 + v 1 t ^ 2 + v 2 t ^ 2 + v 3 t ^ 2))
      (![u' 0, u' 1 + 2 * v' 3, u' 2 - 2 * v' 2] i) 0 := by
  have q : ∀ i, HasDerivAt (fun t => v i t ^ 2) (2 * v i 0 * v' i) 0 := fun i =>
    ((hv i).fun_pow 2).congr_deriv (by simp)
  have m : ∀ i j, HasDerivAt (fun t => v i t * v j t) (v' i * v j 0 + v i 0 * v' j) 0 :=
    fun i j => (hv i).fun_mul (hv j)
  have hN := (((q 0).fun_add (q 1)).fun_add (q 2)).fun_add (q 3)
  have h0 : v 0 0 ^ 2 + v 1 0 ^ 2 + v 2 0 ^ 2 + v 3 0 ^ 2 ≠ 0 := by
    rw [v0, v1, v2, v3]
    norm_num
  fin_cases i
  · refine (((((((q 0).fun_add (q 1)).fun_sub (q 2)).fun_sub (q 3)).fun_mul (hu 0)).fun_add
      ((((m 1 2).fun_sub (m 0 3)).const_mul 2).fun_mul (hu 1))).fun_add
      ((((m 1 3).fun_add (m 0 2)).const_mul 2).fun_mul (hu 2))).fun_div hN h0 |>.congr_deriv ?_
    simp only [u0, u1, u2, v0, v1, v2, v3, Matrix.cons_val, Fin.zero_eta]
    ring
  · refine (((((m 1 2).fun_add (m 0 3)).const_mul 2).fun_mul (hu 0)).fun_add
      ((((q 0).fun_sub (q 1)).fun_add (q 2)).fun_sub (q 3) |>.fun_mul (hu 1))).fun_add
      ((((m 2 3).fun_sub (m 0 1)).const_mul 2).fun_mul (hu 2)) |>.fun_div hN h0
        |>.congr_deriv ?_
    simp only [u0, u1, u2, v0, v1, v2, v3, Matrix.cons_val, Fin.mk_one]
    ring
  · refine (((((m 1 3).fun_sub (m 0 2)).const_mul 2).fun_mul (hu 0)).fun_add
      (((m 2 3).fun_add (m 0 1)).const_mul 2 |>.fun_mul (hu 1))).fun_add
      ((((q 0).fun_sub (q 1)).fun_sub (q 2)).fun_add (q 3) |>.fun_mul (hu 2)) |>.fun_div hN h0
        |>.congr_deriv ?_
    simp only [u0, u1, u2, v0, v1, v2, v3, Matrix.cons_val, Fin.reduceFinMk]
    ring

theorem b12_line (w : E) (i : Fin 7) :
    HasDerivAt (fun t : ℝ => F (b12_z + t • w) i) (b12_S 2 w i) 0 := by
  have l : ∀ i : Fin 7, HasDerivAt (fun t : ℝ => b12_z i + t * w i) (w i) 0 := fun i =>
    (((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (b12_z i)).congr_deriv (one_mul _)
  have z0 : ∀ i : Fin 7, b12_z i + 0 * w i = b12_z i := fun i => by rw [zero_mul, add_zero]
  have hr := b12_quot (u := fun i t => b12_z (![0, 1, 2] i) + t * w (![0, 1, 2] i))
    (v := fun i t => b12_z (![3, 4, 5, 6] i) + t * w (![3, 4, 5, 6] i))
    (fun i => l _) (fun i => l _) (z0 0) (z0 1) (z0 2) (z0 3) (z0 4) (z0 5) (z0 6)
  have eu : ∀ t : ℝ, P (b12_z + t • w) = fun i => b12_z (![0, 1, 2] i) + t * w (![0, 1, 2] i) :=
    fun t => by
      funext i
      fin_cases i <;> rfl
  have ev : ∀ t : ℝ, ![(b12_z + t • w) 3, (b12_z + t • w) 4, (b12_z + t • w) 5,
      (b12_z + t • w) 6] = fun i => b12_z (![3, 4, 5, 6] i) + t * w (![3, 4, 5, 6] i) :=
    fun t => by
      funext i
      fin_cases i <;> rfl
  have hq : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => rot (P (b12_z + t • w))
      ![(b12_z + t • w) 3, (b12_z + t • w) 4, (b12_z + t • w) 5, (b12_z + t • w) 6] i /
        N2 (b12_z + t • w)) (![w 0, w 1 + 2 * w 6, w 2 - 2 * w 5] i) 0 := by
    intro i
    simp only [eu, ev]
    exact hr i
  fin_cases i
  · exact hq 0
  · exact hq 1
  · exact hq 2
  · exact l 3
  · exact l 4
  · exact l 5
  · exact l 6

theorem F_det : ∃ z ∈ W, 0 < (fderiv ℝ F z).det := by
  have hz : b12_z ∈ W := by
    refine ⟨?_, ?_⟩ <;> simp [N1, N2, b12_z]
  refine ⟨b12_z, hz, ?_⟩
  have e : (fderiv ℝ F b12_z : E →ₗ[ℝ] E) = b12_S 2 := by
    refine LinearMap.ext fun w => funext fun i => ?_
    have h1 := (dAt F_smooth hz).hasFDerivAt.hasLineDerivAt w
    exact (hasDerivAt_pi.1 h1 i).unique (b12_line w i)
  change 0 < LinearMap.det (fderiv ℝ F b12_z : E →ₗ[ℝ] E)
  rw [e]
  exact b12_det

theorem sig0_smooth : Sm sig0 := by
  have c : ∀ i : Fin 7, ContDiff ℝ ∞ fun z : E => z i := fun i => contDiff_apply ℝ ℝ i
  have h1 := (N1_smooth.contDiffOn.sqrt fun z (hz : z ∈ W) => hz.1.ne').inv
    fun z hz => (Real.sqrt_pos.2 hz.1).ne'
  have h2 := N2_smooth.contDiffOn.inv fun z (hz : z ∈ W) => hz.2.ne'
  have t0 : ContDiff ℝ ∞ th0 := by unfold th0; fun_prop
  have t1 : ContDiff ℝ ∞ th1 := by unfold th1; fun_prop
  have t2 : ContDiff ℝ ∞ th2 := by unfold th2; fun_prop
  have h3 := (((c 0).smul t0).add ((c 1).smul t1)).add ((c 2).smul t2)
  exact cd_of_eval fun v =>
    (((contDiffOn_const.mul h1).mul h2).smul h3.contDiffOn).clm_apply contDiffOn_const

def det3 (p q s : R3) : ℝ :=
  p 0 * (q 1 * s 2 - q 2 * s 1) + p 1 * (q 2 * s 0 - q 0 * s 2) + p 2 * (q 0 * s 1 - q 1 * s 0)

def im4 (v w : Fin 4 → ℝ) : R3 :=
  ![v 0 * w 1 - v 1 * w 0 - v 2 * w 3 + v 3 * w 2,
    v 0 * w 2 - v 2 * w 0 - v 3 * w 1 + v 1 * w 3,
    v 0 * w 3 - v 3 * w 0 - v 1 * w 2 + v 2 * w 1]

def nn (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

def cr (t u : R3) : R3 :=
  ![t 1 * u 2 - t 2 * u 1, t 2 * u 0 - t 0 * u 2, t 0 * u 1 - t 1 * u 0]

theorem rot_det (v : Fin 4 → ℝ) (p q s : R3) :
    det3 (rot p v) (rot q v) (rot s v) = nn v ^ 3 * det3 p q s := by
  simp only [det3, rot, nn, Matrix.cons_val]
  ring

theorem rot_polar (v w : Fin 4 → ℝ) (u : R3) (i : Fin 3) :
    nn v * (rot u (v + w) i - rot u v i - rot u w i)
      - 2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3) * rot u v i
      = rot (2 • cr (im4 v w) u) v i := by
  fin_cases i <;> simp [rot, nn, cr, im4] <;> ring

theorem det3_expand (u a b s t : R3) :
    det3 u (a + 2 • cr s u) (b + 2 • cr t u) = det3 u a b
      + 2 * ((u 0 * t 0 + u 1 * t 1 + u 2 * t 2) * (u 0 * a 0 + u 1 * a 1 + u 2 * a 2)
        - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (a 0 * t 0 + a 1 * t 1 + a 2 * t 2))
      - 2 * ((u 0 * s 0 + u 1 * s 1 + u 2 * s 2) * (u 0 * b 0 + u 1 * b 1 + u 2 * b 2)
        - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (b 0 * s 0 + b 1 * s 1 + b 2 * s 2))
      + 4 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * det3 u s t := by
  simp [det3, cr]
  ring

theorem im4_comm (v w x : Fin 4 → ℝ) (i : Fin 3) :
    nn v * (im4 w x i - im4 x w i)
      - 2 * ((v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3) * im4 v x i
        - (v 0 * x 0 + v 1 * x 1 + v 2 * x 2 + v 3 * x 3) * im4 v w i)
      = -2 * cr (im4 v w) (im4 v x) i := by
  fin_cases i <;> simp [nn, cr, im4] <;> ring

theorem b13_n2 (z : E) : HasFDerivAt N2
    ((2 * z 3) • dx 3 + (2 * z 4) • dx 4 + (2 * z 5) • dx 5 + (2 * z 6) • dx 6) z := by
  have c : ∀ i : Fin 7, HasFDerivAt (fun z : E => z i) (dx i) z := fun i => hasFDerivAt_apply i z
  refine (((((c 3).pow 2).add ((c 4).pow 2)).add ((c 5).pow 2)).add
    ((c 6).pow 2)).congr_fderiv ?_
  ext x
  simp [dx]

theorem b13_t0 (z y : E) : HasFDerivAt (fun z => th0 z y)
    (y 4 • dx 3 - y 3 • dx 4 - y 6 • dx 5 + y 5 • dx 6) z := by
  have e : (fun z => th0 z y) =
      (y 4 • dx 3 - y 3 • dx 4 - y 6 • dx 5 + y 5 • dx 6 : E →L[ℝ] ℝ) := by
    funext w
    change w 3 * y 4 - w 4 * y 3 - w 5 * y 6 + w 6 * y 5
      = y 4 * w 3 - y 3 * w 4 - y 6 * w 5 + y 5 * w 6
    ring
  rw [e]
  exact ContinuousLinearMap.hasFDerivAt _

theorem b13_t1 (z y : E) : HasFDerivAt (fun z => th1 z y)
    (y 5 • dx 3 - y 3 • dx 5 - y 4 • dx 6 + y 6 • dx 4) z := by
  have e : (fun z => th1 z y) =
      (y 5 • dx 3 - y 3 • dx 5 - y 4 • dx 6 + y 6 • dx 4 : E →L[ℝ] ℝ) := by
    funext w
    change w 3 * y 5 - w 5 * y 3 - w 6 * y 4 + w 4 * y 6
      = y 5 * w 3 - y 3 * w 5 - y 4 * w 6 + y 6 * w 4
    ring
  rw [e]
  exact ContinuousLinearMap.hasFDerivAt _

theorem b13_t2 (z y : E) : HasFDerivAt (fun z => th2 z y)
    (y 6 • dx 3 - y 3 • dx 6 - y 5 • dx 4 + y 4 • dx 5) z := by
  have e : (fun z => th2 z y) =
      (y 6 • dx 3 - y 3 • dx 6 - y 5 • dx 4 + y 4 • dx 5 : E →L[ℝ] ℝ) := by
    funext w
    change w 3 * y 6 - w 6 * y 3 - w 4 * y 5 + w 5 * y 4
      = y 6 * w 3 - y 3 * w 6 - y 5 * w 4 + y 4 * w 5
    ring
  rw [e]
  exact ContinuousLinearMap.hasFDerivAt _

theorem b13_term {A L : E → ℝ} {A' L' : E →L[ℝ] ℝ} {z : E} (h0 : N2 z ≠ 0)
    (hA : HasFDerivAt A A' z) (hL : HasFDerivAt L L' z) :
    HasFDerivAt (fun w => A w * ((N2 w)⁻¹ * L w))
      (((N2 z)⁻¹ * L z) • A' + (A z * (N2 z)⁻¹) • L' - (A z * (N2 z)⁻¹ ^ 2 * L z) •
        ((2 * z 3) • dx 3 + (2 * z 4) • dx 4 + (2 * z 5) • dx 5 + (2 * z 6) • dx 6)) z := by
  refine (hA.mul (((hasDerivAt_inv h0).comp_hasFDerivAt z (b13_n2 z)).mul hL)).congr_fderiv ?_
  ext x
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply]
  ring

theorem b13_val {z : E} (hz : z ∈ W) (x y : E) : fderiv ℝ sig0 z x ![y] =
    (N2 z)⁻¹ * (fderiv ℝ (fun z : E => -2 * z 0 / √(N1 z)) z x * th0 z y
      + fderiv ℝ (fun z : E => -2 * z 1 / √(N1 z)) z x * th1 z y
      + fderiv ℝ (fun z : E => -2 * z 2 / √(N1 z)) z x * th2 z y)
    - 2 * (√(N1 z))⁻¹ * (N2 z)⁻¹ * (z 0 * th0 x y + z 1 * th1 x y + z 2 * th2 x y)
    + 2 * (√(N1 z))⁻¹ * (N2 z)⁻¹ ^ 2 * (2 * (z 3 * x 3 + z 4 * x 4 + z 5 * x 5 + z 6 * x 6)) *
      (z 0 * th0 z y + z 1 * th1 z y + z 2 * th2 z y) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => √(N1 z)) W :=
    N1_smooth.contDiffOn.sqrt fun z hz => hz.1.ne'
  have h2 : ∀ i : Fin 7, DifferentiableAt ℝ (fun z : E => -2 * z i / √(N1 z)) z := fun i =>
    dAt ((contDiffOn_const.mul (contDiff_apply ℝ ℝ i).contDiffOn).div h1
      fun z hz => (Real.sqrt_pos.2 hz.1).ne') hz
  have hA := fun i : Fin 7 => (h2 i).hasFDerivAt
  have h0 := hz.2.ne'
  have hF := ((b13_term h0 (hA 0) (b13_t0 z y)).add (b13_term h0 (hA 1) (b13_t1 z y))).add
    (b13_term h0 (hA 2) (b13_t2 z y))
  have e : (fun w => sig0 w ![y]) = fun w =>
      -2 * w 0 / √(N1 w) * ((N2 w)⁻¹ * th0 w y) + -2 * w 1 / √(N1 w) * ((N2 w)⁻¹ * th1 w y)
        + -2 * w 2 / √(N1 w) * ((N2 w)⁻¹ * th2 w y) := by
    funext w
    change -2 * (√(N1 w))⁻¹ * (N2 w)⁻¹ * (w 0 * th0 w y + w 1 * th1 w y + w 2 * th2 w y) = _
    ring
  rw [← fderiv_continuousAlternatingMap_apply_const_apply (dAt sig0_smooth hz), e]
  refine (DFunLike.congr_fun hF.fderiv x).trans ?_
  have d : ∀ i : Fin 7, dx i x = x i := fun _ => rfl
  have t0 : th0 x y = x 3 * y 4 - x 4 * y 3 - x 5 * y 6 + x 6 * y 5 := rfl
  have t1 : th1 x y = x 3 * y 5 - x 5 * y 3 - x 6 * y 4 + x 4 * y 6 := rfl
  have t2 : th2 x y = x 3 * y 6 - x 6 * y 3 - x 4 * y 5 + x 5 * y 4 := rfl
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, d, t0, t1, t2]
  ring

theorem b13_c0 (z x y : E) : N2 z * (th0 x y - th0 y x)
    - 2 * ((z 3 * x 3 + z 4 * x 4 + z 5 * x 5 + z 6 * x 6) * th0 z y
      - (z 3 * y 3 + z 4 * y 4 + z 5 * y 5 + z 6 * y 6) * th0 z x)
    = -2 * (th1 z x * th2 z y - th2 z x * th1 z y) :=
  im4_comm ![z 3, z 4, z 5, z 6] ![x 3, x 4, x 5, x 6] ![y 3, y 4, y 5, y 6] 0

theorem b13_c1 (z x y : E) : N2 z * (th1 x y - th1 y x)
    - 2 * ((z 3 * x 3 + z 4 * x 4 + z 5 * x 5 + z 6 * x 6) * th1 z y
      - (z 3 * y 3 + z 4 * y 4 + z 5 * y 5 + z 6 * y 6) * th1 z x)
    = -2 * (th2 z x * th0 z y - th0 z x * th2 z y) :=
  im4_comm ![z 3, z 4, z 5, z 6] ![x 3, x 4, x 5, x 6] ![y 3, y 4, y 5, y 6] 1

theorem b13_c2 (z x y : E) : N2 z * (th2 x y - th2 y x)
    - 2 * ((z 3 * x 3 + z 4 * x 4 + z 5 * x 5 + z 6 * x 6) * th2 z y
      - (z 3 * y 3 + z 4 * y 4 + z 5 * y 5 + z 6 * y 6) * th2 z x)
    = -2 * (th0 z x * th1 z y - th1 z x * th0 z y) :=
  im4_comm ![z 3, z 4, z 5, z 6] ![x 3, x 4, x 5, x 6] ![y 3, y 4, y 5, y 6] 2

theorem dsig0 : ∀ z ∈ W, extDeriv sig0 z =
    wdg (fderiv ℝ (fun z : E => -2 * z 0 / √(N1 z)) z) ((N2 z)⁻¹ • th0 z)
    + wdg (fderiv ℝ (fun z : E => -2 * z 1 / √(N1 z)) z) ((N2 z)⁻¹ • th1 z)
    + wdg (fderiv ℝ (fun z : E => -2 * z 2 / √(N1 z)) z) ((N2 z)⁻¹ • th2 z)
    + (4 / (√(N1 z) * N2 z ^ 2)) • (z 0 • wdg (th1 z) (th2 z) + z 1 • wdg (th2 z) (th0 z)
      + z 2 • wdg (th0 z) (th1 z)) := by
  intro z hz
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, extDeriv_one, b13_val hz, b13_val hz]
  generalize v 0 = x
  generalize v 1 = y
  have hn : (N2 z)⁻¹ ^ 2 * N2 z = (N2 z)⁻¹ := by
    rw [pow_two, mul_assoc, inv_mul_cancel₀ hz.2.ne', mul_one]
  have c0 := b13_c0 z x y
  have c1 := b13_c1 z x y
  have c2 := b13_c2 z x y
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wdg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, mul_inv, ← inv_pow]
  generalize (√(N1 z))⁻¹ = q
  generalize (N2 z)⁻¹ = m at hn
  generalize N2 z = n at hn c0 c1 c2
  linear_combination (-2 * q * z 0 * m ^ 2) * c0 + (-2 * q * z 1 * m ^ 2) * c1
    + (-2 * q * z 2 * m ^ 2) * c2 + 2 * q * (z 0 * (th0 x y - th0 y x)
      + z 1 * (th1 x y - th1 y x) + z 2 * (th2 x y - th2 y x)) * hn

def b14_V (z : E) : Fin 4 → ℝ := ![z 3, z 4, z 5, z 6]

theorem b14_poly (a b c d : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c + t ^ 3 * d) b 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const d)
  exact h.congr_deriv (by simp)

theorem b14_rot (u u' : R3) (v w : Fin 4 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => rot (u + t • u') (v + t • w) i)
      (rot u' v i + (rot u (v + w) i - rot u v i - rot u w i)) 0 := by
  have e : (fun t : ℝ => rot (u + t • u') (v + t • w) i) = fun t => rot u v i
      + t * (rot u' v i + (rot u (v + w) i - rot u v i - rot u w i))
      + t ^ 2 * (rot u w i + (rot u' (v + w) i - rot u' v i - rot u' w i))
      + t ^ 3 * rot u' w i := by
    funext t
    fin_cases i <;> simp only [rot, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [e]
  exact b14_poly _ _ _ _

theorem b14_lin (u' u s : R3) (m : ℝ) (v : Fin 4 → ℝ) (i : Fin 3) :
    rot (u' + 2 • cr (m • s) u) v i = rot u' v i + m * rot (2 • cr s u) v i := by
  fin_cases i <;> simp [rot, cr] <;> ring

theorem b14_D {z : E} (hz : z ∈ W) (x : E) : fderiv ℝ (P ∘ F) z x =
    (N2 z)⁻¹ • rot (P x + 2 • cr ((N2 z)⁻¹ • im4 (b14_V z) (b14_V x)) (P z)) (b14_V z) := by
  have hd : DifferentiableAt ℝ (P ∘ F) z :=
    (P_smooth.differentiable (by simp) (F z)).comp z (dAt F_smooth hz)
  have h1 := hasDerivAt_pi.1 (hd.hasFDerivAt.hasLineDerivAt x)
  have h2 := (b13_n2 z).hasLineDerivAt x
  funext i
  have e : (fun t : ℝ => (P ∘ F) (z + t • x) i) = fun t =>
      rot (P z + t • P x) (b14_V z + t • b14_V x) i / N2 (z + t • x) := by
    funext t
    have e1 : P (z + t • x) = P z + t • P x := by funext j; fin_cases j <;> rfl
    have e2 : b14_V (z + t • x) = b14_V z + t • b14_V x := by funext j; fin_cases j <;> rfl
    rw [← e1, ← e2]
    fin_cases i <;> rfl
  have h0 := hz.2.ne'
  have ez : z + (0 : ℝ) • x = z := by rw [zero_smul, add_zero]
  have h3 := (b14_rot (P z) (P x) (b14_V z) (b14_V x) i).div h2 (by rw [ez]; exact h0)
  have h4 := h1 i
  rw [e] at h4
  refine (h4.unique h3).trans ?_
  have hp := rot_polar (b14_V z) (b14_V x) (P z) i
  have hN : nn (b14_V z) = N2 z := rfl
  have hw : ((2 * z 3) • dx 3 + (2 * z 4) • dx 4 + (2 * z 5) • dx 5 + (2 * z 6) • dx 6 :
      E →L[ℝ] ℝ) x = 2 * (b14_V z 0 * b14_V x 0 + b14_V z 1 * b14_V x 1 + b14_V z 2 * b14_V x 2
        + b14_V z 3 * b14_V x 3) := by
    change 2 * z 3 * x 3 + 2 * z 4 * x 4 + 2 * z 5 * x 5 + 2 * z 6 * x 6
      = 2 * (z 3 * x 3 + z 4 * x 4 + z 5 * x 5 + z 6 * x 6)
    ring
  rw [Pi.smul_apply, b14_lin, ← hp, hN, hw, ez, zero_smul, zero_smul, add_zero, add_zero,
    smul_eq_mul]
  field_simp
  ring

theorem b14_om3 (p a b : R3) : om3 p ![a, b] =
    (√(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))⁻¹ ^ 3 * det3 p a b := by
  rw [b7_om3, det3]
  ring

theorem b14_sc (m : ℝ) (p a b : R3) : det3 (m • p) (m • a) (m • b) = m ^ 3 * det3 p a b := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]
  ring

theorem b14_pl {G : E → R3} (z x y : E) : pl G om3 z ![x, y] =
    om3 (G z) ![fderiv ℝ G z x, fderiv ℝ G z y] := by
  refine congrArg (om3 (G z)) ?_
  funext i
  fin_cases i <;> rfl

theorem b14_om (z x y : E) : om z ![x, y] = (√(N1 z))⁻¹ ^ 3 * det3 (P z) (P x) (P y) := by
  have e : P = (ContinuousLinearMap.pi ![dx 0, dx 1, dx 2] : E →L[ℝ] R3) := by
    funext w i
    fin_cases i <;> rfl
  have hd : ∀ w, fderiv ℝ P z w = P w := fun w => by
    rw [e, ContinuousLinearMap.fderiv]
  rw [om, b14_pl, hd, hd, b14_om3]
  rfl

theorem b14_F {z : E} (hz : z ∈ W) (x y : E) : pl F om z ![x, y] = (√(N1 z))⁻¹ ^ 3 *
    det3 (P z) (P x + 2 • cr ((N2 z)⁻¹ • im4 (b14_V z) (b14_V x)) (P z))
      (P y + 2 • cr ((N2 z)⁻¹ • im4 (b14_V z) (b14_V y)) (P z)) := by
  have e1 : pl F om z = pl (P ∘ F) om3 z :=
    (pl_comp om3 (P_smooth.differentiable (by simp) (F z)) (dAt F_smooth hz)).symm
  have e2 : (P ∘ F) z = (N2 z)⁻¹ • rot (P z) (b14_V z) := by
    funext i
    fin_cases i <;> exact div_eq_inv_mul _ _
  have e3 : (P ∘ F) z 0 ^ 2 + (P ∘ F) z 1 ^ 2 + (P ∘ F) z 2 ^ 2 = N1 z := F_df.n1 z hz
  have e4 : (N2 z)⁻¹ ^ 3 * nn (b14_V z) ^ 3 = 1 := by
    rw [← mul_pow]
    change ((N2 z)⁻¹ * N2 z) ^ 3 = 1
    rw [inv_mul_cancel₀ hz.2.ne', one_pow]
  rw [e1, b14_pl, b14_om3, e3, b14_D hz, b14_D hz, e2, b14_sc, rot_det, ← mul_assoc ((N2 z)⁻¹ ^ 3),
    e4, one_mul]

theorem b14_A {z : E} (hz : z ∈ W) (i : Fin 7) (x : E) :
    fderiv ℝ (fun z : E => -2 * z i / √(N1 z)) z x = -2 * x i * (√(N1 z))⁻¹
      + 2 * z i * (√(N1 z))⁻¹ ^ 3 * (z 0 * x 0 + z 1 * x 1 + z 2 * x 2) := by
  have c : ∀ i : Fin 7, HasFDerivAt (fun z : E => z i) (dx i) z := fun i => hasFDerivAt_apply i z
  have h1 : HasFDerivAt N1 _ z := (((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)
  have h2 := ((Real.hasDerivAt_sqrt hz.1.ne').inv (Real.sqrt_pos.2 hz.1).ne').comp_hasFDerivAt z h1
  have h3 := ((c i).const_mul (-2)).mul h2
  refine (DFunLike.congr_fun h3.fderiv x).trans ?_
  simp [dx]
  ring

theorem F_om : ∀ z ∈ W, pl F om z = om z + extDeriv sig0 z := by
  intro z hz
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.add_apply, b14_F hz, b14_om, dsig0 z hz, det3_expand]
  generalize v 0 = x
  generalize v 1 = y
  have hq : (√(N1 z))⁻¹ ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt hz.1.le]
    exact inv_mul_cancel₀ hz.1.ne'
  have p0 : ∀ w, P w 0 = w 0 := fun _ => rfl
  have p1 : ∀ w, P w 1 = w 1 := fun _ => rfl
  have p2 : ∀ w, P w 2 = w 2 := fun _ => rfl
  have s0 : ∀ w, im4 (b14_V z) (b14_V w) 0 = th0 z w := fun _ => rfl
  have s1 : ∀ w, im4 (b14_V z) (b14_V w) 1 = th1 z w := fun _ => rfl
  have s2 : ∀ w, im4 (b14_V z) (b14_V w) 2 = th2 z w := fun _ => rfl
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, wdg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, smul_eq_mul,
    b14_A hz, det3, Pi.smul_apply, p0, p1, p2, s0, s1, s2]
  rw [div_eq_mul_inv, mul_inv, ← inv_pow]
  generalize (√(N1 z))⁻¹ = q at hq
  generalize (N2 z)⁻¹ = m
  linear_combination (q * m * (-2 * (x 0 * th0 z y + x 1 * th1 z y + x 2 * th2 z y)
    + 2 * (y 0 * th0 z x + y 1 * th1 z x + y 2 * th2 z x)
    + 4 * m * (z 0 * (th1 z x * th2 z y - th2 z x * th1 z y)
      + z 1 * (th2 z x * th0 z y - th0 z x * th2 z y)
      + z 2 * (th0 z x * th1 z y - th1 z x * th0 z y)))) * hq

theorem b15_split7 (M : Matrix (Fin 7) (Fin 7) ℝ)
    (h : ∀ (i : Fin 3) (j : Fin 4), M (Fin.castAdd 4 i) (Fin.natAdd 3 j) = 0) :
    M.det = (M.submatrix (Fin.castAdd 4 : Fin 3 → Fin 7) (Fin.castAdd 4)).det *
      (M.submatrix (Fin.natAdd 3 : Fin 4 → Fin 7) (Fin.natAdd 3)).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7) M]
  have h1 : M.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 4 ≃ Fin 7) finSumFinEquiv =
      Matrix.fromBlocks (M.submatrix (Fin.castAdd 4 : Fin 3 → Fin 7) (Fin.castAdd 4)) 0
        (M.submatrix (Fin.natAdd 3 : Fin 4 → Fin 7) (Fin.castAdd 4))
        (M.submatrix (Fin.natAdd 3 : Fin 4 → Fin 7) (Fin.natAdd 3 : Fin 4 → Fin 7)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact h i j
    · rfl
    · rfl
  rw [h1, Matrix.det_fromBlocks_zero₁₂]

theorem b15_det4 (a b c d e f g h i j k l m n o p : ℝ) :
    Matrix.det !![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] =
      a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n)) -
      b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m)) +
      c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m)) -
      d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

def b15_D3 (s t l : E →L[ℝ] ℝ) : ℝ :=
  s (ee 0) * (t (ee 1) * l (ee 2) - t (ee 2) * l (ee 1)) -
  s (ee 1) * (t (ee 0) * l (ee 2) - t (ee 2) * l (ee 0)) +
  s (ee 2) * (t (ee 0) * l (ee 1) - t (ee 1) * l (ee 0))

def b15_D4 (p q r m : E →L[ℝ] ℝ) : ℝ :=
  p (ee 3) * (q (ee 4) * (r (ee 5) * m (ee 6) - r (ee 6) * m (ee 5)) -
    q (ee 5) * (r (ee 4) * m (ee 6) - r (ee 6) * m (ee 4)) +
    q (ee 6) * (r (ee 4) * m (ee 5) - r (ee 5) * m (ee 4))) -
  p (ee 4) * (q (ee 3) * (r (ee 5) * m (ee 6) - r (ee 6) * m (ee 5)) -
    q (ee 5) * (r (ee 3) * m (ee 6) - r (ee 6) * m (ee 3)) +
    q (ee 6) * (r (ee 3) * m (ee 5) - r (ee 5) * m (ee 3))) +
  p (ee 5) * (q (ee 3) * (r (ee 4) * m (ee 6) - r (ee 6) * m (ee 4)) -
    q (ee 4) * (r (ee 3) * m (ee 6) - r (ee 6) * m (ee 3)) +
    q (ee 6) * (r (ee 3) * m (ee 4) - r (ee 4) * m (ee 3))) -
  p (ee 6) * (q (ee 3) * (r (ee 4) * m (ee 5) - r (ee 5) * m (ee 4)) -
    q (ee 4) * (r (ee 3) * m (ee 5) - r (ee 5) * m (ee 3)) +
    q (ee 5) * (r (ee 3) * m (ee 4) - r (ee 4) * m (ee 3)))

def b15_up (s : E →L[ℝ] ℝ) : Prop := ∀ v : E, v 0 = 0 → v 1 = 0 → v 2 = 0 → s v = 0

theorem b15_ee (i j : Fin 7) : ee i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

theorem b15_up_ee {s : E →L[ℝ] ℝ} (hs : b15_up s) (j : Fin 4) :
    s (ee (Fin.natAdd 3 j : Fin 7)) = 0 := by
  refine hs _ ?_ ?_ ?_ <;> rw [b15_ee] <;> refine if_neg ?_ <;> revert j <;> decide

theorem b15_perm (f g : Fin 7 → E →L[ℝ] ℝ) (τ : Equiv.Perm (Fin 7)) (hs : Equiv.Perm.sign τ = -1)
    (h : ∀ i, f (τ i) = g i) :
    Matrix.det (Matrix.of fun i j => f i (ee j)) = -Matrix.det (Matrix.of fun i j => g i (ee j)) := by
  have h1 := Matrix.det_permute τ (Matrix.of fun i j => f i (ee j))
  have h2 : (Matrix.of fun i j => f i (ee j)).submatrix τ id = Matrix.of fun i j => g i (ee j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, h]
  rw [h2, hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
  rw [h1, neg_neg]

theorem b15_det (p q r s t l m : E →L[ℝ] ℝ) (hs : b15_up s) (ht : b15_up t) (hl : b15_up l) :
    Matrix.det (Matrix.of fun i j => (![p, q, r, s, t, l, m] i) (ee j)) =
      -(b15_D3 s t l * b15_D4 p q r m) := by
  refine (b15_perm ![p, q, r, s, t, l, m] ![s, t, l, p, q, r, m]
    (Equiv.swap (0 : Fin 7) 3 * Equiv.swap (1 : Fin 7) 4 * Equiv.swap (2 : Fin 7) 5) (by decide)
    fun i => ?_).trans ?_
  · fin_cases i <;> rfl
  rw [b15_split7]
  · have h5 : (Matrix.of fun i j => (![s, t, l, p, q, r, m] i) (ee j)).submatrix
        (Fin.castAdd 4 : Fin 3 → Fin 7) (Fin.castAdd 4) =
        !![s (ee 0), s (ee 1), s (ee 2); t (ee 0), t (ee 1), t (ee 2);
          l (ee 0), l (ee 1), l (ee 2)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have h6 : (Matrix.of fun i j => (![s, t, l, p, q, r, m] i) (ee j)).submatrix
        (Fin.natAdd 3 : Fin 4 → Fin 7) (Fin.natAdd 3) =
        !![p (ee 3), p (ee 4), p (ee 5), p (ee 6); q (ee 3), q (ee 4), q (ee 5), q (ee 6);
          r (ee 3), r (ee 4), r (ee 5), r (ee 6); m (ee 3), m (ee 4), m (ee 5), m (ee 6)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h5, h6, b15_det4, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val, b15_D3, b15_D4]
    ring
  · intro i j
    fin_cases i
    · exact b15_up_ee hs j
    · exact b15_up_ee ht j
    · exact b15_up_ee hl j

theorem b15_add2 (σ : Fm E 1) (a a' b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp σ (a + a') b l m = Tp σ a b l m + Tp σ a' b l m := by
  simp only [Tp, ContinuousAlternatingMap.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem b15_smul2 (c : ℝ) (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp σ (c • a) b l m = c * Tp σ a b l m := by
  simp only [Tp, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem b15_add3 (σ : Fm E 1) (a b b' : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp σ a (b + b') l m = Tp σ a b l m + Tp σ a b' l m := by
  rw [Tp_symm, b15_add2, Tp_symm σ b, Tp_symm σ b']

theorem b15_smul3 (c : ℝ) (σ : Fm E 1) (a b : Fm E 2) (l m : E →L[ℝ] ℝ) :
    Tp σ a (c • b) l m = c * Tp σ a b l m := by
  rw [Tp_symm, b15_smul2, Tp_symm]

theorem b15_sq (i : Fin 7) (z : E) : HasFDerivAt (fun z : E => z i ^ 2) ((2 * z i) • dx i) z := by
  have h := (ContinuousLinearMap.hasFDerivAt (dx i : E →L[ℝ] ℝ) (x := z)).pow 2
  refine HasFDerivAt.congr_fderiv (f := fun z : E => z i ^ 2) h ?_
  congr 1
  rw [nsmul_eq_mul]
  exact congrArg (fun x : ℝ => 2 * x) (pow_one (z i))

theorem b15_N1 (z v : E) : fderiv ℝ N1 z v = 2 * z 0 * v 0 + 2 * z 1 * v 1 + 2 * z 2 * v 2 := by
  have h : HasFDerivAt N1 ((2 * z 0) • dx 0 + (2 * z 1) • dx 1 + (2 * z 2) • dx 2) z :=
    ((b15_sq 0 z).add (b15_sq 1 z)).add (b15_sq 2 z)
  rw [h.fderiv]
  rfl

theorem b15_N2 (z v : E) : fderiv ℝ N2 z v =
    2 * z 3 * v 3 + 2 * z 4 * v 4 + 2 * z 5 * v 5 + 2 * z 6 * v 6 := by
  have h : HasFDerivAt N2
      ((2 * z 3) • dx 3 + (2 * z 4) • dx 4 + (2 * z 5) • dx 5 + (2 * z 6) • dx 6) z :=
    (((b15_sq 3 z).add (b15_sq 4 z)).add (b15_sq 5 z)).add (b15_sq 6 z)
  rw [h.fderiv]
  rfl

theorem b15_P (z v : E) : fderiv ℝ P z v = P v := by
  have h1 : P = ⇑(ContinuousLinearMap.pi ![dx 0, dx 1, dx 2] : E →L[ℝ] R3) := by
    ext z i
    fin_cases i <;> rfl
  rw [h1, ContinuousLinearMap.fderiv]

theorem b15_om (z : E) : om z = ((√(N1 z))⁻¹ ^ 3) •
    (z 0 • wdg (dx 1) (dx 2) + z 1 • wdg (dx 2) (dx 0) + z 2 • wdg (dx 0) (dx 1)) := by
  ext v
  have h : om z v = om3 (P z) fun i => P (v i) := by
    rw [om, pl, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext1 i
    exact b15_P z (v i)
  rw [h, om3]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, wdg_apply]
  rfl

theorem b15_const {f : E → ℝ} {z v : E} (h : ∀ t : ℝ, f (z + t • v) = f z) :
    fderiv ℝ f z v = 0 := by
  by_cases hf : DifferentiableAt ℝ f z
  · rw [← hf.lineDeriv_eq_fderiv, lineDeriv]
    simp only [h, deriv_const]
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

theorem b15_up_f (i : Fin 7) (hi : i = 0 ∨ i = 1 ∨ i = 2) (z : E) :
    b15_up (fderiv ℝ (fun z : E => -2 * z i / √(N1 z)) z) := by
  intro v h0 h1 h2
  refine b15_const fun t => ?_
  have h3 : ∀ j : Fin 7, v j = 0 → (z + t • v) j = z j := fun j hj => by
    rw [Pi.add_apply, Pi.smul_apply, hj, smul_zero, add_zero]
  have h4 : N1 (z + t • v) = N1 z := by
    rw [N1, N1, h3 0 h0, h3 1 h1, h3 2 h2]
  have h5 : (z + t • v) i = z i := by
    rcases hi with rfl | rfl | rfl
    · exact h3 0 h0
    · exact h3 1 h1
    · exact h3 2 h2
  simp only [h4, h5]

theorem b15_up_N1 (z : E) : b15_up (fderiv ℝ N1 z) := fun v h0 h1 h2 => by
  rw [b15_N1, h0, h1, h2]
  ring

theorem b15_up0 : b15_up (dx 0) := fun _ h _ _ => h

theorem b15_up1 : b15_up (dx 1) := fun _ _ h _ => h

theorem b15_up2 : b15_up (dx 2) := fun _ _ _ h => h

theorem b15_Tp (z : E) (p q r m : E →L[ℝ] ℝ) :
    Tp (cv p) (wdg q r) (om z) (fderiv ℝ N1 z) m =
      -8 * (√(N1 z))⁻¹ ^ 3 * N1 z * b15_D4 p q r m := by
  have h : ∀ i j : Fin 7, dx i (ee j) = if i = j then (1 : ℝ) else 0 := fun i j => b15_ee j i
  rw [b15_om, b15_smul3, b15_add3, b15_add3, b15_smul3, b15_smul3, b15_smul3, Tp_det, Tp_det, Tp_det,
    b15_det _ _ _ _ _ _ _ b15_up1 b15_up2 (b15_up_N1 z),
    b15_det _ _ _ _ _ _ _ b15_up2 b15_up0 (b15_up_N1 z),
    b15_det _ _ _ _ _ _ _ b15_up0 b15_up1 (b15_up_N1 z)]
  generalize b15_D4 p q r m = D
  generalize (√(N1 z))⁻¹ ^ 3 = k
  simp only [b15_D3, h, b15_N1, b15_ee, N1, Fin.reduceEq, if_true, if_false]
  ring

theorem b15_D4_up (p q r m : E →L[ℝ] ℝ) (hq : b15_up q) : b15_D4 p q r m = 0 := by
  have h3 : q (ee 3) = 0 := b15_up_ee hq 0
  have h4 : q (ee 4) = 0 := b15_up_ee hq 1
  have h5 : q (ee 5) = 0 := b15_up_ee hq 2
  have h6 : q (ee 6) = 0 := b15_up_ee hq 3
  rw [b15_D4, h3, h4, h5, h6]
  ring

theorem b15_D4_smul (c : ℝ) (p q r m : E →L[ℝ] ℝ) :
    b15_D4 (c • p) q r m = c * b15_D4 p q r m := by
  simp only [b15_D4, _root_.smul_apply, smul_eq_mul]
  ring

theorem b15_th0 (z v : E) : th0 z v = z 3 * v 4 - z 4 * v 3 - z 5 * v 6 + z 6 * v 5 := rfl

theorem b15_th1 (z v : E) : th1 z v = z 3 * v 5 - z 5 * v 3 - z 6 * v 4 + z 4 * v 6 := rfl

theorem b15_th2 (z v : E) : th2 z v = z 3 * v 6 - z 6 * v 3 - z 4 * v 5 + z 5 * v 4 := rfl

theorem b15_key (z : E) :
    z 0 * b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th1 z) (th2 z) (fderiv ℝ N2 z) +
    z 1 * b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th2 z) (th0 z) (fderiv ℝ N2 z) +
    z 2 * b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th0 z) (th1 z) (fderiv ℝ N2 z) =
      -2 * N1 z * N2 z ^ 2 := by
  simp only [b15_D4, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    b15_th0, b15_th1, b15_th2, b15_N2, b15_ee, Fin.reduceEq, if_true, if_false, mul_one, mul_zero,
    add_zero, zero_add, sub_zero, zero_sub]
  rw [N1, N2]
  ring

theorem Tp_sig0 : ∀ z ∈ W, Tp (sig0 z) (extDeriv sig0 z) (om z) (fderiv ℝ N1 z) (fderiv ℝ N2 z)
    = -128 / (√(N1 z) * N2 z) := by
  intro z hz
  have h1 : √(N1 z) ≠ 0 := (Real.sqrt_pos.2 hz.1).ne'
  have h2 : √(N1 z) ^ 2 = N1 z := Real.sq_sqrt hz.1.le
  have h3 : N2 z ≠ 0 := hz.2.ne'
  have h4 := b15_key z
  rw [dsig0 z hz, sig0, b15_add2, b15_add2, b15_add2, b15_smul2, b15_add2, b15_add2, b15_smul2,
    b15_smul2, b15_smul2]
  simp only [b15_Tp]
  rw [b15_D4_up _ _ _ _ (b15_up_f 0 (Or.inl rfl) z),
    b15_D4_up _ _ _ _ (b15_up_f 1 (Or.inr (Or.inl rfl)) z),
    b15_D4_up _ _ _ _ (b15_up_f 2 (Or.inr (Or.inr rfl)) z), b15_D4_smul, b15_D4_smul, b15_D4_smul]
  generalize b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th1 z) (th2 z) (fderiv ℝ N2 z) = A
    at h4 ⊢
  generalize b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th2 z) (th0 z) (fderiv ℝ N2 z) = B
    at h4 ⊢
  generalize b15_D4 (z 0 • th0 z + z 1 • th1 z + z 2 • th2 z) (th0 z) (th1 z) (fderiv ℝ N2 z) = C
    at h4 ⊢
  generalize √(N1 z) = r at h1 h2 ⊢
  rw [← h2] at h4 ⊢
  generalize N2 z = n at h3 h4 ⊢
  trans 64 / (r ^ 3 * n ^ 3) * (z 0 * A + z 1 * B + z 2 * C)
  · field_simp
    ring
  · rw [h4]
    field_simp
    ring

theorem T_sig0 : T sig0 (extDeriv sig0) om ≠ 0 := by
  have hd : ∀ z ∈ W, dens sig0 (extDeriv sig0) om z = -(wt z * (128 / (√(N1 z) * N2 z))) :=
    fun z hz => by
      rw [dens, Tp_sig0 z hz]
      ring
  have hw : ∀ z, 0 ≤ wt z := fun z => mul_nonneg psi.nonneg psi.nonneg
  have h0 : ∀ z ∈ W, 0 < 128 / (√(N1 z) * N2 z) := fun z hz =>
    div_pos (by norm_num) (mul_pos (Real.sqrt_pos.2 hz.1) hz.2)
  have hi : Integrable (dens sig0 (extDeriv sig0) om) :=
    T_int sig0_smooth (cl_d sig0_smooth).1 (cl_om P_smooth.contDiffOn fun _ hz => P_ne hz).1
  have hn : 0 ≤ fun z => -dens sig0 (extDeriv sig0) om z := fun z => by
    by_cases hz : z ∈ W
    · simp only [hd z hz, neg_neg]
      exact mul_nonneg (hw z) (h0 z hz).le
    · simp only [dens, wt_off hz, zero_mul, neg_zero]
      exact le_rfl
  have hU : IsOpen {z : E | N1 z ∈ Metric.ball 1 psi.rOut ∧ N2 z ∈ Metric.ball 1 psi.rOut} :=
    (Metric.isOpen_ball.preimage cont_N1).inter (Metric.isOpen_ball.preimage cont_N2)
  have hne : {z : E | N1 z ∈ Metric.ball 1 psi.rOut ∧ N2 z ∈ Metric.ball 1 psi.rOut}.Nonempty := by
    refine ⟨![1, 0, 0, 1, 0, 0, 0], ?_, ?_⟩
    · have h : N1 ![1, 0, 0, 1, 0, 0, 0] = 1 := by simp [N1]
      rw [h]
      exact Metric.mem_ball_self psi.rOut_pos
    · have h : N2 ![1, 0, 0, 1, 0, 0, 0] = 1 := by simp [N2]
      rw [h]
      exact Metric.mem_ball_self psi.rOut_pos
  have hs : {z : E | N1 z ∈ Metric.ball 1 psi.rOut ∧ N2 z ∈ Metric.ball 1 psi.rOut} ⊆
      Function.support fun z => -dens sig0 (extDeriv sig0) om z := fun z hz => by
    have hp : 0 < wt z := mul_pos (psi.pos_of_mem_ball hz.1) (psi.pos_of_mem_ball hz.2)
    have hz' : z ∈ W := by
      by_contra hc
      rw [wt_off hc] at hp
      exact lt_irrefl _ hp
    rw [Function.mem_support, hd z hz', neg_neg]
    exact (mul_pos hp (h0 z hz')).ne'
  have hpos : 0 < ∫ z, -dens sig0 (extDeriv sig0) om z :=
    (integral_pos_iff_support_of_nonneg hn hi.neg).2 ((hU.measure_pos volume hne).trans_le
      (measure_mono hs))
  rw [integral_neg] at hpos
  exact (neg_pos.1 hpos).ne

theorem T_swap {σ σ' : E → Fm E 1} (hσ : Sm σ) (hσ' : Sm σ') {b : E → Fm E 2} (hb : Cl b)
    (h : EqOn (extDeriv σ) (extDeriv σ') W) : T σ (extDeriv σ) b = T σ' (extDeriv σ') b := by
  rw [T_congr (fun _ _ => rfl) h (fun _ _ => rfl), T_stokes hσ hσ' hb,
    T_congr (fun _ _ => rfl) h (fun _ _ => rfl)]

theorem cl_om0 : Cl om := cl_om P_smooth.contDiffOn fun _ hz => P_ne hz

theorem leg {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W)) (h0 : ∀ p ∈ univ ×ˢ W, Φ p ≠ 0)
    {σ₀ σ₁ : E → Fm E 1} (hσ₀ : Sm σ₀) (hσ₁ : Sm σ₁)
    (hd₀ : ∀ z ∈ W, pl (fun z => Φ (0, z)) om3 z = om z + extDeriv σ₀ z)
    (hd₁ : ∀ z ∈ W, pl (fun z => Φ (1, z)) om3 z = om z + extDeriv σ₁ z) :
    T σ₀ (extDeriv σ₀) om = T σ₁ (extDeriv σ₁) om := by
  obtain ⟨S, hS, hS0, hSd, hSc⟩ := leg_path hΦ h0 hσ₀ hd₀
  have hSs : ∀ s : ℝ, Sm fun z => S (s, z) := fun s =>
    hS.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩
  have key : ∀ s : ℝ, HasDerivAt
      (fun s => T (fun z => S (s, z)) (extDeriv fun z => S (s, z)) om) 0 s := by
    intro s
    obtain ⟨hb, hder⟩ := T_deriv hS cl_om0.1 s
    refine hder.congr_deriv ?_
    rw [T_stokes (hSs s) hb cl_om0]
    have e1 : T (fun z => deriv (fun s => S (s, z)) s) (pl (fun z => Φ (s, z)) om3) om = 0 := by
      unfold T
      rw [← integral_zero E ℝ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ W
      · obtain ⟨ξ, hξ⟩ := hSc s z hz
        simp only [dens, pl]
        rw [Tp_contract _ ξ _ _ hξ, mul_zero]
      · simp [dens, wt_off hz]
    have e2 : T (fun z => deriv (fun s => S (s, z)) s) (pl (fun z => Φ (s, z)) om3) om =
        T (fun z => deriv (fun s => S (s, z)) s) om om
          + T (fun z => deriv (fun s => S (s, z)) s) (extDeriv fun z => S (s, z)) om := by
      rw [← T_add2 hb cl_om0.1 (cl_d (hSs s)).1 cl_om0.1]
      exact T_congr (fun _ _ => rfl) (fun z hz => hSd s z hz) fun _ _ => rfl
    have e3 : T (fun z => deriv (fun s => S (s, z)) s) om om = 0 := T_om _
    linarith
  have hc := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
    (fun s => (key s).deriv) 0 1
  have h0' : T σ₀ (extDeriv σ₀) om = T (fun z => S (0, z)) (extDeriv fun z => S (0, z)) om :=
    T_congr (fun z hz => (hS0 z hz).symm)
      (extDeriv_congr W_open fun z hz => (hS0 z hz).symm) fun _ _ => rfl
  rw [h0', hc]
  exact T_swap (hSs 1) hσ₁ cl_om0 fun z hz =>
    add_left_cancel ((hSd 1 z hz).symm.trans (hd₁ z hz))

theorem sm_G {k : ℕ} {G : E → E} (hG : Gd G) {b : E → Fm E k} (hb : Sm b) : Sm (pl G b) :=
  sm_pl hG.sm (fun _ hz => hG.mem hz) hb

theorem d_G {k : ℕ} {G : E → E} (hG : Gd G) {b : E → Fm E k} (hb : Sm b) :
    EqOn (extDeriv (pl G b)) (pl G (extDeriv b)) W := fun _ hz =>
  pl_d W_open hG.sm (fun _ hz => hG.mem hz) hb hz

theorem pl_om {G : E → E} (hG : Gd G) : EqOn (pl G om) (pl (P ∘ G) om3) W := fun _ hz =>
  (pl_comp om3 (P_smooth.differentiable (by simp) _) (dAt hG.sm hz)).symm

theorem sq0 {σ : E → Fm E 1} {G : E → E} (hG : Gd G) : T σ (pl G om) (pl G om) = 0 := by
  rw [T_congr (fun _ _ => rfl) (pl_om hG) (pl_om hG), T_sq]

theorem expand {σ : E → Fm E 1} {x y w : E → Fm E 2} (hσ : Sm σ) (hx : Sm x)
    (hy : Sm y) (h : ∀ z ∈ W, w z = x z + y z) :
    T σ w w = T σ x x + 2 * T σ y x + T σ y y := by
  have hxy : Sm fun z => x z + y z := hx.add hy
  rw [T_congr (fun _ _ => rfl) h h, T_add2 hσ hx hy hxy, T_symm σ x, T_symm σ y,
    T_add2 hσ hx hy hx, T_add2 hσ hx hy hy, T_symm σ x y]
  ring

theorem pl_add {k : ℕ} {G : E → E} (x y : E → Fm E k) (z : E) :
    pl G (fun z => x z + y z) z = pl G x z + pl G y z := by
  ext v
  rfl

theorem pl_eqOn {k : ℕ} {G : E → E} (hG : Gd G) {x y : E → Fm E k} (h : EqOn x y W) :
    EqOn (pl G x) (pl G y) W := fun z hz => by
  simp only [pl, h (hG.mem hz)]

theorem pl_pl {k : ℕ} {G : E → E} (hG : Gd G) (b : E → Fm E k) :
    EqOn (pl (G ∘ G) b) (pl G (pl G b)) W := fun _ hz =>
  pl_comp b (dAt hG.sm (hG.mem hz)) (dAt hG.sm hz)

theorem T_DD {G : E → E} (hG : Df G) (σ : E → Fm E 1) (a b : E → Fm E 2) :
    T (pl (G ∘ G) σ) (pl (G ∘ G) a) (pl (G ∘ G) b) = T σ a b := by
  obtain ⟨ε, h1, -, h⟩ := T_D hG
  rw [T_congr (pl_pl hG.toGd σ) (pl_pl hG.toGd a) (pl_pl hG.toGd b), h, h, ← mul_assoc, h1, one_mul]

theorem T_DF (σ : E → Fm E 1) (a b : E → Fm E 2) : T (pl F σ) (pl F a) (pl F b) = T σ a b := by
  obtain ⟨ε, h1, h2, h⟩ := T_D F_df
  obtain ⟨z, hz, hd⟩ := F_det
  have h3 := (pos_iff_pos_of_mul_pos (h2 z hz)).2 hd
  have : ε = 1 := by nlinarith
  rw [h, this, one_mul]

theorem T_sig2 : ∃ σ₂ : E → Fm E 1, Sm σ₂ ∧ (∀ z ∈ W, pl (F ∘ F) om z = om z + extDeriv σ₂ z) ∧
    T σ₂ (extDeriv σ₂) om ≠ 0 := by
  have hF := F_df.toGd
  have sx := sig0_smooth
  have sy : Sm (pl F sig0) := sm_G hF sx
  have sdx := cl_d sx
  have sdy := cl_d sy
  have so := cl_om0
  have h1 : ∀ z ∈ W, pl F om z = om z + extDeriv sig0 z := F_om
  have h2 : EqOn (pl F (extDeriv sig0)) (extDeriv (pl F sig0)) W := (d_G hF sx).symm
  have h3 : ∀ z ∈ W, pl (F ∘ F) om z = pl F om z + extDeriv (pl F sig0) z := fun z hz => by
    rw [pl_pl hF om hz, pl_eqOn hF h1 hz, pl_add, h2 hz]
  have h4 : ∀ z ∈ W, extDeriv (fun z => sig0 z + pl F sig0 z) z
      = extDeriv sig0 z + extDeriv (pl F sig0) z := fun z hz =>
    extDeriv_fun_add (dAt sx hz) (dAt sy hz)
  refine ⟨fun z => sig0 z + pl F sig0 z, sx.add sy, fun z hz => ?_, ?_⟩
  · rw [h3 z hz, h1 z hz, h4 z hz, add_assoc]
  have q1 : T (pl F sig0) (extDeriv (pl F sig0)) (pl F om) = T sig0 (extDeriv sig0) om := by
    rw [← T_DF sig0, T_congr (fun _ _ => rfl) h2 (fun _ _ => rfl)]
  have q2 : T (pl F sig0) (extDeriv (pl F sig0)) (pl F om)
      = T (pl F sig0) (extDeriv (pl F sig0)) om
        + T (pl F sig0) (extDeriv (pl F sig0)) (extDeriv sig0) := by
    rw [T_symm, T_congr (fun _ _ => rfl) h1 (fun _ _ => rfl), T_add2 sy so.1 sdx.1 sdy.1,
      T_symm _ om, T_symm _ (extDeriv sig0)]
  have q3 := expand sy so.1 sdx.1 h1
  rw [sq0 hF, T_om] at q3
  have q4 := expand sx (sm_G hF so.1) sdy.1 h3
  rw [sq0 (hF.comp hF), sq0 hF] at q4
  have q5 : T sig0 (extDeriv (pl F sig0)) (pl F om)
      = T sig0 (extDeriv (pl F sig0)) om + T sig0 (extDeriv (pl F sig0)) (extDeriv sig0) := by
    rw [T_symm, T_congr (fun _ _ => rfl) h1 (fun _ _ => rfl), T_add2 sx so.1 sdx.1 sdy.1,
      T_symm _ om, T_symm _ (extDeriv sig0)]
  have s1 := T_stokes sx sy so
  have s2 := T_stokes sx sy sdx
  have s3 := T_stokes sx sy sdy
  have s4 := T_symm (pl F sig0) (extDeriv sig0) (extDeriv (pl F sig0))
  have t1 : T (fun z => sig0 z + pl F sig0 z) (extDeriv fun z => sig0 z + pl F sig0 z) om
      = 2 * T sig0 (extDeriv sig0) om := by
    rw [T_congr (fun _ _ => rfl) h4 (fun _ _ => rfl), T_add2 (sx.add sy) sdx.1 sdy.1 so.1,
      T_add1 sx sy sdx.1 so.1, T_add1 sx sy sdy.1 so.1]
    linarith
  rw [t1]
  exact mul_ne_zero two_ne_zero T_sig0

theorem om_not_ex : ¬ Ex om := by
  rintro ⟨τ, hτ, hd⟩
  have so := cl_om0
  have sdx := cl_d sig0_smooth
  have q := expand hτ so.1 sdx.1 F_om
  rw [sq0 F_df.toGd, T_om] at q
  have q1 : T sig0 (extDeriv sig0) om = T τ (extDeriv sig0) (extDeriv sig0) := by
    rw [← T_stokes sig0_smooth hτ sdx, T_symm]
    exact T_congr (fun _ _ => rfl) (fun z hz => (hd z hz).symm) fun _ _ => rfl
  have q2 : T τ (extDeriv sig0) om = 0 := by
    rw [← T_stokes sig0_smooth hτ so, T_congr (fun _ _ => rfl) hd fun _ _ => rfl]
    exact T_om _
  exact T_sig0 (by linarith)

theorem no_inv {G : E → E} (hG : Df G) {ρ : E → Fm E 1} (hρ : Sm ρ)
    (hinv : ∀ z ∈ W, pl (G ∘ G) (fun z => om z + extDeriv ρ z) z = om z + extDeriv ρ z)
    {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W)) (h0 : ∀ p ∈ univ ×ˢ W, Φ p ≠ 0)
    (e0 : ∀ z ∈ W, pl (fun z => Φ (0, z)) om3 z = pl (F ∘ F) om z)
    (e1 : ∀ z ∈ W, pl (fun z => Φ (1, z)) om3 z = pl (G ∘ G) om z) : False := by
  have hg : Gd (G ∘ G) := hG.toGd.comp hG.toGd
  have so := cl_om0
  have sρ' : Sm (pl (G ∘ G) ρ) := sm_G hg hρ
  have sσ : Sm fun z => ρ z - pl (G ∘ G) ρ z := hρ.sub sρ'
  have sdρ := cl_d hρ
  have sdσ := cl_d sσ
  have ca : Cl fun z => om z + extDeriv ρ z := by
    refine ⟨so.1.add sdρ.1, fun z hz => ?_⟩
    rw [extDeriv_fun_add (dAt so.1 hz) (dAt sdρ.1 hz), so.2 z hz, sdρ.2 z hz, add_zero]
  have h1 : ∀ z ∈ W, pl (G ∘ G) om z = om z + extDeriv (fun z => ρ z - pl (G ∘ G) ρ z) z := by
    intro z hz
    have := hinv z hz
    rw [pl_add, ← d_G hg hρ hz] at this
    rw [extDeriv_sub' (dAt hρ hz) (dAt sρ' hz), eq_sub_of_add_eq this]
    abel
  obtain ⟨σ₂, s2, hd2, hne⟩ := T_sig2
  rw [leg hΦ h0 s2 sσ (fun z hz => (e0 z hz).trans (hd2 z hz))
    fun z hz => (e1 z hz).trans (h1 z hz)] at hne
  apply hne
  have hsum : EqOn ρ (fun z => (ρ z - pl (G ∘ G) ρ z) + pl (G ∘ G) ρ z) W := fun z _ => by simp
  have split : ∀ {a b : E → Fm E 2}, Sm a → Sm b →
      T ρ a b = T (fun z => ρ z - pl (G ∘ G) ρ z) a b + T (pl (G ∘ G) ρ) a b := by
    intro a b ha hb
    rw [T_congr hsum (fun _ _ => rfl) (fun _ _ => rfl), T_add1 sσ sρ' ha hb]
  set σ : E → Fm E 1 := fun z => ρ z - pl (G ∘ G) ρ z with hσdef
  set α : E → Fm E 2 := fun z => om z + extDeriv ρ z with hαdef
  have x1 : T (pl (G ∘ G) ρ) α α = T ρ α α := by
    rw [← T_DD hG ρ α α]
    exact T_congr (fun _ _ => rfl) (fun z hz => (hinv z hz).symm) fun z hz => (hinv z hz).symm
  have x2 : T (pl (G ∘ G) ρ) α (pl (G ∘ G) om) = T ρ α om := by
    rw [← T_DD hG ρ α om]
    exact T_congr (fun _ _ => rfl) (fun z hz => (hinv z hz).symm) fun _ _ => rfl
  have x3 : T (pl (G ∘ G) ρ) α (pl (G ∘ G) om)
      = T (pl (G ∘ G) ρ) α om + T (pl (G ∘ G) ρ) α (extDeriv σ) := by
    rw [T_symm, T_congr (fun _ _ => rfl) h1 (fun _ _ => rfl), T_add2 sρ' so.1 sdσ.1 ca.1,
      T_symm _ om, T_symm _ (extDeriv σ)]
  have y1 := split ca.1 ca.1
  have y2 := split ca.1 so.1
  have y3 := split ca.1 sdσ.1
  have y4 : T ρ α (extDeriv σ) = T σ (extDeriv ρ) α := by
    rw [T_symm, T_stokes hρ sσ ca]
  have y5 : T σ α α = T σ om α + T σ (extDeriv ρ) α := T_add2 sσ so.1 sdρ.1 ca.1
  have y6 : T σ α om = T σ om om + T σ (extDeriv ρ) om := T_add2 sσ so.1 sdρ.1 so.1
  have y7 : T σ α (extDeriv σ) = T σ om (extDeriv σ) + T σ (extDeriv ρ) (extDeriv σ) :=
    T_add2 sσ so.1 sdρ.1 sdσ.1
  have y8 : T σ om om = 0 := T_om σ
  have y9 := T_stokes sσ hρ so
  have y10 := T_stokes sσ hρ sdσ
  have y11 := expand hρ so.1 sdσ.1 h1
  rw [sq0 hg, T_om] at y11
  have y12 := T_symm σ om α
  have y13 := T_symm σ om (extDeriv σ)
  linarith

theorem ex_smul {k : ℕ} {a : E → Fm E (k + 1)} {ρ : E → Fm E k} (hρ : Sm ρ) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ z ∈ W, extDeriv ρ z = c • a z) : Ex a := by
  refine ⟨c⁻¹ • ρ, contDiffOn_const.smul hρ, fun z hz => ?_⟩
  rw [extDeriv_smul, h z hz, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem core {a : E → Fm E 2} (ha : Cl a) {G : E → E} (hG : Df G) (hGa : ∀ z ∈ W, pl G a z = a z)
    {Φ : ℝ × E → R3} (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ W)) (h0 : ∀ p ∈ univ ×ˢ W, Φ p ≠ 0)
    (e0 : ∀ z ∈ W, pl (fun z => Φ (0, z)) om3 z = pl (F ∘ F) om z)
    (e1 : ∀ z ∈ W, pl (fun z => Φ (1, z)) om3 z = pl (G ∘ G) om z) : Ex a := by
  obtain ⟨s, t, hst, ρ, hρ, hd⟩ := decomp ha cl_om0
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by simpa [hs] using hst
    exact absurd (ex_smul hρ ht fun z hz => by rw [hd z hz, hs, zero_smul, zero_add]) om_not_ex
  by_cases ht : t = 0
  · exact ex_smul hρ hs fun z hz => by rw [hd z hz, ht, zero_smul, add_zero]
  exfalso
  have hsm : Sm ((-t⁻¹) • ρ) := contDiffOn_const.smul hρ
  have hα : ∀ z ∈ W, om z + extDeriv ((-t⁻¹) • ρ) z = (-t⁻¹ * s) • a z := by
    intro z hz
    rw [extDeriv_smul, hd z hz, smul_add, smul_smul, smul_smul, neg_mul t⁻¹ t,
      inv_mul_cancel₀ ht, neg_one_smul]
    abel
  refine no_inv hG hsm (fun z hz => ?_) hΦ h0 e0 e1
  rw [pl_eqOn (hG.toGd.comp hG.toGd) hα hz, hα z hz]
  have h2 : pl (G ∘ G) a z = a z := by
    rw [pl_pl hG.toGd a hz, pl_eqOn hG.toGd hGa hz, hGa z hz]
  rw [← h2]
  ext v
  simp [pl]

theorem P_nrm (z : E) : P (nrm z) = (√(N1 z))⁻¹ • P z := by
  ext i
  fin_cases i <;> simp [P, nrm, div_eq_inv_mul]

theorem inv_sqrt_smooth : ContDiffOn ℝ ∞ (fun z : E => (√(N1 z))⁻¹) W := by
  have hN : ContDiff ℝ ∞ N1 := by unfold N1; fun_prop
  exact ((hN.contDiffOn.sqrt fun z hz => hz.1.ne').inv fun z hz => (Real.sqrt_pos.2 hz.1).ne')

theorem pl_nrm {G : E → E} (hG : Gd G) :
    ∀ z ∈ W, pl (fun z => P (nrm (G z))) om3 z = pl G om z := by
  intro z hz
  have e : EqOn (fun z => P (nrm (G z))) (fun z => (√(N1 z))⁻¹ • (P ∘ G) z) W := fun z hz => by
    simp only [P_nrm, hG.n1 z hz, Function.comp]
  rw [pl_congr e hz, om_scale (P_smooth.comp_contDiffOn hG.sm) (fun z hz => P_ne (hG.mem hz))
    inv_sqrt_smooth (fun z hz => inv_pos.2 (Real.sqrt_pos.2 hz.1)) z hz, pl_om hG hz]

theorem gd_id : Gd (id : E → E) := ⟨contDiffOn_id, fun _ _ => rfl, fun _ _ => rfl⟩

theorem om_nrm : ∀ z ∈ W, pl nrm om z = om z := by
  have hs : ContDiffOn ℝ ∞ nrm W := by
    have hN1 : ContDiff ℝ ∞ N1 := by unfold N1; fun_prop
    have hN2 : ContDiff ℝ ∞ N2 := by unfold N2; fun_prop
    have h1 : ContDiffOn ℝ ∞ (fun z : E => √(N1 z)) W := hN1.contDiffOn.sqrt fun z hz => hz.1.ne'
    have h2 : ContDiffOn ℝ ∞ (fun z : E => √(N2 z)) W := hN2.contDiffOn.sqrt fun z hz => hz.2.ne'
    have c : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun z : E => z i) W := fun i =>
      (contDiff_apply ℝ ℝ i).contDiffOn
    unfold nrm
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (c 0).div h1 fun z hz => (Real.sqrt_pos.2 hz.1).ne'
    · exact (c 1).div h1 fun z hz => (Real.sqrt_pos.2 hz.1).ne'
    · exact (c 2).div h1 fun z hz => (Real.sqrt_pos.2 hz.1).ne'
    · exact (c 3).div h2 fun z hz => (Real.sqrt_pos.2 hz.2).ne'
    · exact (c 4).div h2 fun z hz => (Real.sqrt_pos.2 hz.2).ne'
    · exact (c 5).div h2 fun z hz => (Real.sqrt_pos.2 hz.2).ne'
    · exact (c 6).div h2 fun z hz => (Real.sqrt_pos.2 hz.2).ne'
  intro z hz
  have e := pl_nrm gd_id z hz
  rw [om, ← pl_comp om3 (P_smooth.differentiable (by simp) _) (dAt hs hz)]
  have e2 : pl id om z = om z := by
    ext v
    simp [pl]
  exact e.trans e2

theorem down_exact {k : ℕ} {a : E → Fm E (k + 1)} (h : Ex a) : IsExactForm (down.{u} a) := by
  obtain ⟨ρ, hρ, hd⟩ := h
  refine ⟨down ρ, down_smooth hρ, fun x y hy => ?_⟩
  rw [← down_d hρ x y hy, down_congr fun z hz => (hd z hz).symm]

theorem up_exact {k : ℕ} {α : Form 5 Mf.{u} (k + 1)} (h : IsExactForm α) : Ex (up α) := by
  obtain ⟨β, hβ, hd⟩ := h
  exact ⟨up β, up_smooth hβ, fun z hz => (up_d hβ hd z hz).symm⟩

theorem main' : ¬ (type_of% @OMA.S_mo_474352.main.{u}) := by
  intro h
  obtain ⟨f, hf⟩ := to_diffeo.{u} F_df
  have hc : IsClosedForm (down.{u} om) := by
    refine ⟨down_smooth cl_om0.1, fun x y hy => ?_⟩
    rw [← down_d cl_om0.1 x y hy, down_congr (b' := fun _ => 0) fun z hz => cl_om0.2 z hz]
    ext v
    rfl
  have hne : ¬ IsExactForm (down.{u} om) := fun hex => by
    obtain ⟨ρ, hρ, hd⟩ := up_exact hex
    exact om_not_ex ⟨ρ, hρ, fun z hz => by rw [hd z hz, up_down om hz, om_nrm z hz]⟩
  have hex : IsExactForm (pullback f (down.{u} om) - (1 : ℝ) • down.{u} om) := by
    have e : pullback f (down.{u} om) - (1 : ℝ) • down.{u} om = down (extDeriv sig0) := by
      rw [pullback_down om f.contMDiff F_df.toGd hf, down_congr F_om, one_smul]
      funext m
      ext v
      exact add_sub_cancel_left _ _
    rw [e]
    exact down_exact ⟨sig0, sig0_smooth, fun _ _ => rfl⟩
  obtain ⟨α, hα, hαne, f₁, hhom, hinv⟩ := h 5 Mf.{u} f 2 1 ⟨down om, hc, hne, hex⟩
  obtain ⟨G, hG, hGr⟩ := of_diffeo f₁
  obtain ⟨Φ, hΦ, hΦ0, e0, e1⟩ := smooth_homotopy
    ((Diffeomorph.toC f).comp (Diffeomorph.toC f)) ((Diffeomorph.toC f₁).comp (Diffeomorph.toC f₁))
    (f.contMDiff.comp f.contMDiff) (f₁.contMDiff.comp f₁.contMDiff) (hhom.comp hhom)
  have hfr : ∀ z ∈ W, iota (f (ret z)) = nrm (F z) := fun z hz => by
    rw [hf, iota_ret hz, F_nrm z hz]
  have e0' : EqOn (fun z => Φ (0, z)) (fun z => P (nrm ((F ∘ F) z))) W := fun z hz => by
    have e : f (ret.{u} z) = ret (F z) := by
      rw [← ret_iota (f (ret z)), hfr z hz, ← iota_ret (F_df.toGd.mem hz), ret_iota]
    refine (e0 z hz).trans ?_
    change P (iota (f (f (ret z)))) = _
    rw [e, hfr _ (F_df.toGd.mem hz)]
    rfl
  have e1' : EqOn (fun z => Φ (1, z)) (fun z => P (nrm ((G ∘ G) z))) W := fun z hz => by
    refine (e1 z hz).trans ?_
    change P (iota (f₁ (f₁ (ret z)))) = _
    rw [← hGr z hz, ← hGr _ (hG.toGd.mem hz), iota_ret (hG.toGd.mem (hG.toGd.mem hz))]
    rfl
  have hEx : Ex (up α) := by
    refine core (up_closed hα) hG (fun z hz => ?_) hΦ hΦ0
      (fun z hz => (pl_congr e0' hz).trans (pl_nrm (F_df.toGd.comp F_df.toGd) z hz))
      fun z hz => (pl_congr e1' hz).trans (pl_nrm (hG.toGd.comp hG.toGd) z hz)
    rw [← up_pullback α f₁.contMDiff hG.toGd hGr hz, hinv, one_smul]
  exact hαne (down_up α ▸ down_exact hEx)

end

end Sk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474352.main) := Sk.main'
