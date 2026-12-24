import OMAStatements.S_mo_394442
import Mathlib
open scoped Manifold ContDiff
open ChartedSpace ComplexConjugate MeasureTheory Set OMA.S_mo_394442
noncomputable section
namespace OMA_Helpers

abbrev V := E 2
abbrev T := Fin 4 → AddCircle (1 : ℝ)
abbrev U := Set.Icc (0 : D 2) 1
def r : ℝ := Real.sqrt 2

-- The lattice is the inverse image of the integer lattice under this real shear.
set_option maxHeartbeats 1000000 in
def R : V ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => ![(x 0).re - r * (x 1).im, (x 0).im, (x 1).re, (x 1).im]
    invFun := fun y => ![⟨y 0 + r * y 3, y 1⟩, ⟨y 2, y 3⟩]
    left_inv := by intro x; ext i; fin_cases i <;> simp
    right_inv := by intro y; funext i; fin_cases i <;> simp
    map_add' := by intros; ext i; fin_cases i <;> simp; ring
    map_smul' := by intros; ext i; fin_cases i <;> simp [Complex.real_smul]; ring }

def P : V →+ T where
  toFun x i := ↑(R x i)
  map_zero' := by ext i; simp
  map_add' := by intros; ext i; simp

lemma pc : Continuous P := continuous_pi fun i =>
  (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i).comp R.continuous)

lemma ps : Function.Surjective P := by
  intro x
  choose y hy using fun i => QuotientAddGroup.mk_surjective (x i)
  refine ⟨R.symm y, ?_⟩
  funext i
  change (↑(R (R.symm y) i) : AddCircle (1:ℝ)) = x i
  rw [R.apply_symm_apply]
  exact hy i

lemma po : IsOpenMap P := by
  have H : IsOpenMap (Pi.map (fun _ : Fin 4 => fun x : ℝ => (x : AddCircle (1:ℝ)))) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  exact H.comp R.isOpenMap

def box (x : V) := {y : V | ∀ i, R y i ∈ Ioo (R x i - 1/4) (R x i + 3/4)}

lemma bo (x : V) : IsOpen (box x) := by
  unfold box
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).comp R.continuous)

lemma bi (x : V) : InjOn P (box x) := by
  intro y hy z hz h
  apply R.injective
  funext i
  have H (v) (hv : v ∈ box x) : R v i ∈ Ico (R x i - 1/4) (R x i - 1/4 + 1) :=
    ⟨(hv i).1.le, by linarith [(hv i).2]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (H y hy) (H z hz)).mp (congrFun h i)

def ch (x : V) : OpenPartialHomeomorph T V :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict (bi x).toPartialEquiv
    pc.continuousOn (po.domRestrict (bo x)) (bo x)).symm

instance charts : ChartedSpace V T where
  atlas := range ch
  chartAt x := ch (ps x).choose
  mem_chart_source x := by
    let y := (ps x).choose
    change x ∈ P '' box y
    exact ⟨y, fun i => by constructor <;> linarith, (ps x).choose_spec⟩
  chart_mem_atlas x := mem_range_self _

abbrev C := atlas V T
def atc (x : T) : C := ⟨chartAt V x, chart_mem_atlas V x⟩

lemma cp (c : C) : ⇑c.val.symm = P := by
  rcases c with ⟨c,⟨x,rfl⟩⟩
  rfl
open Filter Topology

-- Every change of coordinates is locally a translation.
lemma trans (c d : C) (x : V) (h : c.val.symm x ∈ d.val.source) :
    (d.val ∘ c.val.symm) =ᶠ[𝓝 x] fun y => y + (d.val (P x) - x) := by
  rw [cp] at h ⊢
  let a := d.val (P x) - x
  have ha : x + a ∈ d.val.target := by
    simpa [a] using d.val.map_source h
  have hz : P a = 0 := by
    unfold a
    have hl := d.val.left_inv h
    rw [cp] at hl
    rw [map_sub, hl, sub_self]
  filter_upwards [(continuous_id.add (continuous_const (y := a))).continuousAt
    (d.val.open_target.mem_nhds ha)] with y hy
  have he := d.val.right_inv (show y + a ∈ d.val.target from hy)
  rw [cp, map_add, hz, add_zero] at he
  exact he

lemma mani : IsManifold 𝓘(ℂ, V) ∞ T := by
  apply isManifold_of_contDiffOn
  intro c d hc hd x hx
  have ht := trans ⟨c,hc⟩ ⟨d,hd⟩ x hx.1.2
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq ht).contDiffWithinAt

lemma der (c d : C) (x : V) (h : c.val.symm x ∈ d.val.source) :
    fderiv ℝ (d.val ∘ c.val.symm) x = ContinuousLinearMap.id ℝ V :=
  ((hasFDerivAt_id x).add_const _ |>.congr_of_eventuallyEq (trans c d x h)).fderiv

-- In degree five every alternating form vanishes, so the empty pairing suffices.
lemma pol : ∃ k : ℕ, Polarizable 2 T k := by
  refine ⟨5, 0, Fin.elim0, fun _ _ => 0, by simp, ?_⟩
  intro B p w hw
  refine ⟨by simp [B], ?_⟩
  rintro ⟨t,ht⟩
  exfalso
  apply ht
  have he (c : atlas V T) (x : V) (v : Fin 5 → V) : w c x v = 0 := by
    apply (w c x).toAlternatingMap.map_linearDependent v
    intro hi
    have hh := hi.fintype_card_le_finrank
    rw [R.toLinearEquiv.finrank_eq] at hh
    simp at hh
  simp [period, he]

abbrev Alt := ContinuousAlternatingMap ℝ V ℂ (Fin 2)
variable {w : Form 2 T 2}
-- The identity derivatives let us compare all local representatives in one space.
def W (w : Form 2 T 2) (x : T) := w (atc x) ((atc x).val x)

lemma we (hw : Kahler w) (c : C) (x : V) (hx : x ∈ c.val.target) :
    w c x = W w (c.val.symm x) := by
  let d := atc (c.val.symm x)
  have hd : c.val.symm x ∈ d.val.source := mem_chart_source V _
  ext v
  have H := ((hw.1 c).2 x hx).2 d hd v
  rw [der c d x hd] at H
  exact H

lemma wc (hw : Kahler w) : Continuous (W w) := by
  rw [continuous_iff_continuousAt]
  intro x
  let c := atc x
  have hx : x ∈ c.val.source := mem_chart_source V _
  apply (((hw.1 c).1.continuousOn.continuousAt
    (c.val.open_target.mem_nhds (c.val.map_source hx))).comp
      (c.val.continuousAt hx)).congr_of_eventuallyEq
  filter_upwards [c.val.open_source.mem_nhds hx] with y hy
  have h := we hw c _ (c.val.map_source hy)
  rw [c.val.left_inv hy] at h
  exact h.symm

abbrev μ : Measure T := Measure.addHaar

def area (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

def F (v : Fin 2 → V) : ℂ := ↑(area (v 0 0) (v 1 0) + area (v 0 1) (v 1 1))

set_option maxHeartbeats 800000 in
def K : Alt where
  toFun := F
  map_update_add' v i x y := by
    fin_cases i <;> simp [F, area] <;> ring
  map_update_smul' v i a x := by
    fin_cases i <;> simp [F, area, Complex.real_smul] <;> ring
  cont := by unfold F area; fun_prop
  map_eq_zero_of_eq' v i j h hn := by
    fin_cases i <;> fin_cases j <;> simp_all [F, area] <;> ring

lemma kah : ∃ w : Form 2 T 2, Kahler w := by
  refine ⟨fun _ _ => K, ?_, ?_⟩
  · intro c
    refine ⟨contDiffOn_const, ?_⟩
    intro x hx
    refine ⟨by ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply], ?_⟩
    intro d hd v
    rw [der c d x hd]
    rfl
  · intro c x hx
    constructor
    · intro v
      change (F v).im = 0 ∧ F (Complex.I • v) = F v
      simp [F, area]
      ring
    · intro v hv
      change 0 < (F ![v,Complex.I • v]).re
      simp [F, area]
      by_contra! h
      apply hv
      funext i
      fin_cases i <;> apply Complex.ext <;> simp <;>
        nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im]

def J (f : T → ℂ) (g : D 2 → T) (x : T) := ∫ t in U, f (x + g t)

lemma jc {f : T → ℂ} {g : D 2 → T} (hf : Continuous f) (hg : Continuous g) :
    Continuous (J f g) :=
  continuous_parametric_integral_of_continuous (f := fun x t => f (x + g t))
    (by unfold Function.uncurry; fun_prop) isCompact_Icc

lemma ja {f : T → ℂ} {g : D 2 → T} (hf : Continuous f) (hg : Continuous g) :
    (∫ x, J f g x ∂μ) = ∫ x, f x ∂μ := by
  have hc : Continuous (Function.uncurry (fun x t => f (x + g t))) := by
    unfold Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry (fun x t => f (x + g t))) (μ.prod (volume.restrict U)) := by
    have h := hc.continuousOn.integrableOn_compact
      (μ := μ.prod volume) (isCompact_univ.prod (isCompact_Icc (a := (0 : D 2)) (b := 1)))
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  unfold J
  rw [integral_integral_swap hi]
  simp [integral_add_right_eq_self, U, Real.volume_Icc_pi, Measure.real]

lemma constQ {f : T → ℂ} (hf : Continuous f) (hq : ∀ x, ∃ q : ℚ, f x = q) :
    ∃ q : ℚ, ∀ x, f x = q := by
  have hr : (range f).Countable := (countable_range (fun q : ℚ => (q : ℂ))).mono (by
    rintro _ ⟨x,rfl⟩; obtain ⟨q,h⟩ := hq x; exact ⟨q,h.symm⟩)
  have hs : (range f).Subsingleton :=
    hr.isTotallyDisconnected _ (Subset.refl _) (isPreconnected_range hf)
  obtain ⟨q,h⟩ := hq 0
  exact ⟨q, fun x => (hs (mem_range_self x) (mem_range_self 0)).trans h⟩

def e (i : Fin 4) : V := R.symm (Pi.single i (1/2))

lemma ep (i : Fin 4) : P (e i) + P (e i) = 0 := by
  ext j
  change (↑(R (e i) j) : AddCircle (1:ℝ)) + ↑(R (e i) j) = 0
  by_cases h : j = i
  · rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1,by norm_num [e,h]⟩
  · simp [e,Pi.single_eq_of_ne h]

variable {i j : Fin 4}
def s (i j : Fin 4) (t : D 2) := t 0 • e i + t 1 • e j

def cub (h : i ≠ j) (x : V) : Cube 2 T 2 where
  c := ⟨ch x, mem_range_self _⟩
  f t := x + s i j t
  smooth := by unfold s; fun_prop
  inside := by
    intro t ht
    change x + s i j t ∈ box x
    intro l
    have h0 : 0 ≤ t 0 := ht.1 _
    have h1 : t 0 ≤ 1 := ht.2 _
    have h2 : 0 ≤ t 1 := ht.1 _
    have h3 : t 1 ≤ 1 := ht.2 _
    by_cases hl : l = i
    · simp [s,e,hl,Pi.single_eq_of_ne h]; constructor <;> linarith
    by_cases hl' : l = j
    · simp [s,e,hl',Pi.single_eq_of_ne h.symm]; constructor <;> linarith
    simp [s,e,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne hl']

lemma fa (h : i ≠ j) (x : V) :
    face (cub h x) 0 1 = face (cub h (x + e i)) 0 0 ∧
    face (cub h x) 1 1 = face (cub h (x + e j)) 1 0 ∧
    face (cub h (x + e i)) 0 1 = face (cub h x) 0 0 ∧
    face (cub h (x + e j)) 1 1 = face (cub h x) 1 0 := by
  have E (y : V) (k : Fin 2) (b : ℝ) (u : U) :
      face (cub h y) k b u =
      P (y + ((if k = 0 then b else u.val 0) • e i +
        (if k = 1 then b else u.val 0) • e j)) := by
    fin_cases k <;> rfl
  refine ⟨?_,?_,?_,?_⟩ <;> funext u <;>
    simp [E, map_add] <;> abel_nf <;> simp [two_smul, ep]

-- Four translated half-squares have cancelling opposite faces.
def z (h : i ≠ j) (x : V) : Cycle 2 T 2 :=
  ⟨Finsupp.single (cub h x) 1 + Finsupp.single (cub h (x + e i)) 1 +
   Finsupp.single (cub h (x + e j)) 1 + Finsupp.single (cub h (x + e i + e j)) 1, by
    intro f
    repeat rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
    repeat rw [Finsupp.sum_single_index (by simp)]
    simp only [one_mul, Fin.sum_univ_two]
    have a := fa h x
    have b := fa h (x + e i)
    have c := fa h (x + e j)
    rw [add_right_comm x (e j) (e i)] at c
    rw [b.2.1,b.2.2.2,c.1,c.2.2.1,a.1,a.2.1,a.2.2.1,a.2.2.2]
    ring⟩

def f (w : Form 2 T 2) (i j : Fin 4) (x : T) := W w x ![e i,e j]

lemma fc (hw : Kahler w) (i j : Fin 4) : Continuous (f w i j) := by
  unfold f
  have := wc hw
  fun_prop

def g (i j : Fin 4) (t : D 2) := P (s i j t)

lemma zp (hw : Kahler w) (h : i ≠ j) (x : V) :
    period w (z h x) =
    J (f w i j) (g i j) (P x) + J (f w i j) (g i j) (P x + P (e i)) +
    J (f w i j) (g i j) (P x + P (e j)) +
    J (f w i j) (g i j) (P x + P (e i) + P (e j)) := by
  let L : D 2 →L[ℝ] V :=
    (ContinuousLinearMap.proj 0).smulRight (e i) + (ContinuousLinearMap.proj 1).smulRight (e j)
  have he (y : V) : (∫ t in U, w (cub h y).c ((cub h y).f t)
      (fun l => fderiv ℝ (cub h y).f t (Pi.single l 1))) = J (f w i j) (g i j) (P y) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have d : fderiv ℝ (cub h y).f t = L := (L.hasFDerivAt.const_add y).fderiv
    have a : (fun l : Fin 2 => L (Pi.single l 1)) = ![e i,e j] := by
      funext l; fin_cases l <;> simp [L]
    dsimp only
    rw [we hw _ _ ((cub h y).inside ht), d, a]
    change W w (P (y + s i j t)) _ = _
    rw [map_add]
    rfl
  unfold period z
  repeat rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]
  repeat rw [Finsupp.sum_single_index (by simp)]
  simp only [Int.cast_one, one_mul, he, map_add]

def M (w : Form 2 T 2) (i j : Fin 4) := ∫ x, f w i j x ∂μ

-- A rational period is constant under translation. Integrate over all translates.
lemma rat (hw : Kahler w) (hq : ∀ t, ∃ q : ℚ, period w t = q) (h : i ≠ j) :
    ∃ q : ℚ, 4 * M w i j = (μ.real univ : ℂ) * q := by
  let B := J (f w i j) (g i j)
  have hg : Continuous (g i j) := pc.comp (by unfold s; fun_prop)
  have hb : Continuous B := jc (fc hw i j) hg
  have hh (a : T) : Integrable (fun x => B (x + a)) μ :=
    (show Continuous (fun x => B (x + a)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := hb.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let a := P (e i)
  let b := P (e j)
  let H := fun x => B x + B (x+a) + B (x+b) + B (x+(a+b))
  obtain ⟨q,hq'⟩ := constQ (f := H) (by unfold H; fun_prop) (by
    intro x
    obtain ⟨y,rfl⟩ := ps x
    obtain ⟨q,hq⟩ := hq (z h y)
    rw [zp hw h y, add_assoc (P y) (P (e i)) (P (e j))] at hq
    exact ⟨q,hq⟩)
  refine ⟨q, ?_⟩
  have he := congrArg (fun u : T → ℂ => ∫ x, u x ∂μ) (funext hq')
  change (∫ x, B x + B (x+a) + B (x+b) + B (x+(a+b)) ∂μ) = ∫ _ : T, (q : ℂ) ∂μ at he
  have h1 : Integrable (fun x => B x + B (x+a)) μ := hi.add (hh a)
  have h2 : Integrable (fun x => B x + B (x+a) + B (x+b)) μ := h1.add (hh b)
  rw [integral_add h2 (hh (a+b)), integral_add h1 (hh b),
    integral_add hi (hh a), integral_add_right_eq_self B, integral_add_right_eq_self B,
    integral_add_right_eq_self B, integral_const, Complex.real_smul] at he
  unfold B at he
  rw [ja (fc hw i j) hg] at he
  unfold M
  rw [← he]
  ring

lemma ee : e 1 = Complex.I • e 0 ∧ e 3 = Complex.I • e 2 + r • e 0 ∧ e 0 ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · funext l
    fin_cases l <;> apply Complex.ext <;> simp +decide [e, R]
  · funext l
    fin_cases l <;> apply Complex.ext <;> simp +decide [e, R, Complex.real_smul]
  · intro hz
    have := congrArg R hz
    simp [e] at this

-- Invariance under multiplication by I detects the shear in the periods.
lemma rel (hw : Kahler w) (x : T) : f w 1 3 x = f w 0 2 x - ↑r * f w 0 1 x := by
  have sw : W w x ![e 1,e 0] = -W w x ![e 0,e 1] := by
    have H := (W w x).toAlternatingMap.map_swap ![e 0,e 1] (show (0:Fin 2) ≠ 1 by decide)
    rw [show ![e 0,e 1] ∘ Equiv.swap 0 1 = ![e 1,e 0] by funext l; fin_cases l <;> rfl] at H
    exact H
  have inv := ((hw.2 (atc x) _ ((atc x).val.map_source (mem_chart_source V x))).1 ![e 0,e 2]).2
  change W w x _ = W w x _ at inv
  rw [show Complex.I • ![e 0,e 2] = ![e 1,Complex.I • e 2] by
    rw [ee.1]; funext l; fin_cases l <;> rfl] at inv
  unfold f
  rw [ee.2.1, ← inv, ← neg_neg (W w x ![e 0,e 1]), ← sw]
  have ad := (W w x).map_update_add ![e 1,e 0] 1 (Complex.I • e 2) (r • e 0)
  have sm := (W w x).map_update_smul ![e 1,e 0] 1 r (e 0)
  have up (v : V) : Function.update ![e 1,e 0] 1 v = ![e 1,v] := by
    funext l; fin_cases l <;> rfl
  simp only [up, Complex.real_smul] at ad sm
  rw [ad,sm]
  ring

lemma fi (hw : Kahler w) (i j : Fin 4) : Integrable (f w i j) μ :=
  (fc hw i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma pos (hw : Kahler w) : M w 0 1 ≠ 0 := by
  have hp (x : T) : 0 < (f w 0 1 x).re := by
    unfold f
    rw [ee.1]
    exact (hw.2 (atc x) _ ((atc x).val.map_source (mem_chart_source V x))).2 _ ee.2.2
  suffices 0 < (M w 0 1).re by
    intro hz; rw [hz, Complex.zero_re] at this; exact lt_irrefl _ this
  unfold M
  change 0 < RCLike.re (∫ x, f w 0 1 x ∂μ)
  rw [← integral_re (fi hw 0 1)]
  have hc : Continuous (fun x => (f w 0 1 x).re) := by
    have := fc hw 0 1
    fun_prop
  exact integral_pos_of_integrable_nonneg_nonzero hc (fi hw 0 1).re
    (fun x => (hp x).le) (hp 0).ne'

lemma irrationalPeriod (hw : Kahler w) : ∃ t, ∀ q : ℚ, period w t ≠ q := by
  by_contra! h
  obtain ⟨a,ha⟩ := rat hw h (show (0:Fin 4) ≠ 1 by decide)
  obtain ⟨b,hb⟩ := rat hw h (show (0:Fin 4) ≠ 2 by decide)
  obtain ⟨c,hc⟩ := rat hw h (show (1:Fin 4) ≠ 3 by decide)
  have he : M w 1 3 = M w 0 2 - (r:ℂ) * M w 0 1 := by
    unfold M
    rw [show f w 1 3 = fun x => f w 0 2 x - (r:ℂ) * f w 0 1 x from funext (rel hw),
      integral_sub (fi hw 0 2) ((fi hw 0 1).const_mul _), integral_const_mul]
  have hr : (r:ℂ) = ↑((b-c)/a : ℚ) := by
    apply mul_right_cancel₀ (show (4:ℂ) * M w 0 1 ≠ 0 from mul_ne_zero (by norm_num) (pos hw))
    calc
      _ = 4 * M w 0 2 - 4 * M w 1 3 := by rw [he]; ring
      _ = _ := by
        rw [ha,hb,hc]
        have hn : (a:ℂ) ≠ 0 := (mul_ne_zero_iff.mp (ha ▸ (show (4:ℂ) * M w 0 1 ≠ 0 from
          mul_ne_zero (by norm_num) (pos hw)) : (μ.real univ : ℂ) * a ≠ 0)).2
        push_cast
        field_simp
  exact irrational_sqrt_two ⟨(b-c)/a, by exact_mod_cast hr.symm⟩

end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_394442.main := by
  exact ⟨2, T, inferInstance, inferInstance, inferInstance, charts, mani, kah, fun _ hw => irrationalPeriod hw, pol⟩
