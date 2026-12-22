import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1
import Mathlib

/-! Combined persistence and density proof, adapted from the two merged child proofs;
see those files for their original credits. -/
/- A small head-strength perturbation makes the data nonneutral. Baire
category then provides a head position avoiding both exceptional sets. -/

namespace MaxwellChildComposition

open Arxiv.«2607.27197» Filter Set
open scoped BigOperators Topology

/-- Every neighborhood of admissible data contains nonneutral Morse data with
distinct critical values. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ U : Set ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3))),
      IsOpen U → (q₀, a₀) ∈ U →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        (q, a) ∈ U ∧ Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a)

/-- A finite sample of Morse equilibria embeds into the Morse equilibria of
every sufficiently close parameter pair. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ p : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3)),
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S.Finite →
      S ⊆ nondegenerateEquilibria p.1 p.2 →
        ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H1 := by
  classical
  intro hDensity hPersist n hn q₀ a₀ ha₀ hq₀ T hT
  obtain ⟨U, hU, hUopen, hUoriginal⟩ := mem_nhds_iff.mp
    (hPersist n (q₀, a₀) (T : Set (EuclideanSpace ℝ (Fin 3))) T.finite_toSet
      (fun x hx => hT x (Finset.mem_coe.mp hx)))
  obtain ⟨q, a, hmem, ha, hq, htotal, hmorse, hdistinct⟩ :=
    hDensity n hn q₀ a₀ ha₀ hq₀ U hUopen hUoriginal
  obtain ⟨embedding⟩ := hU hmem
  let root (x : T) : EuclideanSpace ℝ (Fin 3) := embedding x
  have hinj : Function.Injective root := fun _ _ h => embedding.injective (Subtype.ext h)
  refine ⟨q, a, ha, hq, htotal, hmorse, hdistinct, Finset.univ.image root, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (embedding y).property.1
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

end MaxwellChildComposition


namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1

open Arxiv.«2607.27197» Filter Set
open scoped BigOperators

private theorem continuous_head {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → X) : Continuous (fun b : X => (Fin.cons b a : Fin (n + 1) → X)) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.cons_zero] using (continuous_id' : Continuous (fun b : X => b))
  · simpa only [Fin.cons_succ] using (continuous_const : Continuous (fun _ : X => a i))

/-- Non-Morse equilibria occur on a meagre set of positions of the head site. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q₀ : ℝ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    q₀ ≠ 0 → (∀ j, q j ≠ 0) → q₀ + (∑ j, q j) ≠ 0 → Function.Injective a →
    IsMeagre {b : EuclideanSpace ℝ (Fin 3) | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ equilibria (Fin.cons q₀ q) (Fin.cons b a),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons q₀ q) (Fin.cons b a)) x}

/-- Two distinct Morse equilibria have equal values on a meagre set of
positions of the head site. -/
def H2 : Prop :=
  ∀ (n : ℕ) (q₀ : ℝ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    q₀ ≠ 0 → (∀ j, q j ≠ 0) → q₀ + (∑ j, q j) ≠ 0 → Function.Injective a →
    IsMeagre {b : EuclideanSpace ℝ (Fin 3) | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ nondegenerateEquilibria (Fin.cons q₀ q) (Fin.cons b a),
        ∃ y ∈ nondegenerateEquilibria (Fin.cons q₀ q) (Fin.cons b a),
          x ≠ y ∧ potential (Fin.cons q₀ q) (Fin.cons b a) x =
            potential (Fin.cons q₀ q) (Fin.cons b a) y}

theorem main : H1 → H2 →
    MaxwellChildComposition.H1 := by
  classical
  intro hMorse hValues n hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    intro q₀ a₀ ha₀ hq₀ U hU hp
    let q := Fin.tail q₀
    let a := Fin.tail a₀
    have hqa : ∀ j, q j ≠ 0 := fun j => hq₀ j.succ
    have hsites := Fin.cons_injective_iff.mp (show Function.Injective (Fin.cons (a₀ 0) a) by
      simpa only [a, Fin.cons_self_tail] using ha₀)
    let chargeMap (t : ℝ) := ((Fin.cons t q : Fin (n + 1) → ℝ), a₀)
    have hchargeCont : Continuous chargeMap := (continuous_head q).prodMk continuous_const
    let C := chargeMap ⁻¹' U ∩ {t : ℝ | t ≠ 0}
    have hCopen : IsOpen C := (hU.preimage hchargeCont).inter isOpen_ne
    have hCmem : q₀ 0 ∈ C := ⟨by simpa only [Set.mem_preimage, chargeMap, q, Fin.cons_self_tail] using hp, hq₀ 0⟩
    obtain ⟨t, htC, htne⟩ := (dense_compl_singleton (-(∑ j, q j))).inter_open_nonempty C
      hCopen ⟨q₀ 0, hCmem⟩
    have ht0 : t ≠ 0 := htC.2
    have htQ : t + (∑ j, q j) ≠ 0 := fun h => htne (by
      exact Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h))
    let bMap (b : EuclideanSpace ℝ (Fin 3)) :
        (Fin (n + 1) → ℝ) × (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
      (Fin.cons t q, Fin.cons b a)
    have hbCont : Continuous bMap := continuous_const.prodMk (continuous_head a)
    let B := bMap ⁻¹' U ∩ (Set.range a)ᶜ
    have hBopen : IsOpen B :=
      (hU.preimage hbCont).inter (Set.finite_range a).isClosed.isOpen_compl
    have hBmem : a₀ 0 ∈ B := ⟨by simpa only [Set.mem_preimage, bMap, chargeMap, a, Fin.cons_self_tail] using htC.1, hsites.1⟩
    have hm := hMorse n t q a ht0 hqa htQ hsites.2
    have hv := hValues n t q a ht0 hqa htQ hsites.2
    have hResidual := hm.union hv
    rw [IsMeagre] at hResidual
    obtain ⟨b, hbB, hbGood⟩ := (dense_of_mem_residual hResidual).inter_open_nonempty B
      hBopen ⟨a₀ 0, hBmem⟩
    have hbInj : Function.Injective (Fin.cons b a) := Fin.cons_injective_iff.mpr ⟨hbB.2, hsites.2⟩
    have hnd : ∀ z ∈ equilibria (Fin.cons t q) (Fin.cons b a),
        HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) z := by
      intro z hz
      by_contra hz'
      exact hbGood (Or.inl ⟨hbInj, z, hz, hz'⟩)
    refine ⟨Fin.cons t q, Fin.cons b a, hbB.1, hbInj, ?_, ?_, hnd, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using ht0
      · simpa only [Fin.cons_succ] using hqa i
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using htQ
    · intro x hx y hy heq
      by_contra h
      exact hbGood (Or.inr ⟨hbInj, x, ⟨hx, hnd x hx⟩, y, ⟨hy, hnd y hy⟩, h, heq⟩)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1
namespace Sol_0
/- Following the source-position map from the Morse regularity argument,
non-Morse equilibria give critical values. Sard makes that value set null.
Its compact exhaustion upgrades nullity to meagreness. -/

namespace OMA.MaxwellMovingSite

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]

lemma coulomb_undo (v : E) : coulomb (undo v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr h)
  have hn : ‖undo v‖ = (Real.sqrt ‖v‖)⁻¹ := by
    rw [undo, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt (norm_nonneg v)]
  rw [coulomb, hn, undo, smul_smul]
  simp [hs.ne']

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :=
  ∑ j, q j • coulomb (x - a j)

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

section SourcePosition

variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)

noncomputable def sourceMap (x : E) := x + undo (force q a x)

def domain : Set E := {x | (∀ i, x ≠ a i) ∧ force q a x ≠ 0}

lemma domain_nhds {x : E} (h : x ∈ domain q a) : domain q a ∈ 𝓝 x := by
  exact Filter.inter_mem (eventually_all.mpr fun i => isOpen_compl_singleton.mem_nhds (h.1 i))
    ((force_smooth q a h.1).continuousAt.tendsto (isOpen_compl_singleton.mem_nhds h.2))

lemma source_smooth {x : E} (hx : x ∈ domain q a) : ContDiffAt ℝ 1 (sourceMap q a) x :=
  contDiffAt_id.add ((undo_smooth hx.2).comp x (force_smooth q a hx.1))

lemma coulomb_neg (v : E) : coulomb (-v) = -coulomb v := by simp [coulomb]

lemma source_force (b x : E) :
    force (Fin.cons 1 q) (Fin.cons b a) x =
      coulomb (sourceMap q a x - x) - coulomb (b-x) := by
  have ho : coulomb (x - b) = -coulomb (b - x) := by rw [← neg_sub b x, coulomb_neg]
  simp only [force, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, sourceMap,
    add_sub_cancel_left, coulomb_undo, ho]
  abel

lemma equilibrium_param (b x : E) :
    x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a) ↔ x ∈ domain q a ∧ sourceMap q a x = b := by
  rw [mem_eq, source_force, sub_eq_zero, (Function.LeftInverse.injective undo_coulomb).eq_iff]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : undo (0 : E) = 0 := by simp [undo]
  constructor
  · rintro ⟨⟨hb, ha⟩, he⟩
    have hmap : sourceMap q a x = b := sub_left_injective he
    refine ⟨⟨ha, ?_⟩, hmap⟩
    intro hz
    simp [sourceMap, hz, h0, hb] at hmap
  · rintro ⟨h, rfl⟩
    refine ⟨⟨?_, h.1⟩, rfl⟩
    intro he
    have hu : undo (force q a x) = 0 := by
      have := congrArg (fun y => y - x) he
      simpa [sourceMap] using this.symm
    apply h.2
    rw [← coulomb_undo (force q a x), hu]
    simp [coulomb]

lemma kernel_injective {v : E} (hv : v ≠ 0) : Function.Injective (fderiv ℝ coulomb v) := by
  have hw : coulomb v ≠ 0 := by
    intro h
    have := undo_coulomb v
    exact hv (by simpa [h, undo] using this.symm)
  have hd := ((undo_smooth hw).differentiableAt one_ne_zero).hasFDerivAt.comp v
    ((coulomb_smooth hv).differentiableAt one_ne_zero).hasFDerivAt
  have he : undo ∘ coulomb = id := funext undo_coulomb
  rw [he] at hd
  have hid := hd.unique (hasFDerivAt_id v)
  intro x y h
  have hvv := congrArg (fun L : E →L[ℝ] E => L x) hid
  have hww := congrArg (fun L : E →L[ℝ] E => L y) hid
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h] using hvv.symm.trans
    (show ((fderiv ℝ undo (coulomb v)).comp (fderiv ℝ coulomb v)) x = y by
      simpa only [ContinuousLinearMap.comp_apply, h, ContinuousLinearMap.id_apply] using hww)

lemma regular_iff {b x : E} (he : x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a)) :
    HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons b a)) x ↔
      Function.Injective (fderiv ℝ (sourceMap q a) x) := by
  obtain ⟨hdom, hm⟩ := (equilibrium_param q a b x).mp he
  obtain ⟨ha, _⟩ := (mem_eq _ _ _).mp he
  have hbx : b-x ≠ 0 := sub_ne_zero.mpr (ha 0).symm
  let K := fderiv ℝ coulomb (b-x)
  let T := fderiv ℝ (sourceMap q a) x
  have hC : HasFDerivAt coulomb K (b-x) := ((coulomb_smooth hbx).differentiableAt one_ne_zero).hasFDerivAt
  have hT : HasFDerivAt (sourceMap q a) T x := ((source_smooth q a hdom).differentiableAt one_ne_zero).hasFDerivAt
  have hC' : HasFDerivAt coulomb K (sourceMap q a x - x) := hm ▸ hC
  have h1 := hC'.comp (f := sourceMap q a - id) x (hT.sub (hasFDerivAt_id x))
  have h2 := hC.comp (f := (fun _ : E => b) - id) x ((hasFDerivAt_const b x).sub (hasFDerivAt_id x))
  have hh : HasFDerivAt (force (Fin.cons 1 q) (Fin.cons b a)) (K.comp T) x := by
    convert! h1.sub h2 using 1
    · funext y
      exact source_force q a b y
    · ext v : 1
      simp
  rw [hessian_iff_inj _ _ ha, hh.fderiv]
  exact ⟨fun h u v huv => h (congrArg K huv), (kernel_injective hbx).comp⟩
end SourcePosition

lemma force_scale {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force (fun j => r * q j) a x = r • force q a x := by
  simp only [force, Finset.smul_sum, mul_smul]

lemma equilibria_scale {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    equilibria (fun j => r * q j) a = equilibria q a := by
  ext x
  rw [mem_eq, mem_eq, force_scale]
  simp [hr]

lemma hessian_scale_iff {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ)
    (a : Fin n → E) {x : E} (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential (fun j => r * q j) a) x ↔
      HasNondegenerateHessianAt (potential q a) x := by
  rw [hessian_iff_inj _ _ hx, hessian_iff_inj _ _ hx]
  have hfun : force (fun j => r * q j) a = r • force q a :=
    funext (force_scale r q a)
  rw [hfun, (((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

open Set

lemma bad_sources_meagre {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) :
    IsMeagre {b : E | ∃ x ∈ equilibria (Fin.cons 1 q) (Fin.cons b a),
      ¬ HasNondegenerateHessianAt (potential (Fin.cons 1 q) (Fin.cons b a)) x} := by
  let T := sourceMap q a
  let D := domain q a
  let bad := {x ∈ D | ¬ Function.Injective (fderiv ℝ T x)}
  have hD : IsOpen D := isOpen_iff_mem_nhds.mpr fun _ hx => domain_nhds q a hx
  have hT : ContDiffOn ℝ 1 T D := fun _ hx => (source_smooth q a hx).contDiffWithinAt
  have null : volume (T '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ T x)
    · exact fun x hx => ((source_smooth q a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  have hdet : ContinuousOn (fun x => (fderiv ℝ T x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hT.continuousOn_fderiv_of_isOpen hD le_rfl)
  let C : Set D := {x | (fderiv ℝ T (x : E)).det = 0}
  have hC : IsClosed C :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hdet) continuous_const
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  have hCcompact : IsSigmaCompact C :=
    isSigmaCompact_univ.of_isClosed_subset hC (subset_univ _)
  have hbad : IsSigmaCompact bad := by
    convert hCcompact.image continuous_subtype_val using 1
    ext x
    change (x ∈ D ∧ ¬ Function.Injective (fderiv ℝ T x)) ↔ x ∈ Subtype.val '' C
    constructor
    · rintro ⟨hx, hk⟩
      exact ⟨⟨x, hx⟩, LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun he => hk (LinearMap.ker_eq_bot.mp he)), rfl⟩
    · rintro ⟨⟨y, hy⟩, he, rfl⟩
      exact ⟨hy, fun hi => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
        (LinearMap.ker_eq_bot.mpr hi)⟩
  have himage : IsMeagre (T '' bad) := by
    obtain ⟨K, hK, hcov⟩ :=
      hbad.image_of_continuousOn (hT.continuousOn.mono fun _ hx => hx.1)
    rw [← hcov]
    apply isMeagre_iUnion
    intro j
    apply IsNowhereDense.isMeagre
    apply ((hK j).isClosed.isNowhereDense_iff).mpr
    by_contra hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hpos : 0 < volume (interior (K j)) := Measure.measure_pos_of_mem_nhds volume
      (isOpen_interior.mem_nhds hx)
    exact hpos.not_ge (null ▸ measure_mono
      (interior_subset.trans (hcov ▸ subset_iUnion K j)))
  apply himage.mono
  rintro b ⟨x, hx, hdeg⟩
  obtain ⟨hd, he⟩ := (equilibrium_param q a b x).mp hx
  exact ⟨x, ⟨hd, fun hi => hdeg ((regular_iff q a hx).mpr hi)⟩, he⟩

lemma bad_sources_meagre_scaled {n : ℕ} (t : ℝ) (q : Fin n → ℝ) (a : Fin n → E)
    (ht : t ≠ 0) :
    IsMeagre {b : E | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x} := by
  apply (bad_sources_meagre (fun j => t⁻¹ * q j) a).mono
  rintro b ⟨_, x, hx, hdeg⟩
  have he : (fun j : Fin (n + 1) => t⁻¹ * (Fin.cons t q : Fin (n + 1) → ℝ) j) =
      Fin.cons 1 (fun j => t⁻¹ * q j) := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [ht]
    · simp
  refine ⟨x, ?_, ?_⟩
  · rwa [← he, equilibria_scale _ (inv_ne_zero ht)]
  · simpa only [← he, hessian_scale_iff _ (inv_ne_zero ht) _ _
      ((mem_eq _ _ _).mp hx).1] using hdeg

end OMA.MaxwellMovingSite

theorem solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1.H1 := by
  intro n t q a ht _ _ _
  exact OMA.MaxwellMovingSite.bad_sources_meagre_scaled t q a ht
end Sol_0
namespace Sol_1
/- A Morse critical value separates locally from every other Morse critical value. -/

namespace OMA.MaxwellValueCharts

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory
open scoped Topology Gradient RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev Dual := E →L[ℝ] ℝ

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w
lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp
noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹)^2 := by
  by_cases h : v = 0
  · simp [h, coulomb]
  rw [coulomb, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr h]

lemma undo_coulomb (v : E) : undo (coulomb v) = v := by
  by_cases h : v = 0
  · simp [h, coulomb, undo]
  rw [undo, norm_coulomb, Real.sqrt_sq (by positivity), coulomb, smul_smul]
  simp [norm_ne_zero_iff.mpr h]


open scoped BigOperators

variable {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (a : Fin n → E)

noncomputable abbrev V (b x : E) := potential (Fin.cons r q) (Fin.cons b a) x

lemma splitV (b x : E) : V r q a b x = r / dist b x + potential q a x := by
  simp [V, potential, Fin.sum_univ_succ, dist_comm b x]

lemma smoothV {b x : E} (ha : x ∉ Set.range (Fin.cons b a)) :
    ContDiffAt ℝ 2 (Function.uncurry (V r q a)) (b,x) := by
  have h : ∀ i, x ≠ (Fin.cons b a : Fin (n+1) → E) i := by
    intro i he
    exact ha ⟨i, he.symm⟩
  have he : Function.uncurry (V r q a) = fun z : E × E =>
      r / ‖z.1-z.2‖ + ∑ i, q i / ‖z.2-a i‖ := by
    funext z
    change V r q a z.1 z.2 = _
    rw [splitV]
    simp only [potential, dist_eq_norm]
  rw [he]
  apply ContDiffAt.add
  · apply ContDiffAt.div contDiffAt_const
    · apply ContDiffAt.norm (𝕜 := ℝ) (contDiffAt_fst.sub contDiffAt_snd)
      exact sub_ne_zero.mpr (h 0).symm
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h 0).symm)
  · apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.div contDiffAt_const
    · apply ContDiffAt.norm (𝕜 := ℝ) (contDiffAt_snd.sub contDiffAt_const)
      exact sub_ne_zero.mpr (h j.succ)
    · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h j.succ))

lemma branch {b x : E} (hx : x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a)) :
    ∃ g : E → E, g b = x ∧ ContDiffAt ℝ 1 g b ∧
      ∀ᶠ z : E × E in 𝓝 (b,x), z.2 ∈ equilibria (Fin.cons r q) (Fin.cons z.1 a) →
        g z.1 = z.2 := by
  let F := fun z : E × E => fderiv ℝ (V r q a z.1) z.2
  have hs : ContDiffAt ℝ 1 F (b,x) := by
    apply ContDiffAt.fderiv (g := fun z : E × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 ((Function.uncurry (V r q a)) ∘ (fun z : (E × E) × E => (z.1.1,z.2))) ((b,x),x)
      exact (smoothV r q a hx.1.1).comp ((b,x),x)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    · exact contDiffAt_snd
    · norm_num
  have hzero : F (b,x) = 0 := grad_zero.mp hx.1.2
  have hi := (hessian_iff _ _).mp hx.2
  have hPart : fderiv ℝ (fun y => F (b,y)) x =
      (fderiv ℝ F (b,x)).comp (.inr ℝ E E) :=
    ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)).fderiv
  change (fderiv ℝ (fun y => F (b,y)) x).IsInvertible at hi
  rw [hPart] at hi
  refine ⟨hs.implicitFunction one_ne_zero hi, hs.implicitFunction_apply_self ..,
    hs.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  filter_upwards [hs.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with z hz h
  exact hz.mp ((grad_zero.mp h.2).trans hzero.symm)

lemma envelope {b x : E} (hx : x ∈ equilibria (Fin.cons r q) (Fin.cons b a))
    {g : E → E} (hg : ContDiffAt ℝ 1 g b) (he : g b = x) :
    HasFDerivAt (fun c => V r q a c (g c)) (dCharge r x b) b := by
  let U := Function.uncurry (V r q a)
  let L := fderiv ℝ U (b,x)
  have hU : HasFDerivAt U L (b,x) := ((smoothV r q a hx.1).differentiableAt (by norm_num)).hasFDerivAt
  have hsp : L.comp (.inr ℝ E E) = 0 := by
    rw [← (hU.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) b x)).fderiv]
    exact grad_zero.mp hx.2
  have hbx : b ≠ x := fun h => hx.1 ⟨0,h⟩
  have hhead : L.comp (.inl ℝ E E) = dCharge r x b := by
    have hp := hU.comp b (hasFDerivAt_prodMk_left (𝕜 := ℝ) b x)
    change HasFDerivAt (fun c => V r q a c x) _ b at hp
    simp only [splitV] at hp
    exact hp.unique ((charge_derivative r x b hbx).add_const _)
  have hg' := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := (he ▸ hU : HasFDerivAt U L (b,g b)).comp b
    ((hasFDerivAt_id b).prodMk hg')
  apply HasFDerivAt.congr_fderiv hcomp
  rw [← hhead]
  symm
  ext v
  change L (v,0) = L (v, fderiv ℝ g b v)
  have hv : L (0, fderiv ℝ g b v) = 0 := congrArg (fun k : E →L[ℝ] ℝ => k (fderiv ℝ g b v)) hsp
  rw [show (v,fderiv ℝ g b v) = (v,0) + (0, fderiv ℝ g b v) by simp, map_add, hv, add_zero]

lemma sep {r : ℝ} (hr : r ≠ 0) {b x y : E} (hxy : x ≠ y) :
    dCharge r x b ≠ dCharge r y b := by
  intro h
  have hk (z : E) : dCharge r z b = (innerSL ℝ) ((-r) • coulomb (b-z)) := by
    simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]
  rw [hk, hk] at h
  have hh := (toDual ℝ E).injective h
  have hC : coulomb (b-x) = coulomb (b-y) :=
    (smul_right_injective E (neg_ne_zero.mpr hr)) hh
  exact hxy (sub_right_injective ((Function.LeftInverse.injective undo_coulomb) hC))

end OMA.MaxwellValueCharts



/-
A countable-local-chart principle for separating values on regular fibers.
-/

open Set Filter
open scoped Topology

namespace MaxwellCriticalValueSeparation

/-- If every incidence point has an open chart whose projected bad part is
nowhere dense, the full projected bad set is meagre. -/
theorem projected_incidence_meagre
    {Z P : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace P] (π : Z → P) (I : Set Z)
    (hlocal : ∀ z ∈ I, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      IsNowhereDense (π '' (I ∩ U))) :
    IsMeagre (π '' I) := by
  classical
  choose U hUopen hUin hUbad using fun z : I => hlocal z z.property
  have hcover : I ⊆ ⋃ z : I, U z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hUin ⟨z, hz⟩⟩
  obtain ⟨J, hJcount, hJcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof I).elim_countable_subcover U hUopen hcover
  have hsmall : IsMeagre (⋃ j ∈ J, π '' (I ∩ U j)) :=
    isMeagre_biUnion hJcount (fun j _ => (hUbad j).isMeagre)
  apply hsmall.mono
  rintro p ⟨z, hz, rfl⟩
  obtain ⟨j, hj, hzU⟩ := Set.mem_iUnion₂.mp (hJcover hz)
  exact Set.mem_iUnion₂.mpr ⟨j, hj, ⟨z, ⟨hz, hzU⟩, rfl⟩⟩

/-- A nonzero derivative makes a local level set nowhere dense. -/
theorem local_zero_nowhereDense
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (b : E) (hf : ContDiffAt ℝ 1 f b)
    (hb : fderiv ℝ f b ≠ 0) :
    ∃ V : Set E, IsOpen V ∧ b ∈ V ∧ IsNowhereDense {x | x ∈ V ∧ f x = 0} := by
  have hsmooth : ∀ᶠ x in 𝓝 b, ContDiffAt ℝ 1 f x := hf.eventually (by simp)
  have hderiv : ∀ᶠ x in 𝓝 b, fderiv ℝ f x ≠ 0 :=
    (hf.continuousAt_fderiv (by simp)).eventually_ne hb
  obtain ⟨V, hVsub, hVopen, hbV⟩ := mem_nhds_iff.mp (hsmooth.and hderiv)
  refine ⟨V, hVopen, hbV, ?_⟩
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x hx hclosure
  have hVx : V ∈ 𝓝 x := hVopen.mem_nhds hx.1
  have hzero : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hclosure, hVx] with y hy hyV
    have hyC : ContinuousAt f y := (hVsub hyV).1.continuousAt
    have himage : f '' {z | z ∈ V ∧ f z = 0} ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨z, hz, rfl⟩
      simpa using hz.2
    have hmem : f y ∈ ({0} : Set ℝ) :=
      (closure_minimal himage isClosed_singleton) (mem_closure_image hyC hy)
    simpa using hmem
  have heq := hzero.fderiv_eq (𝕜 := ℝ)
  have hfx : fderiv ℝ f x = 0 := by simpa using heq
  exact (hVsub hx.1).2 hfx

/-- Local root branches with nowhere-dense coincidence sets imply generic
separation of all distinct points in every fiber. -/
theorem bad_pair_values_meagre
    {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [SecondCountableTopology P] [SecondCountableTopology X]
    (roots : P → X → Prop) (value : P → X → Y)
    (hlocal : ∀ p x y, roots p x → roots p y → x ≠ y → value p x = value p y →
      ∃ U : Set (P × X × X), IsOpen U ∧ (p, x, y) ∈ U ∧
        ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ (∀ z ∈ U, z.1 ∈ V) ∧
        ∃ f g : P → X,
          (∀ p' x' y', (p', x', y') ∈ U → roots p' x' → roots p' y' →
            x' = f p' ∧ y' = g p') ∧
          IsNowhereDense {p' | p' ∈ V ∧ value p' (f p') = value p' (g p')}) :
    IsMeagre {p | ∃ x y, roots p x ∧ roots p y ∧ x ≠ y ∧ value p x = value p y} := by
  classical
  let I : Set (P × X × X) := {z | roots z.1 z.2.1 ∧ roots z.1 z.2.2 ∧
    z.2.1 ≠ z.2.2 ∧ value z.1 z.2.1 = value z.1 z.2.2}
  have hl : ∀ z ∈ I, ∃ U : Set (P × X × X), IsOpen U ∧ z ∈ U ∧
      IsNowhereDense (Prod.fst '' (I ∩ U)) := by
    intro ⟨p, x, y⟩ hz
    obtain ⟨U, hUopen, hUin, V, hVopen, hpV, hUV, f, g, hbranch, hbad⟩ :=
      hlocal p x y hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    refine ⟨U, hUopen, hUin, hbad.mono ?_⟩
    rintro p' ⟨⟨p'', x', y'⟩, ⟨hI, hU⟩, rfl⟩
    have hpV' : p'' ∈ V := hUV (p'', x', y') hU
    obtain ⟨rfl, rfl⟩ := hbranch p'' x' y' hU hI.1 hI.2.1
    exact ⟨hpV', hI.2.2.2⟩
  have hm := projected_incidence_meagre (Prod.fst : P × X × X → P) I hl
  convert hm using 1
  ext p
  simp [I]


end MaxwellCriticalValueSeparation

namespace OMA.MaxwellValueCharts

open Arxiv.«2607.27197» Filter Set
open scoped Topology

theorem separated_pairs {n : ℕ} (r : ℝ) (hr : r ≠ 0) (q : Fin n → ℝ) (a : Fin n → E) :
    IsMeagre {b | ∃ x y : E,
      x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a) ∧
      y ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a) ∧
      x ≠ y ∧ V r q a b x = V r q a b y} := by
  apply MaxwellCriticalValueSeparation.bad_pair_values_meagre
    (fun b x => x ∈ nondegenerateEquilibria (Fin.cons r q) (Fin.cons b a)) (V r q a)
  intro b x y hx hy hxy _
  obtain ⟨f, hf, hsf, hgraphf⟩ := branch r q a hx
  obtain ⟨g, hg, hsg, hgraphg⟩ := branch r q a hy
  let D := fun c => V r q a c (f c) - V r q a c (g c)
  have hval {z : E} {w : E → E} (hz : z ∈ equilibria (Fin.cons r q) (Fin.cons b a))
      (hw : w b = z) (hsw : ContDiffAt ℝ 1 w b) :
      ContDiffAt ℝ 1 (fun c => V r q a c (w c)) b := by
    have hsm : ContDiffAt ℝ 1 (Function.uncurry (V r q a)) (b,z) :=
      (smoothV r q a hz.1).of_le (by norm_num)
    rw [← hw] at hsm
    change ContDiffAt ℝ 1 ((Function.uncurry (V r q a)) ∘ (fun c => (c,w c))) b
    exact hsm.comp b (contDiffAt_id.prodMk hsw)
  have hD : ContDiffAt ℝ 1 D b := (hval hx.1 hf hsf).sub (hval hy.1 hg hsg)
  have hne : fderiv ℝ D b ≠ 0 := by
    rw [show fderiv ℝ D b = dCharge r x b - dCharge r y b from
      ((envelope r q a hx.1 hsf hf).sub (envelope r q a hy.1 hsg hg)).fderiv]
    exact sub_ne_zero.mpr (sep hr hxy)
  obtain ⟨W, hW, hbW, hbad⟩ := MaxwellCriticalValueSeparation.local_zero_nowhereDense D b hD hne
  let z : E × E × E := (b,x,y)
  have hfx : Tendsto (fun p : E × E × E => (p.1,p.2.1)) (𝓝 z) (𝓝 (b,x)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have hgy : Tendsto (fun p : E × E × E => (p.1,p.2.2)) (𝓝 z) (𝓝 (b,y)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hWz : ∀ᶠ p : E × E × E in 𝓝 z, p.1 ∈ W := continuous_fst.continuousAt (hW.mem_nhds hbW)
  have hF : ∀ᶠ p : E × E × E in 𝓝 z, p.2.1 ∈ equilibria (Fin.cons r q) (Fin.cons p.1 a) →
      f p.1 = p.2.1 := hfx hgraphf
  have hG : ∀ᶠ p : E × E × E in 𝓝 z, p.2.2 ∈ equilibria (Fin.cons r q) (Fin.cons p.1 a) →
      g p.1 = p.2.2 := hgy hgraphg
  obtain ⟨U, hU, hUopen, hzU⟩ := mem_nhds_iff.mp (hWz.and (hF.and hG))
  refine ⟨U, hUopen, hzU, W, hW, hbW, fun p hp => (hU hp).1, f, g, ?_, ?_⟩
  · intro p x' y' hmem h1 h2
    have hgraph := (hU hmem).2
    exact ⟨(hgraph.1 h1.1).symm, (hgraph.2 h2.1).symm⟩
  · apply hbad.mono
    intro c hc
    exact ⟨hc.1, sub_eq_zero.mpr hc.2⟩

end OMA.MaxwellValueCharts

theorem solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1.H2 := by
  intro n r q a hr _ _ _
  apply (OMA.MaxwellValueCharts.separated_pairs r hr q a).mono
  rintro b ⟨_, x, hx, y, hy, hne, he⟩
  exact ⟨x, y, hx, hy, hne, he⟩
end Sol_1
theorem maxwellDensity : MaxwellChildComposition.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1.main Sol_0.solution Sol_1.solution


/-! Finite Morse samples persist under joint changes of charges and sites.
The implicit-function and finite-sample arguments adapt the checked R3.H1
proof. Here the equation is the spatial differential of the potential. -/

namespace OMA.MaxwellLevelPersistence

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ
abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

lemma grad_zero {V : E → ℝ} {x} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v,w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A,hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma spatialDeriv {F : P × E → Dual} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

variable [CompleteSpace P]

/-- The implicit branch preserves both the field equation and spatial invertibility. -/
theorem fieldBranch {F : P × E → Dual} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀,x)) (hzero : F (p₀,x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀,y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t,y)) (g t)).IsInvertible := by
  let p : P × E := (p₀,x)
  change (fderiv ℝ (fun y => F (p.1, y)) p.2).IsInvertible at hinv
  rw [spatialDeriv (hs.differentiableAt one_ne_zero)] at hinv
  let g := hs.implicitFunction one_ne_zero hinv
  have hg : Tendsto g (𝓝 p₀) (𝓝 x) :=
    (hs.hasStrictFDerivAt one_ne_zero).tendsto_implicitFunctionOfProdDomain hinv
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (fun q : P × E =>
      (fderiv ℝ F q).comp (.inr ℝ P E)) p := by
    have hf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    exact hf.clm_comp continuousAt_const
  have hopen : IsOpen {L : E →L[ℝ] Dual | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinv' := hc.tendsto (hopen.mem_nhds hinv)
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hs.eventually (by norm_num)).mono fun q hq => hq.differentiableAt one_ne_zero
  have hp : Tendsto (fun t => (t,g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

private theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  let F := fun z : Params n × E => fderiv ℝ (potential z.1.1 z.1.2) z.2
  have haway : ∀ j, x ≠ p.2 j := fun j h => hx.1.1 ⟨j, h.symm⟩
  have hs : ContDiffAt ℝ 1 F (p,x) := by
    apply ContDiffAt.fderiv (g := fun z : Params n × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 (fun z : (Params n × E) × E =>
        ∑ j, z.1.1.1 j / dist z.2 (z.1.1.2 j)) ((p,x),x)
      apply ContDiffAt.sum
      intro j _
      simp only [dist_eq_norm]
      apply ContDiffAt.div
      · fun_prop
      · apply ContDiffAt.norm (𝕜 := ℝ)
        · fun_prop
        · exact sub_ne_zero.mpr (haway j)
      · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haway j))
    · exact contDiffAt_snd
    · norm_num
  have hz : F (p,x) = 0 := grad_zero.mp hx.1.2
  obtain ⟨g, hg, he⟩ := fieldBranch hs hz ((hessian_iff _ _).mp hx.2)
  refine ⟨g, hg, ?_⟩
  have hav : ∀ᶠ z in 𝓝 p, ∀ j, g z ≠ z.2 j := by
    apply eventually_all.mpr
    intro j
    have hv : Continuous (fun z : Params n => z.2 j) :=
      (continuous_apply j).comp continuous_snd
    exact (hg.prodMk_nhds hv.continuousAt) (isClosed_diagonal.isOpen_compl.mem_nhds (haway j))
  filter_upwards [he, hav] with z he hz
  exact ⟨⟨fun ⟨j, hj⟩ => hz j hj.symm, grad_zero.mpr he.1⟩, (hessian_iff _ _).mpr he.2⟩

theorem sampleEventually {n : ℕ} (p : Params n) (S : Set E) (hS : S.Finite)
    (hs : S ⊆ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, Nonempty (S ↪ nondegenerateEquilibria z.1 z.2) := by
  classical
  let := hS.fintype
  choose g hg hm using fun i : S => pointBranch p (hs i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : S => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val,j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  exact ⟨⟨fun i => ⟨g i z, hmem i⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩⟩

end OMA.MaxwellLevelPersistence

theorem maxwellPersist :
    MaxwellChildComposition.H2 := by
  intro n p S hS hs
  exact OMA.MaxwellLevelPersistence.sampleEventually p S hS hs

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H1 :=
  MaxwellChildComposition.main maxwellDensity maxwellPersist
