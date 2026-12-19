import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R10
import Mathlib
-- Credit: @longvvy
/-!
# Transfer to rational arrays with independent equilibrium tuples

The nonneutral perturbation and persistence arguments follow the local Maxwell R6.H1.R1.H1 proof. The derivation construction follows R9.H1.R2.H1 (and @steves83), and the analytic paths follow R9.H1.R1.H1. Discreteness follows the local three-charge proof by aliuyar1234.

Pair the points in a limiting tuple with distinct probes, matching each probe limit to itself. Left multiplication of each row by its diagonal inverse removes the singularity at such a limit. The other rows are generically invertible by analytic continuation from a diagonal configuration. Compactness and local uniqueness then give full rank for every small tuple at once. Rational derivations of free probe coordinates transfer this rank to the equilibrium coordinates.
-/
noncomputable section
namespace OMA.MaxwellSheetTransfer

open Arxiv.«2607.27197» Filter InnerProductSpace MeasureTheory Set
open scoped Topology Gradient BigOperators RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ
abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

/- ### Coulomb force and Hessian -/

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ L.IsInvertible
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
  · rintro ⟨A, hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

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
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v
noncomputable def undo (w : E) : E := (Real.sqrt ‖w‖ ^ 3)⁻¹ • w

lemma norm_coulomb (v : E) : ‖coulomb v‖ = (‖v‖⁻¹) ^ 2 := by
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

lemma coulomb_contDiffAt {v : E} (h : v ≠ 0) (m : WithTop ℕ∞) : ContDiffAt ℝ m coulomb v := by
  have hn : ContDiffAt ℝ m (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma undo_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 undo v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  have hp := norm_pos_iff.mpr h
  exact (((hn.sqrt hp.ne').pow 3).inv (pow_ne_zero 3 (Real.sqrt_pos.mpr hp).ne')).smul contDiffAt_id

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, q j • coulomb (x - a j)

lemma force_contDiffAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) (m : WithTop ℕ∞) : ContDiffAt ℝ m (force q a) x := by
  unfold force
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ m (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ m (coulomb ∘ fun y : E => y - a j) x :=
    (coulomb_contDiffAt (sub_ne_zero.mpr (hx j)) m).comp x hs
  exact (contDiffAt_const (c := q j)).smul hc

lemma potential_contDiffAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) (m : WithTop ℕ∞) : ContDiffAt ℝ m (potential q a) x := by
  unfold potential
  apply ContDiffAt.sum
  intro j _
  simp only [dist_eq_norm]
  exact contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr (hx j)))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j)))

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
    ((force_contDiffAt q a hx 1).differentiableAt one_ne_zero).hasFDerivAt.neg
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

/-- Explicit derivative of `coulomb v = ‖v‖⁻³ • v` at `v ≠ 0`. -/
noncomputable def dcoulomb (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E -
    (3 * (‖v‖ ^ 5)⁻¹) • (innerSL ℝ v).smulRight v

lemma hasFDerivAt_coulomb {v : E} (hv : v ≠ 0) :
    HasFDerivAt coulomb (dcoulomb v) v := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : HasFDerivAt (fun z : E => ‖z‖) ((‖v‖)⁻¹ • innerSL ℝ v) v := by
    have h := dist_derivative 0 v hv
    simpa [dist_zero_right, sub_zero] using h
  have hpow3 : HasFDerivAt (fun z : E => ‖z‖ ^ 3) ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v)) v := by
    refine (hnorm.pow 3).congr_fderiv ?_
    ext u
    simp [smul_smul]
  have hinv3 : HasFDerivAt (fun z : E => (‖z‖ ^ 3)⁻¹)
      ((-((‖v‖ ^ 3) ^ 2)⁻¹) • ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v))) v := by
    refine ((hasDerivAt_inv (pow_ne_zero 3 hnv)).comp_hasFDerivAt v hpow3).congr_fderiv ?_
    ext u
    simp [smul_smul]
  have hmul : HasFDerivAt coulomb
      ((‖v‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E +
        ((-((‖v‖ ^ 3) ^ 2)⁻¹) • ((3 * ‖v‖ ^ 2) • ((‖v‖)⁻¹ • innerSL ℝ v))).smulRight v) v :=
    hinv3.smul (hasFDerivAt_id v)
  refine hmul.congr_fderiv ?_
  ext u
  simp only [dcoulomb, _root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have hcoeff : -((‖v‖ ^ 3) ^ 2)⁻¹ * (3 * ‖v‖ ^ 2 * ‖v‖⁻¹) = -(3 * (‖v‖ ^ 5)⁻¹) := by
    field_simp [hnv]
  have hsmul : -((‖v‖ ^ 3) ^ 2)⁻¹ * (3 * ‖v‖ ^ 2 * (‖v‖⁻¹ * ⟪v, u⟫_ℝ)) =
      -(3 * (‖v‖ ^ 5)⁻¹ * ⟪v, u⟫_ℝ) := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (-((‖v‖ ^ 3) ^ 2)⁻¹), hcoeff]
    ring
  rw [smul_smul, hsmul, neg_smul, sub_eq_add_neg]
/- ### Nonneutral Morse perturbation and persistence -/

section Persistence

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

omit [CompleteSpace P] in
lemma spatialDeriv {F : P × E → Dual} {p : P × E} (h : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun x => F (p.1, x)) p.2 = (fderiv ℝ F p).comp (.inr ℝ P E) := by
  rcases p with ⟨t, x⟩
  exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

theorem fieldBranch {F : P × E → Dual} {p₀ : P} {x : E}
    (hs : ContDiffAt ℝ 1 F (p₀, x)) (hzero : F (p₀, x) = 0)
    (hinv : (fderiv ℝ (fun y => F (p₀, y)) x).IsInvertible) :
    ∃ g : P → E, Tendsto g (𝓝 p₀) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 p₀, F (t, g t) = 0 ∧ (fderiv ℝ (fun y => F (t, y)) (g t)).IsInvertible := by
  let p : P × E := (p₀, x)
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
  have hp : Tendsto (fun t => (t, g t)) (𝓝 p₀) (𝓝 p) := tendsto_id.prodMk_nhds hg
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, hp hinv', hp hd]
    with t he hi hed
  exact ⟨he.trans hzero, spatialDeriv hed ▸ hi⟩

theorem pointBranch {n : ℕ} (p : Params n) {x : E}
    (hx : x ∈ nondegenerateEquilibria p.1 p.2) :
    ∃ g : Params n → E, Tendsto g (𝓝 p) (𝓝 x) ∧
      ∀ᶠ z in 𝓝 p, g z ∈ nondegenerateEquilibria z.1 z.2 := by
  let F := fun z : Params n × E => fderiv ℝ (potential z.1.1 z.1.2) z.2
  have haway : ∀ j, x ≠ p.2 j := fun j h => hx.1.1 ⟨j, h.symm⟩
  have hs : ContDiffAt ℝ 1 F (p, x) := by
    apply ContDiffAt.fderiv (g := fun z : Params n × E => z.2) (n := 2)
    · change ContDiffAt ℝ 2 (fun z : (Params n × E) × E =>
        ∑ j, z.1.1.1 j / dist z.2 (z.1.1.2 j)) ((p, x), x)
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
  have hz : F (p, x) = 0 := grad_zero.mp hx.1.2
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

theorem sampleEventually {n : ℕ} (p : Params n) (T : Finset E)
    (hs : ∀ x ∈ T, x ∈ nondegenerateEquilibria p.1 p.2) :
    ∀ᶠ z in 𝓝 p, ∃ S : Finset E, (∀ x ∈ S, x ∈ nondegenerateEquilibria z.1 z.2) ∧ T.card ≤ S.card := by
  classical
  choose g hg hm using fun i : T => pointBranch p (hs i.1 i.2)
  have hinj : ∀ᶠ z in 𝓝 p, Function.Injective (fun i : T => g i z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · have hn : (i.val, j.val) ∈ (Set.diagonal E)ᶜ := fun he => hij (Subtype.ext he)
      filter_upwards [(hg i).prodMk_nhds (hg j) (isClosed_diagonal.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun he => (hz he).elim
  filter_upwards [hinj, eventually_all.mpr hm] with z hinj hmem
  refine ⟨Finset.univ.image (fun i : T => g i z), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

end Persistence

section MovingSite

variable {m : ℕ} (q : Fin m → ℝ) (a : Fin m → E)

noncomputable def sourceMap (x : E) : E := x + undo (force q a x)

def domain : Set E := {x | (∀ i, x ≠ a i) ∧ force q a x ≠ 0}

lemma source_smooth {x : E} (hx : x ∈ domain q a) : ContDiffAt ℝ 1 (sourceMap q a) x :=
  contDiffAt_id.add ((undo_smooth hx.2).comp x (force_contDiffAt q a hx.1 1))

lemma coulomb_neg (v : E) : coulomb (-v) = -coulomb v := by simp [coulomb]

lemma source_force (b x : E) :
    force (Fin.cons 1 q) (Fin.cons b a) x =
      coulomb (sourceMap q a x - x) - coulomb (b - x) := by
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
    ((coulomb_contDiffAt hv 1).differentiableAt one_ne_zero).hasFDerivAt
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
  have hbx : b - x ≠ 0 := sub_ne_zero.mpr (ha 0).symm
  let K := fderiv ℝ coulomb (b - x)
  let T := fderiv ℝ (sourceMap q a) x
  have hC : HasFDerivAt coulomb K (b - x) :=
    ((coulomb_contDiffAt hbx 1).differentiableAt one_ne_zero).hasFDerivAt
  have hT : HasFDerivAt (sourceMap q a) T x :=
    ((source_smooth q a hdom).differentiableAt one_ne_zero).hasFDerivAt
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
  rw [hfun, (((force_contDiffAt q a hx 1).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv]
  constructor
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z
    rw [he]
  · intro h y z he
    apply h
    change r • (fderiv ℝ (force q a) x) y = r • (fderiv ℝ (force q a) x) z at he
    exact (smul_right_injective E hr) he

lemma bad_sources_null (t : ℝ) (ht : t ≠ 0) :
    volume {b : E | ∃ x ∈ equilibria (Fin.cons t q) (Fin.cons b a),
      ¬ HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) x} = 0 := by
  let q' := fun j => t⁻¹ * q j
  let T := sourceMap q' a
  let bad := {x ∈ domain q' a | ¬ Function.Injective (fderiv ℝ T x)}
  have hnull : volume (T '' bad) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ T x)
    · exact fun x hx =>
        ((source_smooth q' a hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun hk => hx.2 (LinearMap.ker_eq_bot.mp hk))
  refine measure_mono_null ?_ hnull
  rintro b ⟨x, hx, hdeg⟩
  have he : (fun j : Fin (m + 1) => t⁻¹ * (Fin.cons t q : Fin (m + 1) → ℝ) j) =
      Fin.cons 1 q' := by
    ext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp [ht]
    · simp [q']
  have hx' : x ∈ equilibria (Fin.cons 1 q') (Fin.cons b a) := by
    rwa [← he, equilibria_scale _ (inv_ne_zero ht)]
  have hdeg' : ¬ HasNondegenerateHessianAt (potential (Fin.cons 1 q') (Fin.cons b a)) x := by
    simpa only [← he, hessian_scale_iff _ (inv_ne_zero ht) _ _ ((mem_eq _ _ _).mp hx).1] using hdeg
  obtain ⟨hd, hmap⟩ := (equilibrium_param q' a b x).mp hx'
  exact ⟨x, ⟨hd, fun hi => hdeg' ((regular_iff q' a hx').mpr hi)⟩, hmap⟩

end MovingSite

theorem exists_nonneutral_morse_sample {n : ℕ} (hn : 0 < n)
    (q₀ : Fin n → ℝ) (a₀ : Fin n → E) (ha₀ : Function.Injective a₀) (hq₀ : ∀ j, q₀ j ≠ 0)
    (T : Finset E) (hT : ∀ x ∈ T, x ∈ nondegenerateEquilibria q₀ a₀) :
    ∃ (q₁ : Fin n → ℝ) (a' : Fin n → E) (S₀ : Finset E),
      Function.Injective a' ∧ (∀ j, q₁ j ≠ 0) ∧ (∑ j, q₁ j) ≠ 0 ∧
      (∀ x ∈ equilibria q₁ a', HasNondegenerateHessianAt (potential q₁ a') x) ∧
      (∀ x ∈ S₀, x ∈ equilibria q₁ a') ∧ T.card ≤ S₀.card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpers := sampleEventually (q₀, a₀) T hT
  have hq_open : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), ∀ j, p.1 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    exact ((continuous_apply j).comp continuous_fst).continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (hq₀ j))
  have ha_open : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), Function.Injective p.2 := by
    have hpair : ∀ᶠ p : Params (m + 1) in 𝓝 (q₀, a₀), ∀ i j : Fin (m + 1), i ≠ j → p.2 i ≠ p.2 j := by
      apply eventually_all.mpr; intro i
      apply eventually_all.mpr; intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hc : Continuous (fun p : Params (m + 1) => (p.2 i, p.2 j)) :=
          ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply j).comp continuous_snd)
        have hne : (a₀ i, a₀ j) ∈ (Set.diagonal E)ᶜ := fun h => hij (ha₀ h)
        filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
          with p hp _ hEq
        exact hp hEq
    filter_upwards [hpair] with p hp i j hij
    by_contra hne
    exact hp i j hne hij
  have hall := (hpers.and (hq_open.and ha_open))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hall
  obtain ⟨P_q, hPq, P_a, hPa, hcombine⟩ := hall
  -- Choose q₁ near q₀ with ∑ j, q₁ j ≠ 0
  obtain ⟨ε, hε, hball_q⟩ := Metric.mem_nhds_iff.mp hPq
  let δq : ℝ := if (∑ j, q₀ j) = 0 then ε / 2 else 0
  let q₁ : Fin (m + 1) → ℝ := Function.update q₀ 0 (q₀ 0 + δq)
  have hq₁_mem : P_q q₁ := by
    apply hball_q
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [q₁, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      by_cases hsum : (∑ i, q₀ i) = 0
      · simp [δq, hsum, abs_of_pos (half_pos hε)]; linarith
      · simp [δq, hsum, hε]
    · simp [q₁, Function.update_of_ne hj, hε]
  have hsum_ne : (∑ j, q₁ j) ≠ 0 := by
    have hsum_eq : ∑ j, q₁ j = (∑ j, q₀ j) + δq := by
      rw [← Finset.add_sum_erase Finset.univ q₁ (Finset.mem_univ (0 : Fin (m + 1))),
          ← Finset.add_sum_erase Finset.univ q₀ (Finset.mem_univ (0 : Fin (m + 1)))]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), q₁ j =
          ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), q₀ j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest, show q₁ 0 = q₀ 0 + δq from Function.update_self 0 _ q₀]
      ring
    rw [hsum_eq]
    by_cases hsum : (∑ j, q₀ j) = 0
    · simp [δq, hsum]; linarith
    · simp [δq, hsum]
  -- Now move a 0 inside an open ball around a₀ 0, keeping a ∘ Fin.succ fixed
  let a_rest : Fin m → E := fun j => a₀ j.succ
  let q_rest : Fin m → ℝ := fun j => q₁ j.succ
  have hcons_cont : Continuous (fun b : E => Fin.cons (α := fun _ => E) b a_rest) := by
    rw [continuous_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_id
    · exact continuous_const
  have hcons_at : Fin.cons (α := fun _ => E) (a₀ 0) a_rest = a₀ := by
    ext j
    refine Fin.cases rfl (fun i => rfl) j
  have hb_nhds : {b : E | P_a (Fin.cons (α := fun _ => E) b a_rest)} ∈ 𝓝 (a₀ 0) :=
    hcons_cont.continuousAt.preimage_mem_nhds (by rwa [hcons_at])
  obtain ⟨ρ, hρ, hball_b⟩ := Metric.mem_nhds_iff.mp hb_nhds
  have hq₁_valid : ∀ j, q₁ j ≠ 0 := (hcombine hq₁_mem (mem_of_mem_nhds hPa)).2.1
  have hbad_null := bad_sources_null q_rest a_rest (q₁ 0) (hq₁_valid 0)
  have hball_pos : 0 < volume (Metric.ball (a₀ 0) ρ) :=
    Measure.measure_pos_of_mem_nhds volume (Metric.ball_mem_nhds _ hρ)
  have hdiff_ne : (Metric.ball (a₀ 0) ρ \
      {b : E | ∃ x ∈ equilibria (Fin.cons (q₁ 0) q_rest) (Fin.cons b a_rest),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons (q₁ 0) q_rest) (Fin.cons b a_rest)) x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_pos.not_ge (hbad_null ▸ measure_mono hemp)
  obtain ⟨b, hb_ball, hb_good⟩ := hdiff_ne
  have hq₁_cons : Fin.cons (q₁ 0) q_rest = q₁ := by
    ext j
    refine Fin.cases rfl (fun i => rfl) j
  have hres := hcombine hq₁_mem (hball_b hb_ball)
  obtain ⟨⟨S₀, hS₀, hcard⟩, hq₁_nz, ha'_inj⟩ := hres
  refine ⟨q₁, Fin.cons b a_rest, S₀, ha'_inj, hq₁_nz, hsum_ne, ?_,
    fun x hx => (hS₀ x hx).1, hcard⟩
  intro x hx
  by_contra hdeg
  exact hb_good ⟨x, hq₁_cons.symm ▸ hx, hq₁_cons.symm ▸ hdeg⟩
namespace H2Field
open Set KaehlerDifferential

/-- Prescribe the derivative of each element in a transcendence basis. -/
theorem prescribeBasis {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {v : ι → K}
    (hv : IsTranscendenceBasis ℚ v) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (v i) = w i := by
  let P := MvPolynomial ι ℚ
  let F := IntermediateField.adjoin ℚ (range v)
  let : Algebra ℚ (FractionRing P) := OreLocalization.instAlgebra
  let : Algebra ℚ F := F.algebra'
  let : SMul ℚ F := (inferInstance : Algebra ℚ F).toSMul
  let e : FractionRing P ≃+* F := hv.1.aevalEquivField.toRingEquiv
  let : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  let : IsScalarTower ℚ P F := IsScalarTower.of_algebraMap_eq (R := ℚ) (S := P) (A := F)
    (fun r => (RingHom.map_rat_algebraMap (algebraMap P F) r).symm)
  let eP : FractionRing P ≃ₐ[P] F :=
    { e with commutes' := fun _ => rfl }
  let : IsFractionRing P F := IsLocalization.isLocalization_of_algEquiv _ eP
  let : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  let : Algebra.IsAlgebraic F K := hv.isAlgebraic_field
  let : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let bF := (isBaseChange_of_formallyEtale ℚ P F).basis (mvPolynomialBasis ℚ ι)
  let bK := (isBaseChange_of_formallyEtale ℚ F K).basis bF
  have hb (i : ι) : bK i = D ℚ K (v i) := by
    change ((isBaseChange_of_formallyEtale ℚ F K).basis _) i = _
    rw [IsBaseChange.basis_apply]
    change map ℚ ℚ F K (((isBaseChange_of_formallyEtale ℚ P F).basis _) i) = _
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, map_D, map_D]
    congr 1
    change (e (algebraMap P (FractionRing P) (.X i)) : K) = v i
    exact hv.1.aevalEquivField_algebraMap_apply_coe (.X i) |>.trans (MvPolynomial.aeval_X _ _)
  refine ⟨linearMapEquivDerivation ℚ K (bK.constr K w), fun i => ?_⟩
  change bK.constr K w (D ℚ K (v i)) = w i
  rw [← hb, Module.Basis.constr_basis]

/-- Any prescribed coordinate velocities on an algebraically independent family extend to a
rational derivation of the ambient field. -/
theorem prescribe {ι K : Type} [Field K] [CharZero K] [Algebra ℚ K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) (w : ι → K) :
    ∃ δ : Derivation ℚ K K, ∀ i, δ (x i) = w i := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset (R := ℚ) hx.coe_range
  let f : ι → s := fun i => ⟨x i, hs (mem_range_self _)⟩
  have hf : Function.Injective f := fun i j h => hx.injective (congrArg Subtype.val h)
  let g : s → K := Function.extend f w (fun _ => 0)
  obtain ⟨δ, hδ⟩ := prescribeBasis hb g
  exact ⟨δ, fun i => (hδ (f i)).trans (hf.extend_apply _ _ _)⟩

end H2Field
open Cardinal Filter Topology

abbrev Der := Derivation ℚ ℝ ℝ

theorem flexible {I : Type} [Finite I] :
    ∃ z : I → ℝ, ∀ v : I → ℝ, ∃ D : Der, ∀ i, D (z i) = v i := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have h : ℵ₀ ≤ #s := by
    by_contra! hsmall
    let F := IntermediateField.adjoin ℚ s
    have : Algebra.IsAlgebraic F ℝ := by
      have ht := hs.isAlgebraic_field
      rw [Subtype.range_coe] at ht
      exact ht
    have hF : #F ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ s).trans
      (sup_le (sup_le (by simp) hsmall.le) le_rfl)
    have hr : #ℝ ≤ ℵ₀ := (Algebra.IsAlgebraic.cardinalMk_le_max F ℝ).trans
      (max_le hF le_rfl)
    exact not_le_of_gt (by simpa using aleph0_lt_continuum : ℵ₀ < #ℝ) hr
  obtain ⟨e⟩ : Nonempty (I ↪ s) := (lt_aleph0_of_finite I).le.trans h
  exact ⟨_, H2Field.prescribe (hs.1.comp e e.injective)⟩

-- Coordinate velocities can be prescribed arbitrarily in each block.
def Free {s : ℕ} (q : Fin s → ℝ) (b : Fin s → E) : Prop :=
  ∀ (u : Fin s → ℝ) (v : Fin s → Fin 3 → ℝ),
    ∃ D : Der, (∀ i, D (q i) = u i) ∧ ∀ i k, D (b i k) = v i k

theorem ratFixed (D : Der) (q : ℚ) : D (q : ℝ) = 0 :=
  D.map_algebraMap q

theorem denseFree {s : ℕ} (q : Fin s → ℝ) (b : Fin s → E) :
    ∃ᶠ p : (Fin s → ℝ) × (Fin s → E) in 𝓝 (q,b), Free p.1 p.2 := by
  obtain ⟨z, hz⟩ := flexible (I := Fin s ⊕ (Fin s × Fin 3))
  have ratseq (x : ℝ) : ∃ r : ℕ → ℚ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) :=
    by
      obtain ⟨r,_,_,hr⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono x
      exact ⟨r,hr⟩
  choose r hr using ratseq
  let Q (n : ℕ) (i : Fin s) := z (.inl i) + r (q i - z (.inl i)) n
  let B (n : ℕ) (i : Fin s) : E := WithLp.toLp 2
    (fun k => z (.inr (i,k)) + r (b i k - z (.inr (i,k))) n)
  have hQ : Tendsto Q atTop (𝓝 q) := tendsto_pi_nhds.mpr fun i => by
    simpa [Q] using (hr (q i - z (.inl i))).const_add (z (.inl i))
  have hB : Tendsto B atTop (𝓝 b) := tendsto_pi_nhds.mpr fun i => by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr ?_)
    intro k
    simpa [B] using (hr (b i k - z (.inr (i,k)))).const_add (z (.inr (i,k)))
  intro h
  obtain ⟨n,hn⟩ := ((hQ.prodMk_nhds hB).eventually h).exists
  apply hn
  intro u v
  obtain ⟨D,hD⟩ := hz (Sum.elim u (Function.uncurry v))
  refine ⟨D,fun i => ?_,fun i k => ?_⟩
  · simp [Q,map_add,hD,ratFixed]
  · simp [B,map_add,hD,ratFixed]

lemma di (D : Der) {r : ℝ} (hr : r ≠ 0) :
    D r⁻¹ = -(D r) / r ^ 2 := by
  have h := D.leibniz r r⁻¹
  rw [mul_inv_cancel₀ hr,Derivation.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at h
  field_simp at h ⊢
  nlinarith

def dot (u : Fin 3 → ℝ) (w : E) : ℝ := u 0*w 0 + u 1*w 1 + u 2*w 2

lemma sq3 (w : E) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

def vel (D : Der) (x : E) : E := WithLp.toLp 2 (fun k => D (x k))

lemma inner3 (x y : E) : ⟪x,y⟫_ℝ = dot x.ofLp y := by
  simp [dot,PiLp.inner_apply,Fin.sum_univ_succ,add_assoc,mul_comm]

lemma normVel (D : Der) (x : E) (hx : x ≠ 0) :
    D ‖x‖ = ‖x‖⁻¹ * ⟪x, vel D x⟫_ℝ := by
  have he := congrArg D (sq3 x)
  norm_num [D.leibniz_pow,smul_eq_mul] at he
  rw [inner3]
  field_simp [norm_ne_zero_iff.mpr hx]
  simp [dot,vel]
  linarith

lemma kernelVel (D : Der) {x : E} (h : x ≠ 0) :
    vel D (coulomb x) = fderiv ℝ coulomb x (vel D x) := by
  have hn := norm_ne_zero_iff.mpr h
  have hnorm : HasFDerivAt (fun z : E => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    simpa using dist_derivative 0 x h
  have hder := ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x
      (hnorm.pow 3)).smul (hasFDerivAt_id x)
  change HasFDerivAt coulomb _ x at hder
  rw [hder.fderiv]
  ext k
  simp [vel,coulomb,D.leibniz,di D (pow_ne_zero 3 hn),D.leibniz_pow,normVel D x h,
    smul_eq_mul,ContinuousLinearMap.smulRight_apply]
  ring

/-- Each span of two vectors is proper in three-space. -/
lemma span_pair_ne_top (v w : E) : Submodule.span ℝ {v,w} ≠ ⊤ := by
  classical
  let S : Finset E := {v,w}
  have hs : Module.finrank ℝ (Submodule.span ℝ (S : Set E)) ≤ 2 := by
    calc
      _ ≤ S.card := finrank_span_finset_le_card S
      _ ≤ 2 := by
        calc
          S.card ≤ ({w} : Finset E).card + 1 := Finset.card_insert_le v _
          _ = 2 := by simp
  intro h
  have heq : Submodule.span ℝ (S : Set E) = ⊤ := by simpa [S] using h
  rw [heq, finrank_top] at hs
  have hd : Module.finrank ℝ E ≤ 2 := hs
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  omega

/-- A single bend vector simultaneously avoids every prescribed site-anchor
pair for all real parameter values, including outside the unit interval. -/
theorem exists_common_bend {n m : ℕ} (a c : Fin n → E) (b : Fin m → E)
    (ha : ∀ i j, a i ≠ b j) (hc : ∀ i j, c i ≠ b j) :
    ∃ z : E, ∀ (i : Fin n) (j : Fin m) (t : ℝ),
      a i + t • (c i - a i) + (t * (1-t)) • z ≠ b j := by
  classical
  let P : Fin n × Fin m → Submodule ℝ E := fun ij =>
    Submodule.span ℝ {b ij.2 - a ij.1, c ij.1 - a ij.1}
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P
    (fun ij => span_pair_ne_top _ _)
  refine ⟨z, ?_⟩
  intro i j t h
  by_cases ht : t = 0
  · subst t
    exact ha i j (by simpa using h)
  by_cases ht1 : t = 1
  · subst t
    apply hc i j
    simpa using h
  have hco : t * (1-t) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr (Ne.symm ht1))
  have hv : (t * (1-t)) • z = (b j - a i) - t • (c i - a i) := by
    rw [← h]
    abel
  have hm : (t * (1-t)) • z ∈ P (i,j) := by
    rw [hv]
    apply Submodule.sub_mem
    · exact Submodule.subset_span (by simp)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact hz (i,j) ((P (i,j)).smul_mem_iff hco |>.mp hm)

/-- Both site arrays are connected by an entire analytic path avoiding every anchor. -/
theorem exists_analytic_path {n m : ℕ} (a c : Fin n → E) (b : Fin m → E)
    (ha : ∀ i j, a i ≠ b j) (hc : ∀ i j, c i ≠ b j) :
    ∃ A : ℝ → Fin n → E, A 0 = a ∧ A 1 = c ∧
      (∀ t i j, A t i ≠ b j) ∧ AnalyticOnNhd ℝ A Set.univ := by
  obtain ⟨z, hz⟩ := exists_common_bend a c b ha hc
  let A : ℝ → Fin n → E := fun t i => a i + t • (c i - a i) + (t * (1-t)) • z
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [A]
  · funext i
    simp [A]
  · intro t i j
    exact hz i j t
  · intro t _
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℝ (fun u : ℝ => a i + u • (c i - a i) + (u * (1-u)) • z) t
    fun_prop
open scoped ContDiff
variable {n m k : ℕ}

def invK (v : E) : E →L[ℝ] E :=
  ‖v‖ ^ 3 • ContinuousLinearMap.id ℝ E -
    ((3/2:ℝ) * ‖v‖) • (innerSL ℝ v).smulRight v

lemma cancelK {v : E} (h : v ≠ 0) (u : E) : invK v (dcoulomb v u) = u := by
  have hn := norm_ne_zero_iff.mpr h
  simp only [invK, dcoulomb, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, smul_sub, smul_smul]
  rw [mul_inv_cancel₀ (pow_ne_zero 3 hn), one_smul, sub_sub, ← add_smul]
  convert sub_zero u using 2
  conv_rhs => rw [← zero_smul ℝ v]
  congr 1
  field_simp
  ring

def block (s : Finset (Fin m)) (x b : Fin m → E) : (Fin m → E) →ₗ[ℝ] (Fin m → E) where
  toFun v i := v i + if i ∈ s then invK (x i - b i)
    (∑ j ∈ Finset.univ.erase i, dcoulomb (x i - b j) (v j)) else 0
  map_add' v w := by ext i : 1; simp only [Pi.add_apply]; split <;> simp [Finset.sum_add_distrib] <;> abel
  map_smul' c v := by ext i : 1; simp only [RingHom.id_apply, Pi.smul_apply]; split <;> simp [← Finset.smul_sum,smul_add]


abbrev V (m : ℕ) := Fin m → E
def delta (s : Finset (Fin m)) (x b : V m) := LinearMap.det (block s x b)

lemma delta_cont {s : Finset (Fin m)} {x b : V m}
    (h : ∀ i ∈ s, ∀ j, j ≠ i → x i ≠ b j) :
    ContinuousAt (fun p : V m × V m => delta s p.1 p.2) (x,b) := by
  let B := Module.finBasis ℝ (V m)
  suffices h : ∀ i j, ContinuousAt (fun p : V m × V m =>
      LinearMap.toMatrix B B (block s p.1 p.2) i j) (x,b) by
    simp only [delta, ← LinearMap.det_toMatrix B, Matrix.det_apply']
    fun_prop
  intro i j
  simp only [LinearMap.toMatrix_apply]
  change ContinuousAt (fun p : V m × V m => (B.coord i).toContinuousLinearMap
    (block s p.1 p.2 (B j))) (x,b)
  apply ContinuousAt.clm_apply continuousAt_const
  apply continuousAt_pi.mpr
  intro l
  simp only [block,LinearMap.coe_mk,AddHom.coe_mk]
  split
  next hl =>
    have hd : ContinuousAt (fun p : V m × V m =>
        ∑ r ∈ Finset.univ.erase l, dcoulomb (p.1 l - p.2 r) (B j r)) (x,b) := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro r hr
      change ContinuousAt _ _
      have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h l hl r (Finset.ne_of_mem_erase hr)))
      simp only [dcoulomb, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      fun_prop (disch := exact pow_ne_zero _ hn)
    simp only [invK, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    fun_prop
  next => fun_prop

lemma delta_analytic (s : Finset (Fin m)) (x : V m) (A : ℝ → V m)
    (ha : AnalyticOnNhd ℝ A Set.univ) (hne : ∀ t i j, A t i ≠ x j) :
    AnalyticOnNhd ℝ (fun t => delta s x (A t)) Set.univ := by
  let B := Module.finBasis ℝ (V m)
  have hd (i j : Fin (Module.finrank ℝ (V m))) (t : ℝ) : ContDiffAt ℝ ω
      (fun u => LinearMap.toMatrix B B (block s x (A u)) i j) t := by
    simp only [LinearMap.toMatrix_apply]
    change ContDiffAt ℝ ω (fun u => (B.coord i).toContinuousLinearMap
      (block s x (A u) (B j))) t
    apply ContDiffAt.clm_apply contDiffAt_const
    apply contDiffAt_pi.mpr
    intro l
    have hA : ContDiffAt ℝ ω A t := (ha t trivial).contDiffAt
    have hn (r : Fin m) := sub_ne_zero.mpr (hne t r l).symm
    have hnorm (r : Fin m) : ContDiffAt ℝ ω (fun u => ‖x l - A u r‖) t :=
      ContDiffAt.norm ℝ (by fun_prop) (hn r)
    simp only [block,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · have hsum : ContDiffAt ℝ ω (fun u => ∑ r ∈ Finset.univ.erase l,
          dcoulomb (x l - A u r) (B j r)) t := by
        apply ContDiffAt.sum
        intro r _
        have hi : ContDiffAt ℝ ω (fun u => ⟪x l - A u r, B j r⟫_ℝ) t :=
          ContDiffAt.inner ℝ (by fun_prop) contDiffAt_const
        simp only [dcoulomb, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
        fun_prop (disch := first | exact hn r | exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hn r)))
      have hi : ContDiffAt ℝ ω (fun u => ⟪x l - A u l,
          ∑ r ∈ Finset.univ.erase l, dcoulomb (x l - A u r) (B j r)⟫_ℝ) t :=
        ContDiffAt.inner ℝ (by fun_prop) hsum
      simp only [invK, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      fun_prop (disch := exact hn l)
    · fun_prop
  intro t _
  apply ContDiffAt.analyticAt
  simp only [delta, ← LinearMap.det_toMatrix B, Matrix.det_apply']
  fun_prop (disch := aesop)



def good (s : Finset (Fin m)) (x : V m) : Set (V m) :=
  {b | (∀ i j, b i ≠ x j) ∧ delta s x b ≠ 0}

lemma avoid (x : V m) : Dense {b : V m | ∀ i j, b i ≠ x j} := by
  have h := dense_pi (α := fun _ : Fin m => E) (s := fun _ => (range x)ᶜ) univ
    (fun i _ => (finite_range x).countable.dense_compl ℝ)
  exact fun z => closure_mono (t := {b : V m | ∀ i j, b i ≠ x j}) (s := univ.pi (fun _ : Fin m => (range x)ᶜ)) (fun ⦃b⦄ hb i j he => hb i trivial ⟨j,he.symm⟩) (h z)

lemma good_open (s : Finset (Fin m)) (x : V m) : IsOpen (good s x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨hb,hd⟩
  have hc := delta_cont (s := s) (x := x) (b := b) (fun i _ j _ => (hb j i).symm)
  have h1 : ∀ᶠ c in 𝓝 b, ∀ i j, c i ≠ x j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (continuous_apply i).continuousAt.eventually_ne (hb i j)
  exact h1.and ((hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
    (isOpen_compl_singleton.mem_nhds hd))

lemma good_dense (s : Finset (Fin m)) (x : V m)
    (hx : ∀ i ∈ s, ∀ j, j ≠ i → x i ≠ x j) : Dense (good s x) := by
  have hd : delta s x x ≠ 0 := by
    have h : block s x x = LinearMap.id := by
      ext v i : 2
      simp [block,invK]
    simp [delta,h]
  have he : ∀ᶠ b in 𝓝 x, delta s x b ≠ 0 :=
    ((delta_cont hx).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      (isOpen_compl_singleton.mem_nhds hd)
  obtain ⟨c,hc,hc'⟩ := ((mem_closure_iff_frequently.mp (avoid x x)).and_eventually he).exists
  suffices h : {b : V m | ∀ i j, b i ≠ x j} ⊆ closure (good s x) from
    fun b => closure_minimal h isClosed_closure (avoid x b)
  intro b hb
  obtain ⟨A,h0,h1,hn,ha⟩ := exists_analytic_path b c x hb hc
  have hu := delta_analytic s x A ha hn
  have hfreq : ∀ᶠ u in 𝓝[≠] (0:ℝ), delta s x (A u) ≠ 0 := by
    by_contra hf
    have hz := hu.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ 0) (by simpa using hf)
    exact hc' (by simpa [h1] using hz (mem_univ 1))
  rw [← h0]
  exact mem_closure_of_tendsto (ha 0 trivial).continuousAt.continuousWithinAt
    (hfreq.mono fun u h => ⟨hn u,h⟩)


open Polynomial in
lemma indep {I : Type} (x : I → ℝ) (h : ∀ f : I → ℝ, ∃ D : Der, ∀ i, D (x i) = f i) :
    AlgebraicIndependent ℚ x := by
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap ℚ ℝ).injective
  intro t _ _ i hi
  obtain ⟨D,hD⟩ := h (fun j => if j = i then 1 else 0)
  let R := Algebra.adjoin ℚ (x '' t)
  have hR (c : R) : D (algebraMap R ℝ c) = 0 := by
    change D c.val = 0
    apply Algebra.adjoin_induction (p := fun z _ => D z = 0) _ _ _ _ c.property
    · rintro _ ⟨j,hj,rfl⟩
      simp [hD,show j ≠ i from fun e => hi (e ▸ hj)]
    · exact fun r => D.map_algebraMap r
    · intro a b _ _ ha hb; simp [ha,hb]
    · intro a b _ _ ha hb; simp [D.leibniz,ha,hb]
  have hd (p : R[X]) : D (aeval (x i) p) = aeval (x i) (derivative p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [derivative_mul,derivative_X_pow, D.leibniz, D.leibniz_pow,show D a.val = 0 from hR a,hD,smul_eq_mul]
  let rec hz (p : R[X]) (hp : aeval (x i) p = 0) : p = 0 := by
    by_cases hn : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hn] at hp ⊢
      rw [aeval_C] at hp
      rw [show p.coeff 0 = 0 from Subtype.ext hp, map_zero]
    have hh := hz (derivative p) (by rw [← hd,hp,map_zero])
    rw [eq_C_of_derivative_eq_zero hh] at hp ⊢
    rw [aeval_C] at hp
    rw [show p.coeff 0 = 0 from Subtype.ext hp, map_zero]
  termination_by p.natDegree
  decreasing_by exact natDegree_derivative_lt hn
  exact fun ⟨p,hp,he⟩ => hp (hz p he)

def W (p : Params n) (b : V m) (t : ℝ) : Params (n+m) :=
  (Fin.append p.1 (fun _ : Fin m => t^2), Fin.append p.2 b)

lemma forceW (p : Params n) (b : V m) (t : ℝ) (x : E) :
    force (W p b t).1 (W p b t).2 x =
    force p.1 p.2 x + t^2 • ∑ j, coulomb (x-b j) := by
  simp [W,force, Fin.sum_univ_add, Finset.smul_sum]

lemma awayW (p : Params n) (b : V m) (t : ℝ) (x : E) :
    (∀ i, x ≠ (W p b t).2 i) ↔ (∀ i, x ≠ p.2 i) ∧ (∀ j, x ≠ b j) := by
  simp [W,Fin.forall_fin_add]

def J (x : E) (b : V m) (v : V m) := ∑ j, dcoulomb (x - b j) (v j)

lemma diffEq (p : Params n) (b : V m) (t : ℝ) (x : E)
    (hx : x ∈ equilibria (W p b t).1 (W p b t).2)
    (D : Der) (hp : ∀ i, D (p.1 i) = 0) (ha : ∀ i, vel D (p.2 i) = 0)
    (ht : D t = 0) :
    fderiv ℝ (force (W p b t).1 (W p b t).2) x (vel D x) =
      t^2 • J x b (fun j => vel D (b j)) := by
  let c := W p b t
  obtain ⟨hs,hz⟩ := (mem_eq c.1 c.2 x).mp hx
  have hc (i) : D (c.1 i) = 0 := by
    revert i
    simp [c,W,Fin.forall_fin_add, hp, pow_two,D.leibniz,ht]
  have hder (i) := (hasFDerivAt_coulomb (sub_ne_zero.mpr (hs i))).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (c.2 i))
  have hf := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hder j).const_smul (c.1 j))
  change HasFDerivAt (force c.1 c.2) _ x at hf
  have hsum : (∑ i, c.1 i • dcoulomb (x-c.2 i) (vel D (c.2 i))) =
      t^2 • J x b (fun j => vel D (b j)) := by
    simp [c,W,Fin.sum_univ_add,J,ha,Finset.smul_sum]
  rw [← hsum, hf.fderiv, _root_.sum_apply]
  apply sub_eq_zero.mp
  have hv : vel D (force c.1 c.2 x) = 0 := by rw [hz]; ext; simp [vel]
  rw [← hv, ← Finset.sum_sub_distrib]
  ext k
  let πk : E →L[ℝ] ℝ := EuclideanSpace.proj k
  change πk (∑ i, _) = D (πk (force c.1 c.2 x))
  rw [force,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := kernelVel D (sub_ne_zero.mpr (hs i))
  rw [(hasFDerivAt_coulomb (sub_ne_zero.mpr (hs i))).fderiv,
    show vel D (x-c.2 i) = vel D x - vel D (c.2 i) by ext; simp [vel],map_sub] at he
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ← smul_sub, ← he]
  simp [πk,vel,D.leibniz,hc,smul_eq_mul]


def Full (x : Fin k → E) (b : V m) : Prop := ∀ u : V k, ∃ v : V m, ∀ i, J (x i) b v = u i

lemma rank_of_delta (x : V k) (b : V m) (e : Fin k ↪ Fin m)
    (z : V m) (hz : ∀ i, z (e i) = x i) (hx : ∀ i j, x i ≠ b j)
    (hd : delta (Finset.univ.image e) z b ≠ 0) : Full x b := by
  classical
  intro u
  let s := Finset.univ.image e
  let U := Function.extend e u (fun _ => 0)
  obtain ⟨v,hv⟩ := ((block s z b).equivOfDetNeZero hd).surjective
    (fun i => invK (z i - b i) (U i))
  change block s z b v = _ at hv
  refine ⟨v,fun i => ?_⟩
  have hi : e i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have h := congrFun hv (e i)
  simp only [block,LinearMap.coe_mk,AddHom.coe_mk,hi,if_true,hz,U,e.injective.extend_apply] at h
  have hn := sub_ne_zero.mpr (hx i (e i))
  have hs : Function.Surjective (dcoulomb (x i - b (e i))) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (dcoulomb (x i - b (e i))).toLinearMap) rfl).mp
      (by have h := kernel_injective hn; rw [(hasFDerivAt_coulomb hn).fderiv] at h; exact h)
  have hin : Function.LeftInverse (dcoulomb (x i - b (e i))) (invK (x i - b (e i))) := by
    intro y; obtain ⟨a,rfl⟩ := hs y; rw [cancelK hn]
  apply hin.injective
  unfold J
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e i)),map_add,cancelK hn]
  exact h


def Generic (U : Set E) (b : V m) : Prop :=
  Function.Injective b ∧ (∀ j, b j ∉ U) ∧ ∀ (s : Finset (Fin m)) (x : V m),
    (∀ i, x i ∈ U) → (∀ i ∈ s, ∀ j, j ≠ i → x i ≠ x j) → delta s x b ≠ 0

lemma inj_near {a : V m} (ha : Function.Injective a) :
    ∀ᶠ b in 𝓝 a, Function.Injective b := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [((continuous_apply i).continuousAt.prodMk_nhds
      (continuous_apply j).continuousAt) (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (a i,a j) ∈ (Set.diagonal E)ᶜ from ha.ne h))] with b hb
    exact fun e => (hb e).elim

lemma generic_exists (U : Set E) (hu : U.Countable) (hm : 0 < m) :
    ∃ b : V m, Generic U b := by
  classical
  let := hu.to_subtype
  let I := {p : Finset (Fin m) × (Fin m → U) //
    ∀ i ∈ p.1, ∀ j, j ≠ i → (p.2 i).val ≠ (p.2 j).val}
  let G (i : I) := good i.val.1 (fun j => (i.val.2 j).val)
  have hd : Dense (⋂ i, G i) := dense_iInter_of_isOpen
    (fun _ => good_open _ _) (fun i => good_dense _ _ i.property)
  let e : Fin m ↪ E := Fin.valEmbedding.trans (Infinite.natEmbedding E)
  obtain ⟨b,hb,hi⟩ := ((mem_closure_iff_frequently.mp (hd e)).and_eventually
    (inj_near e.injective)).exists
  rw [mem_iInter] at hb
  refine ⟨b,hi,fun j hj => ?_,fun s x hx h => ?_⟩
  · exact (hb ⟨(∅,fun _ => ⟨b j,hj⟩),by simp⟩).1 j ⟨0,hm⟩ rfl
  · exact (hb ⟨(s,fun i => ⟨x i,hx i⟩),h⟩).2

lemma matching (x : V k) (b : V m) (hk : k ≤ m) (hx : Function.Injective x)
    (hb : Function.Injective b) :
    ∃ e : Fin k ↪ Fin m, ∀ i j, x i = b j → e i = j := by
  classical
  let I := {i // x i ∈ range b}
  choose g hg using fun i : I => i.property
  have hin : Function.Injective g := fun i j h =>
    Subtype.ext (hx ((hg i).symm.trans ((congrArg b h).trans (hg j))))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : I => Fin.castLE hk i.val) g
    (fun _ _ h => Subtype.ext (Fin.ext (congrArg (@Fin.val m) h))) hin
  refine ⟨⟨fun i => σ (Fin.castLE hk i), fun i j h => Fin.ext (congrArg (@Fin.val m) (σ.injective h))⟩,?_⟩
  intro i j h
  let r : I := ⟨i,j,h.symm⟩
  exact (hσ r).trans (hb ((hg r).trans h))


lemma full_near {U : Set E} {d : E} (hd : d ∈ U)
    {b : V m} (hb : Generic U b) (hk : k ≤ m)
    {x : V k} (hx : Function.Injective x) (hm : ∀ i, (x i ∈ U ∧ x i ≠ d) ∨ x i ∈ range b) :
    ∀ᶠ p : V k × V m in 𝓝 (x,b), (∀ i j, p.1 i ≠ p.2 j) → Full p.1 p.2 := by
  classical
  obtain ⟨e,he⟩ := matching x b hk hx hb.1
  let z (w : V k) : V m := Function.extend e w (fun _ => d)
  have ze (w : V k) (i) : z w (e i) = w i := e.injective.extend_apply _ _ _
  have zc : Continuous z := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [ze]; exact continuous_apply i
    · simp only [z, Function.extend_apply' _ _ _ hj]
      exact continuous_const
  let s := Finset.univ.image e
  have hj (j) : j ∈ s ↔ j ∈ range e := by simp [s,mem_range]
  have hz (j) (h : j ∈ s) : (z x j ∈ U ∧ z x j ≠ d) ∨ z x j = b j := by
    obtain ⟨i,rfl⟩ := (hj j).mp h
    rw [ze]
    rcases hm i with h | ⟨l,hl⟩
    · exact Or.inl h
    · exact Or.inr (by rw [he i l hl.symm,hl])
  have hne : ∀ i ∈ s, ∀ j, j ≠ i → z x i ≠ b j := by
    intro i hi j hji h
    rcases hz i hi with hu | hu
    · exact hb.2.1 j (h ▸ hu.1)
    · exact hji (hb.1 (h.symm.trans hu))
  let r := s.filter fun i => z x i ∈ U
  let y (i : Fin m) := if i ∈ r then z x i else d
  have hy (i) : y i ∈ U := by
    unfold y; split
    next h => exact (Finset.mem_filter.mp h).2
    next => exact hd
  have hd' := hb.2.2 r y hy (by
    intro i hi j hji
    rw [show y i = z x i from if_pos hi]
    obtain ⟨his,hiu⟩ := Finset.mem_filter.mp hi
    by_cases h : j ∈ r
    · rw [show y j = z x j from if_pos h]
      obtain ⟨l,rfl⟩ := (hj i).mp his
      obtain ⟨a,rfl⟩ := (hj j).mp (Finset.mem_filter.mp h).1
      rw [ze,ze]; exact fun heq => hji (congrArg e (hx heq).symm)
    · rw [show y j = d from if_neg h]
      exact ((hz i his).resolve_right (fun heq => hb.2.1 i (heq ▸ hiu))).2)
  have eq : block s (z x) b = block r y b := by
    apply LinearMap.ext; intro v; funext i
    simp only [block,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hi : i ∈ r
    · simp [hi,(Finset.mem_filter.mp hi).1,y]
    · rw [if_neg hi]
      by_cases h : i ∈ s
      · have h0 := (hz i h).resolve_left (fun a => hi (Finset.mem_filter.mpr ⟨h,a.1⟩))
        simp [h,h0,invK]
      · simp [h]
  have h0 : delta s (z x) b ≠ 0 := by unfold delta; rw [eq]; exact hd'
  have hc : Continuous (fun p : V k × V m => (z p.1,p.2)) := by fun_prop
  filter_upwards [((delta_cont hne).tendsto.comp (hc.tendsto (x,b))).eventually
    (isOpen_compl_singleton.mem_nhds h0)] with p hp
  exact fun h => rank_of_delta _ _ e _ (ze p.1) h hp


abbrev Data (n m : ℕ) := Params n × V m × ℝ
def arr (c : Data n m) := W c.1 c.2.1 c.2.2
def root (c : Data n m) (x : E) := x ∈ equilibria (arr c).1 (arr c).2

lemma root_eq {c : Data n m} {x : E} (h : root c x) :
    ((∀ i, x ≠ c.1.2 i) ∧ (∀ j, x ≠ c.2.1 j)) ∧
    force c.1.1 c.1.2 x + c.2.2^2 • ∑ j, coulomb (x-c.2.1 j) = 0 := by
  simpa only [root,arr,mem_eq,awayW,forceW] using h

lemma arr_cont : Continuous (arr (n:=n) (m:=m)) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> rw [Fin.forall_fin_add] <;>
    simp only [Fin.append_left,Fin.append_right] <;> constructor <;> intro i <;> fun_prop

lemma scaleK (x : E) {r : ℝ} (hr : 0 < r) : coulomb (r • x) = (r^2)⁻¹ • coulomb x := by
  simp only [coulomb,norm_smul,Real.norm_of_nonneg hr.le,smul_smul,mul_pow,mul_inv_rev]
  congr 1
  field_simp

abbrev L := (hyperfilter ℕ : Filter ℕ)

lemma limit_in {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {u : ℕ → X} (hu : ∀ᶠ i in L, u i ∈ K) : ∃ x ∈ K, Tendsto u L (𝓝 x) := by
  exact hk.ultrafilter_le_nhds ((hyperfilter ℕ).map u) (le_principal_iff.mpr hu)

lemma root_limit {u : ℕ → Params n} {p : Params n} (hu : Tendsto u L (𝓝 p))
    (ht : (∑ i, p.1 i) ≠ 0) {w : ℕ → E}
    (hw : ∀ᶠ i in L, force (u i).1 (u i).2 (w i) = 0) :
    ∃ x, Tendsto w L (𝓝 x) := by
  by_cases h : ∃ r : ℝ, ∀ᶠ i in L, w i ∈ Metric.closedBall 0 r
  · obtain ⟨r,hr⟩ := h
    obtain ⟨x,_,hx⟩ := limit_in (isCompact_closedBall _ _) hr
    exact ⟨x,hx⟩
  have hn : Tendsto (fun i => ‖w i‖) L atTop := by
    apply tendsto_atTop.2
    intro r
    have hr : ∃ᶠ i in L, w i ∉ Metric.closedBall 0 r := by
      exact fun he => not_exists.mp h r (he.mono fun _ hh => not_not.mp hh)
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp hr] with i hi
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hi
    exact hi.le
  let t (i : ℕ) := ‖w i‖⁻¹
  have ht0 : Tendsto t L (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hp : ∀ᶠ i in L, 0 < t i := (hn.eventually (eventually_gt_atTop 0)).mono
    fun _ hi => inv_pos.mpr hi
  obtain ⟨y,hy,hy'⟩ := limit_in (isCompact_sphere (0:E) 1) (u := fun i => t i • w i)
    (hp.mono fun i hi => by
      have hn' := (inv_pos.mp hi).ne'
      simp [norm_smul,Real.norm_of_nonneg hi.le,t,hn'])
  have hy0 : y ≠ 0 := by intro he; simp [he] at hy
  have hc : Tendsto (fun i => ∑ j, (u i).1 j • coulomb (t i • w i - t i • (u i).2 j))
      L (𝓝 (∑ j, p.1 j • coulomb y)) := by
    apply tendsto_finsetSum
    intro j _
    have h1 := tendsto_pi_nhds.mp hu.fst_nhds j
    have h2 := tendsto_pi_nhds.mp hu.snd_nhds j
    exact h1.smul (((coulomb_contDiffAt hy0 1).continuousAt.tendsto).comp
      (by simpa using hy'.sub (ht0.smul h2)))
  have hz := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0:E)) |>.congr' (by
    filter_upwards [hw,hp] with i he hi
    simp only [← smul_sub,scaleK _ hi,smul_comm ((u i).1 _),← Finset.smul_sum]
    change 0 = _ • force _ _ _
    rw [he,smul_zero]))
  rw [← Finset.sum_smul] at hz
  exact (smul_ne_zero ht (show coulomb y ≠ 0 by
    intro he; apply hy0; simpa [he,undo] using (undo_coulomb y).symm) hz).elim


abbrev center (p : Params n) (b : V m) : Data n m := (p,b,0)

def Valid (p : Params n) : Prop :=
  Function.Injective p.2 ∧ (∀ i, p.1 i ≠ 0) ∧ (∑ i, p.1 i) ≠ 0 ∧
  ∀ x ∈ equilibria p.1 p.2, HasNondegenerateHessianAt (potential p.1 p.2) x

def sites (p : Params n) := range p.2 ∪ equilibria p.1 p.2

def GraphAt (c : Data n m) (x : E) : Prop :=
  ∃ g : Data n m → E, ∀ᶠ y : Data n m × E in 𝓝 (c,x), 0 < y.1.2.2 → root y.1 y.2 → g y.1 = y.2

lemma makeGraph {c : Data n m} {x : E} (F : Data n m × E → E)
    (hf : ContDiffAt ℝ 1 F (c,x)) (hz : F (c,x) = 0)
    (hi : Function.Injective (fderiv ℝ (fun y => F (c,y)) x))
    (he : ∀ᶠ y : Data n m × E in 𝓝 (c,x), 0 < y.1.2.2 → root y.1 y.2 → F y = 0) :
    GraphAt c x := by
  let A := fderiv ℝ (fun y => F (c,y)) x
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) rfl).mp hi
  have hin : ((fderiv ℝ F (c,x)).comp (.inr ℝ (Data n m) E)).IsInvertible := by
    rw [← ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) c x)).fderiv]
    exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  refine ⟨hf.implicitFunction one_ne_zero hin,?_⟩
  filter_upwards [he,hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hin] with y hy hh
  exact fun ht h => hh.mp ((hy ht h).trans hz.symm)

abbrev Y (n m : ℕ) := Data n m × E
def partialF (s : Finset (Fin n)) (r : Finset (Fin m)) (y : Y n m) :=
  (∑ i ∈ s, y.1.1.1 i • coulomb (y.2-y.1.1.2 i)) +
    y.1.2.2^2 • ∑ j ∈ r, coulomb (y.2-y.1.2.1 j)

lemma partial_smooth {s : Finset (Fin n)} {r : Finset (Fin m)} {p : Params n} {b : V m} {x : E}
    (hs : ∀ i ∈ s, x ≠ p.2 i) (hr : ∀ j ∈ r, x ≠ b j) :
    ContDiffAt ℝ 1 (partialF s r) (center p b,x) := by
  unfold partialF
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro i hi
    refine ContDiffAt.fun_smul (by fun_prop) ?_
    exact (coulomb_contDiffAt (sub_ne_zero.mpr (hs i hi)) 1).comp (center p b,x)
      (f := fun y : Y n m => y.2-y.1.1.2 i) (by fun_prop)
  · refine ContDiffAt.fun_smul (by fun_prop) ?_
    apply ContDiffAt.sum
    intro j hj
    exact (coulomb_contDiffAt (sub_ne_zero.mpr (hr j hj)) 1).comp (center p b,x)
      (f := fun y : Y n m => y.2-y.1.2.1 j) (by fun_prop)

lemma oldGraph {p : Params n} {b : V m} {x : E}
    (hp : Valid p) (he : x ∈ equilibria p.1 p.2) (hb : ∀ j, x ≠ b j) :
    GraphAt (center p b) x := by
  obtain ⟨h,hz⟩ := (mem_eq _ _ _).mp he
  have hf : (fun y => partialF Finset.univ Finset.univ (center p b,y)) = force p.1 p.2 := by
    funext y; simp [partialF,force]
  refine makeGraph _ (partial_smooth (s := .univ) (r := .univ) (fun i _ => h i)
    (fun j _ => hb j)) (congrFun hf x |>.trans hz) ?_ ?_
  · rw [hf]; exact (hessian_iff_inj _ _ h).mp (hp.2.2.2 x he)
  · exact Eventually.of_forall fun _ _ hy => (root_eq hy).2

lemma probeGraph {p : Params n} {b : V m} (hb : Generic (sites p) b) (j : Fin m) :
    GraphAt (center p b) (b j) := by
  have ha (i) : b j ≠ p.2 i := fun e => hb.2.1 j (Or.inl ⟨i,e.symm⟩)
  let F := partialF (n:=n) Finset.univ (Finset.univ.erase j)
  have hf : ContDiffAt ℝ 1 F (center p b,b j) := partial_smooth
    (fun i _ => ha i) (fun i hi => hb.1.ne (Finset.ne_of_mem_erase hi).symm)
  have hn : -F (center p b,b j) ≠ 0 := by
    rw [neg_ne_zero]
    simp only [F,partialF,center,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_smul,add_zero]
    exact fun h => hb.2.1 j (Or.inr ((mem_eq _ _ _).mpr ⟨ha,h⟩))
  let G (y : Y n m) := y.2-y.1.2.1 j-y.1.2.2 • undo (-F y)
  have hg : ContDiffAt ℝ 1 G (center p b,b j) := by
    have hu := (undo_smooth hn).comp (center p b,b j) hf.neg
    unfold G
    refine ContDiffAt.sub (by fun_prop) (ContDiffAt.fun_smul (by fun_prop) ?_)
    exact hu
  refine makeGraph G hg (by simp [G,center]) ?_ ?_
  · have he : (fun y => G (center p b,y)) = fun y => y-b j := by funext y; simp [G,center]
    rw [he]
    change Function.Injective (fderiv ℝ (fun y => id y - b j) (b j))
    rw [((hasFDerivAt_id (𝕜:=ℝ) (b j)).sub_const (b j)).fderiv]
    exact Function.injective_id
  · -- positive probe scale
    apply Eventually.of_forall
    intro y ht hy
    have hz := (root_eq hy).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),smul_add,add_comm
      (y.1.2.2^2 • coulomb _),← add_assoc] at hz
    have he : -F y = y.1.2.2^2 • coulomb (y.2-y.1.2.1 j) :=
      (eq_neg_of_add_eq_zero_right hz).symm
    unfold G
    rw [he]
    have hh := scaleK (y.2-y.1.2.1 j) (inv_pos.mpr ht)
    rw [inv_pow,inv_inv] at hh
    rw [← hh,undo_coulomb,smul_inv_smul₀ ht.ne',sub_self]

theorem equilibria_discrete (q : Fin n → ℝ) (a : Fin n → E)
    (hnd : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    IsDiscrete (equilibria q a) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let V := potential q a
  let H := fderiv ℝ (fderiv ℝ V) x
  have hker : H.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := hnd x hx v h
    apply hw
    simpa [iteratedFDeriv_two_apply, H, V] using congrArg (fun l : E →L[ℝ] ℝ => l w) hv
  have hdim := (toDual ℝ E).toLinearEquiv.finrank_eq
  let L := ContinuousLinearEquiv.ofBijective H hker
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mp hker)
  have hs : ContDiffAt ℝ 2 V x := by
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const
      (fun h => hx.1 ⟨i, h.symm⟩)) (dist_ne_zero.mpr fun h => hx.1 ⟨i, h.symm⟩)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hd.hasStrictFDerivAt (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)


lemma countSites {p : Params n} (hp : Valid p) : (sites p).Countable := by
  apply (finite_range p.2).countable.union
  let : DiscreteTopology (equilibria p.1 p.2) := isDiscrete_iff_discreteTopology.mp (equilibria_discrete _ _ hp.2.2.2)
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)


lemma classify {p : Params n} {b : V m} (hp : Valid p) (hb : Generic (sites p) b)
    {c : ℕ → Data n m} (hc : Tendsto c L (𝓝 (center p b))) {w : ℕ → E} {x : E}
    (hw : Tendsto w L (𝓝 x)) (he : ∀ i, root (c i) (w i)) :
    (x ∈ equilibria p.1 p.2 ∨ x ∈ range b) ∧ GraphAt (center p b) x := by
  by_cases h : x ∈ range b
  · refine ⟨Or.inr h,?_⟩
    obtain ⟨j,rfl⟩ := h
    exact probeGraph hb j
  have hx (j) (_ : j ∈ Finset.univ) : x ≠ b j := fun e => h ⟨j,e.symm⟩
  have hy := hc.prodMk_nhds hw
  have ha (i) : x ≠ p.2 i := by
    intro eq
    have hf := partial_smooth (s := Finset.univ.erase i) (p := p)
      (fun j hj => eq.symm ▸ hp.1.ne (Finset.ne_of_mem_erase hj).symm) hx
    let F := partialF (Finset.univ.erase i) (Finset.univ (α:= Fin m))
    have ht : Tendsto (fun l => F (c l,w l)) L (𝓝 (F (center p b,x))) :=
      hf.continuousAt.tendsto.comp hy
    have hq := tendsto_pi_nhds.mp hc.fst_nhds.fst_nhds i
    have hd := hw.sub (tendsto_pi_nhds.mp hc.fst_nhds.snd_nhds i)
    have hs : Tendsto (fun l => ‖w l - (c l).1.2 i‖^2 * ‖F (c l,w l)‖) L (𝓝 0) := by
      simpa [center,eq] using (hd.norm.pow 2).mul ht.norm
    have hs' : Tendsto (fun l => |(c l).1.1 i|) L (𝓝 0) := by
      apply hs.congr'
      apply Eventually.of_forall
      intro l
      obtain ⟨⟨hl,_⟩,hz⟩ := root_eq (he l)
      unfold force at hz
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_assoc] at hz
      have hf' : F (c l,w l) = -((c l).1.1 i • coulomb (w l - (c l).1.2 i)) :=
        eq_neg_of_add_eq_zero_right hz
      dsimp only
      rw [hf',norm_neg,norm_smul,Real.norm_eq_abs,norm_coulomb]
      have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hl i))
      field_simp
    exact hp.2.1 i (abs_eq_zero.mp (tendsto_nhds_unique hq.abs hs'))
  have hf := partial_smooth (s := .univ) (p := p) (fun j _ => ha j) hx
  have hz := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hy)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (root_eq (he i)).2.symm))
  have h0 : x ∈ equilibria p.1 p.2 := (mem_eq _ _ _).mpr ⟨ha,by
    simpa [partialF,center,force] using hz⟩
  exact ⟨Or.inl h0,oldGraph hp h0 fun j => hx j (Finset.mem_univ _)⟩

lemma full_eventually {p : Params n} {b : V m} (hp : Valid p) (hb : Generic (sites p) b)
    (hn : 0 < n) (hk : k ≤ m) :
    ∀ᶠ c in 𝓝 (center p b), 0 < c.2.2 → ∀ x : V k, Function.Injective x →
      (∀ i, root c (x i)) → Full x c.2.1 := by
  classical
  by_contra h
  have hf : ∃ᶠ c in 𝓝 (center p b), 0 < c.2.2 ∧ ∃ x : V k,
      Function.Injective x ∧ (∀ i, root c (x i)) ∧ ¬ Full x c.2.1 := by
    intro hn'
    apply h
    filter_upwards [hn'] with c hh
    intro ht x hi he
    exact Classical.byContradiction fun hn => hh ⟨ht,x,hi,he,hn⟩
  obtain ⟨c,ht,hd⟩ := exists_seq_forall_of_frequently hf
  choose w hi he hf' using fun l => (hd l).2
  have hc : Tendsto c L (𝓝 (center p b)) := ht.mono_left (by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
  have htot : (∑ i, (arr (center p b)).1 i) ≠ 0 := by
    simpa [arr,center,W,Fin.sum_univ_add] using hp.2.2.1
  choose x hx using fun i => root_limit ((arr_cont.tendsto _).comp hc) htot
    (w := fun l => w l i) (Eventually.of_forall fun l => ((mem_eq _ _ _).mp (he l i)).2)
  have hm (i) := classify hp hb hc (hx i) (fun l => he l i)
  have hin : Function.Injective x := by
    intro i j hij
    obtain ⟨g,hg⟩ := (hm j).2
    have hxi := hx i
    rw [hij] at hxi
    obtain ⟨l,h1,h2⟩ := (((hc.prodMk_nhds hxi).eventually hg).and
      ((hc.prodMk_nhds (hx j)).eventually hg)).exists
    exact hi l ((h1 (hd l).1 (he l i)).symm.trans (h2 (hd l).1 (he l j)))
  let i₀ : Fin n := ⟨0,hn⟩
  have hr := full_near (d := p.2 i₀) (Or.inl (mem_range_self i₀)) hb hk hin (by
    intro i
    exact (hm i).1.imp_left fun h => ⟨Or.inr h,((mem_eq _ _ _).mp h).1 i₀⟩)
  have hw : Tendsto w L (𝓝 x) := tendsto_pi_nhds.mpr hx
  obtain ⟨l,hl⟩ := ((hw.prodMk_nhds hc.snd_nhds.fst_nhds).eventually hr).exists
  exact hf' l (hl fun i => (root_eq (he l i)).1.2)


def RationalData (c : Data n m) : Prop :=
  (∀ i, ∃ r : ℚ, c.1.1 i = r) ∧ (∀ i j, ∃ r : ℚ, c.1.2 i j = r) ∧
  (∃ r : ℚ, c.2.2 = r) ∧ 0 < c.2.2 ∧
  ∀ v : V m, ∃ D : Der, ∀ j, vel D (c.2.1 j) = v j

def Rich (c : Data n m) : Prop :=
  ∀ k ≤ m, ∀ x : V k, Function.Injective x → (∀ i, root c (x i)) → Full x c.2.1

def H (c : Data n m) (x : E) := fderiv ℝ (force (arr c).1 (arr c).2) x

lemma velocity {c : Data n m} (hc : RationalData c) (hr : Rich c) {x : V k}
    (hk : k ≤ m) (hi : Function.Injective x) (hx : ∀ i, root c (x i)) (u : V k) :
    ∃ D : Der, ∀ i, H c (x i) (vel D (x i)) = u i := by
  obtain ⟨hq,ha,⟨r,he⟩,ht,hb⟩ := hc
  obtain ⟨v,hv⟩ := hr k hk x hi hx (fun i => (c.2.2^2)⁻¹ • u i)
  obtain ⟨D,hD⟩ := hb v
  have hq' (i) : D (c.1.1 i) = 0 := by
    obtain ⟨a,h⟩ := hq i; rw [h,ratFixed]
  have ha' (i) : vel D (c.1.2 i) = 0 := by
    ext j; obtain ⟨a,h⟩ := ha i j; simp [vel,h,ratFixed]
  refine ⟨D,fun i => ?_⟩
  exact (diffEq c.1 c.2.1 c.2.2 _ (hx i) D hq' ha' (by rw [he,ratFixed])).trans
    (by simp only [hD,hv,smul_inv_smul₀ (pow_ne_zero 2 ht.ne')])

lemma H_inj {c : Data n m} (hc : RationalData c) (hr : Rich c) (hm : 0 < m)
    {x : E} (hx : root c x) : Function.Injective (H c x) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (H c x).toLinearMap) rfl).mpr
  intro u
  obtain ⟨D,hD⟩ := velocity hc hr (x := fun _ : Fin 1 => x) hm
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => hx) (fun _ => u)
  exact ⟨vel D x,hD 0⟩

lemma independent {c : Data n m} (hc : RationalData c) (hr : Rich c) (hm : 0 < m)
    (hk : k ≤ m) (x : V k) (hi : Function.Injective x) (hx : ∀ i, root c (x i)) :
    AlgebraicIndependent ℚ (fun p : Fin k × Fin 3 => x p.1 p.2) := by
  apply indep
  intro f
  let u (i : Fin k) : E := WithLp.toLp 2 (fun j => f (i,j))
  obtain ⟨D,hD⟩ := velocity hc hr hk hi hx (fun i => H c (x i) (u i))
  exact ⟨D, fun p => congrArg (fun y : E => y p.2) (H_inj hc hr hm (hx p.1) (hD p.1))⟩

lemma rational_near (p : Params n) (b : V m) :
    ∃ᶠ c in 𝓝 (center p b), RationalData c := by
  have rq (x : ℝ) : ∃ r : ℕ → ℚ, (∀ i, x < (r i : ℝ)) ∧ Tendsto (fun i => (r i : ℝ)) atTop (𝓝 x) := by
    obtain ⟨r,_,hr,ht⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono x
    exact ⟨r,hr,ht⟩
  choose r hr ht using rq
  let q (l : ℕ) (i : Fin n) := (r (p.1 i) l : ℝ)
  let a (l : ℕ) (i : Fin n) : E := WithLp.toLp 2 (fun j => (r (p.2 i j) l : ℝ))
  have hq : Tendsto q atTop (𝓝 p.1) := tendsto_pi_nhds.mpr fun i => ht _
  have ha : Tendsto a atTop (𝓝 p.2) := tendsto_pi_nhds.mpr fun i => by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j => ht (p.2 i j))
  obtain ⟨z,hz,hf⟩ := exists_seq_forall_of_frequently (denseFree 0 b)
  intro h
  obtain ⟨l,hl⟩ := (((hq.prodMk_nhds ha).prodMk_nhds
    (hz.snd_nhds.prodMk_nhds (ht 0))).eventually h).exists
  apply hl
  refine ⟨fun i => ⟨_,rfl⟩,fun i j => ⟨_,rfl⟩,⟨_,rfl⟩,hr 0 l,fun v => ?_⟩
  obtain ⟨D,_,hD⟩ := hf l 0 (fun i j => v i j)
  exact ⟨D,fun j => by ext k; exact hD j k⟩


lemma improve {p : Params n} (hp : Valid p) (hn : 0 < n) (hm : 0 < m)
    (S : Finset E) (hs : ∀ x ∈ S, x ∈ equilibria p.1 p.2) :
    ∃ c : Data n m, RationalData c ∧ Rich c ∧ Function.Injective (arr c).2 ∧
      (∀ i, (arr c).1 i ≠ 0) ∧ (∑ i, (arr c).1 i) ≠ 0 ∧
      (S.card : ℕ∞) ≤ (equilibria (arr c).1 (arr c).2).encard := by
  classical
  obtain ⟨b,hb⟩ := generic_exists (sites p) (countSites hp) hm
  let a := center p b
  have hi : Function.Injective (arr a).2 := by
    intro i j
    revert i j
    simp only [Fin.forall_fin_add,arr,a,W,Fin.append_left,Fin.append_right]
    refine ⟨fun i => ⟨fun j e => congrArg _ (hp.1 e),
      fun j e => (hb.2.1 j (Or.inl ⟨i,e⟩)).elim⟩,
      fun i => ⟨fun j e => (hb.2.1 i (Or.inl ⟨j,e.symm⟩)).elim,
        fun j e => congrArg _ (hb.1 e)⟩⟩
  have ht : (∑ i, (arr a).1 i) ≠ 0 := by
    simpa [arr,a,center,W,Fin.sum_univ_add] using hp.2.2.1
  have hS (x) (h : x ∈ S) : x ∈ nondegenerateEquilibria (arr a).1 (arr a).2 := by
    have he := hs x h
    have hF : force (arr a).1 (arr a).2 = force p.1 p.2 := by
      funext y; simp [arr,a,forceW]
    obtain ⟨h1,h2⟩ := (mem_eq _ _ _).mp he
    have hav : ∀ i, x ≠ (arr a).2 i :=
      (awayW p b 0 x).mpr ⟨h1,fun j h => hb.2.1 j (Or.inr (h ▸ he))⟩
    refine ⟨(mem_eq _ _ _).mpr ⟨hav,by rw [hF,h2]⟩,?_⟩
    rw [hessian_iff_inj _ _ hav,hF]
    exact (hessian_iff_inj _ _ h1).mp (hp.2.2.2 _ he)
  have h1 := (arr_cont.tendsto a).eventually (sampleEventually _ S hS)
  have h2 := (arr_cont.tendsto a).snd_nhds.eventually (inj_near hi)
  have h3 : ∀ᶠ c in 𝓝 a, (∑ i, (arr c).1 i) ≠ 0 := by
    have hc : Continuous (fun c : Data n m => ∑ i, (arr c).1 i) := by
      have := arr_cont (n:=n) (m:=m)
      fun_prop
    exact (hc.tendsto a).eventually_ne ht
  have h4 : ∀ᶠ c in 𝓝 a, ∀ i, c.1.1 i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact (show Continuous (fun c : Data n m => c.1.1 i) by fun_prop).continuousAt.eventually_ne (hp.2.1 i)
  have h5 : ∀ᶠ c in 𝓝 a, 0 < c.2.2 → Rich c := by
    filter_upwards [eventually_all.mpr (fun i : Fin (m+1) =>
      full_eventually hp hb hn (Nat.le_of_lt_succ i.isLt))] with c hc
    exact fun h k hk => hc ⟨k,Nat.lt_succ_of_le hk⟩ h
  obtain ⟨c,hc,⟨T,hT,hcard⟩,hci,hct,hcq,hcr⟩ :=
    ((rational_near p b).and_eventually (h1.and (h2.and (h3.and (h4.and h5))))).exists
  have hpos := hc.2.2.2.1
  refine ⟨c,hc,hcr hpos,hci,?_,hct,?_⟩
  · simp only [arr,W,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    exact ⟨hcq,fun _ => pow_ne_zero 2 hpos.ne'⟩
  · calc
      _ ≤ (T.card : ℕ∞) := by exact_mod_cast hcard
      _ = (T : Set E).encard := by rw [Set.encard_coe_eq_coe_finsetCard]
      _ ≤ _ := Set.encard_le_encard fun x hx => (hT x hx).1

end OMA.MaxwellSheetTransfer
end

open OMA.MaxwellSheetTransfer

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R10.H1 := by
  classical
  intro n hn q a ha hq T hT
  obtain ⟨q₀,a₀,S,hi,hq₀,ht,hm,hs,hsize⟩ :=
    exists_nonneutral_morse_sample hn q a ha hq T hT
  have hN := pow_pos hn 2
  obtain ⟨c,hc,hr,hin,hne,htot,hkeep⟩ := improve (p := (q₀,a₀))
    ⟨hi,hq₀,ht,hm⟩ hn hN S hs
  refine ⟨(arr c).1,(arr c).2,⟨hin,hne,htot,?_,?_,?_,?_⟩,le_trans ?_ hkeep⟩
  · intro x hx
    exact (hessian_iff_inj _ _ ((mem_eq _ _ _).mp hx).1).mpr (H_inj hc hr hN hx)
  · simp only [arr,W,Fin.forall_fin_add,Fin.append_left,Fin.append_right]
    obtain ⟨r,h⟩ := hc.2.2.1
    exact ⟨hc.1,fun _ => ⟨r^2,by rw [h,Rat.cast_pow]⟩⟩
  · let I := Finset.univ.image (Fin.natAdd n : Fin (n^2) → Fin (n+n^2))
    refine ⟨I,c.2.2^2,?_,pow_pos hc.2.2.2.1 2,?_,?_⟩
    · unfold I
      rw [Finset.card_image_of_injective _ (Fin.natAdd_injective (n^2) n),Finset.card_univ,Fintype.card_fin]
    · intro i h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      simp [arr,W]
    · rw [Fin.forall_fin_add]
      exact ⟨fun i _ j => by simpa only [arr,W,Fin.append_left] using hc.2.1 i j,
        fun i h => (h (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim⟩
  · exact fun _ hk x hix hx => independent hc hr hN hk x hix hx
  · exact_mod_cast hsize

