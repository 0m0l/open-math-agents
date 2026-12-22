import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7
import Mathlib
section
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1
open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology
private theorem crossing_on_right (f : ℝ → ℝ) {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioc a b))
    (hlim : Tendsto f (𝓝[Ioi a] a) atTop) (hL : f b < L) :
    ∃ x ∈ Ioo a b, f x = L := by
  have hhigh : ∀ᶠ x in 𝓝[Ioi a] a, L < f x :=
    hlim.eventually (eventually_gt_atTop L)
  have hbelow : ∀ᶠ x in 𝓝[Ioi a] a, x < b :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hab)
  have habove : ∀ᶠ x in 𝓝[Ioi a] a, a < x := self_mem_nhdsWithin
  obtain ⟨y, hyHigh, hyBelow, hyAbove⟩ := (hhigh.and (hbelow.and habove)).exists
  have hclosed : ContinuousOn f (Icc y b) :=
    hcont.mono (fun _ hx => ⟨hyAbove.trans_le hx.1, hx.2⟩)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hyBelow.le hclosed
    (show L ∈ Icc (f b) (f y) from ⟨hL.le, hyHigh.le⟩)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => hL.ne (h ▸ hfx))
  exact ⟨x, ⟨hyAbove.trans_le hx.1, hxb⟩, hfx⟩
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q₀ a₀) →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a) ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ S, x ∈ equilibria q a) ∧
          T.card ≤ S.card
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let f := deriv (deriv (deriv I))
    ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
      ContinuousOn f (Ioc (potential q a x) b) ∧
      Tendsto f (𝓝[Ioi (potential q a x)] (potential q a x)) atTop
theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7.H1 := by
  classical
  intro hTransfer hPeak n hn q₀ a₀ ha₀ hq₀ T hT
  obtain ⟨q, a, ha, hq, htotal, hmorse, hdistinct, S, hS, hsize⟩ :=
    hTransfer n hn q₀ a₀ ha₀ hq₀ T hT
  refine ⟨q, a, ha, hq, htotal, hmorse, hdistinct, ?_⟩
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let f := deriv (deriv (deriv I))
  change ∃ L : ℝ, ∀ M : ℝ, L < M → (T.card : ℕ∞) ≤ ({t : ℝ | f t = M}).encard
  let P := S.image (potential q a)
  have hPcard : P.card = S.card := Finset.card_image_of_injOn (fun _ hx _ hy h => hdistinct
    (hS _ hx) (hS _ hy) h)
  have hb (c : P) : ∃ b : ℝ, (c : ℝ) < b ∧ ContinuousOn f (Ioc c b) ∧
      Tendsto f (𝓝[Ioi (c : ℝ)] (c : ℝ)) atTop := by
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp c.property
    have hp := hPeak n hn q a ha hq htotal hmorse hdistinct x (hS x hx)
    rw [← heq]
    exact hp
  choose endpoint hlt hcont hlim using hb
  let candidates (c : P) := insert (endpoint c) (P.filter fun d => (c : ℝ) < d)
  have hne (c : P) : (candidates c).Nonempty := ⟨endpoint c, Finset.mem_insert_self _ _⟩
  let right (c : P) := (candidates c).min' (hne c)
  have hrmem (c : P) : right c ∈ candidates c := Finset.min'_mem _ _
  have hrlt (c : P) : (c : ℝ) < right c := by
    rcases Finset.mem_insert.mp (hrmem c) with h | h
    · exact h.symm ▸ hlt c
    · exact (Finset.mem_filter.mp h).2
  have hrle (c : P) : right c ≤ endpoint c :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hsep (c d : P) (h : (c : ℝ) < (d : ℝ)) : right c ≤ (d : ℝ) :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨d.property, h⟩))
  let L := ∑ c : P, |f (right c)|
  refine ⟨L, ?_⟩
  intro M hM
  have hlow (c : P) : f (right c) < M :=
    ((le_abs_self _).trans (Finset.single_le_sum
      (fun d _ => abs_nonneg (f (right d))) (Finset.mem_univ c))).trans_lt hM
  have hx (c : P) : ∃ x ∈ Ioo (c : ℝ) (right c), f x = M :=
    crossing_on_right f (hrlt c)
      ((hcont c).mono (fun _ hz => ⟨hz.1, hz.2.trans (hrle c)⟩)) (hlim c) (hlow c)
  choose cross hcross heq using hx
  have hinj : Function.Injective cross := by
    intro c d h
    apply Subtype.ext
    rcases lt_trichotomy (c : ℝ) (d : ℝ) with hcd | hcd | hdc
    · exact False.elim ((not_lt_of_ge (hsep c d hcd))
        (((hcross d).1.trans_le h.symm.le).trans (hcross c).2))
    · exact hcd
    · exact False.elim ((not_lt_of_ge (hsep d c hdc))
        (((hcross c).1.trans_le h.le).trans (hcross d).2))
  let X : Finset ℝ := Finset.univ.image cross
  have hX : (X : Set ℝ) ⊆ {t : ℝ | f t = M} := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact heq c
  have hXcard : X.card = S.card := by
    rw [show X = Finset.univ.image cross from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe, hPcard]
  have hcount := Set.encard_mono hX
  rw [Set.encard_coe_eq_coe_finsetCard, hXcard] at hcount
  exact (by exact_mod_cast hsize : (T.card : ℕ∞) ≤ S.card).trans hcount
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1
end
section
namespace MaxwellChildComposition
open Arxiv.«2607.27197» Filter Set
open scoped BigOperators Topology
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ U : Set ((Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 3))),
      IsOpen U → (q₀, a₀) ∈ U →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        (q, a) ∈ U ∧ Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a)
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
def H1 : Prop :=
  ∀ (n : ℕ) (q₀ : ℝ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    q₀ ≠ 0 → (∀ j, q j ≠ 0) → q₀ + (∑ j, q j) ≠ 0 → Function.Injective a →
    IsMeagre {b : EuclideanSpace ℝ (Fin 3) | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ equilibria (Fin.cons q₀ q) (Fin.cons b a),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons q₀ q) (Fin.cons b a)) x}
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
open Set Filter
open scoped Topology
namespace MaxwellCriticalValueSeparation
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
theorem sub_H1 : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H1 :=
  MaxwellChildComposition.main maxwellDensity maxwellPersist
end
section
section
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1
open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
      ContDiffOn ℝ 3 I (Ioo (potential q a x) b)
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let F := deriv (deriv I)
    ∀ x ∈ equilibria q a, ∀ K : ℝ, ∃ b : ℝ, potential q a x < b ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b →
        K * (v - u) ≤ F v - F u
theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H2 := by
  intro hSmooth hSecant n hn q a ha hq htotal hmorse hdistinct
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let F := deriv (deriv I)
  change ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
    ContinuousOn (deriv F) (Ioc (potential q a x) b) ∧
    Tendsto (deriv F) (𝓝[Ioi (potential q a x)] (potential q a x)) atTop
  intro x hx
  let c := potential q a x
  obtain ⟨b, hcb, hI⟩ := hSmooth n hn q a ha hq htotal hmorse hdistinct x hx
  have hI' : ContDiffOn ℝ 2 (deriv I) (Ioo c b) :=
    hI.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF : ContDiffOn ℝ 1 F (Ioo c b) :=
    hI'.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF' : ContinuousOn (deriv F) (Ioo c b) :=
    hF.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  let d := (c + b) / 2
  have hcd : c < d := by dsimp [c, d]; linarith
  have hdb : d < b := by dsimp [c, d]; linarith
  refine ⟨d, hcd, hF'.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hdb⟩), ?_⟩
  apply tendsto_atTop.mpr
  intro K
  obtain ⟨b', hcb', hsec⟩ := hSecant n hn q a ha hq htotal hmorse hdistinct x hx K
  let G (t : ℝ) := F t - K * t
  have hG : MonotoneOn G (Ioo c (min b b')) := by
    intro u hu v hv huv
    rcases huv.lt_or_eq with huv | rfl
    · have h := hsec u v hu.1 huv (hv.2.trans_le (min_le_right _ _))
      dsimp [G]
      linarith
    · exact le_rfl
  filter_upwards [Ioo_mem_nhdsGT (lt_min hcb hcb')] with t ht
  have ht' : t ∈ Ioo c b := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hdF : DifferentiableAt ℝ F t :=
    (hF.differentiableOn (by norm_num) t ht').differentiableAt (isOpen_Ioo.mem_nhds ht')
  have hdG : HasDerivAt G (deriv F t - K) t := by
    exact hdF.hasDerivAt.fun_sub (hasDerivAt_const_mul K)
  have hnonneg : 0 ≤ derivWithin G (Ioo c (min b b')) t := hG.derivWithin_nonneg
  rwa [derivWithin_of_isOpen isOpen_Ioo ht, hdG.deriv, sub_nonneg] at hnonneg
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1
end
section
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1
open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology Interval ContDiff
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).Finite
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    ∀ t : ℝ, t ≠ 0 → t ∉ potential q a '' equilibria q a →
      ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ᶠ s in 𝓝 t, I s = I t + ∫ z in t..s, f z
theorem primitive_contDiff_three (f : ℝ → ℝ) (a : ℝ)
    (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 3 (fun t => ∫ s in a..t, f s) := by
  have hdiff : Differentiable ℝ (fun t => ∫ s in a..t, f s) := by
    intro t
    exact (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  have hderiv : deriv (fun t => ∫ s in a..t, f s) = f := by
    funext t
    exact hf.continuous.deriv_integral f a t
  have hthree : ContDiff ℝ (2 + 1) (fun t => ∫ s in a..t, f s) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdiff, ?_, ?_⟩
    · simp
    · rw [hderiv]
      exact hf
  have hnum : (2 : ℕ∞ω) + 1 = 3 := by norm_num
  rw [hnum] at hthree
  exact hthree
theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H1 := by
  intro hfin hdens n hn q a ha hq htotal hmorse _
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  change ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
    ContDiffOn ℝ 3 I (Ioo (potential q a x) b)
  intro x hx
  let c := potential q a x
  let S := insert 0 (potential q a '' equilibria q a)
  have hS : S.Finite := ((hfin n hn q a ha hq htotal hmorse).image _).insert _
  have hc : c ∉ S \ {c} := fun h => h.2 rfl
  have hopen := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  refine ⟨c+r, by change c < c+r; linarith, ?_⟩
  intro t ht
  change c < t ∧ t < c+r at ht
  have htball : t ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2]
  have hout : t ∉ S := fun h => hball htball ⟨h, ht.1.ne'⟩
  obtain ⟨f,hf,heq⟩ := hdens n hn q a ha hq htotal t
    (fun h => hout (Or.inl h)) (fun h => hout (Or.inr h))
  have hcd : ContDiff ℝ 3 (fun s => I t + ∫ z in t..s, f z) :=
    contDiff_const.add (primitive_contDiff_three f t hf)
  exact (hcd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1
namespace OMA.MaxwellFiniteEquilibria
open Arxiv.«2607.27197» Filter InnerProductSpace Set
open scoped BigOperators Gradient Topology
private abbrev E := EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
private noncomputable def coulombTerm (c : ℝ) (v : E) : E :=
  (-c / ‖v‖ ^ 3) • v
private noncomputable def force (x : E) : E :=
  ∑ j, coulombTerm (q j) (x - a j)
private theorem continuousAt_coulombTerm (c : ℝ) {v : E} (hv : v ≠ 0) :
    ContinuousAt (coulombTerm c) v := by
  have hn := norm_ne_zero_iff.mpr hv
  unfold coulombTerm
  fun_prop (disch := exact pow_ne_zero _ hn)
private theorem norm_sub_derivative {b x : E} (hne : x ≠ b) :
    HasFDerivAt (fun y : E => ‖y - b‖) (‖x - b‖⁻¹ • innerSL ℝ (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : E => ‖y - b‖ ^ 2)
      (2 • innerSL ℝ (x - b)) x := by
    simpa using ((hasFDerivAt_id x).sub_const b).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [hn]
    norm_num
private theorem coulomb_hasGradient (c : ℝ) {b x : E} (hne : x ≠ b) :
    HasGradientAt (fun y : E => c / dist y b) (coulombTerm c (x - b)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt x (norm_sub_derivative hne)).const_mul c
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hd using 1
  ext v
  simp [coulombTerm, toDual_apply_apply, div_eq_mul_inv, smul_smul]
  field_simp [hn]
  simp
private theorem mem_equilibria_iff (x : E) :
    x ∈ equilibria q a ↔ x ∉ range a ∧ force q a x = 0 := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro hx
  have hg : HasGradientAt (potential q a) (force q a x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    unfold potential force
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun j _ =>
      (coulomb_hasGradient (q j) (fun h => hx ⟨j, h.symm⟩)).hasFDerivAt
  rw [hg.gradient]
private theorem equilibria_discrete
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
    intro j _
    have hne : x ≠ a j := fun h => hx.1 ⟨j, h.symm⟩
    exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const hne)
      (dist_ne_zero.mpr hne)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ V) x := hs.fderiv_right (by norm_num)
  have hl : HasStrictFDerivAt (fderiv ℝ V) (L : E →L[ℝ] (E →L[ℝ] ℝ)) x :=
    hd.hasStrictFDerivAt (by norm_num)
  let U := hl.toOpenPartialHomeomorph (fderiv ℝ V)
  have hxU : x ∈ U.source := hl.mem_toOpenPartialHomeomorph_source
  refine ⟨U.source, U.open_source, Set.ext fun y => ?_⟩
  simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hyU, hy⟩ => U.injOn hyU hxU ?_, fun h => h ▸ ⟨hxU, hx⟩⟩
  change fderiv ℝ V y = fderiv ℝ V x
  exact (toDual ℝ E).symm.injective (hy.2.trans hx.2.symm)
private theorem eventually_not_equilibrium_at_site
    (ha : Function.Injective a) (i : Fin n) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, coulombTerm (q j) (x - a j)
  have hc : ContinuousAt rest (a i) := by
    apply tendsto_finsetSum
    intro j hj
    have hne : a i - a j ≠ 0 :=
      sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm)
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := a i) (by fun_prop)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by
    simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hsrc ⟨i, h.symm⟩)
  have hrest : rest x = -coulombTerm (q i) (x - a i) := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => coulombTerm (q j) (x - a j))
      (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [hrest, norm_neg, coulombTerm, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp [hn]
private theorem equilibria_closed (ha : Function.Injective a) (hq : ∀ i, q i ≠ 0) :
    IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hsrc : x ∈ range a
  · obtain ⟨i, rfl⟩ := hsrc
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (force q a) x := by
    apply tendsto_finsetSum
    intro j _
    have hne : x - a j ≠ 0 := sub_ne_zero.mpr fun h => hsrc ⟨j, h.symm⟩
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun y : E => y - a j) (x := x) (by fun_prop)
  have hne : force q a x ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hsrc, h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2
private noncomputable def scaledForce (t : ℝ) (e : E) : E :=
  ∑ j, coulombTerm (q j) (e - t • a j)
private theorem eventually_scaledForce_ne_zero (htotal : (∑ j, q j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e ∈ Metric.sphere (0 : E) 1, scaledForce q a t e ≠ 0 := by
  apply (isCompact_sphere (0 : E) (1 : ℝ)).eventually_forall_of_forall_eventually
  intro e he
  have hu : ‖e‖ = 1 := by simpa using he
  have he0 : e ≠ 0 := by
    intro h
    simp [h] at hu
  have hc : ContinuousAt (fun z : ℝ × E => scaledForce q a z.1 z.2) (0, e) := by
    apply tendsto_finsetSum
    intro j _
    have hne : e - (0 : ℝ) • a j ≠ 0 := by simpa using he0
    exact (continuousAt_coulombTerm (q j) hne).comp'
      (f := fun z : ℝ × E => z.2 - z.1 • a j) (x := (0, e)) (by fun_prop)
  have hne : scaledForce q a 0 e ≠ 0 := by
    simpa [scaledForce, coulombTerm, hu, ← Finset.sum_smul] using
      smul_ne_zero (neg_ne_zero.mpr htotal) he0
  exact hc.eventually_ne hne
private theorem rescale_force (x : E) (t : ℝ) (ht : 0 < t) (hx : x ∉ range a) :
    scaledForce q a t (t • x) = (1 / t ^ 2) • force q a x := by
  rw [scaledForce, force, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hx ⟨j, h.symm⟩)
  rw [coulombTerm, coulombTerm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    smul_smul, smul_smul, mul_pow]
  congr 1
  field_simp
private theorem equilibria_bounded (htotal : (∑ j, q j) ≠ 0) :
    Bornology.IsBounded (equilibria q a) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_scaledForce_ne_zero q a htotal)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨δ⁻¹, fun x hx => ?_⟩
  by_contra! hlarge
  have hnorm : 0 < ‖x‖ := (inv_pos.mpr hδ).trans hlarge
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hnorm
  have hsmall : t < δ := (inv_lt_comm₀ hnorm hδ).mpr hlarge
  have htb : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using hsmall
  have hunit : t • x ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, t, hnorm.ne']
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp hx
  exact hball htb (t • x) hunit (by rw [rescale_force q a x t ht hsrc, hzero, smul_zero])
theorem finite_equilibria (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    (htotal : (∑ j, q j) ≠ 0)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).Finite :=
  (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨equilibria_closed q a ha hq, equilibria_bounded q a htotal⟩).finite
    (equilibria_discrete q a hmorse)
end OMA.MaxwellFiniteEquilibria
private theorem maxwellSublemma1 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H1 := by
  intro n _ q a ha hq htotal hmorse
  exact OMA.MaxwellFiniteEquilibria.finite_equilibria q a ha hq htotal hmorse
namespace MaxwellRegularDensity
open Arxiv.«2607.27197» MeasureTheory Set Filter
open scoped BigOperators Topology Gradient Interval ContDiff
abbrev E := EuclideanSpace ℝ (Fin 3)
private noncomputable def eb (j : Fin 3) : E :=
  EuclideanSpace.single j (1 : ℝ)
private lemma inner_eb_right (v : E) (j : Fin 3) : inner ℝ v (eb j) = v.ofLp j := by
  simp [eb, EuclideanSpace.inner_single_right]
private lemma inner_eb_left (v : E) (j : Fin 3) : inner ℝ (eb j) v = v.ofLp j := by
  rw [real_inner_comm, inner_eb_right]
private noncomputable def gradTerm (p y : E) : E :=
  -(‖y - p‖ ^ 3)⁻¹ • (y - p)
private noncomputable def coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ k, q k • gradTerm (a k) y
private lemma hasFDerivAt_norm_sq_sub (p y : E) :
    HasFDerivAt (fun z : E => ‖z - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - p)) y := by
  have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  refine h1.norm_sq.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_id, two_smul, add_apply]
private lemma hasDerivAt_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
  exact Real.rpow_neg_one r
private lemma sq_rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma sq_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ ((3 / 2 : ℝ)) = r ^ 3 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma hasFDerivAt_inv_dist {p y : E} (h : y ≠ p) :
    HasFDerivAt (fun z : E => (dist z p)⁻¹) (innerSL ℝ (gradTerm p y)) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (hasDerivAt_rpow_neg_half hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have heq : (fun z : E => (dist z p)⁻¹) =ᶠ[𝓝 y] (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [dist_eq_norm, sq_rpow_neg_half hzpos]
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gradTerm, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [sq_rpow_neg_three_halves hpos]
  ring
private lemma hasFDerivAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (potential q a) (innerSL ℝ (coulombGrad q a y)) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum : HasFDerivAt (fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹)
      (∑ k : Fin n, q k • innerSL ℝ (gradTerm (a k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_inv_dist (hne k)).const_mul (q k)
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [coulombGrad]
private lemma fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    fderiv ℝ (potential q a) y = innerSL ℝ (coulombGrad q a y) :=
  (hasFDerivAt_potential q a hy).fderiv
private lemma norm_fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ‖fderiv ℝ (potential q a) y‖ = ‖coulombGrad q a y‖ := by
  rw [fderiv_potential q a hy]
  exact LinearIsometry.norm_map (InnerProductSpace.toDual ℝ E).toLinearIsometry _
private lemma gradient_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∇ (potential q a) y = coulombGrad q a y := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_potential q a hy]
  rfl
private lemma contDiff_norm_sq_sub (p : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E => ‖z - p‖ ^ 2) := by
  have heq : (fun z : E => ‖z - p‖ ^ 2) = fun z : E => inner ℝ (z - p) (z - p) := by
    ext z; exact (real_inner_self_eq_norm_sq (z - p)).symm
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
private lemma contDiffAt_inv_dist {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (dist z p)⁻¹) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [dist_eq_norm, sq_rpow_neg_half hzpos]
private lemma contDiffAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (potential q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (contDiffAt_inv_dist (hne k))
private lemma contDiffAt_gradTerm {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gradTerm p) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hscalar : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))) y := by
    simpa [Function.comp_def] using
      ((Real.contDiffAt_rpow_const_of_ne (p := -(3 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt).neg
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => z - p) y :=
    (contDiff_id.sub contDiff_const).contDiffAt
  refine (hscalar.smul hvec).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  change -(‖z - p‖ ^ 3)⁻¹ • (z - p) = (-(‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p)
  rw [sq_rpow_neg_three_halves hzpos]
private lemma contDiffAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coulombGrad q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact ContDiffAt.sum fun k _ => (contDiffAt_gradTerm (hne k)).const_smul (q k)
private lemma contDiffAt_norm_fderiv_cube {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hgrad : coulombGrad q a y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖fderiv ℝ (potential q a) z‖ ^ 3) y := by
  have hpos : 0 < ‖coulombGrad q a y‖ := norm_pos_iff.mpr hgrad
  have hsq_ne : ‖coulombGrad q a y‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcg := contDiffAt_coulombGrad q a hy
  have hnormsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖coulombGrad q a z‖ ^ 2) y := by
    have heq : (fun z : E => ‖coulombGrad q a z‖ ^ 2) =
        fun z => inner ℝ (coulombGrad q a z) (coulombGrad q a z) := by
      ext z; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hcg.inner ℝ hcg
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖coulombGrad q a z‖ ^ 2) ^ ((3 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := (3 / 2 : ℝ)) hsq_ne).comp y hnormsq
  have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  refine hcd.congr_of_eventuallyEq ?_
  have hev_nz : ∀ᶠ z in 𝓝 y, coulombGrad q a z ≠ 0 :=
    hcg.continuousAt.eventually (isOpen_ne.mem_nhds hgrad)
  filter_upwards [hopen_pole.mem_nhds hy, hev_nz] with z hz hzg
  rw [norm_fderiv_potential q a hz, sq_rpow_three_halves (norm_pos_iff.mpr hzg)]
private lemma norm_gradTerm {p y : E} (h : y ≠ p) :
    ‖gradTerm p y‖ = (‖y - p‖ ^ 2)⁻¹ := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [gradTerm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
  field_simp [hpos.ne']
private noncomputable def slabIntegrand {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (s : ℝ) (x : E) : ℝ :=
  let u := potential q a x
  let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0
private lemma exists_pole_potential_large {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, x ∉ Set.range a →
      (∃ j : Fin n, dist x (a j) < δ) → B < |potential q a x| := by
  have hsingle : ∀ j : Fin n, ∃ δj : ℝ, 0 < δj ∧ ∀ x : E, x ∉ Set.range a →
      dist x (a j) < δj → B < |potential q a x| := by
    intro j
    let s : Finset (Fin n) := Finset.univ.erase j
    have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ s, 2 * r ≤ ‖a j - a k‖ := by
      by_cases hs : s.Nonempty
      · let d : ℝ := s.inf' hs (fun k => ‖a j - a k‖)
        have hd : 0 < d := (Finset.lt_inf'_iff hs).mpr fun k hk =>
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (ha h.symm))
        exact ⟨d / 2, half_pos hd, fun k hk => by linarith [Finset.inf'_le (fun k => ‖a j - a k‖) hk]⟩
      · exact ⟨1, zero_lt_one, fun k hk => False.elim (hs ⟨k, hk⟩)⟩
    obtain ⟨r, hr_pos, hr_sep⟩ := hr_ex
    let M : ℝ := ∑ k ∈ s, |q k| / r
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
    let B' : ℝ := max B 0
    have hqj_pos : 0 < |q j| := abs_pos.mpr (hq j)
    let δj : ℝ := min r (|q j| / (B' + M + 1))
    have hδj_pos : 0 < δj := lt_min hr_pos (div_pos hqj_pos (by linarith [le_max_right B 0]))
    refine ⟨δj, hδj_pos, fun x hx hlt => ?_⟩
    rw [dist_eq_norm] at hlt
    have hne : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
    have hxj_pos : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
    have hxj_lt_r : ‖x - a j‖ < r := hlt.trans_le (min_le_left _ _)
    have hxj_lt_ratio : ‖x - a j‖ < |q j| / (B' + M + 1) := hlt.trans_le (min_le_right _ _)
    have hrest : |∑ k ∈ s, q k / dist x (a k)| ≤ M := by
      calc |∑ k ∈ s, q k / dist x (a k)|
          ≤ ∑ k ∈ s, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ s, |q k| / r := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_div, dist_eq_norm, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))]
            have hxk_ge : r ≤ ‖x - a k‖ := by
              have htri : ‖a j - a k‖ ≤ ‖a j - x‖ + ‖x - a k‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (a j - x) (x - a k)
              have hsym : ‖a j - x‖ = ‖x - a j‖ := norm_sub_rev (a j) x
              linarith [hr_sep k hk, htri, hsym]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hr_pos hxk_ge
    have hsplit : potential q a x = q j / dist x (a j) + ∑ k ∈ s, q k / dist x (a k) :=
      (Finset.add_sum_erase Finset.univ (fun k => q k / dist x (a k)) (Finset.mem_univ j)).symm
    have hmain : B' + M + 1 < |q j / dist x (a j)| := by
      rw [abs_div, dist_eq_norm, abs_of_pos hxj_pos, lt_div_iff₀ hxj_pos]
      have h1 : (B' + M + 1) * ‖x - a j‖ < (B' + M + 1) * (|q j| / (B' + M + 1)) :=
        mul_lt_mul_of_pos_left hxj_lt_ratio (by linarith [le_max_right B 0])
      rwa [mul_div_cancel₀ _ (by linarith [le_max_right B 0] : B' + M + 1 ≠ 0)] at h1
    have htri : |q j / dist x (a j)| - |∑ k ∈ s, q k / dist x (a k)| ≤ |potential q a x| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_sub (q j / dist x (a j)) (-(∑ k ∈ s, q k / dist x (a k)))
      simpa [sub_neg_eq_add, abs_neg] using h1
    have hB_le : B ≤ B' := le_max_left B 0
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose δj hδj_pos hδj_prop using hsingle
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδj_pos j, ?_⟩
  intro x hx ⟨j, hj⟩
  exact hδj_prop j x hx (hj.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))
private lemma exists_radius_potential_small {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R < ‖x‖ → |potential q a x| < c := by
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := max (2 * A + 1) (2 * S / c + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, hR_pos, fun x hx => ?_⟩
  have h1 : 2 * A + 1 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h2 : 2 * S / c + 1 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hbound : |potential q a x| ≤ 2 * S / ‖x‖ := by
    calc |potential q a x|
        ≤ ∑ k : Fin n, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hak : ‖a k‖ ≤ A :=
            Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
          have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
            have := norm_sub_norm_le x (a k)
            linarith
          have hpos : 0 < ‖x - a k‖ := by linarith
          rw [abs_div, dist_eq_norm, abs_of_pos hpos]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hx_pos) hge
      _ = S / (‖x‖ / 2) := by rw [← Finset.sum_div]
      _ = 2 * S / ‖x‖ := by ring
  have hlt : 2 * S / ‖x‖ < c := by
    rw [div_lt_iff₀ hx_pos]
    have hmul : 2 * S < c * ‖x‖ := by
      have h2' : 2 * S / c < ‖x‖ := by linarith
      have := (div_lt_iff₀ hc).mp h2'
      linarith
    linarith
  exact hbound.trans_lt hlt
private lemma integrable_slabIntegrand {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (s : ℝ) :
    Integrable (slabIntegrand q a s) volume := by
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_pole_potential_large hn q a ha hq (|s| + 1)
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := 2 * A + 2
  have hR_pos : 0 < R := by linarith
  let K : Set E := Metric.closedBall (0 : E) R ∩ ⋂ j : Fin n, {x : E | δ ≤ dist x (a j)}
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_nopole : ∀ x ∈ K, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hcont_K : ContinuousOn (fun x : E => ‖coulombGrad q a x‖ ^ 3) K := fun x hx =>
    (((contDiffAt_coulombGrad q a (hK_nopole x hx)).continuousAt.norm).pow 3).continuousWithinAt
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖coulombGrad q a x‖ ^ 3 ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_comp.exists_isMaxOn hKne hcont_K
      exact ⟨max (‖coulombGrad q a x₀‖ ^ 3) 0, le_max_right _ _,
        fun x hx => (hx₀max hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x hx => False.elim (hKne ⟨x, hx⟩)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hM_ex
  let C : ℝ := max (M * (1 + R) ^ 6) ((16 * S) ^ 3) + 1
  have hC_pos : 0 < C := by positivity
  have hdom_int : Integrable (fun x : E => C * (1 + ‖x‖) ^ (-6 : ℝ)) volume := by
    have hfin : (Module.finrank ℝ E : ℝ) < (6 : ℝ) := by
      simp [E]; norm_num
    exact (integrable_one_add_norm hfin).const_mul C
  have hmeas : AEStronglyMeasurable (slabIntegrand q a s) volume := by
    have hV_meas : Measurable (potential q a) := by
      unfold potential; fun_prop
    have hcg_meas : Measurable (fun x : E => ‖coulombGrad q a x‖ ^ 3) := by
      have h1 : Measurable (coulombGrad q a) := by
        unfold coulombGrad gradTerm; fun_prop
      exact h1.norm.pow_const 3
    have h0_meas : Measurable (fun x : E =>
        let u := potential q a x
        let w := ‖coulombGrad q a x‖ ^ 3
        if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0) := by
      refine Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas ?_
      exact Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas.neg measurable_const
    refine h0_meas.aestronglyMeasurable.congr ?_
    have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [slabIntegrand, norm_fderiv_potential q a hx]
  refine hdom_int.mono' hmeas ?_
  have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  have hne_all : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
  have hpos_one : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hrpow_eq : (1 + ‖x‖) ^ (-6 : ℝ) = ((1 + ‖x‖) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_one.le, Real.rpow_natCast]
  by_cases hnear : ∃ j : Fin n, dist x (a j) < δ
  · have hbig : |s| + 1 < |potential q a x| := hδ_prop x hx hnear
    have h0 : slabIntegrand q a s x = 0 := by
      unfold slabIntegrand
      have hc1 : ¬ (0 < potential q a x ∧ potential q a x ≤ s) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_pos h1]
          exact h2.trans (le_abs_self s)
        linarith
      have hc2 : ¬ (s < potential q a x ∧ potential q a x ≤ 0) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_nonpos h2]
          have : -s ≤ |s| := neg_le_abs s
          linarith
        linarith
      rw [if_neg hc1, if_neg hc2]
    rw [h0, norm_zero]
    positivity
  · push Not at hnear
    have hsi_le : ‖slabIntegrand q a s x‖ ≤ ‖coulombGrad q a x‖ ^ 3 := by
      have hw : ‖fderiv ℝ (potential q a) x‖ ^ 3 = ‖coulombGrad q a x‖ ^ 3 := by
        rw [norm_fderiv_potential q a hx]
      dsimp only [slabIntegrand]
      rw [hw]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
    refine hsi_le.trans ?_
    rw [hrpow_eq]
    by_cases hleR : ‖x‖ ≤ R
    · have hxK : x ∈ K :=
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hleR,
          Set.mem_iInter.mpr hnear⟩
      have h1 : ‖coulombGrad q a x‖ ^ 3 ≤ M := hM_bound x hxK
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (1 + R) ^ 6 := pow_le_pow_left₀ hpos_one.le (by linarith) 6
      have hC_ge : M * (1 + R) ^ 6 ≤ C := (le_max_left _ _).trans (by linarith)
      have hmul : ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6 ≤ C := by
        calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
            ≤ M * (1 + R) ^ 6 := mul_le_mul h1 hpow_le (by positivity) hM_nonneg
          _ ≤ C := hC_ge
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      exact hmul
    · push Not at hleR
      have hx_ge2 : 2 ≤ ‖x‖ := by linarith
      have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have hcg_le : ‖coulombGrad q a x‖ ≤ 4 * S / ‖x‖ ^ 2 := by
        calc ‖coulombGrad q a x‖
            ≤ ∑ k : Fin n, ‖q k • gradTerm (a k) x‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs, norm_gradTerm (hne_all k), ← div_eq_mul_inv]
              have hak : ‖a k‖ ≤ A :=
                Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
              have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
                have := norm_sub_norm_le x (a k)
                linarith
              have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - a k‖ ^ 2 := sq_le_sq' (by linarith) hge
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsq
          _ = S / (‖x‖ / 2) ^ 2 := by rw [← Finset.sum_div]
          _ = 4 * S / ‖x‖ ^ 2 := by ring
      have hcube : ‖coulombGrad q a x‖ ^ 3 ≤ (4 * S / ‖x‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hcg_le 3
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (2 * ‖x‖) ^ 6 := pow_le_pow_left₀ hpos_one.le h1x_le 6
      have hC_ge : (16 * S) ^ 3 ≤ C := (le_max_right _ _).trans (by linarith)
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      have hprod_le : (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 = (16 * S) ^ 3 := by
        have hx0 : ‖x‖ ≠ 0 := by linarith
        field_simp [hx0]
        ring
      calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
          ≤ (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 :=
            mul_le_mul hcube hpow_le (by positivity) (by positivity)
        _ = (16 * S) ^ 3 := hprod_le
        _ ≤ C := hC_ge
private lemma slabIntegrand_sub_of_le {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {t s : ℝ} (hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0)) (hle : t ≤ s) (x : E) :
    slabIntegrand q a s x - slabIntegrand q a t x =
      Set.indicator {y : E | t < potential q a y ∧ potential q a y ≤ s}
        (fun y => ‖fderiv ℝ (potential q a) y‖ ^ 3) x := by
  dsimp only [slabIntegrand]
  set u := potential q a x
  set w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  rcases hsame with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · have h1 : ¬ (s < u ∧ u ≤ 0) := fun h => by linarith
    have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_pos ⟨ht.trans hm.1, hm.2⟩,
        if_neg (fun h => by linarith [hm.1, h.2]), sub_zero]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hle_t : u ≤ t
      · by_cases hpos : 0 < u
        · rw [if_pos ⟨hpos, hle_t.trans hle⟩, if_pos ⟨hpos, hle_t⟩, sub_self]
        · rw [if_neg (fun h => hpos h.1), if_neg (fun h => hpos h.1), sub_self]
      · have hgt_s : s < u := by
          by_contra h
          exact hm ⟨lt_of_not_ge hle_t, le_of_not_gt h⟩
        rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2]), sub_self]
  · have h1 : ¬ (0 < u ∧ u ≤ s) := fun h => by linarith
    have h2 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_neg (fun h => by linarith [hm.2, h.1]),
        if_pos ⟨hm.1, hm.2.trans hs.le⟩, zero_sub, neg_neg]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hgt_s : s < u
      · by_cases hle0 : u ≤ 0
        · rw [if_pos ⟨hgt_s, hle0⟩, if_pos ⟨hle.trans_lt hgt_s, hle0⟩, sub_self]
        · rw [if_neg (fun h => hle0 h.2), if_neg (fun h => hle0 h.2), sub_self]
      · have hle_t : u ≤ t := by
          by_contra h
          exact hm ⟨lt_of_not_ge h, le_of_not_gt hgt_s⟩
        rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]), sub_self]
private noncomputable def coordEquiv : E ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
private lemma coordEquiv_apply (w : E) :
    coordEquiv w = (w.ofLp 0, (w.ofLp 1, w.ofLp 2)) := by
  rfl
private lemma coordEquiv_symm_apply (u : ℝ) (y : ℝ × ℝ) :
    coordEquiv.symm (u, y) = WithLp.toLp 2 ![u, y.1, y.2] := by
  ext i
  fin_cases i <;> rfl
private lemma measurePreserving_coordEquiv :
    MeasurePreserving coordEquiv volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)
private noncomputable def straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then potential q a x else x.ofLp (Equiv.swap (0 : Fin 3) j i))
private lemma straightenMap_ofLp_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3) (x : E) :
    (straightenMap q a j x).ofLp 0 = potential q a x := by
  simp [straightenMap]
private noncomputable def straightenCLM (g : E) (j : Fin 3) : E →L[ℝ] E :=
  ((innerSL ℝ g).smulRight (eb 0)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2))
private lemma straightenCLM_apply (g : E) (j : Fin 3) (v : E) :
    straightenCLM g j v =
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then inner ℝ g v else v.ofLp (Equiv.swap (0 : Fin 3) j i)) := by
  ext i
  fin_cases i
  · simp [straightenCLM, eb]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]
private noncomputable def straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) : E ≃L[ℝ] E :=
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) j
  let invLin : E →L[ℝ] E :=
    (((g.ofLp j)⁻¹ • (innerSL ℝ (eb 0) - g.ofLp (σ 1) • innerSL ℝ (eb 1) -
        g.ofLp (σ 2) • innerSL ℝ (eb 2))).smulRight (eb j)) +
      ((innerSL ℝ (eb 1)).smulRight (eb (σ 1))) +
      ((innerSL ℝ (eb 2)).smulRight (eb (σ 2)))
  ContinuousLinearEquiv.equivOfInverse (straightenCLM g j) invLin
    (by
      intro v
      ext i
      have hinner : inner ℝ g v =
          g.ofLp 0 * v.ofLp 0 + g.ofLp 1 * v.ofLp 1 + g.ofLp 2 * v.ofLp 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)
    (by
      intro u
      ext i
      have hinner_fn : ∀ w : E, inner ℝ g w =
          g.ofLp 0 * w.ofLp 0 + g.ofLp 1 * w.ofLp 1 + g.ofLp 2 * w.ofLp 2 := fun w => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner_fn] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)
private lemma coe_straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    (straightenCLE g j hgj : E →L[ℝ] E) = straightenCLM g j := by
  ext v; simp [straightenCLE]
private lemma abs_det_straightenCLM (g : E) (j : Fin 3) :
    |(straightenCLM g j).det| = |g.ofLp j| := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (straightenCLM g j).det =
      LinearMap.det (straightenCLM g j : E →ₗ[ℝ] E) := rfl
  rw [hdet, ← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_three]
  have hM : ∀ r c : Fin 3,
      LinearMap.toMatrix b b (straightenCLM g j : E →ₗ[ℝ] E) r c =
        (straightenCLM g j (eb c)).ofLp r := by
    intro r c
    rw [LinearMap.toMatrix_apply]
    have hbc : b c = eb c := by
      ext k; simp [b, eb]
    rw [hbc]
    simp [b]
  simp only [hM]
  fin_cases j <;>
    simp [straightenCLM_apply, eb, EuclideanSpace.inner_single_right,
      Equiv.swap_apply_def, abs_neg]
private lemma abs_det_straightenCLE_symm (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| = |g.ofLp j|⁻¹ := by
  have hcomp : (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v; simp
  have hdet_mul : ((straightenCLE g j hgj).symm : E →L[ℝ] E).det *
      (straightenCLE g j hgj : E →L[ℝ] E).det = 1 := by
    change LinearMap.det (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E) *
        LinearMap.det ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| *
      |(straightenCLM g j).det| = 1 := by
    rw [← abs_mul, ← coe_straightenCLE g j hgj, hdet_mul, abs_one]
  rw [abs_det_straightenCLM] at habs
  exact eq_inv_of_mul_eq_one_left habs
private lemma hasFDerivAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (straightenMap q a j) (straightenCLM (coulombGrad q a y) j) y := by
  have h0 : HasFDerivAt (fun z : E => (potential q a z) • eb 0)
      ((innerSL ℝ (coulombGrad q a y)).smulRight (eb 0)) y :=
    (hasFDerivAt_potential q a hy).smul_const (eb 0)
  have h1 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsum := (h0.add h1).add h2
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 + z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1 +
        z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2 := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb]
  rw [heq]
  exact hsum
private lemma contDiffAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) y := by
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb, EuclideanSpace.inner_single_left]
  rw [heq]
  exact (((contDiffAt_potential q a hy).smul contDiffAt_const).add
    (ContinuousLinearMap.contDiff _).contDiffAt).add
    (ContinuousLinearMap.contDiff _).contDiffAt
private lemma slice_integrable_of_compact_support (h : E → ℝ) (hcont : Continuous h)
    (hcs : HasCompactSupport h) (u : ℝ) :
    Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := hcs.isBounded.subset_closedBall (0 : E)
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (max M 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hcont_y : Continuous (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) := by
    have h1 : Continuous (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) := by
      have : (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) =
          fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
        ext y i; fin_cases i <;> simp [eb]
      rw [this]
      fun_prop
    have heq : (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) =
        fun y => h (WithLp.toLp 2 ![u, y.1, y.2]) := by
      ext y; rw [coordEquiv_symm_apply]
    rw [heq]
    exact hcont.comp h1
  have hsupp : Function.support (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) ⊆ B := by
    intro y hy
    have hmem : coordEquiv.symm (u, y) ∈ tsupport h := subset_tsupport h hy
    have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
    have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hyn : ‖y‖ ≤ max M 1 := by
      rw [Prod.norm_def]
      exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
        (hy2.trans (hball.trans (le_max_left M 1)))
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn
  have hcs_y : HasCompactSupport (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) :=
    HasCompactSupport.of_support_subset_isCompact hB_comp hsupp
  exact hcont_y.integrable_of_hasCompactSupport hcs_y
private lemma hasDerivAt_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume))
      (∫ y : ℝ × ℝ, fderiv ℝ h (coordEquiv.symm (u₀, y)) (eb 0) ∂(volume.prod volume)) u₀ := by
  let h' : E → ℝ := fun x => fderiv ℝ h x (eb 0)
  have hcd' : ContDiff ℝ (⊤ : ℕ∞) h' := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hcd.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp hfd
  have hcs' : HasCompactSupport h' := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
    by_contra hnot
    have hev : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd0 : fderiv ℝ h x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [h', hfd0])
  obtain ⟨M, hM⟩ := hcs'.isBounded.subset_closedBall (0 : E)
  let M' : ℝ := max M 1
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) M'
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : (volume.prod volume) B < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) M').measure_lt_top
  have hC_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : E, ‖h' x‖ ≤ C₀ := by
    obtain ⟨C₁, hC₁⟩ := hcd'.continuous.bounded_above_of_compact_support hcs'
    exact ⟨max C₁ 0, le_max_right _ _, fun x => (hC₁ x).trans (le_max_left _ _)⟩
  obtain ⟨C₀, _, hC₀⟩ := hC_bound
  let bound : ℝ × ℝ → ℝ := B.indicator (fun _ => C₀)
  have hbound_int : Integrable bound (volume.prod volume) :=
    (integrableOn_const hB_vol.ne).integrable_indicator hB_meas
  have hcont_line : ∀ u : ℝ, Continuous (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) := by
    intro u
    have heq : (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) =
        fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
      ext y i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
    rw [heq]; fun_prop
  have hF_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) :=
    Eventually.of_forall fun u => (hcd.continuous.comp (hcont_line u)).aestronglyMeasurable
  have hF_int : Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    slice_integrable_of_compact_support h hcd.continuous hcs u₀
  have hF'_meas :
      AEStronglyMeasurable (fun y : ℝ × ℝ => h' (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    (hcd'.continuous.comp (hcont_line u₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      ‖h' (coordEquiv.symm (u, y))‖ ≤ bound y := by
    refine Eventually.of_forall fun y u _ => ?_
    dsimp only [bound]
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      exact hC₀ _
    · rw [Set.indicator_of_notMem hyB]
      have h0 : h' (coordEquiv.symm (u, y)) = 0 := by
        by_contra hne
        have hmem : coordEquiv.symm (u, y) ∈ tsupport h' := subset_tsupport h' hne
        have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
        have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hyn : ‖y‖ ≤ M' := by
          rw [Prod.norm_def]
          exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
            (hy2.trans (hball.trans (le_max_left M 1)))
        exact hyB (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn)
      rw [h0, norm_zero]
  have h_diff : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      HasDerivAt (fun s : ℝ => h (coordEquiv.symm (s, y))) (h' (coordEquiv.symm (u, y))) u := by
    refine Eventually.of_forall fun y u _ => ?_
    have hline : HasDerivAt (fun s : ℝ => coordEquiv.symm (s, y)) (eb 0) u := by
      have heq : (fun s : ℝ => coordEquiv.symm (s, y)) =
          fun s => s • eb 0 + (y.1 • eb 1 + y.2 • eb 2) := by
        ext s i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
      rw [heq]
      simpa using ((hasDerivAt_id u).smul_const (eb 0)).add_const (y.1 • eb 1 + y.2 • eb 2)
    have hfd : HasFDerivAt h (fderiv ℝ h (coordEquiv.symm (u, y))) (coordEquiv.symm (u, y)) :=
      (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt u hline
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.prod volume)
    (F := fun u y => h (coordEquiv.symm (u, y))) (F' := fun u y => h' (coordEquiv.symm (u, y)))
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
private lemma contDiff_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) :
    ContDiff ℝ 2 (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume)) := by
  let slice (g : E → ℝ) : ℝ → ℝ := fun u =>
    ∫ y : ℝ × ℝ, g (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let deriv0 (g : E → ℝ) : E → ℝ := fun x => fderiv ℝ g x (eb 0)
  have hstep : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) ∧ HasCompactSupport (deriv0 g) ∧
      Differentiable ℝ (slice g) ∧ deriv (slice g) = slice (deriv0 g) := by
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) :=
      (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp (hg.fderiv_right (by simp))
    have hgc' : HasCompactSupport (deriv0 g) := by
      refine HasCompactSupport.of_support_subset_isCompact hgc fun x hx => ?_
      by_contra hnot
      have hev : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ g x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact hx (by simp [deriv0, hfd0])
    have hdiff : Differentiable ℝ (slice g) := fun u =>
      (hasDerivAt_slice_integral g hg hgc u).differentiableAt
    have hder : deriv (slice g) = slice (deriv0 g) := by
      ext u; exact (hasDerivAt_slice_integral g hg hgc u).deriv
    exact ⟨hg', hgc', hdiff, hder⟩
  obtain ⟨hcd1, hcs1, hdiff0, hder0⟩ := hstep h hcd hcs
  obtain ⟨hcd2, hcs2, hdiff1, hder1⟩ := hstep (deriv0 h) hcd1 hcs1
  obtain ⟨_, _, hdiff2, _⟩ := hstep (deriv0 (deriv0 h)) hcd2 hcs2
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (slice (deriv0 h)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, by simp, by rw [hder1]; exact contDiff_zero.mpr hdiff2.continuous⟩
  have h2 : ContDiff ℝ (2 : ℕ∞ω) (slice h) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff0, by simp, by rw [hder0]; exact h1⟩
  exact h2
theorem regular_level_density :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n hn q a ha hq _htotal
  dsimp only
  intro t ht_ne ht_reg
  let V : E → ℝ := potential q a
  let w : E → ℝ := fun x => ‖fderiv ℝ V x‖ ^ 3
  let I : ℝ → ℝ := fun s => ∫ x : E, slabIntegrand q a s x
  let ε₀ : ℝ := |t| / 4
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨R₀, hR₀_pos, hR₀_prop⟩ := exists_radius_potential_small q a (c := |t| / 2) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := exists_pole_potential_large hn q a ha hq (|t| + ε₀ + 1)
  let K₀ : Set E := Metric.closedBall (0 : E) R₀ ∩ ⋂ j : Fin n, {x : E | δ₀ ≤ dist x (a j)}
  have hK₀_closed : IsClosed K₀ :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : E) R₀).of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hK₀_nopole : ∀ x ∈ K₀, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ₀ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hV_cont_K₀ : ContinuousOn V K₀ := fun x hx =>
    (contDiffAt_potential q a (hK₀_nopole x hx)).continuousAt.continuousWithinAt
  have hslab_sub_K₀ : ∀ x : E, x ∉ Set.range a → |V x - t| ≤ ε₀ → x ∈ K₀ := by
    intro x hx hVt
    have hε₀_eq : ε₀ = |t| / 4 := rfl
    have h1 : |t| / 2 < |V x| := by
      have := abs_sub_abs_le_abs_sub t (V x)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |V x| < |t| + ε₀ + 1 := by
      have := abs_sub_abs_le_abs_sub (V x) t
      linarith
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      linarith [hR₀_prop x hgt]
    · show δ₀ ≤ dist x (a j)
      by_contra hlt
      push Not at hlt
      linarith [hδ₀_prop x hx ⟨j, hlt⟩]
  let S_t : Set E := {x : E | x ∉ Set.range a ∧ V x = t}
  have hSt_eq : S_t = K₀ ∩ V ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx (by simp [hVt, hε₀_pos.le]), hVt⟩
    · rintro ⟨hxK, hVt⟩
      exact ⟨hK₀_nopole x hxK, hVt⟩
  have hSt_closed : IsClosed S_t := by
    rw [hSt_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_singleton
  have hSt_comp : IsCompact S_t :=
    hK₀_comp.of_isClosed_subset hSt_closed (by rw [hSt_eq]; exact Set.inter_subset_left)
  let T₀ : Set E := {x : E | x ∉ Set.range a ∧ |V x - t| ≤ ε₀}
  have hT₀_eq : T₀ = K₀ ∩ V ⁻¹' Set.Icc (t - ε₀) (t + ε₀) := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx hVt, by rw [Set.mem_preimage, Set.mem_Icc]; rw [abs_le] at hVt; constructor <;> linarith⟩
    · rintro ⟨hxK, hVt⟩
      rw [Set.mem_preimage, Set.mem_Icc] at hVt
      exact ⟨hK₀_nopole x hxK, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hT₀_closed : IsClosed T₀ := by
    rw [hT₀_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc
  have hT₀_comp : IsCompact T₀ :=
    hK₀_comp.of_isClosed_subset hT₀_closed (by rw [hT₀_eq]; exact Set.inter_subset_left)
  have hchart_ex : ∀ p : S_t,
      ∃ (j : Fin 3) (e : OpenPartialHomeomorph E E) (U : Set E) (β : ContDiffBump (p : E)),
        IsOpen U ∧ (p : E) ∈ U ∧ U ⊆ e.source ∧ U ⊆ (Set.range a)ᶜ ∧
        (∀ x ∈ U, e x = straightenMap q a j x) ∧
        (∀ x ∈ U, (coulombGrad q a x).ofLp j ≠ 0) ∧
        (∀ x ∈ U, coulombGrad q a x ≠ 0) ∧
        Metric.closedBall (p : E) β.rOut ⊆ U := by
    intro ⟨p, hp⟩
    have hgrad_ne : coulombGrad q a p ≠ 0 := by
      intro h0
      have heq : p ∈ equilibria q a := ⟨hp.1, by rw [gradient_potential q a hp.1, h0]⟩
      exact ht_reg ⟨p, heq, hp.2⟩
    have hj_ex : ∃ j : Fin 3, (coulombGrad q a p).ofLp j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hgrad_ne
      ext i
      exact hall i
    obtain ⟨j, hgj⟩ := hj_ex
    let L : E ≃L[ℝ] E := straightenCLE (coulombGrad q a p) j hgj
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) p := contDiffAt_straightenMap q a j hp.1
    have hfd : HasFDerivAt (straightenMap q a j) (L : E →L[ℝ] E) p := by
      rw [coe_straightenCLE]
      exact hasFDerivAt_straightenMap q a j hp.1
    let e : OpenPartialHomeomorph E E := hcd.toOpenPartialHomeomorph (straightenMap q a j) hfd (by simp)
    have hp_src : p ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
    have hcont_g : ContinuousAt (coulombGrad q a) p := (contDiffAt_coulombGrad q a hp.1).continuousAt
    have hcont_gj : ContinuousAt (fun z : E => (coulombGrad q a z).ofLp j) p :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.comp hcont_g
    have hev : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ x ∉ Set.range a ∧ (coulombGrad q a x).ofLp j ≠ 0 :=
      Filter.Eventually.and (e.open_source.mem_nhds hp_src)
        (Filter.Eventually.and (hopen_pole.mem_nhds hp.1)
          (hcont_gj.eventually (isOpen_ne.mem_nhds hgj)))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U : Set E := Metric.ball p r
    let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
    refine ⟨j, e, U, β, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun x hx => (hr_ball x hx).1,
      fun x hx => (hr_ball x hx).2.1,
      fun _ _ => rfl,
      fun x hx => (hr_ball x hx).2.2,
      fun x hx h0 => (hr_ball x hx).2.2 (by simp [h0]),
      Metric.closedBall_subset_ball (by change r / 2 < r; linarith)⟩
  choose jChart eChart UChart βChart hU_open hU_mem hU_src hU_nopole hU_eq hU_gj hU_g hβ_sub
    using hchart_ex
  obtain ⟨ι, hι_cover⟩ := hSt_comp.elim_finite_subcover
    (fun p : S_t => Metric.ball (p : E) (βChart p).rIn)
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (βChart ⟨x, hx⟩).rIn_pos⟩)
  let G : E → ℝ := fun x => ∑ k ∈ ι, βChart k x
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    ContDiff.sum fun k _ => (βChart k).contDiff
  have hG_nonneg : ∀ x : E, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun k _ => (βChart k).nonneg
  have hG_ge_one : ∀ x ∈ S_t, 1 ≤ G x := by
    intro x hx
    obtain ⟨k, hkι, hxk⟩ := Set.mem_iUnion₂.mp (hι_cover hx)
    have h1 : βChart k x = 1 := (βChart k).one_of_mem_closedBall (Metric.ball_subset_closedBall hxk)
    calc (1 : ℝ) = βChart k x := h1.symm
      _ ≤ ∑ m ∈ ι, βChart m x :=
          Finset.single_le_sum (fun m _ => (βChart m).nonneg) hkι
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ ε₀ ∧
      ∀ x : E, x ∉ Set.range a → |V x - t| ≤ 2 * ε → (1 / 2 : ℝ) ≤ G x := by
    let B : Set E := T₀ ∩ {x : E | G x ≤ 1 / 2}
    have hB_closed : IsClosed B := hT₀_closed.inter (isClosed_le hG_cd.continuous continuous_const)
    have hB_comp : IsCompact B := hT₀_comp.of_isClosed_subset hB_closed Set.inter_subset_left
    by_cases hBne : B.Nonempty
    · have hV_cont_B : ContinuousOn (fun x : E => |V x - t|) B := fun x hx =>
        (((contDiffAt_potential q a hx.1.1).continuousAt.sub continuousAt_const).abs).continuousWithinAt
      obtain ⟨x₀, hx₀B, hx₀min⟩ := hB_comp.exists_isMinOn hBne hV_cont_B
      have hpos : 0 < |V x₀ - t| := by
        rw [abs_pos, sub_ne_zero]
        intro hEq
        have hG1 : 1 ≤ G x₀ := hG_ge_one x₀ ⟨hx₀B.1.1, hEq⟩
        have hG2 : G x₀ ≤ 1 / 2 := hx₀B.2
        linarith
      refine ⟨min (ε₀ / 2) (|V x₀ - t| / 4), lt_min (half_pos hε₀_pos) (by positivity),
        by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)], ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      have hxT₀ : x ∈ T₀ := ⟨hx, hVt.trans (by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)])⟩
      have hxB : x ∈ B := ⟨hxT₀, hlt.le⟩
      have hle : |V x₀ - t| ≤ |V x - t| := hx₀min hxB
      have h2 : 2 * min (ε₀ / 2) (|V x₀ - t| / 4) ≤ |V x₀ - t| / 2 := by
        linarith [min_le_right (ε₀ / 2) (|V x₀ - t| / 4)]
      linarith
    · refine ⟨ε₀ / 2, half_pos hε₀_pos, by linarith, ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      exact hBne ⟨x, ⟨hx, by linarith⟩, hlt.le⟩
  obtain ⟨ε, hε_pos, h2ε_le, hG_half⟩ := hε_ex
  let θ : ContDiffBump t := ⟨ε, 2 * ε, hε_pos, by linarith⟩
  let WChart (k : S_t) : Set E := eChart k '' UChart k
  let hChart (k : S_t) (w₀ : E) : ℝ :=
    if w₀ ∈ WChart k then
      let x := (eChart k).symm w₀
      θ (V x) * (βChart k x / G x) * w x * |((coulombGrad q a x).ofLp (jChart k))|⁻¹
    else 0
  have hChart_props : ∀ k : S_t,
      ContDiff ℝ (⊤ : ℕ∞) (hChart k) ∧ HasCompactSupport (hChart k) ∧
      ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
    intro k
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩
      exact (eChart k).map_source (hU_src k hxU)
    have hsymm_mem : ∀ w₀ ∈ WChart k, (eChart k).symm w₀ ∈ UChart k := by
      rintro _ ⟨x, hxU, rfl⟩
      rw [(eChart k).left_inv (hU_src k hxU)]
      exact hxU
    have hsymm_fderiv : ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hstr : HasStrictFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) :=
        hcd_e.hasStrictFDerivAt' hfd_e (by simp)
      have hfd_s : HasFDerivAt (eChart k).symm (Lx.symm : E →L[ℝ] E) w₀ :=
        ((eChart k).hasStrictFDerivAt_symm (hW_sub_tgt hw₀) hstr).hasFDerivAt
      refine ⟨hfd_s.fderiv.symm ▸ hfd_s, ?_⟩
      rw [hfd_s.fderiv]
      exact abs_det_straightenCLE_symm _ _ _
    have hsymm_cd : ∀ w₀ ∈ WChart k, ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm w₀ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      exact (eChart k).contDiffAt_symm (hW_sub_tgt hw₀) hfd_e hcd_e
    let C_k : Set E := (eChart k) '' (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut)
    have hCk_comp : IsCompact C_k := by
      have hsub : T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut ⊆ (eChart k).source :=
        fun x hx => hU_src k (hβ_sub k hx.2)
      have hcomp_dom : IsCompact (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut) :=
        hT₀_comp.inter_right Metric.isClosed_closedBall
      exact hcomp_dom.image_of_continuousOn ((eChart k).continuousOn.mono hsub)
    have hsupp_sub : Function.support (hChart k) ⊆ C_k := by
      intro w₀ hw₀
      have hwW : w₀ ∈ WChart k := by
        by_contra hnot
        exact hw₀ (by dsimp only [hChart]; rw [if_neg hnot])
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hwW
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      have hθ_ne : θ (V ((eChart k).symm w₀)) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hβ_ne : βChart k ((eChart k).symm w₀) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hV_le : |V ((eChart k).symm w₀) - t| ≤ 2 * ε := by
        have hmem := (θ.support_eq ▸ hθ_ne : V ((eChart k).symm w₀) ∈ Metric.ball t (2 * ε))
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        exact hmem.le
      have hxT₀ : (eChart k).symm w₀ ∈ T₀ := ⟨hnp, hV_le.trans h2ε_le⟩
      have hxB : (eChart k).symm w₀ ∈ Metric.closedBall (k : E) (βChart k).rOut := by
        rw [← (βChart k).tsupport_eq]
        exact subset_tsupport _ hβ_ne
      exact ⟨(eChart k).symm w₀, ⟨hxT₀, hxB⟩, (eChart k).right_inv (hW_sub_tgt hwW)⟩
    have hcs : HasCompactSupport (hChart k) :=
      HasCompactSupport.of_support_subset_isCompact hCk_comp hsupp_sub
    have hcd_all : ContDiff ℝ (⊤ : ℕ∞) (hChart k) := by
      rw [contDiff_iff_contDiffAt]
      intro w₀
      by_cases hwC : w₀ ∈ C_k
      · rcases hwC with ⟨x, ⟨hxT₀, hxB⟩, rfl⟩
        have hxU : x ∈ UChart k := hβ_sub k hxB
        have hwW : eChart k x ∈ WChart k := ⟨x, hxU, rfl⟩
        have hx_inv : (eChart k).symm (eChart k x) = x := (eChart k).left_inv (hU_src k hxU)
        by_cases hGpos : 0 < G x
        · have hsymm_at : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm (eChart k x) :=
            hsymm_cd (eChart k x) hwW
          have hV_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => V ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_potential q a hxT₀.1
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => θ (V ((eChart k).symm z))) (eChart k x) := by
            simpa [Function.comp_def] using θ.contDiff.contDiffAt.comp (eChart k x) hV_at
          have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => βChart k ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using (βChart k).contDiff.contDiffAt.comp (eChart k x) hsymm_at
          have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => G ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using hG_cd.contDiffAt.comp (eChart k x) hsymm_at
          have hG_ne : G ((eChart k).symm (eChart k x)) ≠ 0 := by rw [hx_inv]; exact hGpos.ne'
          have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => w ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_norm_fderiv_cube q a hxT₀.1 (hU_g k x hxU)
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hgj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => (coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)) (eChart k x) := by
            have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => z.ofLp (jChart k)) := by
              have heq : (fun z : E => z.ofLp (jChart k)) = fun z => innerSL ℝ (eb (jChart k)) z := by
                ext z; simp [inner_eb_left]
              rw [heq]
              exact (innerSL ℝ (eb (jChart k))).contDiff
            have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (coulombGrad q a z).ofLp (jChart k)) x := by
              simpa [Function.comp_def] using h2.contDiffAt.comp x (contDiffAt_coulombGrad q a hxT₀.1)
            rw [← hx_inv] at h3
            simpa [Function.comp_def] using h3.comp (eChart k x) hsymm_at
          have hgj_ne : (coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k) ≠ 0 := by
            rw [hx_inv]; exact hU_gj k x hxU
          have habs_gj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => |(coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)|⁻¹) (eChart k x) := by
            have habs_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => |r|⁻¹)
                ((coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k)) := by
              rcases lt_or_gt_of_ne hgj_ne with hlt | hgt
              · refine ((contDiffAt_id.neg).inv (neg_ne_zero.mpr hgj_ne)).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr
                simp [abs_of_neg (Set.mem_Iio.mp hr)]
              · refine (contDiffAt_id.inv hgj_ne).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr
                simp [abs_of_pos (Set.mem_Ioi.mp hr)]
            simpa [Function.comp_def] using habs_inv.comp (eChart k x) hgj_at
          have hprod := ((hθ_at.mul (hβ_at.div hG_at hG_ne)).mul hw_at).mul habs_gj_at
          refine hprod.congr_of_eventuallyEq ?_
          filter_upwards [hW_open.mem_nhds hwW] with z hz
          dsimp only [hChart, Pi.mul_apply, Pi.div_apply]
          rw [if_pos hz]
        · 
          have hgt : 2 * ε < |V x - t| := by
            by_contra hle
            push Not at hle
            have hhalf := hG_half x hxT₀.1 hle
            linarith
          have hV_cont_w : ContinuousAt (fun z => |V ((eChart k).symm z) - t|) (eChart k x) := by
            have h1 : ContinuousAt (fun y => |V y - t|) ((eChart k).symm (eChart k x)) := by
              rw [hx_inv]
              exact ((contDiffAt_potential q a hxT₀.1).continuousAt.sub continuousAt_const).abs
            exact h1.comp (hsymm_cd (eChart k x) hwW).continuousAt
          have hev_gt : ∀ᶠ z in 𝓝 (eChart k x), 2 * ε < |V ((eChart k).symm z) - t| :=
            hV_cont_w.eventually (isOpen_Ioi.mem_nhds (by simpa [hx_inv] using hgt))
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [hev_gt] with z hz
          by_cases hzW : z ∈ WChart k
          · have hθ0 : θ (V ((eChart k).symm z)) = 0 := by
              rw [← Function.notMem_support, θ.support_eq, Metric.mem_ball, Real.dist_eq]
              exact not_lt.mpr hz.le
            simp only [hChart, if_pos hzW, hθ0, zero_mul]
          · simp only [hChart, if_neg hzW]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hCk_comp.isClosed.isOpen_compl.mem_nhds hwC] with z hz
        by_contra hne
        exact hz (hsupp_sub hne)
    exact ⟨hcd_all, hcs, hsymm_fderiv⟩
  let fChart (k : S_t) (u : ℝ) : ℝ :=
    ∫ y : ℝ × ℝ, hChart k (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let f : ℝ → ℝ := fun u => ∑ k ∈ ι, fChart k u
  have hf_cd : ContDiff ℝ 2 f :=
    ContDiff.sum fun k _ => contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1
  have hslab_eq : ∀ u v : ℝ, t - ε ≤ u → u ≤ v → v ≤ t + ε →
      ∫ x in {y : E | u < V y ∧ V y ≤ v}, w x = ∫ z in u..v, f z := by
    intro u v hu huv hv
    let S_uv : Set E := {y : E | u < V y ∧ V y ≤ v}
    let S_uv' : Set E := {y : E | y ∉ Set.range a ∧ u < V y ∧ V y ≤ v}
    have hS_ae : (S_uv : Set E) =ᵐ[volume] S_uv' := by
      have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
      have hx' : x ∉ Set.range a := hx
      change (x ∈ S_uv) = (x ∈ S_uv')
      exact propext ⟨fun h => ⟨hx', h⟩, fun h => h.2⟩
    rw [MeasureTheory.setIntegral_congr_set hS_ae]
    have hpart : ∀ x ∈ S_uv',
        w x = ∑ k ∈ ι, (θ (V x) * (βChart k x / G x) * w x) := by
      intro x hx
      have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have hθ1 : θ (V x) = 1 :=
        θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hVt)
      have hGpos : 0 < G x := by linarith [hG_half x hx.1 (by linarith)]
      rw [hθ1]
      have hsum1 : ∑ k ∈ ι, (βChart k x / G x) = 1 := by
        rw [← Finset.sum_div, div_self hGpos.ne']
      calc w x = 1 * w x := (one_mul _).symm
        _ = (∑ k ∈ ι, βChart k x / G x) * w x := by rw [hsum1]
        _ = ∑ k ∈ ι, (1 * (βChart k x / G x) * w x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hS_uv'_meas : MeasurableSet S_uv' := by
      have hV_meas : Measurable V := by unfold V potential; fun_prop
      exact (Set.finite_range a).isClosed.isOpen_compl.measurableSet.inter
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
    have hterm_int : ∀ k ∈ ι,
        IntegrableOn (fun x => θ (V x) * (βChart k x / G x) * w x) S_uv' volume := by
      intro k _
      have hsub : S_uv' ⊆ T₀ := fun x hx =>
        ⟨hx.1, abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
      have hcont : ContinuousOn (fun x => θ (V x) * (βChart k x / G x) * w x)
          (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) := by
        intro x hx
        have hnp : x ∉ Set.range a := hK₀_nopole x hx.1
        have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        have hGpos : 0 < G x := by linarith [hG_half x hnp (by linarith)]
        have hV_c : ContinuousAt V x := (contDiffAt_potential q a hnp).continuousAt
        have hw_c : ContinuousAt w x := by
          have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
          have heq : w =ᶠ[𝓝 x] fun z => ‖coulombGrad q a z‖ ^ 3 := by
            filter_upwards [hopen_pole.mem_nhds hnp] with z hz
            exact congrArg (· ^ 3) (norm_fderiv_potential q a hz)
          exact ((((contDiffAt_coulombGrad q a hnp).continuousAt.norm).pow 3).congr heq.symm)
        exact (((θ.continuous.continuousAt.comp hV_c).mul
          ((βChart k).continuous.continuousAt.div hG_cd.continuous.continuousAt hGpos.ne')).mul
          hw_c).continuousWithinAt
      have hcomp_Icc : IsCompact (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) :=
        hK₀_comp.of_isClosed_subset
          (hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc) Set.inter_subset_left
      have hsub_Icc : S_uv' ⊆ K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε) := fun x hx =>
        ⟨hslab_sub_K₀ x hx.1 (abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩),
          by rw [Set.mem_preimage, Set.mem_Icc]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
      exact (hcont.integrableOn_compact hcomp_Icc).mono_set hsub_Icc
    rw [MeasureTheory.setIntegral_congr_fun hS_uv'_meas hpart,
      MeasureTheory.integral_finsetSum _ hterm_int]
    have hfChart_int : ∀ k ∈ ι, IntervalIntegrable (fChart k) volume u v := fun k _ =>
      (contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1).continuous.intervalIntegrable u v
    rw [intervalIntegral.integral_finsetSum hfChart_int]
    refine Finset.sum_congr rfl fun k _ => ?_
    let g_k : E → ℝ := fun x => θ (V x) * (βChart k x / G x) * w x
    let A_k : Set E := WChart k ∩ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩; exact (eChart k).map_source (hU_src k hxU)
    have hAk_meas : MeasurableSet A_k := by
      have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
      exact hW_open.measurableSet.inter
        ((measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const))
    have himg_eq : (eChart k).symm '' A_k = UChart k ∩ S_uv' := by
      ext x
      constructor
      · rintro ⟨w₀, ⟨⟨y, hyU, rfl⟩, hw_u, hw_v⟩, rfl⟩
        rw [(eChart k).left_inv (hU_src k hyU)]
        rw [hU_eq k y hyU, straightenMap_ofLp_zero] at hw_u hw_v
        exact ⟨hyU, hU_nopole k hyU, hw_u, hw_v⟩
      · rintro ⟨hxU, _, hxu, hxv⟩
        refine ⟨eChart k x, ⟨⟨x, hxU, rfl⟩, ?_, ?_⟩, (eChart k).left_inv (hU_src k hxU)⟩
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxu
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxv
    have hrestrict : ∫ x in S_uv', g_k x = ∫ x in UChart k ∩ S_uv', g_k x := by
      rw [← MeasureTheory.integral_indicator hS_uv'_meas,
        ← MeasureTheory.integral_indicator ((hU_open k).measurableSet.inter hS_uv'_meas)]
      congr 1; ext x
      by_cases hxS : x ∈ S_uv'
      · by_cases hxU : x ∈ UChart k
        · simp [hxS, hxU]
        · have hβ0 : βChart k x = 0 := by
            rw [← Function.notMem_support, (βChart k).support_eq]
            exact fun h => hxU (hβ_sub k (Metric.ball_subset_closedBall h))
          simp [hxS, hxU, g_k, hβ0]
      · simp [hxS]
    rw [hrestrict, ← himg_eq]
    have hsymm_inj : Set.InjOn (eChart k).symm A_k :=
      (eChart k).symm.injOn.mono (fun w₀ hw₀ => hW_sub_tgt hw₀.1)
    have hsymm_fd : ∀ w₀ ∈ A_k,
        HasFDerivWithinAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) A_k w₀ :=
      fun w₀ hw₀ => ((hChart_props k).2.2 w₀ hw₀.1).1.hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hAk_meas hsymm_fd hsymm_inj g_k]
    have hrewrite : ∫ w₀ in A_k,
        |(fderiv ℝ (eChart k).symm w₀).det| • g_k ((eChart k).symm w₀) =
        ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ := by
      have hSlab0_meas : MeasurableSet {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
        have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
        exact (measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const)
      rw [← MeasureTheory.integral_indicator hAk_meas,
        ← MeasureTheory.integral_indicator hSlab0_meas]
      congr 1; ext w₀
      by_cases hwS : u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v
      · have hwS' : w₀ ∈ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        by_cases hwW : w₀ ∈ WChart k
        · have hwA : w₀ ∈ A_k := ⟨hwW, hwS⟩
          have hdet_eq := ((hChart_props k).2.2 w₀ hwW).2
          rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_pos hwW, g_k, smul_eq_mul, hdet_eq]
          ring
        · have hwA : w₀ ∉ A_k := fun h => hwW h.1
          rw [Set.indicator_of_notMem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_neg hwW]
      · have hwS' : w₀ ∉ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        have hwA : w₀ ∉ A_k := fun h => hwS h.2
        rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwS']
    rw [hrewrite]
    have hmp := measurePreserving_coordEquiv
    have hpre : coordEquiv ⁻¹' (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) =
        {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
      ext w₀; simp [coordEquiv_apply, Set.mem_Ioc]
    have hcomp_eq : ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ =
        ∫ p in Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ)),
          hChart k (coordEquiv.symm p) ∂(volume.prod (volume.prod volume)) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb coordEquiv.measurableEmbedding]
      congr 1; ext w₀; simp
    rw [hcomp_eq]
    have hInt_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
        (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) (volume.prod (volume.prod volume)) := by
      have hInt_E : Integrable (hChart k) volume :=
        (hChart_props k).1.continuous.integrable_of_hasCompactSupport (hChart_props k).2.1
      have hInt_P : Integrable (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
          (volume.prod (volume.prod volume)) := by
        rw [← hmp.integrable_comp_emb coordEquiv.measurableEmbedding]
        simpa [Function.comp_def] using hInt_E
      exact hInt_P.integrableOn
    rw [MeasureTheory.setIntegral_prod _ hInt_prod]
    simp only [MeasureTheory.Measure.restrict_univ]
    rw [intervalIntegral.integral_of_le huv]
  refine ⟨f, hf_cd, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with s hs
  change I s = I t + ∫ z in t..s, f z
  have hε₀_eq : ε₀ = |t| / 4 := rfl
  have hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0) := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · right
      have hε_small : ε < -t / 2 := by
        have : |t| = -t := abs_of_neg hlt
        linarith
      exact ⟨hlt, by linarith [hs.2]⟩
    · left
      have hε_small : ε < t / 2 := by
        have : |t| = t := abs_of_pos hgt
        linarith
      exact ⟨hgt, by linarith [hs.1]⟩
  have hint_s := integrable_slabIntegrand hn q a ha hq s
  have hint_t := integrable_slabIntegrand hn q a ha hq t
  have hsub_int : I s - I t = ∫ x : E, (slabIntegrand q a s x - slabIntegrand q a t x) :=
    (MeasureTheory.integral_sub hint_s hint_t).symm
  have hV_meas : Measurable V := by unfold V potential; fun_prop
  rcases le_total t s with hle | hle
  · have hmeas_ts : MeasurableSet {y : E | t < V y ∧ V y ≤ s} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I s - I t = ∫ x in {y : E | t < V y ∧ V y ≤ s}, w x := by
      rw [hsub_int]
      have hcongr : (fun x : E => slabIntegrand q a s x - slabIntegrand q a t x) =
          Set.indicator {y : E | t < V y ∧ V y ≤ s} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_ts]
    have hval := hslab_eq t s (by linarith) hle hs.2.le
    linarith
  · have hsame' : (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0) := by
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    have hmeas_st : MeasurableSet {y : E | s < V y ∧ V y ≤ t} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I t - I s = ∫ x in {y : E | s < V y ∧ V y ≤ t}, w x := by
      rw [← MeasureTheory.integral_sub hint_t hint_s]
      have hcongr : (fun x : E => slabIntegrand q a t x - slabIntegrand q a s x) =
          Set.indicator {y : E | s < V y ∧ V y ≤ t} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame' hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_st]
    have hval := hslab_eq s t hs.1.le hle (by linarith)
    rw [intervalIntegral.integral_symm s t]
    linarith
end MaxwellRegularDensity
private theorem maxwellSublemma2 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.H2 :=
  MaxwellRegularDensity.regular_level_density
theorem sub_H1_1605a68a : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H1_R1.main maxwellSublemma1 maxwellSublemma2
end
section
section
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1
open Arxiv.«2607.27197» MeasureTheory Set
open scoped BigOperators
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let F := deriv (deriv I)
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ x ∈ equilibria q a, ∃ ρ b : ℝ, 0 < ρ ∧
      Disjoint (Metric.ball x ρ) (Set.range a) ∧ potential q a x < b ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b →
        (∫⁻ y in Metric.ball x ρ ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
          D y) ≤ ENNReal.ofReal (F v - F u)
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ x ∈ equilibria q a, ∀ ρ : ℝ, 0 < ρ →
      ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∃ (b : ℝ) (A : Fin m → Set (EuclideanSpace ℝ (Fin 3))),
        potential q a x < b ∧ (∀ j, MeasurableSet (A j)) ∧
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        (∀ j, A j ⊆ Metric.ball x ρ) ∧
        ∀ u v : ℝ, potential q a x < u → u < v → v < b → ∀ j,
          ENNReal.ofReal (η * (v - u)) ≤
            ∫⁻ y in A j ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
              D y
theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H2 := by
  intro hPush hLocal n hn q a ha hq htotal hmorse hdistinct
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let F := deriv (deriv I)
  let D (y : EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
  change ∀ x ∈ equilibria q a, ∀ K : ℝ, ∃ b : ℝ, potential q a x < b ∧
    ∀ u v : ℝ, potential q a x < u → u < v → v < b → K * (v - u) ≤ F v - F u
  intro x hx K
  obtain ⟨ρ, b₀, hρ, _, hb₀, hpush⟩ := hPush n hn q a ha hq htotal hmorse hdistinct x hx
  obtain ⟨η, hη, hlocal⟩ := hLocal n hn q a ha hq htotal hmorse hdistinct x hx ρ hρ
  obtain ⟨m, hm⟩ := exists_nat_gt (max K 1 / η)
  have hlarge : max K 1 < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
  obtain ⟨b₁, A, hb₁, hAmeas, hAdisj, hAsub, hAbound⟩ := hlocal m
  refine ⟨min b₀ b₁, lt_min hb₀ hb₁, ?_⟩
  intro u v hu huv hv
  let U := potential q a
  let slab : Set (EuclideanSpace ℝ (Fin 3)) := {y | u < U y ∧ U y ≤ v}
  let pieces (j : Fin m) := A j ∩ slab
  have hSlabMeas : MeasurableSet slab := by
    have hU : Measurable U := by
      unfold U potential
      fun_prop
    exact (measurableSet_lt measurable_const hU).inter (measurableSet_le hU measurable_const)
  have hPiecesMeas (j : Fin m) : MeasurableSet (pieces j) := (hAmeas j).inter hSlabMeas
  have hPiecesDisj : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) :=
    fun _ _ hij => (hAdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hPiecesSub : (⋃ j, pieces j) ⊆ Metric.ball x ρ ∩ slab := by
    refine Set.iUnion_subset fun j y hy => ?_
    exact ⟨hAsub j hy.1, hy.2⟩
  have hηdiff : 0 ≤ η * (v - u) := mul_nonneg hη.le (sub_nonneg.mpr huv.le)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
    hAbound u v hu huv (hv.trans_le (min_le_right _ _)) j
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hηdiff), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hsum
  have hbound : ENNReal.ofReal ((m : ℝ) * η * (v - u)) ≤ ENNReal.ofReal (F v - F u) := by
    apply hsum.trans
    change (∑ j, ∫⁻ y in pieces j, D y) ≤ _
    have hUnion := lintegral_iUnion (μ := volume) hPiecesMeas hPiecesDisj D
    rw [tsum_fintype] at hUnion
    rw [← hUnion]
    exact (lintegral_mono_set hPiecesSub).trans (hpush u v hu huv
      (hv.trans_le (min_le_left _ _)))
  have hpos : 0 < (m : ℝ) * η * (v - u) :=
    mul_pos (zero_lt_one.trans_le ((le_max_right K 1).trans hlarge.le)) (sub_pos.mpr huv)
  have hreal := (ENNReal.ofReal_le_ofReal_iff').mp hbound
  have hK : K ≤ (m : ℝ) * η := (le_max_left K 1).trans hlarge.le
  exact (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr huv.le)).trans
    (hreal.resolve_right (not_le_of_gt hpos))
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1
end
section
namespace MaxwellSecantPush
open Arxiv.«2607.27197» MeasureTheory Set Filter
open scoped BigOperators Topology Gradient Interval ContDiff
abbrev E := EuclideanSpace ℝ (Fin 3)
private noncomputable def eb (j : Fin 3) : E :=
  EuclideanSpace.single j (1 : ℝ)
private lemma inner_eb_right (v : E) (j : Fin 3) : inner ℝ v (eb j) = v.ofLp j := by
  simp [eb, EuclideanSpace.inner_single_right]
private lemma inner_eb_left (v : E) (j : Fin 3) : inner ℝ (eb j) v = v.ofLp j := by
  rw [real_inner_comm, inner_eb_right]
private noncomputable def gradTerm (p y : E) : E :=
  -(‖y - p‖ ^ 3)⁻¹ • (y - p)
private noncomputable def coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ k, q k • gradTerm (a k) y
private lemma hasFDerivAt_norm_sq_sub (p y : E) :
    HasFDerivAt (fun z : E => ‖z - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - p)) y := by
  have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  refine h1.norm_sq.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_id, two_smul, add_apply]
private lemma hasDerivAt_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
  exact Real.rpow_neg_one r
private lemma sq_rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma sq_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ ((3 / 2 : ℝ)) = r ^ 3 := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma hasFDerivAt_inv_dist {p y : E} (h : y ≠ p) :
    HasFDerivAt (fun z : E => (dist z p)⁻¹) (innerSL ℝ (gradTerm p y)) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (hasDerivAt_rpow_neg_half hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have heq : (fun z : E => (dist z p)⁻¹) =ᶠ[𝓝 y] (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [dist_eq_norm, sq_rpow_neg_half hzpos]
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gradTerm, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [sq_rpow_neg_three_halves hpos]
  ring
private lemma hasFDerivAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (potential q a) (innerSL ℝ (coulombGrad q a y)) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum : HasFDerivAt (fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹)
      (∑ k : Fin n, q k • innerSL ℝ (gradTerm (a k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_inv_dist (hne k)).const_mul (q k)
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [coulombGrad]
private lemma fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    fderiv ℝ (potential q a) y = innerSL ℝ (coulombGrad q a y) :=
  (hasFDerivAt_potential q a hy).fderiv
private lemma norm_fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ‖fderiv ℝ (potential q a) y‖ = ‖coulombGrad q a y‖ := by
  rw [fderiv_potential q a hy]
  exact LinearIsometry.norm_map (InnerProductSpace.toDual ℝ E).toLinearIsometry _
private lemma gradient_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∇ (potential q a) y = coulombGrad q a y := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_potential q a hy]
  rfl
private lemma contDiff_norm_sq_sub (p : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : E => ‖z - p‖ ^ 2) := by
  have heq : (fun z : E => ‖z - p‖ ^ 2) = fun z : E => inner ℝ (z - p) (z - p) := by
    ext z; exact (real_inner_self_eq_norm_sq (z - p)).symm
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
private lemma contDiffAt_inv_dist {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (dist z p)⁻¹) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [dist_eq_norm, sq_rpow_neg_half hzpos]
private lemma contDiffAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (potential q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  exact ContDiffAt.sum fun k _ => contDiffAt_const.mul (contDiffAt_inv_dist (hne k))
private lemma contDiffAt_gradTerm {p y : E} (h : y ≠ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (gradTerm p) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : ‖y - p‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hscalar : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))) y := by
    simpa [Function.comp_def] using
      ((Real.contDiffAt_rpow_const_of_ne (p := -(3 / 2 : ℝ)) hsq).comp y
        (contDiff_norm_sq_sub p).contDiffAt).neg
  have hvec : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => z - p) y :=
    (contDiff_id.sub contDiff_const).contDiffAt
  refine (hscalar.smul hvec).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  change -(‖z - p‖ ^ 3)⁻¹ • (z - p) = (-(‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p)
  rw [sq_rpow_neg_three_halves hzpos]
private lemma contDiffAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coulombGrad q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact ContDiffAt.sum fun k _ => (contDiffAt_gradTerm (hne k)).const_smul (q k)
private lemma contDiffAt_norm_fderiv_cube {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hgrad : coulombGrad q a y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖fderiv ℝ (potential q a) z‖ ^ 3) y := by
  have hpos : 0 < ‖coulombGrad q a y‖ := norm_pos_iff.mpr hgrad
  have hsq_ne : ‖coulombGrad q a y‖ ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hcg := contDiffAt_coulombGrad q a hy
  have hnormsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => ‖coulombGrad q a z‖ ^ 2) y := by
    have heq : (fun z : E => ‖coulombGrad q a z‖ ^ 2) =
        fun z => inner ℝ (coulombGrad q a z) (coulombGrad q a z) := by
      ext z; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact hcg.inner ℝ hcg
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (‖coulombGrad q a z‖ ^ 2) ^ ((3 / 2 : ℝ))) y := by
    simpa [Function.comp_def] using
      (Real.contDiffAt_rpow_const_of_ne (p := (3 / 2 : ℝ)) hsq_ne).comp y hnormsq
  have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  refine hcd.congr_of_eventuallyEq ?_
  have hev_nz : ∀ᶠ z in 𝓝 y, coulombGrad q a z ≠ 0 :=
    hcg.continuousAt.eventually (isOpen_ne.mem_nhds hgrad)
  filter_upwards [hopen_pole.mem_nhds hy, hev_nz] with z hz hzg
  rw [norm_fderiv_potential q a hz, sq_rpow_three_halves (norm_pos_iff.mpr hzg)]
private lemma norm_gradTerm {p y : E} (h : y ≠ p) :
    ‖gradTerm p y‖ = (‖y - p‖ ^ 2)⁻¹ := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [gradTerm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
  field_simp [hpos.ne']
private noncomputable def slabIntegrand {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (s : ℝ) (x : E) : ℝ :=
  let u := potential q a x
  let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0
private lemma exists_pole_potential_large {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, x ∉ Set.range a →
      (∃ j : Fin n, dist x (a j) < δ) → B < |potential q a x| := by
  have hsingle : ∀ j : Fin n, ∃ δj : ℝ, 0 < δj ∧ ∀ x : E, x ∉ Set.range a →
      dist x (a j) < δj → B < |potential q a x| := by
    intro j
    let s : Finset (Fin n) := Finset.univ.erase j
    have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ s, 2 * r ≤ ‖a j - a k‖ := by
      by_cases hs : s.Nonempty
      · let d : ℝ := s.inf' hs (fun k => ‖a j - a k‖)
        have hd : 0 < d := (Finset.lt_inf'_iff hs).mpr fun k hk =>
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (ha h.symm))
        exact ⟨d / 2, half_pos hd, fun k hk => by linarith [Finset.inf'_le (fun k => ‖a j - a k‖) hk]⟩
      · exact ⟨1, zero_lt_one, fun k hk => False.elim (hs ⟨k, hk⟩)⟩
    obtain ⟨r, hr_pos, hr_sep⟩ := hr_ex
    let M : ℝ := ∑ k ∈ s, |q k| / r
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
    let B' : ℝ := max B 0
    have hqj_pos : 0 < |q j| := abs_pos.mpr (hq j)
    let δj : ℝ := min r (|q j| / (B' + M + 1))
    have hδj_pos : 0 < δj := lt_min hr_pos (div_pos hqj_pos (by linarith [le_max_right B 0]))
    refine ⟨δj, hδj_pos, fun x hx hlt => ?_⟩
    rw [dist_eq_norm] at hlt
    have hne : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
    have hxj_pos : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
    have hxj_lt_r : ‖x - a j‖ < r := hlt.trans_le (min_le_left _ _)
    have hxj_lt_ratio : ‖x - a j‖ < |q j| / (B' + M + 1) := hlt.trans_le (min_le_right _ _)
    have hrest : |∑ k ∈ s, q k / dist x (a k)| ≤ M := by
      calc |∑ k ∈ s, q k / dist x (a k)|
          ≤ ∑ k ∈ s, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ s, |q k| / r := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_div, dist_eq_norm, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))]
            have hxk_ge : r ≤ ‖x - a k‖ := by
              have htri : ‖a j - a k‖ ≤ ‖a j - x‖ + ‖x - a k‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (a j - x) (x - a k)
              have hsym : ‖a j - x‖ = ‖x - a j‖ := norm_sub_rev (a j) x
              linarith [hr_sep k hk, htri, hsym]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hr_pos hxk_ge
    have hsplit : potential q a x = q j / dist x (a j) + ∑ k ∈ s, q k / dist x (a k) :=
      (Finset.add_sum_erase Finset.univ (fun k => q k / dist x (a k)) (Finset.mem_univ j)).symm
    have hmain : B' + M + 1 < |q j / dist x (a j)| := by
      rw [abs_div, dist_eq_norm, abs_of_pos hxj_pos, lt_div_iff₀ hxj_pos]
      have h1 : (B' + M + 1) * ‖x - a j‖ < (B' + M + 1) * (|q j| / (B' + M + 1)) :=
        mul_lt_mul_of_pos_left hxj_lt_ratio (by linarith [le_max_right B 0])
      rwa [mul_div_cancel₀ _ (by linarith [le_max_right B 0] : B' + M + 1 ≠ 0)] at h1
    have htri : |q j / dist x (a j)| - |∑ k ∈ s, q k / dist x (a k)| ≤ |potential q a x| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_sub (q j / dist x (a j)) (-(∑ k ∈ s, q k / dist x (a k)))
      simpa [sub_neg_eq_add, abs_neg] using h1
    have hB_le : B ≤ B' := le_max_left B 0
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose δj hδj_pos hδj_prop using hsingle
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδj_pos j, ?_⟩
  intro x hx ⟨j, hj⟩
  exact hδj_prop j x hx (hj.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))
private lemma exists_radius_potential_small {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, R < ‖x‖ → |potential q a x| < c := by
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := max (2 * A + 1) (2 * S / c + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, hR_pos, fun x hx => ?_⟩
  have h1 : 2 * A + 1 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have h2 : 2 * S / c + 1 < ‖x‖ := (le_max_right _ _).trans_lt hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hbound : |potential q a x| ≤ 2 * S / ‖x‖ := by
    calc |potential q a x|
        ≤ ∑ k : Fin n, |q k / dist x (a k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hak : ‖a k‖ ≤ A :=
            Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
          have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
            have := norm_sub_norm_le x (a k)
            linarith
          have hpos : 0 < ‖x - a k‖ := by linarith
          rw [abs_div, dist_eq_norm, abs_of_pos hpos]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hx_pos) hge
      _ = S / (‖x‖ / 2) := by rw [← Finset.sum_div]
      _ = 2 * S / ‖x‖ := by ring
  have hlt : 2 * S / ‖x‖ < c := by
    rw [div_lt_iff₀ hx_pos]
    have hmul : 2 * S < c * ‖x‖ := by
      have h2' : 2 * S / c < ‖x‖ := by linarith
      have := (div_lt_iff₀ hc).mp h2'
      linarith
    linarith
  exact hbound.trans_lt hlt
private lemma integrable_slabIntegrand {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (s : ℝ) :
    Integrable (slabIntegrand q a s) volume := by
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_pole_potential_large hn q a ha hq (|s| + 1)
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := 2 * A + 2
  have hR_pos : 0 < R := by linarith
  let K : Set E := Metric.closedBall (0 : E) R ∩ ⋂ j : Fin n, {x : E | δ ≤ dist x (a j)}
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_nopole : ∀ x ∈ K, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hcont_K : ContinuousOn (fun x : E => ‖coulombGrad q a x‖ ^ 3) K := fun x hx =>
    (((contDiffAt_coulombGrad q a (hK_nopole x hx)).continuousAt.norm).pow 3).continuousWithinAt
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖coulombGrad q a x‖ ^ 3 ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_comp.exists_isMaxOn hKne hcont_K
      exact ⟨max (‖coulombGrad q a x₀‖ ^ 3) 0, le_max_right _ _,
        fun x hx => (hx₀max hx).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x hx => False.elim (hKne ⟨x, hx⟩)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hM_ex
  let C : ℝ := max (M * (1 + R) ^ 6) ((16 * S) ^ 3) + 1
  have hC_pos : 0 < C := by positivity
  have hdom_int : Integrable (fun x : E => C * (1 + ‖x‖) ^ (-6 : ℝ)) volume := by
    have hfin : (Module.finrank ℝ E : ℝ) < (6 : ℝ) := by
      simp [E]; norm_num
    exact (integrable_one_add_norm hfin).const_mul C
  have hmeas : AEStronglyMeasurable (slabIntegrand q a s) volume := by
    have hV_meas : Measurable (potential q a) := by
      unfold potential; fun_prop
    have hcg_meas : Measurable (fun x : E => ‖coulombGrad q a x‖ ^ 3) := by
      have h1 : Measurable (coulombGrad q a) := by
        unfold coulombGrad gradTerm; fun_prop
      exact h1.norm.pow_const 3
    have h0_meas : Measurable (fun x : E =>
        let u := potential q a x
        let w := ‖coulombGrad q a x‖ ^ 3
        if 0 < u ∧ u ≤ s then w else if s < u ∧ u ≤ 0 then -w else 0) := by
      refine Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas ?_
      exact Measurable.ite
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        hcg_meas.neg measurable_const
    refine h0_meas.aestronglyMeasurable.congr ?_
    have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [slabIntegrand, norm_fderiv_potential q a hx]
  refine hdom_int.mono' hmeas ?_
  have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  have hne_all : ∀ k : Fin n, x ≠ a k := fun k hk => hx ⟨k, hk.symm⟩
  have hpos_one : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hrpow_eq : (1 + ‖x‖) ^ (-6 : ℝ) = ((1 + ‖x‖) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_one.le, Real.rpow_natCast]
  by_cases hnear : ∃ j : Fin n, dist x (a j) < δ
  · have hbig : |s| + 1 < |potential q a x| := hδ_prop x hx hnear
    have h0 : slabIntegrand q a s x = 0 := by
      unfold slabIntegrand
      have hc1 : ¬ (0 < potential q a x ∧ potential q a x ≤ s) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_pos h1]
          exact h2.trans (le_abs_self s)
        linarith
      have hc2 : ¬ (s < potential q a x ∧ potential q a x ≤ 0) := by
        rintro ⟨h1, h2⟩
        have : |potential q a x| ≤ |s| := by
          rw [abs_of_nonpos h2]
          have : -s ≤ |s| := neg_le_abs s
          linarith
        linarith
      rw [if_neg hc1, if_neg hc2]
    rw [h0, norm_zero]
    positivity
  · push Not at hnear
    have hsi_le : ‖slabIntegrand q a s x‖ ≤ ‖coulombGrad q a x‖ ^ 3 := by
      have hw : ‖fderiv ℝ (potential q a) x‖ ^ 3 = ‖coulombGrad q a x‖ ^ 3 := by
        rw [norm_fderiv_potential q a hx]
      dsimp only [slabIntegrand]
      rw [hw]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [norm_zero]; positivity
    refine hsi_le.trans ?_
    rw [hrpow_eq]
    by_cases hleR : ‖x‖ ≤ R
    · have hxK : x ∈ K :=
        ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hleR,
          Set.mem_iInter.mpr hnear⟩
      have h1 : ‖coulombGrad q a x‖ ^ 3 ≤ M := hM_bound x hxK
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (1 + R) ^ 6 := pow_le_pow_left₀ hpos_one.le (by linarith) 6
      have hC_ge : M * (1 + R) ^ 6 ≤ C := (le_max_left _ _).trans (by linarith)
      have hmul : ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6 ≤ C := by
        calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
            ≤ M * (1 + R) ^ 6 := mul_le_mul h1 hpow_le (by positivity) hM_nonneg
          _ ≤ C := hC_ge
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      exact hmul
    · push Not at hleR
      have hx_ge2 : 2 ≤ ‖x‖ := by linarith
      have h1x_le : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have hcg_le : ‖coulombGrad q a x‖ ≤ 4 * S / ‖x‖ ^ 2 := by
        calc ‖coulombGrad q a x‖
            ≤ ∑ k : Fin n, ‖q k • gradTerm (a k) x‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin n, |q k| / (‖x‖ / 2) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs, norm_gradTerm (hne_all k), ← div_eq_mul_inv]
              have hak : ‖a k‖ ≤ A :=
                Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
              have hge : ‖x‖ / 2 ≤ ‖x - a k‖ := by
                have := norm_sub_norm_le x (a k)
                linarith
              have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - a k‖ ^ 2 := sq_le_sq' (by linarith) hge
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsq
          _ = S / (‖x‖ / 2) ^ 2 := by rw [← Finset.sum_div]
          _ = 4 * S / ‖x‖ ^ 2 := by ring
      have hcube : ‖coulombGrad q a x‖ ^ 3 ≤ (4 * S / ‖x‖ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hcg_le 3
      have hpow_le : (1 + ‖x‖) ^ 6 ≤ (2 * ‖x‖) ^ 6 := pow_le_pow_left₀ hpos_one.le h1x_le 6
      have hC_ge : (16 * S) ^ 3 ≤ C := (le_max_right _ _).trans (by linarith)
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos_one 6)]
      have hprod_le : (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 = (16 * S) ^ 3 := by
        have hx0 : ‖x‖ ≠ 0 := by linarith
        field_simp [hx0]
        ring
      calc ‖coulombGrad q a x‖ ^ 3 * (1 + ‖x‖) ^ 6
          ≤ (4 * S / ‖x‖ ^ 2) ^ 3 * (2 * ‖x‖) ^ 6 :=
            mul_le_mul hcube hpow_le (by positivity) (by positivity)
        _ = (16 * S) ^ 3 := hprod_le
        _ ≤ C := hC_ge
private lemma slabIntegrand_sub_of_le {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {t s : ℝ} (hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0)) (hle : t ≤ s) (x : E) :
    slabIntegrand q a s x - slabIntegrand q a t x =
      Set.indicator {y : E | t < potential q a y ∧ potential q a y ≤ s}
        (fun y => ‖fderiv ℝ (potential q a) y‖ ^ 3) x := by
  dsimp only [slabIntegrand]
  set u := potential q a x
  set w := ‖fderiv ℝ (potential q a) x‖ ^ 3
  rcases hsame with ⟨ht, hs⟩ | ⟨ht, hs⟩
  · have h1 : ¬ (s < u ∧ u ≤ 0) := fun h => by linarith
    have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_pos ⟨ht.trans hm.1, hm.2⟩,
        if_neg (fun h => by linarith [hm.1, h.2]), sub_zero]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hle_t : u ≤ t
      · by_cases hpos : 0 < u
        · rw [if_pos ⟨hpos, hle_t.trans hle⟩, if_pos ⟨hpos, hle_t⟩, sub_self]
        · rw [if_neg (fun h => hpos h.1), if_neg (fun h => hpos h.1), sub_self]
      · have hgt_s : s < u := by
          by_contra h
          exact hm ⟨lt_of_not_ge hle_t, le_of_not_gt h⟩
        rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2]), sub_self]
  · have h1 : ¬ (0 < u ∧ u ≤ s) := fun h => by linarith
    have h2 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith
    rw [if_neg h1, if_neg h2]
    by_cases hm : t < u ∧ u ≤ s
    · have hmem : x ∈ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_mem hmem, if_neg (fun h => by linarith [hm.2, h.1]),
        if_pos ⟨hm.1, hm.2.trans hs.le⟩, zero_sub, neg_neg]
    · have hmem : x ∉ {y : E | t < potential q a y ∧ potential q a y ≤ s} := hm
      rw [Set.indicator_of_notMem hmem]
      by_cases hgt_s : s < u
      · by_cases hle0 : u ≤ 0
        · rw [if_pos ⟨hgt_s, hle0⟩, if_pos ⟨hle.trans_lt hgt_s, hle0⟩, sub_self]
        · rw [if_neg (fun h => hle0 h.2), if_neg (fun h => hle0 h.2), sub_self]
      · have hle_t : u ≤ t := by
          by_contra h
          exact hm ⟨lt_of_not_ge h, le_of_not_gt hgt_s⟩
        rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]), sub_self]
private noncomputable def coordEquiv : E ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
private lemma coordEquiv_apply (w : E) :
    coordEquiv w = (w.ofLp 0, (w.ofLp 1, w.ofLp 2)) := by
  rfl
private lemma coordEquiv_symm_apply (u : ℝ) (y : ℝ × ℝ) :
    coordEquiv.symm (u, y) = WithLp.toLp 2 ![u, y.1, y.2] := by
  ext i
  fin_cases i <;> rfl
private lemma measurePreserving_coordEquiv :
    MeasurePreserving coordEquiv volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)
private noncomputable def straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    (x : E) : E :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = 0 then potential q a x else x.ofLp (Equiv.swap (0 : Fin 3) j i))
private lemma straightenMap_ofLp_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3) (x : E) :
    (straightenMap q a j x).ofLp 0 = potential q a x := by
  simp [straightenMap]
private noncomputable def straightenCLM (g : E) (j : Fin 3) : E →L[ℝ] E :=
  ((innerSL ℝ g).smulRight (eb 0)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) +
    ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2))
private lemma straightenCLM_apply (g : E) (j : Fin 3) (v : E) :
    straightenCLM g j v =
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i = 0 then inner ℝ g v else v.ofLp (Equiv.swap (0 : Fin 3) j i)) := by
  ext i
  fin_cases i
  · simp [straightenCLM, eb]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]
  · simp [straightenCLM, eb, EuclideanSpace.inner_single_left]
private noncomputable def straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) : E ≃L[ℝ] E :=
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) j
  let invLin : E →L[ℝ] E :=
    (((g.ofLp j)⁻¹ • (innerSL ℝ (eb 0) - g.ofLp (σ 1) • innerSL ℝ (eb 1) -
        g.ofLp (σ 2) • innerSL ℝ (eb 2))).smulRight (eb j)) +
      ((innerSL ℝ (eb 1)).smulRight (eb (σ 1))) +
      ((innerSL ℝ (eb 2)).smulRight (eb (σ 2)))
  ContinuousLinearEquiv.equivOfInverse (straightenCLM g j) invLin
    (by
      intro v
      ext i
      have hinner : inner ℝ g v =
          g.ofLp 0 * v.ofLp 0 + g.ofLp 1 * v.ofLp 1 + g.ofLp 2 * v.ofLp 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)
    (by
      intro u
      ext i
      have hinner_fn : ∀ w : E, inner ℝ g w =
          g.ofLp 0 * w.ofLp 0 + g.ofLp 1 * w.ofLp 1 + g.ofLp 2 * w.ofLp 2 := fun w => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp [mul_comm]
      fin_cases j <;> fin_cases i <;>
        simp [invLin, straightenCLM_apply, σ, eb, EuclideanSpace.inner_single_left,
          Equiv.swap_apply_def, hinner_fn] at hgj ⊢ <;>
        (try field_simp [hgj]) <;> ring)
private lemma coe_straightenCLE (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    (straightenCLE g j hgj : E →L[ℝ] E) = straightenCLM g j := by
  ext v; simp [straightenCLE]
private lemma abs_det_straightenCLM (g : E) (j : Fin 3) :
    |(straightenCLM g j).det| = |g.ofLp j| := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : (straightenCLM g j).det =
      LinearMap.det (straightenCLM g j : E →ₗ[ℝ] E) := rfl
  rw [hdet, ← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_three]
  have hM : ∀ r c : Fin 3,
      LinearMap.toMatrix b b (straightenCLM g j : E →ₗ[ℝ] E) r c =
        (straightenCLM g j (eb c)).ofLp r := by
    intro r c
    rw [LinearMap.toMatrix_apply]
    have hbc : b c = eb c := by
      ext k; simp [b, eb]
    rw [hbc]
    simp [b]
  simp only [hM]
  fin_cases j <;>
    simp [straightenCLM_apply, eb, EuclideanSpace.inner_single_right,
      Equiv.swap_apply_def, abs_neg]
private lemma abs_det_straightenCLE_symm (g : E) (j : Fin 3) (hgj : g.ofLp j ≠ 0) :
    |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| = |g.ofLp j|⁻¹ := by
  have hcomp : (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp
      ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by
    ext v; simp
  have hdet_mul : ((straightenCLE g j hgj).symm : E →L[ℝ] E).det *
      (straightenCLE g j hgj : E →L[ℝ] E).det = 1 := by
    change LinearMap.det (((straightenCLE g j hgj).symm : E →L[ℝ] E) : E →ₗ[ℝ] E) *
        LinearMap.det ((straightenCLE g j hgj : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |((straightenCLE g j hgj).symm : E →L[ℝ] E).det| *
      |(straightenCLM g j).det| = 1 := by
    rw [← abs_mul, ← coe_straightenCLE g j hgj, hdet_mul, abs_one]
  rw [abs_det_straightenCLM] at habs
  exact eq_inv_of_mul_eq_one_left habs
private lemma hasFDerivAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (straightenMap q a j) (straightenCLM (coulombGrad q a y) j) y := by
  have h0 : HasFDerivAt (fun z : E => (potential q a z) • eb 0)
      ((innerSL ℝ (coulombGrad q a y)).smulRight (eb 0)) y :=
    (hasFDerivAt_potential q a hy).smul_const (eb 0)
  have h1 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2)
      ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) y := by
    have heq : (fun z : E => z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2) =
        fun z => ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
      ext z i
      simp [inner_eb_right, real_inner_comm]
    rw [heq]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsum := (h0.add h1).add h2
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 + z.ofLp (Equiv.swap (0 : Fin 3) j 1) • eb 1 +
        z.ofLp (Equiv.swap (0 : Fin 3) j 2) • eb 2 := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb]
  rw [heq]
  exact hsum
private lemma contDiffAt_straightenMap {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j : Fin 3)
    {y : E} (hy : y ∉ Set.range a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) y := by
  have heq : straightenMap q a j = fun z : E =>
      potential q a z • eb 0 +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 1))).smulRight (eb 1)) z +
        ((innerSL ℝ (eb (Equiv.swap (0 : Fin 3) j 2))).smulRight (eb 2)) z := by
    ext z i
    fin_cases i <;> simp [straightenMap, eb, EuclideanSpace.inner_single_left]
  rw [heq]
  exact (((contDiffAt_potential q a hy).smul contDiffAt_const).add
    (ContinuousLinearMap.contDiff _).contDiffAt).add
    (ContinuousLinearMap.contDiff _).contDiffAt
private lemma slice_integrable_of_compact_support (h : E → ℝ) (hcont : Continuous h)
    (hcs : HasCompactSupport h) (u : ℝ) :
    Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := hcs.isBounded.subset_closedBall (0 : E)
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (max M 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hcont_y : Continuous (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) := by
    have h1 : Continuous (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) := by
      have : (fun y : ℝ × ℝ => WithLp.toLp 2 ![u, y.1, y.2] : ℝ × ℝ → E) =
          fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
        ext y i; fin_cases i <;> simp [eb]
      rw [this]
      fun_prop
    have heq : (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) =
        fun y => h (WithLp.toLp 2 ![u, y.1, y.2]) := by
      ext y; rw [coordEquiv_symm_apply]
    rw [heq]
    exact hcont.comp h1
  have hsupp : Function.support (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) ⊆ B := by
    intro y hy
    have hmem : coordEquiv.symm (u, y) ∈ tsupport h := subset_tsupport h hy
    have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
    have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
      have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
      simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
    have hyn : ‖y‖ ≤ max M 1 := by
      rw [Prod.norm_def]
      exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
        (hy2.trans (hball.trans (le_max_left M 1)))
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn
  have hcs_y : HasCompactSupport (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) :=
    HasCompactSupport.of_support_subset_isCompact hB_comp hsupp
  exact hcont_y.integrable_of_hasCompactSupport hcs_y
private lemma hasDerivAt_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume))
      (∫ y : ℝ × ℝ, fderiv ℝ h (coordEquiv.symm (u₀, y)) (eb 0) ∂(volume.prod volume)) u₀ := by
  let h' : E → ℝ := fun x => fderiv ℝ h x (eb 0)
  have hcd' : ContDiff ℝ (⊤ : ℕ∞) h' := by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hcd.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp hfd
  have hcs' : HasCompactSupport h' := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
    by_contra hnot
    have hev : h =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd0 : fderiv ℝ h x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [h', hfd0])
  obtain ⟨M, hM⟩ := hcs'.isBounded.subset_closedBall (0 : E)
  let M' : ℝ := max M 1
  let B : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) M'
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : (volume.prod volume) B < ⊤ := (isCompact_closedBall (0 : ℝ × ℝ) M').measure_lt_top
  have hC_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : E, ‖h' x‖ ≤ C₀ := by
    obtain ⟨C₁, hC₁⟩ := hcd'.continuous.bounded_above_of_compact_support hcs'
    exact ⟨max C₁ 0, le_max_right _ _, fun x => (hC₁ x).trans (le_max_left _ _)⟩
  obtain ⟨C₀, _, hC₀⟩ := hC_bound
  let bound : ℝ × ℝ → ℝ := B.indicator (fun _ => C₀)
  have hbound_int : Integrable bound (volume.prod volume) :=
    (integrableOn_const hB_vol.ne).integrable_indicator hB_meas
  have hcont_line : ∀ u : ℝ, Continuous (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) := by
    intro u
    have heq : (fun y : ℝ × ℝ => coordEquiv.symm (u, y)) =
        fun y => u • eb 0 + y.1 • eb 1 + y.2 • eb 2 := by
      ext y i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
    rw [heq]; fun_prop
  have hF_meas : ∀ᶠ u in 𝓝 u₀,
      AEStronglyMeasurable (fun y : ℝ × ℝ => h (coordEquiv.symm (u, y))) (volume.prod volume) :=
    Eventually.of_forall fun u => (hcd.continuous.comp (hcont_line u)).aestronglyMeasurable
  have hF_int : Integrable (fun y : ℝ × ℝ => h (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    slice_integrable_of_compact_support h hcd.continuous hcs u₀
  have hF'_meas :
      AEStronglyMeasurable (fun y : ℝ × ℝ => h' (coordEquiv.symm (u₀, y))) (volume.prod volume) :=
    (hcd'.continuous.comp (hcont_line u₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      ‖h' (coordEquiv.symm (u, y))‖ ≤ bound y := by
    refine Eventually.of_forall fun y u _ => ?_
    dsimp only [bound]
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      exact hC₀ _
    · rw [Set.indicator_of_notMem hyB]
      have h0 : h' (coordEquiv.symm (u, y)) = 0 := by
        by_contra hne
        have hmem : coordEquiv.symm (u, y) ∈ tsupport h' := subset_tsupport h' hne
        have hball : ‖coordEquiv.symm (u, y)‖ ≤ M := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
        have hy1 : |y.1| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 1
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hy2 : |y.2| ≤ ‖coordEquiv.symm (u, y)‖ := by
          have hle := PiLp.norm_apply_le (coordEquiv.symm (u, y)) 2
          simpa [coordEquiv_symm_apply, Real.norm_eq_abs] using hle
        have hyn : ‖y‖ ≤ M' := by
          rw [Prod.norm_def]
          exact max_le (hy1.trans (hball.trans (le_max_left M 1)))
            (hy2.trans (hball.trans (le_max_left M 1)))
        exact hyB (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hyn)
      rw [h0, norm_zero]
  have h_diff : ∀ᵐ y ∂(volume.prod volume), ∀ u ∈ Set.univ,
      HasDerivAt (fun s : ℝ => h (coordEquiv.symm (s, y))) (h' (coordEquiv.symm (u, y))) u := by
    refine Eventually.of_forall fun y u _ => ?_
    have hline : HasDerivAt (fun s : ℝ => coordEquiv.symm (s, y)) (eb 0) u := by
      have heq : (fun s : ℝ => coordEquiv.symm (s, y)) =
          fun s => s • eb 0 + (y.1 • eb 1 + y.2 • eb 2) := by
        ext s i; rw [coordEquiv_symm_apply]; fin_cases i <;> simp [eb]
      rw [heq]
      simpa using ((hasDerivAt_id u).smul_const (eb 0)).add_const (y.1 • eb 1 + y.2 • eb 2)
    have hfd : HasFDerivAt h (fderiv ℝ h (coordEquiv.symm (u, y))) (coordEquiv.symm (u, y)) :=
      (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt u hline
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.prod volume)
    (F := fun u y => h (coordEquiv.symm (u, y))) (F' := fun u y => h' (coordEquiv.symm (u, y)))
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
private lemma contDiff_slice_integral (h : E → ℝ) (hcd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hcs : HasCompactSupport h) :
    ContDiff ℝ 2 (fun u : ℝ => ∫ y : ℝ × ℝ, h (coordEquiv.symm (u, y)) ∂(volume.prod volume)) := by
  let slice (g : E → ℝ) : ℝ → ℝ := fun u =>
    ∫ y : ℝ × ℝ, g (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let deriv0 (g : E → ℝ) : E → ℝ := fun x => fderiv ℝ g x (eb 0)
  have hstep : ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) ∧ HasCompactSupport (deriv0 g) ∧
      Differentiable ℝ (slice g) ∧ deriv (slice g) = slice (deriv0 g) := by
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv0 g) :=
      (ContinuousLinearMap.apply ℝ ℝ (eb 0)).contDiff.comp (hg.fderiv_right (by simp))
    have hgc' : HasCompactSupport (deriv0 g) := by
      refine HasCompactSupport.of_support_subset_isCompact hgc fun x hx => ?_
      by_contra hnot
      have hev : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd0 : fderiv ℝ g x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact hx (by simp [deriv0, hfd0])
    have hdiff : Differentiable ℝ (slice g) := fun u =>
      (hasDerivAt_slice_integral g hg hgc u).differentiableAt
    have hder : deriv (slice g) = slice (deriv0 g) := by
      ext u; exact (hasDerivAt_slice_integral g hg hgc u).deriv
    exact ⟨hg', hgc', hdiff, hder⟩
  obtain ⟨hcd1, hcs1, hdiff0, hder0⟩ := hstep h hcd hcs
  obtain ⟨hcd2, hcs2, hdiff1, hder1⟩ := hstep (deriv0 h) hcd1 hcs1
  obtain ⟨_, _, hdiff2, _⟩ := hstep (deriv0 (deriv0 h)) hcd2 hcs2
  have h1 : ContDiff ℝ (1 : ℕ∞ω) (slice (deriv0 h)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff1, by simp, by rw [hder1]; exact contDiff_zero.mpr hdiff2.continuous⟩
  have h2 : ContDiff ℝ (2 : ℕ∞ω) (slice h) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hdiff0, by simp, by rw [hder0]; exact h1⟩
  exact h2
private theorem regular_level_density :
    ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → E),
      Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
      let I (t : ℝ) := ∫ x : E,
        let u := potential q a x
        let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
        if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
      ∀ t : ℝ, t ≠ 0 → t ∉ potential q a '' equilibria q a →
        ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ∀ᶠ s in 𝓝 t, I s = I t + ∫ z in t..s, f z := by
  classical
  intro n hn q a ha hq _htotal
  dsimp only
  intro t ht_ne ht_reg
  let V : E → ℝ := potential q a
  let w : E → ℝ := fun x => ‖fderiv ℝ V x‖ ^ 3
  let I : ℝ → ℝ := fun s => ∫ x : E, slabIntegrand q a s x
  let ε₀ : ℝ := |t| / 4
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨R₀, hR₀_pos, hR₀_prop⟩ := exists_radius_potential_small q a (c := |t| / 2) (by positivity)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := exists_pole_potential_large hn q a ha hq (|t| + ε₀ + 1)
  let K₀ : Set E := Metric.closedBall (0 : E) R₀ ∩ ⋂ j : Fin n, {x : E | δ₀ ≤ dist x (a j)}
  have hK₀_closed : IsClosed K₀ :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : E) R₀).of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hK₀_nopole : ∀ x ∈ K₀, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ₀ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have hV_cont_K₀ : ContinuousOn V K₀ := fun x hx =>
    (contDiffAt_potential q a (hK₀_nopole x hx)).continuousAt.continuousWithinAt
  have hslab_sub_K₀ : ∀ x : E, x ∉ Set.range a → |V x - t| ≤ ε₀ → x ∈ K₀ := by
    intro x hx hVt
    have hε₀_eq : ε₀ = |t| / 4 := rfl
    have h1 : |t| / 2 < |V x| := by
      have := abs_sub_abs_le_abs_sub t (V x)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |V x| < |t| + ε₀ + 1 := by
      have := abs_sub_abs_le_abs_sub (V x) t
      linarith
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      linarith [hR₀_prop x hgt]
    · show δ₀ ≤ dist x (a j)
      by_contra hlt
      push Not at hlt
      linarith [hδ₀_prop x hx ⟨j, hlt⟩]
  let S_t : Set E := {x : E | x ∉ Set.range a ∧ V x = t}
  have hSt_eq : S_t = K₀ ∩ V ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx (by simp [hVt, hε₀_pos.le]), hVt⟩
    · rintro ⟨hxK, hVt⟩
      exact ⟨hK₀_nopole x hxK, hVt⟩
  have hSt_closed : IsClosed S_t := by
    rw [hSt_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_singleton
  have hSt_comp : IsCompact S_t :=
    hK₀_comp.of_isClosed_subset hSt_closed (by rw [hSt_eq]; exact Set.inter_subset_left)
  let T₀ : Set E := {x : E | x ∉ Set.range a ∧ |V x - t| ≤ ε₀}
  have hT₀_eq : T₀ = K₀ ∩ V ⁻¹' Set.Icc (t - ε₀) (t + ε₀) := by
    ext x
    constructor
    · rintro ⟨hx, hVt⟩
      exact ⟨hslab_sub_K₀ x hx hVt, by rw [Set.mem_preimage, Set.mem_Icc]; rw [abs_le] at hVt; constructor <;> linarith⟩
    · rintro ⟨hxK, hVt⟩
      rw [Set.mem_preimage, Set.mem_Icc] at hVt
      exact ⟨hK₀_nopole x hxK, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hT₀_closed : IsClosed T₀ := by
    rw [hT₀_eq]
    exact hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc
  have hT₀_comp : IsCompact T₀ :=
    hK₀_comp.of_isClosed_subset hT₀_closed (by rw [hT₀_eq]; exact Set.inter_subset_left)
  have hchart_ex : ∀ p : S_t,
      ∃ (j : Fin 3) (e : OpenPartialHomeomorph E E) (U : Set E) (β : ContDiffBump (p : E)),
        IsOpen U ∧ (p : E) ∈ U ∧ U ⊆ e.source ∧ U ⊆ (Set.range a)ᶜ ∧
        (∀ x ∈ U, e x = straightenMap q a j x) ∧
        (∀ x ∈ U, (coulombGrad q a x).ofLp j ≠ 0) ∧
        (∀ x ∈ U, coulombGrad q a x ≠ 0) ∧
        Metric.closedBall (p : E) β.rOut ⊆ U := by
    intro ⟨p, hp⟩
    have hgrad_ne : coulombGrad q a p ≠ 0 := by
      intro h0
      have heq : p ∈ equilibria q a := ⟨hp.1, by rw [gradient_potential q a hp.1, h0]⟩
      exact ht_reg ⟨p, heq, hp.2⟩
    have hj_ex : ∃ j : Fin 3, (coulombGrad q a p).ofLp j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hgrad_ne
      ext i
      exact hall i
    obtain ⟨j, hgj⟩ := hj_ex
    let L : E ≃L[ℝ] E := straightenCLE (coulombGrad q a p) j hgj
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (straightenMap q a j) p := contDiffAt_straightenMap q a j hp.1
    have hfd : HasFDerivAt (straightenMap q a j) (L : E →L[ℝ] E) p := by
      rw [coe_straightenCLE]
      exact hasFDerivAt_straightenMap q a j hp.1
    let e : OpenPartialHomeomorph E E := hcd.toOpenPartialHomeomorph (straightenMap q a j) hfd (by simp)
    have hp_src : p ∈ e.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
    have hcont_g : ContinuousAt (coulombGrad q a) p := (contDiffAt_coulombGrad q a hp.1).continuousAt
    have hcont_gj : ContinuousAt (fun z : E => (coulombGrad q a z).ofLp j) p :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.comp hcont_g
    have hev : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ x ∉ Set.range a ∧ (coulombGrad q a x).ofLp j ≠ 0 :=
      Filter.Eventually.and (e.open_source.mem_nhds hp_src)
        (Filter.Eventually.and (hopen_pole.mem_nhds hp.1)
          (hcont_gj.eventually (isOpen_ne.mem_nhds hgj)))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    let U : Set E := Metric.ball p r
    let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
    refine ⟨j, e, U, β, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun x hx => (hr_ball x hx).1,
      fun x hx => (hr_ball x hx).2.1,
      fun _ _ => rfl,
      fun x hx => (hr_ball x hx).2.2,
      fun x hx h0 => (hr_ball x hx).2.2 (by simp [h0]),
      Metric.closedBall_subset_ball (by change r / 2 < r; linarith)⟩
  choose jChart eChart UChart βChart hU_open hU_mem hU_src hU_nopole hU_eq hU_gj hU_g hβ_sub
    using hchart_ex
  obtain ⟨ι, hι_cover⟩ := hSt_comp.elim_finite_subcover
    (fun p : S_t => Metric.ball (p : E) (βChart p).rIn)
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (βChart ⟨x, hx⟩).rIn_pos⟩)
  let G : E → ℝ := fun x => ∑ k ∈ ι, βChart k x
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    ContDiff.sum fun k _ => (βChart k).contDiff
  have hG_nonneg : ∀ x : E, 0 ≤ G x := fun x =>
    Finset.sum_nonneg fun k _ => (βChart k).nonneg
  have hG_ge_one : ∀ x ∈ S_t, 1 ≤ G x := by
    intro x hx
    obtain ⟨k, hkι, hxk⟩ := Set.mem_iUnion₂.mp (hι_cover hx)
    have h1 : βChart k x = 1 := (βChart k).one_of_mem_closedBall (Metric.ball_subset_closedBall hxk)
    calc (1 : ℝ) = βChart k x := h1.symm
      _ ≤ ∑ m ∈ ι, βChart m x :=
          Finset.single_le_sum (fun m _ => (βChart m).nonneg) hkι
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ ε₀ ∧
      ∀ x : E, x ∉ Set.range a → |V x - t| ≤ 2 * ε → (1 / 2 : ℝ) ≤ G x := by
    let B : Set E := T₀ ∩ {x : E | G x ≤ 1 / 2}
    have hB_closed : IsClosed B := hT₀_closed.inter (isClosed_le hG_cd.continuous continuous_const)
    have hB_comp : IsCompact B := hT₀_comp.of_isClosed_subset hB_closed Set.inter_subset_left
    by_cases hBne : B.Nonempty
    · have hV_cont_B : ContinuousOn (fun x : E => |V x - t|) B := fun x hx =>
        (((contDiffAt_potential q a hx.1.1).continuousAt.sub continuousAt_const).abs).continuousWithinAt
      obtain ⟨x₀, hx₀B, hx₀min⟩ := hB_comp.exists_isMinOn hBne hV_cont_B
      have hpos : 0 < |V x₀ - t| := by
        rw [abs_pos, sub_ne_zero]
        intro hEq
        have hG1 : 1 ≤ G x₀ := hG_ge_one x₀ ⟨hx₀B.1.1, hEq⟩
        have hG2 : G x₀ ≤ 1 / 2 := hx₀B.2
        linarith
      refine ⟨min (ε₀ / 2) (|V x₀ - t| / 4), lt_min (half_pos hε₀_pos) (by positivity),
        by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)], ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      have hxT₀ : x ∈ T₀ := ⟨hx, hVt.trans (by linarith [min_le_left (ε₀ / 2) (|V x₀ - t| / 4)])⟩
      have hxB : x ∈ B := ⟨hxT₀, hlt.le⟩
      have hle : |V x₀ - t| ≤ |V x - t| := hx₀min hxB
      have h2 : 2 * min (ε₀ / 2) (|V x₀ - t| / 4) ≤ |V x₀ - t| / 2 := by
        linarith [min_le_right (ε₀ / 2) (|V x₀ - t| / 4)]
      linarith
    · refine ⟨ε₀ / 2, half_pos hε₀_pos, by linarith, ?_⟩
      intro x hx hVt
      by_contra hlt
      push Not at hlt
      exact hBne ⟨x, ⟨hx, by linarith⟩, hlt.le⟩
  obtain ⟨ε, hε_pos, h2ε_le, hG_half⟩ := hε_ex
  let θ : ContDiffBump t := ⟨ε, 2 * ε, hε_pos, by linarith⟩
  let WChart (k : S_t) : Set E := eChart k '' UChart k
  let hChart (k : S_t) (w₀ : E) : ℝ :=
    if w₀ ∈ WChart k then
      let x := (eChart k).symm w₀
      θ (V x) * (βChart k x / G x) * w x * |((coulombGrad q a x).ofLp (jChart k))|⁻¹
    else 0
  have hChart_props : ∀ k : S_t,
      ContDiff ℝ (⊤ : ℕ∞) (hChart k) ∧ HasCompactSupport (hChart k) ∧
      ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
    intro k
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩
      exact (eChart k).map_source (hU_src k hxU)
    have hsymm_mem : ∀ w₀ ∈ WChart k, (eChart k).symm w₀ ∈ UChart k := by
      rintro _ ⟨x, hxU, rfl⟩
      rw [(eChart k).left_inv (hU_src k hxU)]
      exact hxU
    have hsymm_fderiv : ∀ w₀ ∈ WChart k,
        HasFDerivAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) w₀ ∧
        |(fderiv ℝ (eChart k).symm w₀).det| = |((coulombGrad q a ((eChart k).symm w₀)).ofLp (jChart k))|⁻¹ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hstr : HasStrictFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) :=
        hcd_e.hasStrictFDerivAt' hfd_e (by simp)
      have hfd_s : HasFDerivAt (eChart k).symm (Lx.symm : E →L[ℝ] E) w₀ :=
        ((eChart k).hasStrictFDerivAt_symm (hW_sub_tgt hw₀) hstr).hasFDerivAt
      refine ⟨hfd_s.fderiv.symm ▸ hfd_s, ?_⟩
      rw [hfd_s.fderiv]
      exact abs_det_straightenCLE_symm _ _ _
    have hsymm_cd : ∀ w₀ ∈ WChart k, ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm w₀ := by
      intro w₀ hw₀
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hw₀
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      let Lx : E ≃L[ℝ] E := straightenCLE (coulombGrad q a ((eChart k).symm w₀)) (jChart k)
        (hU_gj k _ hxU)
      have heq_e : (eChart k : E → E) =ᶠ[𝓝 ((eChart k).symm w₀)] straightenMap q a (jChart k) := by
        filter_upwards [(hU_open k).mem_nhds hxU] with x hx
        exact hU_eq k x hx
      have hfd_e : HasFDerivAt (eChart k) (Lx : E →L[ℝ] E) ((eChart k).symm w₀) := by
        rw [coe_straightenCLE]
        exact (hasFDerivAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k) ((eChart k).symm w₀) :=
        (contDiffAt_straightenMap q a (jChart k) hnp).congr_of_eventuallyEq heq_e
      exact (eChart k).contDiffAt_symm (hW_sub_tgt hw₀) hfd_e hcd_e
    let C_k : Set E := (eChart k) '' (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut)
    have hCk_comp : IsCompact C_k := by
      have hsub : T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut ⊆ (eChart k).source :=
        fun x hx => hU_src k (hβ_sub k hx.2)
      have hcomp_dom : IsCompact (T₀ ∩ Metric.closedBall (k : E) (βChart k).rOut) :=
        hT₀_comp.inter_right Metric.isClosed_closedBall
      exact hcomp_dom.image_of_continuousOn ((eChart k).continuousOn.mono hsub)
    have hsupp_sub : Function.support (hChart k) ⊆ C_k := by
      intro w₀ hw₀
      have hwW : w₀ ∈ WChart k := by
        by_contra hnot
        exact hw₀ (by dsimp only [hChart]; rw [if_neg hnot])
      have hxU : (eChart k).symm w₀ ∈ UChart k := hsymm_mem w₀ hwW
      have hnp : (eChart k).symm w₀ ∉ Set.range a := hU_nopole k hxU
      have hθ_ne : θ (V ((eChart k).symm w₀)) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hβ_ne : βChart k ((eChart k).symm w₀) ≠ 0 := by
        intro h0
        exact hw₀ (by dsimp only [hChart]; rw [if_pos hwW, h0]; simp)
      have hV_le : |V ((eChart k).symm w₀) - t| ≤ 2 * ε := by
        have hmem := (θ.support_eq ▸ hθ_ne : V ((eChart k).symm w₀) ∈ Metric.ball t (2 * ε))
        rw [Metric.mem_ball, Real.dist_eq] at hmem
        exact hmem.le
      have hxT₀ : (eChart k).symm w₀ ∈ T₀ := ⟨hnp, hV_le.trans h2ε_le⟩
      have hxB : (eChart k).symm w₀ ∈ Metric.closedBall (k : E) (βChart k).rOut := by
        rw [← (βChart k).tsupport_eq]
        exact subset_tsupport _ hβ_ne
      exact ⟨(eChart k).symm w₀, ⟨hxT₀, hxB⟩, (eChart k).right_inv (hW_sub_tgt hwW)⟩
    have hcs : HasCompactSupport (hChart k) :=
      HasCompactSupport.of_support_subset_isCompact hCk_comp hsupp_sub
    have hcd_all : ContDiff ℝ (⊤ : ℕ∞) (hChart k) := by
      rw [contDiff_iff_contDiffAt]
      intro w₀
      by_cases hwC : w₀ ∈ C_k
      · rcases hwC with ⟨x, ⟨hxT₀, hxB⟩, rfl⟩
        have hxU : x ∈ UChart k := hβ_sub k hxB
        have hwW : eChart k x ∈ WChart k := ⟨x, hxU, rfl⟩
        have hx_inv : (eChart k).symm (eChart k x) = x := (eChart k).left_inv (hU_src k hxU)
        by_cases hGpos : 0 < G x
        · have hsymm_at : ContDiffAt ℝ (⊤ : ℕ∞) (eChart k).symm (eChart k x) :=
            hsymm_cd (eChart k x) hwW
          have hV_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => V ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_potential q a hxT₀.1
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => θ (V ((eChart k).symm z))) (eChart k x) := by
            simpa [Function.comp_def] using θ.contDiff.contDiffAt.comp (eChart k x) hV_at
          have hβ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => βChart k ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using (βChart k).contDiff.contDiffAt.comp (eChart k x) hsymm_at
          have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => G ((eChart k).symm z)) (eChart k x) := by
            simpa [Function.comp_def] using hG_cd.contDiffAt.comp (eChart k x) hsymm_at
          have hG_ne : G ((eChart k).symm (eChart k x)) ≠ 0 := by rw [hx_inv]; exact hGpos.ne'
          have hw_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => w ((eChart k).symm z)) (eChart k x) := by
            have := contDiffAt_norm_fderiv_cube q a hxT₀.1 (hU_g k x hxU)
            rw [← hx_inv] at this
            simpa [Function.comp_def] using this.comp (eChart k x) hsymm_at
          have hgj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => (coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)) (eChart k x) := by
            have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E => z.ofLp (jChart k)) := by
              have heq : (fun z : E => z.ofLp (jChart k)) = fun z => innerSL ℝ (eb (jChart k)) z := by
                ext z; simp [inner_eb_left]
              rw [heq]
              exact (innerSL ℝ (eb (jChart k))).contDiff
            have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : E => (coulombGrad q a z).ofLp (jChart k)) x := by
              simpa [Function.comp_def] using h2.contDiffAt.comp x (contDiffAt_coulombGrad q a hxT₀.1)
            rw [← hx_inv] at h3
            simpa [Function.comp_def] using h3.comp (eChart k x) hsymm_at
          have hgj_ne : (coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k) ≠ 0 := by
            rw [hx_inv]; exact hU_gj k x hxU
          have habs_gj_at : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun z => |(coulombGrad q a ((eChart k).symm z)).ofLp (jChart k)|⁻¹) (eChart k x) := by
            have habs_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ => |r|⁻¹)
                ((coulombGrad q a ((eChart k).symm (eChart k x))).ofLp (jChart k)) := by
              rcases lt_or_gt_of_ne hgj_ne with hlt | hgt
              · refine ((contDiffAt_id.neg).inv (neg_ne_zero.mpr hgj_ne)).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr
                simp [abs_of_neg (Set.mem_Iio.mp hr)]
              · refine (contDiffAt_id.inv hgj_ne).congr_of_eventuallyEq ?_
                filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr
                simp [abs_of_pos (Set.mem_Ioi.mp hr)]
            simpa [Function.comp_def] using habs_inv.comp (eChart k x) hgj_at
          have hprod := ((hθ_at.mul (hβ_at.div hG_at hG_ne)).mul hw_at).mul habs_gj_at
          refine hprod.congr_of_eventuallyEq ?_
          filter_upwards [hW_open.mem_nhds hwW] with z hz
          dsimp only [hChart, Pi.mul_apply, Pi.div_apply]
          rw [if_pos hz]
        · 
          have hgt : 2 * ε < |V x - t| := by
            by_contra hle
            push Not at hle
            have hhalf := hG_half x hxT₀.1 hle
            linarith
          have hV_cont_w : ContinuousAt (fun z => |V ((eChart k).symm z) - t|) (eChart k x) := by
            have h1 : ContinuousAt (fun y => |V y - t|) ((eChart k).symm (eChart k x)) := by
              rw [hx_inv]
              exact ((contDiffAt_potential q a hxT₀.1).continuousAt.sub continuousAt_const).abs
            exact h1.comp (hsymm_cd (eChart k x) hwW).continuousAt
          have hev_gt : ∀ᶠ z in 𝓝 (eChart k x), 2 * ε < |V ((eChart k).symm z) - t| :=
            hV_cont_w.eventually (isOpen_Ioi.mem_nhds (by simpa [hx_inv] using hgt))
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [hev_gt] with z hz
          by_cases hzW : z ∈ WChart k
          · have hθ0 : θ (V ((eChart k).symm z)) = 0 := by
              rw [← Function.notMem_support, θ.support_eq, Metric.mem_ball, Real.dist_eq]
              exact not_lt.mpr hz.le
            simp only [hChart, if_pos hzW, hθ0, zero_mul]
          · simp only [hChart, if_neg hzW]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hCk_comp.isClosed.isOpen_compl.mem_nhds hwC] with z hz
        by_contra hne
        exact hz (hsupp_sub hne)
    exact ⟨hcd_all, hcs, hsymm_fderiv⟩
  let fChart (k : S_t) (u : ℝ) : ℝ :=
    ∫ y : ℝ × ℝ, hChart k (coordEquiv.symm (u, y)) ∂(volume.prod volume)
  let f : ℝ → ℝ := fun u => ∑ k ∈ ι, fChart k u
  have hf_cd : ContDiff ℝ 2 f :=
    ContDiff.sum fun k _ => contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1
  have hslab_eq : ∀ u v : ℝ, t - ε ≤ u → u ≤ v → v ≤ t + ε →
      ∫ x in {y : E | u < V y ∧ V y ≤ v}, w x = ∫ z in u..v, f z := by
    intro u v hu huv hv
    let S_uv : Set E := {y : E | u < V y ∧ V y ≤ v}
    let S_uv' : Set E := {y : E | y ∉ Set.range a ∧ u < V y ∧ V y ≤ v}
    have hS_ae : (S_uv : Set E) =ᵐ[volume] S_uv' := by
      have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
      have hx' : x ∉ Set.range a := hx
      change (x ∈ S_uv) = (x ∈ S_uv')
      exact propext ⟨fun h => ⟨hx', h⟩, fun h => h.2⟩
    rw [MeasureTheory.setIntegral_congr_set hS_ae]
    have hpart : ∀ x ∈ S_uv',
        w x = ∑ k ∈ ι, (θ (V x) * (βChart k x / G x) * w x) := by
      intro x hx
      have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have hθ1 : θ (V x) = 1 :=
        θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hVt)
      have hGpos : 0 < G x := by linarith [hG_half x hx.1 (by linarith)]
      rw [hθ1]
      have hsum1 : ∑ k ∈ ι, (βChart k x / G x) = 1 := by
        rw [← Finset.sum_div, div_self hGpos.ne']
      calc w x = 1 * w x := (one_mul _).symm
        _ = (∑ k ∈ ι, βChart k x / G x) * w x := by rw [hsum1]
        _ = ∑ k ∈ ι, (1 * (βChart k x / G x) * w x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hS_uv'_meas : MeasurableSet S_uv' := by
      have hV_meas : Measurable V := by unfold V potential; fun_prop
      exact (Set.finite_range a).isClosed.isOpen_compl.measurableSet.inter
        ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
    have hterm_int : ∀ k ∈ ι,
        IntegrableOn (fun x => θ (V x) * (βChart k x / G x) * w x) S_uv' volume := by
      intro k _
      have hsub : S_uv' ⊆ T₀ := fun x hx =>
        ⟨hx.1, abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
      have hcont : ContinuousOn (fun x => θ (V x) * (βChart k x / G x) * w x)
          (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) := by
        intro x hx
        have hnp : x ∉ Set.range a := hK₀_nopole x hx.1
        have hVt : |V x - t| ≤ ε := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        have hGpos : 0 < G x := by linarith [hG_half x hnp (by linarith)]
        have hV_c : ContinuousAt V x := (contDiffAt_potential q a hnp).continuousAt
        have hw_c : ContinuousAt w x := by
          have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
          have heq : w =ᶠ[𝓝 x] fun z => ‖coulombGrad q a z‖ ^ 3 := by
            filter_upwards [hopen_pole.mem_nhds hnp] with z hz
            exact congrArg (· ^ 3) (norm_fderiv_potential q a hz)
          exact ((((contDiffAt_coulombGrad q a hnp).continuousAt.norm).pow 3).congr heq.symm)
        exact (((θ.continuous.continuousAt.comp hV_c).mul
          ((βChart k).continuous.continuousAt.div hG_cd.continuous.continuousAt hGpos.ne')).mul
          hw_c).continuousWithinAt
      have hcomp_Icc : IsCompact (K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε)) :=
        hK₀_comp.of_isClosed_subset
          (hV_cont_K₀.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc) Set.inter_subset_left
      have hsub_Icc : S_uv' ⊆ K₀ ∩ V ⁻¹' Set.Icc (t - ε) (t + ε) := fun x hx =>
        ⟨hslab_sub_K₀ x hx.1 (abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩),
          by rw [Set.mem_preimage, Set.mem_Icc]; constructor <;> linarith [hx.2.1, hx.2.2]⟩
      exact (hcont.integrableOn_compact hcomp_Icc).mono_set hsub_Icc
    rw [MeasureTheory.setIntegral_congr_fun hS_uv'_meas hpart,
      MeasureTheory.integral_finsetSum _ hterm_int]
    have hfChart_int : ∀ k ∈ ι, IntervalIntegrable (fChart k) volume u v := fun k _ =>
      (contDiff_slice_integral (hChart k) (hChart_props k).1 (hChart_props k).2.1).continuous.intervalIntegrable u v
    rw [intervalIntegral.integral_finsetSum hfChart_int]
    refine Finset.sum_congr rfl fun k _ => ?_
    let g_k : E → ℝ := fun x => θ (V x) * (βChart k x / G x) * w x
    let A_k : Set E := WChart k ∩ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}
    have hW_open : IsOpen (WChart k) :=
      (eChart k).isOpen_image_of_subset_source (hU_open k) (hU_src k)
    have hW_sub_tgt : WChart k ⊆ (eChart k).target := by
      rintro _ ⟨x, hxU, rfl⟩; exact (eChart k).map_source (hU_src k hxU)
    have hAk_meas : MeasurableSet A_k := by
      have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
      exact hW_open.measurableSet.inter
        ((measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const))
    have himg_eq : (eChart k).symm '' A_k = UChart k ∩ S_uv' := by
      ext x
      constructor
      · rintro ⟨w₀, ⟨⟨y, hyU, rfl⟩, hw_u, hw_v⟩, rfl⟩
        rw [(eChart k).left_inv (hU_src k hyU)]
        rw [hU_eq k y hyU, straightenMap_ofLp_zero] at hw_u hw_v
        exact ⟨hyU, hU_nopole k hyU, hw_u, hw_v⟩
      · rintro ⟨hxU, _, hxu, hxv⟩
        refine ⟨eChart k x, ⟨⟨x, hxU, rfl⟩, ?_, ?_⟩, (eChart k).left_inv (hU_src k hxU)⟩
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxu
        · rw [hU_eq k x hxU, straightenMap_ofLp_zero]; exact hxv
    have hrestrict : ∫ x in S_uv', g_k x = ∫ x in UChart k ∩ S_uv', g_k x := by
      rw [← MeasureTheory.integral_indicator hS_uv'_meas,
        ← MeasureTheory.integral_indicator ((hU_open k).measurableSet.inter hS_uv'_meas)]
      congr 1; ext x
      by_cases hxS : x ∈ S_uv'
      · by_cases hxU : x ∈ UChart k
        · simp [hxS, hxU]
        · have hβ0 : βChart k x = 0 := by
            rw [← Function.notMem_support, (βChart k).support_eq]
            exact fun h => hxU (hβ_sub k (Metric.ball_subset_closedBall h))
          simp [hxS, hxU, g_k, hβ0]
      · simp [hxS]
    rw [hrestrict, ← himg_eq]
    have hsymm_inj : Set.InjOn (eChart k).symm A_k :=
      (eChart k).symm.injOn.mono (fun w₀ hw₀ => hW_sub_tgt hw₀.1)
    have hsymm_fd : ∀ w₀ ∈ A_k,
        HasFDerivWithinAt (eChart k).symm (fderiv ℝ (eChart k).symm w₀) A_k w₀ :=
      fun w₀ hw₀ => ((hChart_props k).2.2 w₀ hw₀.1).1.hasFDerivWithinAt
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hAk_meas hsymm_fd hsymm_inj g_k]
    have hrewrite : ∫ w₀ in A_k,
        |(fderiv ℝ (eChart k).symm w₀).det| • g_k ((eChart k).symm w₀) =
        ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ := by
      have hSlab0_meas : MeasurableSet {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
        have h0 : Measurable (fun w₀ : E => w₀.ofLp 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
        exact (measurableSet_lt measurable_const h0).inter (measurableSet_le h0 measurable_const)
      rw [← MeasureTheory.integral_indicator hAk_meas,
        ← MeasureTheory.integral_indicator hSlab0_meas]
      congr 1; ext w₀
      by_cases hwS : u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v
      · have hwS' : w₀ ∈ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        by_cases hwW : w₀ ∈ WChart k
        · have hwA : w₀ ∈ A_k := ⟨hwW, hwS⟩
          have hdet_eq := ((hChart_props k).2.2 w₀ hwW).2
          rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_pos hwW, g_k, smul_eq_mul, hdet_eq]
          ring
        · have hwA : w₀ ∉ A_k := fun h => hwW h.1
          rw [Set.indicator_of_notMem hwA, Set.indicator_of_mem hwS']
          simp only [hChart, if_neg hwW]
      · have hwS' : w₀ ∉ {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := hwS
        have hwA : w₀ ∉ A_k := fun h => hwS h.2
        rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwS']
    rw [hrewrite]
    have hmp := measurePreserving_coordEquiv
    have hpre : coordEquiv ⁻¹' (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) =
        {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v} := by
      ext w₀; simp [coordEquiv_apply, Set.mem_Ioc]
    have hcomp_eq : ∫ w₀ in {w₀ : E | u < w₀.ofLp 0 ∧ w₀.ofLp 0 ≤ v}, hChart k w₀ =
        ∫ p in Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ)),
          hChart k (coordEquiv.symm p) ∂(volume.prod (volume.prod volume)) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb coordEquiv.measurableEmbedding]
      congr 1; ext w₀; simp
    rw [hcomp_eq]
    have hInt_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
        (Set.Ioc u v ×ˢ (Set.univ : Set (ℝ × ℝ))) (volume.prod (volume.prod volume)) := by
      have hInt_E : Integrable (hChart k) volume :=
        (hChart_props k).1.continuous.integrable_of_hasCompactSupport (hChart_props k).2.1
      have hInt_P : Integrable (fun p : ℝ × (ℝ × ℝ) => hChart k (coordEquiv.symm p))
          (volume.prod (volume.prod volume)) := by
        rw [← hmp.integrable_comp_emb coordEquiv.measurableEmbedding]
        simpa [Function.comp_def] using hInt_E
      exact hInt_P.integrableOn
    rw [MeasureTheory.setIntegral_prod _ hInt_prod]
    simp only [MeasureTheory.Measure.restrict_univ]
    rw [intervalIntegral.integral_of_le huv]
  refine ⟨f, hf_cd, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t - ε < t) (by linarith : t < t + ε)] with s hs
  change I s = I t + ∫ z in t..s, f z
  have hε₀_eq : ε₀ = |t| / 4 := rfl
  have hsame : (0 < t ∧ 0 < s) ∨ (t < 0 ∧ s < 0) := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · right
      have hε_small : ε < -t / 2 := by
        have : |t| = -t := abs_of_neg hlt
        linarith
      exact ⟨hlt, by linarith [hs.2]⟩
    · left
      have hε_small : ε < t / 2 := by
        have : |t| = t := abs_of_pos hgt
        linarith
      exact ⟨hgt, by linarith [hs.1]⟩
  have hint_s := integrable_slabIntegrand hn q a ha hq s
  have hint_t := integrable_slabIntegrand hn q a ha hq t
  have hsub_int : I s - I t = ∫ x : E, (slabIntegrand q a s x - slabIntegrand q a t x) :=
    (MeasureTheory.integral_sub hint_s hint_t).symm
  have hV_meas : Measurable V := by unfold V potential; fun_prop
  rcases le_total t s with hle | hle
  · have hmeas_ts : MeasurableSet {y : E | t < V y ∧ V y ≤ s} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I s - I t = ∫ x in {y : E | t < V y ∧ V y ≤ s}, w x := by
      rw [hsub_int]
      have hcongr : (fun x : E => slabIntegrand q a s x - slabIntegrand q a t x) =
          Set.indicator {y : E | t < V y ∧ V y ≤ s} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_ts]
    have hval := hslab_eq t s (by linarith) hle hs.2.le
    linarith
  · have hsame' : (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0) := by
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    have hmeas_st : MeasurableSet {y : E | s < V y ∧ V y ≤ t} :=
      (measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const)
    have hdiff : I t - I s = ∫ x in {y : E | s < V y ∧ V y ≤ t}, w x := by
      rw [← MeasureTheory.integral_sub hint_t hint_s]
      have hcongr : (fun x : E => slabIntegrand q a t x - slabIntegrand q a s x) =
          Set.indicator {y : E | s < V y ∧ V y ≤ t} w := by
        ext x; exact slabIntegrand_sub_of_le q a hsame' hle x
      rw [hcongr, MeasureTheory.integral_indicator hmeas_st]
    have hval := hslab_eq s t hs.1.le hle (by linarith)
    rw [intervalIntegral.integral_symm s t]
    linarith
private lemma sum_sq_coord (v : E) : ∑ j : Fin 3, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
private lemma sum_coord_smul_eb (v : E) : ∑ j : Fin 3, (v.ofLp j) • eb j = v := by
  ext i
  simp [eb, Pi.single_apply]
private lemma norm_eb (j : Fin 3) : ‖eb j‖ = 1 := by
  simp [eb]
private noncomputable def hessTerm (p y : E) : E →L[ℝ] E :=
  (3 / ‖y - p‖ ^ 5) • ((innerSL ℝ (y - p)).smulRight (y - p)) -
    (‖y - p‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E
private noncomputable def coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E →L[ℝ] E :=
  ∑ k, q k • hessTerm (a k) y
private lemma hasDerivAt_rpow_neg_three_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma hasDerivAt_rpow_neg_five_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) (-(5 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma sq_rpow_neg_five_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(5 / 2 : ℝ)) = (r ^ 5)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma sq_rpow_neg_seven_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(7 / 2 : ℝ)) = (r ^ 7)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma hasFDerivAt_gradTerm {p y : E} (h : y ≠ p) :
    HasFDerivAt (gradTerm p) (hessTerm p y) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp : HasFDerivAt (fun z : E => (‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p))) y := by
    simpa [Function.comp_def] using
      (hasDerivAt_rpow_neg_three_halves hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have hscalar : HasFDerivAt (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))))
      (-((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p)))) y :=
    hcomp.fun_neg
  have hvec : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  have hsmul := hscalar.fun_smul hvec
  have heq : gradTerm p =ᶠ[𝓝 y] fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    simp only [gradTerm, sq_rpow_neg_three_halves hzpos]
  refine (hsmul.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
    FunLike.coe_add, FunLike.coe_neg, ContinuousLinearMap.coe_id',
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [sq_rpow_neg_three_halves hpos, sq_rpow_neg_five_halves hpos]
  simp only [neg_smul, smul_eq_mul, neg_mul, neg_neg, sub_eq_add_neg]
  rw [add_comm]
  congr 1
  rw [← smul_assoc]
  congr 1
  simp only [smul_eq_mul]
  ring
private lemma hasFDerivAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (coulombGrad q a) (coulombHess q a y) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_gradTerm (hne k)).const_smul (q k)
private lemma continuousAt_coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContinuousAt (coulombHess q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hhess : ∀ k : Fin n, ContinuousAt (hessTerm (a k)) y := by
    intro k
    unfold hessTerm
    have hsub : ContinuousAt (fun z : E => z - a k) y := continuousAt_id.sub continuousAt_const
    have hnorm : ContinuousAt (fun z : E => ‖z - a k‖) y := hsub.norm
    have hnz : ‖y - a k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k))
    have h1 : ContinuousAt (fun z : E => 3 / ‖z - a k‖ ^ 5) y :=
      continuousAt_const.div (hnorm.pow 5) (pow_ne_zero 5 hnz)
    have h2 : ContinuousAt (fun z : E => (innerSL ℝ (z - a k)).smulRight (z - a k)) y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      set v : E := y - a k
      set δ₀ : ℝ := min 1 (ε / (2 * ‖v‖ + 2))
      have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (div_pos hε (by linarith only [norm_nonneg v]))
      refine ⟨δ₀, hδ₀, fun z hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      set u : E := z - a k
      have huv : u - v = z - y := by dsimp [u, v]; abel
      have hu_le : ‖u‖ ≤ ‖v‖ + 1 := by
        have h1 : ‖z - y‖ < 1 := hz.trans_le (min_le_left _ _)
        calc ‖u‖ = ‖(u - v) + v‖ := by congr 1; abel
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ = ‖z - y‖ + ‖v‖ := by rw [huv]
          _ ≤ ‖v‖ + 1 := by linarith only [h1]
      have hop : ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖ ≤
          (‖u‖ + ‖v‖) * ‖z - y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        have hde : ((innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v) w =
            inner ℝ u w • (u - v) + inner ℝ (u - v) w • v := by
          simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, smul_sub, inner_sub_left, sub_smul]
          abel
        rw [hde]
        calc ‖inner ℝ u w • (u - v) + inner ℝ (u - v) w • v‖
            ≤ ‖inner ℝ u w • (u - v)‖ + ‖inner ℝ (u - v) w • v‖ := norm_add_le _ _
          _ = |inner ℝ u w| * ‖u - v‖ + |inner ℝ (u - v) w| * ‖v‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ (‖u‖ * ‖w‖) * ‖u - v‖ + (‖u - v‖ * ‖w‖) * ‖v‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u - v) w) (norm_nonneg _))
          _ = (‖u‖ + ‖v‖) * ‖z - y‖ * ‖w‖ := by rw [huv]; ring
      have hsum_le : ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith only [hu_le]
      have hlt : ‖z - y‖ < ε / (2 * ‖v‖ + 2) := hz.trans_le (min_le_right _ _)
      have hpos : 0 < 2 * ‖v‖ + 2 := by linarith only [norm_nonneg v]
      have hmul : (2 * ‖v‖ + 2) * ‖z - y‖ < ε := by
        have := (lt_div_iff₀ hpos).mp hlt
        linarith only [this]
      calc ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖
          ≤ (‖u‖ + ‖v‖) * ‖z - y‖ := hop
        _ ≤ (2 * ‖v‖ + 2) * ‖z - y‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hsum_le]) (norm_nonneg _)
        _ < ε := hmul
    have h3 : ContinuousAt (fun z : E => (‖z - a k‖ ^ 3)⁻¹) y :=
      (hnorm.pow 3).inv₀ (pow_ne_zero 3 hnz)
    exact (h1.smul h2).sub (h3.smul continuousAt_const)
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt (fun z : E => ∑ k ∈ s, q k • hessTerm (a k) z) y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons k s _ ih =>
      simp_rw [Finset.sum_cons]
      exact ((hhess k).const_smul (q k)).add ih
  exact hsum Finset.univ
private lemma coulombHess_isSymmetric {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    (coulombHess q a y).toLinearMap.IsSymmetric := by
  intro v w
  simp only [coulombHess, ContinuousLinearMap.coe_coe, FunLike.coe_sum,
    FunLike.coe_smul, hessTerm, FunLike.coe_sub,
    ContinuousLinearMap.coe_id', Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm v y, real_inner_comm v (a k)]
  ring
private lemma coulombHess_trace_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∑ j : Fin 3, inner ℝ (coulombHess q a y (eb j)) (eb j) = 0 := by
  have hne : ∀ k : Fin n, ‖y - a k‖ ≠ 0 := fun k =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hk => hy ⟨k, hk.symm⟩)
  simp only [coulombHess, FunLike.coe_sum, FunLike.coe_smul,
    hessTerm, FunLike.coe_sub, ContinuousLinearMap.coe_id',
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_smul_left,
    inner_sub_left, RCLike.conj_to_real, inner_eb_right, real_inner_self_eq_norm_sq,
    norm_eb, one_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ∑ i : Fin 3, (y.ofLp i - (a k).ofLp i) * (y.ofLp i - (a k).ofLp i) =
      ‖y - a k‖ ^ 2 := by
    simpa only [sq, PiLp.sub_apply] using sum_sq_coord (y - a k)
  rw [hsq]
  have hk := hne k
  field_simp [hk]
  ring
private lemma iteratedFDeriv_two_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (v w : E) :
    iteratedFDeriv ℝ 2 (potential q a) y ![v, w] = inner ℝ (coulombHess q a y v) w := by
  rw [iteratedFDeriv_two_apply]
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have heq : fderiv ℝ (potential q a) =ᶠ[𝓝 y] fun z => innerSL ℝ (coulombGrad q a z) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact fderiv_potential q a hz
  have hcomp : HasFDerivAt (fun z => innerSL ℝ (coulombGrad q a z))
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp (coulombHess q a y)) y :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.hasFDerivAt.comp y
      (hasFDerivAt_coulombGrad q a hy)
  have hf := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [hf]
  simp
private lemma hasDerivAt_gradTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => gradTerm p (y + s • eb j))
        (hessTerm p (y + t • eb j) (eb j)) t := by
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
    hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
  filter_upwards [hmem] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_gradTerm ht).comp_hasDerivAt t hline
private lemma hasDerivAt_hessTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => hessTerm p (y + t • eb j) (eb j))
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) 0 := by
  set z : E := y - p with hz_def
  have hz : z ≠ 0 := sub_ne_zero.mpr h
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have hev : (fun t : ℝ => hessTerm p (y + t • eb j) (eb j)) =ᶠ[𝓝 0]
      fun t : ℝ =>
        (3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t)) •
            (z + t • eb j) -
          ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ))) • eb j := by
    have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
      hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
    filter_upwards [hmem] with t ht
    have htpos : 0 < ‖y + t • eb j - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    have heq1 : y + t • eb j - p = z + t • eb j := by dsimp [z]; abel
    have hnormsq : ‖y + t • eb j - p‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2 := by
      rw [heq1, norm_add_sq_real, norm_smul, norm_eb, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, inner_eb_right]
      ring
    have hinner : inner ℝ (y + t • eb j - p) (eb j) = z.ofLp j + t := by
      rw [heq1, inner_add_left, inner_eb_right, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eb]
      simp
    simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.sub_apply, Pi.smul_apply, id_eq,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [hinner, ← hnormsq, sq_rpow_neg_five_halves htpos, sq_rpow_neg_three_halves htpos,
      heq1, div_eq_mul_inv, smul_smul]
  have hpoly : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) (2 * z.ofLp j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t) (2 * z.ofLp j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.ofLp j)).const_add (‖z‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa using h1.fun_add h2
  have hval0 : ‖z‖ ^ 2 + 2 * z.ofLp j * (0 : ℝ) + (0 : ℝ) ^ 2 = ‖z‖ ^ 2 := by ring
  have hpow5 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(5 / 2 : ℝ)))
        (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_five_halves hsq
    exact houter.comp 0 hpoly
  have hpow3 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_three_halves hsq
    exact houter.comp 0 hpoly
  have hlin : HasDerivAt (fun t : ℝ => z.ofLp j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ofLp j)
  have hcoeff1 : HasDerivAt
      (fun t : ℝ => 3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t))
      (3 * (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) * (z.ofLp j + 0) +
        3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) ^ (-(5 / 2 : ℝ))) * 1) 0 :=
    (hpow5.const_mul 3).fun_mul hlin
  have hvec : HasDerivAt (fun t : ℝ => z + t • eb j) (eb j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb j)).const_add z
  have hfull := (hcoeff1.fun_smul hvec).fun_sub (hpow3.smul_const (eb j))
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [hval0, zero_smul, add_zero, sq_rpow_neg_seven_halves hr, sq_rpow_neg_five_halves hr]
  rw [sub_eq_add_neg, ← neg_smul]
  have hrear : ∀ (a b c : ℝ) (u v : E), a • v + b • u + c • v = b • u + (a + c) • v := by
    intro a b c u v; rw [add_smul]; abel
  rw [hrear]
  congr 1
  · congr 1; ring
  · congr 1; ring
private lemma sum_deriv_hessTerm_zero {p y : E} (h : y ≠ p) :
    ∑ j : Fin 3,
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) = 0 := by
  have hr : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have h1 : (∑ j : Fin 3, (-15 * (‖y - p‖ ^ 7)⁻¹ * (y - p).ofLp j ^ 2 +
      3 * (‖y - p‖ ^ 5)⁻¹)) = -(6 * (‖y - p‖ ^ 5)⁻¹) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_coord, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr]
    ring
  have h2 : ∑ j : Fin 3, (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j =
      (6 * (‖y - p‖ ^ 5)⁻¹) • (y - p) := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_coord_smul_eb]
  rw [h1, h2, neg_smul, neg_add_cancel]
private lemma hasDerivAt_coulombGrad_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => coulombGrad q a (y + s • eb j))
        (coulombHess q a (y + t • eb j) (eb j)) t := by
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_coulombGrad q a ht).comp_hasDerivAt t hline
private lemma hasDerivAt_coulombHess_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => coulombHess q a (y + t • eb j) (eb j))
      (∑ k : Fin n, q k •
        ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
          (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)) 0 := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
    (hasDerivAt_hessTerm_line (hne k) j).const_smul (q k)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [coulombHess]
private lemma second_deriv_norm_curve {γ γ' : ℝ → E} {γ'' : E}
    (hγ : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' γ'' 0)
    (h0 : γ 0 ≠ 0) :
    deriv (deriv (fun t : ℝ => ‖γ t‖)) 0 =
      (inner ℝ (γ 0) γ'' + ‖γ' 0‖ ^ 2) / ‖γ 0‖ -
        (inner ℝ (γ 0) (γ' 0)) ^ 2 / ‖γ 0‖ ^ 3 := by
  have hdγ0 : HasDerivAt γ (γ' 0) 0 := hγ.self_of_nhds
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
    hdγ0.continuousAt.eventually (isOpen_ne.mem_nhds h0)
  have h1ev : deriv (fun t : ℝ => ‖γ t‖) =ᶠ[𝓝 0]
      fun t => inner ℝ (γ t) (γ' t) / ‖γ t‖ := by
    filter_upwards [hγ, hne] with t hdt hnt
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t := by
      simpa [mul_comm, real_inner_comm] using hdt.norm_sq
    have hpos : 0 < ‖γ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnt)
    have hsqrt : HasDerivAt (fun s => Real.sqrt (‖γ s‖ ^ 2))
        ((2 * inner ℝ (γ t) (γ' t)) / (2 * Real.sqrt (‖γ t‖ ^ 2))) t :=
      hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq, hsqrt.deriv, Real.sqrt_sq (norm_nonneg _)]
    have hnt' : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hnt
    field_simp [hnt']
  rw [h1ev.deriv_eq]
  have hnum : HasDerivAt (fun t => inner ℝ (γ t) (γ' t))
      (inner ℝ (γ 0) γ'' + inner ℝ (γ' 0) (γ' 0)) 0 := by
    simpa [add_comm] using hdγ0.inner ℝ hγ'
  have hden : HasDerivAt (fun t => ‖γ t‖) (inner ℝ (γ 0) (γ' 0) / ‖γ 0‖) 0 := by
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ 0) (γ' 0)) 0 := by
      simpa [mul_comm, real_inner_comm] using hdγ0.norm_sq
    have hpos : 0 < ‖γ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hsqrt := hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    refine hsqrt.congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
    have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp [h0']
  have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hdiv := hnum.fun_div hden h0'
  rw [hdiv.deriv, real_inner_self_eq_norm_sq]
  field_simp [h0']
private lemma kato_identity {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hg : coulombGrad q a y ≠ 0) :
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0) =
      ((∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) -
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2) /
          ‖coulombGrad q a y‖ := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  let G2 : Fin 3 → E := fun j =>
    ∑ k : Fin n, q k •
      ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
        (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)
  have hG2_sum : ∑ j : Fin 3, G2 j = 0 := by
    simp only [G2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.smul_sum, sum_deriv_hessTerm_zero (hne k), smul_zero]
  have hterm : ∀ j : Fin 3,
      deriv (deriv (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0 =
        (inner ℝ (coulombGrad q a y) (G2 j) +
          ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ -
          (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 / ‖coulombGrad q a y‖ ^ 3 := by
    intro j
    have heq : (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖) =ᶠ[𝓝 0]
        (fun t : ℝ => ‖coulombGrad q a (y + t • eb j)‖) := by
      have hcont : Continuous (fun t : ℝ => y + t • eb j) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
      exact norm_fderiv_potential q a ht
    rw [heq.deriv.deriv_eq]
    have h0 : coulombGrad q a (y + (0 : ℝ) • eb j) ≠ 0 := by simpa using hg
    have hsec := second_deriv_norm_curve
      (hasDerivAt_coulombGrad_line q a hy j)
      (hasDerivAt_coulombHess_line q a hy j)
      h0
    simpa [G2] using hsec
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsum1 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (G2 j) +
        ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ =
      (∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← inner_sum, hG2_sum, inner_zero_right, zero_add]
  have hsum2 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 /
          ‖coulombGrad q a y‖ ^ 3 =
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2 /
          ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div]
    have hparseval :
        ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 =
          ‖coulombHess q a y (coulombGrad q a y)‖ ^ 2 := by
      rw [← sum_sq_coord (coulombHess q a y (coulombGrad q a y))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_eb_right]
      exact congrArg (· ^ 2) (coulombHess_isSymmetric q a y (coulombGrad q a y) (eb j)).symm
    rw [hparseval, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow]
    have hg' : ‖coulombGrad q a y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp [hg']
  rw [hsum1, hsum2, sub_div]
private noncomputable def katoVal {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : ℝ :=
  ((∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) -
    ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2) /
      ‖coulombGrad q a y‖
private lemma katoVal_nonneg {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    0 ≤ katoVal q a y := by
  unfold katoVal
  by_cases hg : coulombGrad q a y = 0
  · simp [hg]
  have hgn : 0 < ‖coulombGrad q a y‖ := norm_pos_iff.mpr hg
  apply div_nonneg _ hgn.le
  set u : E := (‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hgn.ne']
  have hu_sq : ∑ j : Fin 3, (u.ofLp j) ^ 2 = 1 := by
    rw [sum_sq_coord, hu_norm, one_pow]
  have hu_expand : coulombHess q a y u = ∑ j : Fin 3, (u.ofLp j) • coulombHess q a y (eb j) := by
    conv_lhs => rw [← sum_coord_smul_eb u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  have hnorm_le : ‖coulombHess q a y u‖ ≤ ∑ j : Fin 3, |u.ofLp j| * ‖coulombHess q a y (eb j)‖ := by
    rw [hu_expand]
    calc ‖∑ j : Fin 3, (u.ofLp j) • coulombHess q a y (eb j)‖
        ≤ ∑ j : Fin 3, ‖(u.ofLp j) • coulombHess q a y (eb j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, |u.ofLp j| * ‖coulombHess q a y (eb j)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun j => |u.ofLp j|) (fun j => ‖coulombHess q a y (eb j)‖)
  have habs_sq : ∑ j : Fin 3, |u.ofLp j| ^ 2 = 1 := by
    simpa only [sq_abs] using hu_sq
  rw [habs_sq, one_mul] at hcs
  have hsq : ‖coulombHess q a y u‖ ^ 2 ≤ ∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2 := by
    calc ‖coulombHess q a y u‖ ^ 2
        ≤ (∑ j : Fin 3, |u.ofLp j| * ‖coulombHess q a y (eb j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2 := hcs
  linarith
private lemma continuousAt_katoVal {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hg : coulombGrad q a y ≠ 0) :
    ContinuousAt (katoVal q a) y := by
  unfold katoVal
  have hH : ContinuousAt (coulombHess q a) y := continuousAt_coulombHess q a hy
  have hG : ContinuousAt (coulombGrad q a) y := (contDiffAt_coulombGrad q a hy).continuousAt
  have hGnorm : ContinuousAt (fun z => ‖coulombGrad q a z‖) y := hG.norm
  have hGne : ‖coulombGrad q a y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have h1 : ContinuousAt (fun z => ∑ j : Fin 3, ‖coulombHess q a z (eb j)‖ ^ 2) y := by
    have hterm : ∀ j : Fin 3, ContinuousAt (fun z => ‖coulombHess q a z (eb j)‖ ^ 2) y := fun j =>
      ((ContinuousLinearMap.apply ℝ E (eb j)).continuous.continuousAt.comp hH).norm.pow 2
    have hsum : ∀ s : Finset (Fin 3), ContinuousAt (fun z => ∑ j ∈ s, ‖coulombHess q a z (eb j)‖ ^ 2) y := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons j s _ ih => simp_rw [Finset.sum_cons]; exact (hterm j).add ih
    exact hsum Finset.univ
  have hu : ContinuousAt (fun z => (‖coulombGrad q a z‖)⁻¹ • coulombGrad q a z) y :=
    (hGnorm.inv₀ hGne).smul hG
  have h2 : ContinuousAt (fun z => ‖coulombHess q a z ((‖coulombGrad q a z‖)⁻¹ • coulombGrad q a z)‖ ^ 2) y := by
    have happ : ContinuousAt (fun z => coulombHess q a z ((‖coulombGrad q a z‖)⁻¹ • coulombGrad q a z)) y := by
      have hbil : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := isBoundedBilinearMap_apply.continuous
      exact hbil.continuousAt.comp (hH.prodMk hu)
    exact (happ.norm).pow 2
  exact (h1.sub h2).div hGnorm hGne
private lemma exists_far_grad_ne_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    (htotal : (∑ j, q j) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : E, R < ‖z‖ → coulombGrad q a z ≠ 0 := by
  let Q : ℝ := ∑ j, q j
  have hQ : 0 < |Q| := abs_pos.mpr htotal
  let A : ℝ := ∑ k : Fin n, ‖a k‖
  let S : ℝ := ∑ k : Fin n, |q k|
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  let R : ℝ := max (2 * A + 2) (96 * A * S / |Q| + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, hR_pos, fun z hz => ?_⟩
  have h1 : 2 * A + 2 < ‖z‖ := (le_max_left _ _).trans_lt hz
  have h2 : 96 * A * S / |Q| + 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have hr : 0 < ‖z‖ := by linarith
  let mainVec : E := (-(Q * (‖z‖ ^ 3)⁻¹)) • z
  have hmain_norm : ‖mainVec‖ = |Q| / ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
    field_simp [hr.ne']
  have hdiff_eq : coulombGrad q a z - mainVec =
      ∑ k : Fin n, q k • (gradTerm (a k) z - gradTerm 0 z) := by
    have hmain_sum : mainVec = ∑ k : Fin n, q k • gradTerm 0 z := by
      simp only [gradTerm, sub_zero, mainVec, Q]
      rw [← Finset.sum_smul, smul_smul, mul_neg]
    rw [hmain_sum, coulombGrad, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
  have hterm_le : ∀ k : Fin n, ‖gradTerm (a k) z - gradTerm 0 z‖ ≤ 48 * A / ‖z‖ ^ 3 := by
    intro k
    have hak : ‖a k‖ ≤ A := Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ k)
    have hrk_lo : ‖z‖ / 2 ≤ ‖z - a k‖ := by
      have := norm_sub_norm_le z (a k); linarith
    have hrk_hi : ‖z - a k‖ ≤ 3 * ‖z‖ / 2 := by
      have := norm_sub_le z (a k); linarith
    have hrk_pos : 0 < ‖z - a k‖ := by linarith
    have hdiff_r : |‖z - a k‖ - ‖z‖| ≤ A := by
      calc |‖z - a k‖ - ‖z‖| ≤ ‖(z - a k) - z‖ := abs_norm_sub_norm_le (z - a k) z
        _ = ‖a k‖ := by rw [sub_sub_cancel_left, norm_neg]
        _ ≤ A := hak
    have hsplit : gradTerm (a k) z - gradTerm 0 z =
        ((‖z‖ ^ 3)⁻¹ - (‖z - a k‖ ^ 3)⁻¹) • z + (‖z - a k‖ ^ 3)⁻¹ • a k := by
      simp only [gradTerm, sub_zero, smul_sub, sub_smul, neg_smul]
      abel
    rw [hsplit]
    have hpart1 : ‖((‖z‖ ^ 3)⁻¹ - (‖z - a k‖ ^ 3)⁻¹) • z‖ ≤ 40 * A / ‖z‖ ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hinv_diff : (‖z‖ ^ 3)⁻¹ - (‖z - a k‖ ^ 3)⁻¹ =
          (‖z - a k‖ - ‖z‖) * (‖z - a k‖ ^ 2 + ‖z - a k‖ * ‖z‖ + ‖z‖ ^ 2) /
            (‖z‖ ^ 3 * ‖z - a k‖ ^ 3) := by
        field_simp [hr.ne', hrk_pos.ne']
        ring
      rw [hinv_diff, abs_div, abs_mul, abs_of_pos (mul_pos (pow_pos hr 3) (pow_pos hrk_pos 3))]
      have hquad_pos : 0 ≤ ‖z - a k‖ ^ 2 + ‖z - a k‖ * ‖z‖ + ‖z‖ ^ 2 := by positivity
      rw [abs_of_nonneg hquad_pos]
      have hquad_le : ‖z - a k‖ ^ 2 + ‖z - a k‖ * ‖z‖ + ‖z‖ ^ 2 ≤ 5 * ‖z‖ ^ 2 := by
        have hsq1 : ‖z - a k‖ ^ 2 ≤ (3 * ‖z‖ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrk_hi 2
        have hmul1 : ‖z - a k‖ * ‖z‖ ≤ (3 * ‖z‖ / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hrk_hi hr.le
        have hsq_pos : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
        linarith
      have hden_ge : ‖z‖ ^ 3 * (‖z‖ / 2) ^ 3 ≤ ‖z‖ ^ 3 * ‖z - a k‖ ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hrk_lo 3) (by positivity)
      have hnum_le : |‖z - a k‖ - ‖z‖| * (‖z - a k‖ ^ 2 + ‖z - a k‖ * ‖z‖ + ‖z‖ ^ 2) ≤
          A * (5 * ‖z‖ ^ 2) :=
        mul_le_mul hdiff_r hquad_le hquad_pos hA
      have hden_pos : 0 < ‖z‖ ^ 3 * (‖z‖ / 2) ^ 3 := mul_pos (pow_pos hr 3) (pow_pos (half_pos hr) 3)
      have hnum_nn : 0 ≤ A * (5 * ‖z‖ ^ 2) := mul_nonneg hA (mul_nonneg (by norm_num) (sq_nonneg _))
      have hfrac : |‖z - a k‖ - ‖z‖| * (‖z - a k‖ ^ 2 + ‖z - a k‖ * ‖z‖ + ‖z‖ ^ 2) /
          (‖z‖ ^ 3 * ‖z - a k‖ ^ 3) ≤ A * (5 * ‖z‖ ^ 2) / (‖z‖ ^ 3 * (‖z‖ / 2) ^ 3) :=
        div_le_div₀ hnum_nn hnum_le hden_pos hden_ge
      calc _ ≤ (A * (5 * ‖z‖ ^ 2) / (‖z‖ ^ 3 * (‖z‖ / 2) ^ 3)) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hfrac hr.le
        _ = 40 * A / ‖z‖ ^ 3 := by field_simp [hr.ne']; ring
    have hpart2 : ‖(‖z - a k‖ ^ 3)⁻¹ • a k‖ ≤ 8 * A / ‖z‖ ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hrk_pos 3)),
        ← div_eq_inv_mul]
      have hden_ge : (‖z‖ / 2) ^ 3 ≤ ‖z - a k‖ ^ 3 := pow_le_pow_left₀ (by linarith) hrk_lo 3
      calc ‖a k‖ / ‖z - a k‖ ^ 3 ≤ A / (‖z‖ / 2) ^ 3 :=
            div_le_div₀ hA hak (by positivity) hden_ge
        _ = 8 * A / ‖z‖ ^ 3 := by field_simp [hr.ne']; ring
    calc ‖((‖z‖ ^ 3)⁻¹ - (‖z - a k‖ ^ 3)⁻¹) • z + (‖z - a k‖ ^ 3)⁻¹ • a k‖
        ≤ ‖((‖z‖ ^ 3)⁻¹ - (‖z - a k‖ ^ 3)⁻¹) • z‖ + ‖(‖z - a k‖ ^ 3)⁻¹ • a k‖ := norm_add_le _ _
      _ ≤ 40 * A / ‖z‖ ^ 3 + 8 * A / ‖z‖ ^ 3 := add_le_add hpart1 hpart2
      _ = 48 * A / ‖z‖ ^ 3 := by ring
  have hdiff_le : ‖coulombGrad q a z - mainVec‖ ≤ 48 * A * S / ‖z‖ ^ 3 := by
    rw [hdiff_eq]
    calc ‖∑ k : Fin n, q k • (gradTerm (a k) z - gradTerm 0 z)‖
        ≤ ∑ k : Fin n, ‖q k • (gradTerm (a k) z - gradTerm 0 z)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin n, |q k| * (48 * A / ‖z‖ ^ 3) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hterm_le k) (abs_nonneg _)
      _ = S * (48 * A / ‖z‖ ^ 3) := by rw [← Finset.sum_mul]
      _ = 48 * A * S / ‖z‖ ^ 3 := by ring
  have hlt : 48 * A * S / ‖z‖ ^ 3 < |Q| / ‖z‖ ^ 2 := by
    rw [div_lt_div_iff₀ (pow_pos hr 3) (pow_pos hr 2)]
    have hmul : 96 * A * S < |Q| * ‖z‖ := by
      have h2' : 96 * A * S / |Q| < ‖z‖ := by linarith
      have := (div_lt_iff₀ hQ).mp h2'
      linarith
    have hsq : 0 < ‖z‖ ^ 2 := pow_pos hr 2
    nlinarith [mul_nonneg hA hS]
  intro hzero
  rw [hzero, zero_sub, norm_neg, hmain_norm] at hdiff_le
  linarith
private lemma exists_pole_grad_ne_zero {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : E, z ∉ Set.range a →
      (∃ j : Fin n, dist z (a j) < δ) → coulombGrad q a z ≠ 0 := by
  have hsingle : ∀ j : Fin n, ∃ δj : ℝ, 0 < δj ∧ ∀ z : E, z ∉ Set.range a →
      dist z (a j) < δj → coulombGrad q a z ≠ 0 := by
    intro j
    let s : Finset (Fin n) := Finset.univ.erase j
    have hr_ex : ∃ r : ℝ, 0 < r ∧ ∀ k ∈ s, 2 * r ≤ ‖a j - a k‖ := by
      by_cases hs : s.Nonempty
      · let d : ℝ := s.inf' hs (fun k => ‖a j - a k‖)
        have hd : 0 < d := (Finset.lt_inf'_iff hs).mpr fun k hk =>
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hk).1 (ha h.symm))
        exact ⟨d / 2, half_pos hd, fun k hk => by linarith [Finset.inf'_le (fun k => ‖a j - a k‖) hk]⟩
      · exact ⟨1, zero_lt_one, fun k hk => False.elim (hs ⟨k, hk⟩)⟩
    obtain ⟨r, hr_pos, hr_sep⟩ := hr_ex
    let M : ℝ := ∑ k ∈ s, |q k| / r ^ 2
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
    have hqj_pos : 0 < |q j| := abs_pos.mpr (hq j)
    let δj : ℝ := min r (Real.sqrt (|q j| / (M + 1)))
    have hδj_pos : 0 < δj := lt_min hr_pos (Real.sqrt_pos.mpr (div_pos hqj_pos (by linarith)))
    refine ⟨δj, hδj_pos, fun z hz hlt => ?_⟩
    rw [dist_eq_norm] at hlt
    have hne : ∀ k : Fin n, z ≠ a k := fun k hk => hz ⟨k, hk.symm⟩
    have hzj_pos : 0 < ‖z - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne j))
    have hzj_lt_r : ‖z - a j‖ < r := hlt.trans_le (min_le_left _ _)
    have hzj_lt_sq : ‖z - a j‖ ^ 2 < |q j| / (M + 1) := by
      have h1 : ‖z - a j‖ < Real.sqrt (|q j| / (M + 1)) := hlt.trans_le (min_le_right _ _)
      have h2 := pow_lt_pow_left₀ h1 hzj_pos.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (div_nonneg hqj_pos.le (by linarith))] at h2
    have hrest : ‖∑ k ∈ s, q k • gradTerm (a k) z‖ ≤ M := by
      calc ‖∑ k ∈ s, q k • gradTerm (a k) z‖
          ≤ ∑ k ∈ s, ‖q k • gradTerm (a k) z‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ s, |q k| / r ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_smul, Real.norm_eq_abs, norm_gradTerm (hne k), ← div_eq_mul_inv]
            have hzk_ge : r ≤ ‖z - a k‖ := by
              have htri : ‖a j - a k‖ ≤ ‖a j - z‖ + ‖z - a k‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (a j - z) (z - a k)
              have hsym : ‖a j - z‖ = ‖z - a j‖ := norm_sub_rev (a j) z
              linarith [hr_sep k hk, htri, hsym]
            exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hr_pos 2)
              (pow_le_pow_left₀ hr_pos.le hzk_ge 2)
    have hmain : M + 1 < ‖q j • gradTerm (a j) z‖ := by
      rw [norm_smul, Real.norm_eq_abs, norm_gradTerm (hne j), ← div_eq_mul_inv,
        lt_div_iff₀ (pow_pos hzj_pos 2)]
      have h1 : (M + 1) * ‖z - a j‖ ^ 2 < (M + 1) * (|q j| / (M + 1)) :=
        mul_lt_mul_of_pos_left hzj_lt_sq (by linarith)
      rwa [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)] at h1
    have hsplit : coulombGrad q a z = q j • gradTerm (a j) z + ∑ k ∈ s, q k • gradTerm (a k) z :=
      (Finset.add_sum_erase Finset.univ (fun k => q k • gradTerm (a k) z) (Finset.mem_univ j)).symm
    intro hzero
    rw [hsplit] at hzero
    have heq : q j • gradTerm (a j) z = -(∑ k ∈ s, q k • gradTerm (a k) z) := eq_neg_of_add_eq_zero_left hzero
    have hnorm_eq : ‖q j • gradTerm (a j) z‖ = ‖∑ k ∈ s, q k • gradTerm (a k) z‖ := by
      rw [heq, norm_neg]
    linarith
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose δj hδj_pos hδj_prop using hsingle
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δj,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδj_pos j, ?_⟩
  intro z hz ⟨j, hj⟩
  exact hδj_prop j z hz (hj.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))
private lemma equilibria_isolated {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {z : E} (hz : z ∈ equilibria q a) (hm : HasNondegenerateHessianAt (potential q a) z) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball z r ∩ equilibria q a = {z} := by
  have hz_nopole : z ∉ Set.range a := hz.1
  have hz_grad : coulombGrad q a z = 0 := by
    rw [← gradient_potential q a hz_nopole]; exact hz.2
  have hinj : ∀ v : E, v ≠ 0 → coulombHess q a z v ≠ 0 := by
    intro v hv h0
    obtain ⟨w, hw⟩ := hm v hv
    rw [iteratedFDeriv_two_potential q a hz_nopole v w, h0, inner_zero_left] at hw
    exact hw rfl
  have hcomp_sph : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne_sph : (Metric.sphere (0 : E) 1).Nonempty := ⟨eb 0, by simp [norm_eb]⟩
  have hcont_sph : ContinuousOn (fun v : E => ‖coulombHess q a z v‖) (Metric.sphere (0 : E) 1) :=
    (coulombHess q a z).continuous.norm.continuousOn
  obtain ⟨v₀, hv₀, hv₀_min⟩ := hcomp_sph.exists_isMinOn hne_sph hcont_sph
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀
    rw [h0, norm_zero] at this
    norm_num at this
  set c₀ : ℝ := ‖coulombHess q a z v₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hinj v₀ hv₀_ne)
  have hlower : ∀ v : E, c₀ * ‖v‖ ≤ ‖coulombHess q a z v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := (‖v‖)⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ hvn.ne']
    have hmin_u : c₀ ≤ ‖coulombHess q a z u‖ := hv₀_min hu_mem
    have hscale : ‖coulombHess q a z u‖ = (‖v‖)⁻¹ * ‖coulombHess q a z v‖ := by
      simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [hscale] at hmin_u
    have hmul := mul_le_mul_of_nonneg_right hmin_u hvn.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hvn.ne'] at hmul
  have hfd := (hasFDerivAt_coulombGrad q a hz_nopole).isLittleO
  have hsmall := (Asymptotics.isLittleO_iff.mp hfd) (half_pos hc₀_pos)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  refine ⟨r, hr_pos, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy_ball, hy_eq⟩
    by_contra hyz
    have hy_grad : coulombGrad q a y = 0 := by
      rw [← gradient_potential q a hy_eq.1]; exact hy_eq.2
    have hbound := hr_ball y hy_ball
    rw [hy_grad, hz_grad, sub_zero, zero_sub, norm_neg] at hbound
    have hlo := hlower (y - z)
    have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
    nlinarith
  · rintro rfl
    exact ⟨by simpa using hr_pos, hz⟩
private lemma equilibria_finite {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (htotal : (∑ j, q j) ≠ 0)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) :
    (equilibria q a).Finite := by
  obtain ⟨R, _, hR⟩ := exists_far_grad_ne_zero q a htotal
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pole_grad_ne_zero hn q a ha hq
  let K : Set E := Metric.closedBall (0 : E) R ∩ ⋂ j : Fin n, {z : E | δ ≤ dist z (a j)}
  have hK_closed : IsClosed K :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_nopole : ∀ z ∈ K, z ∉ Set.range a := by
    intro z hz ⟨j, hj⟩
    have h1 : δ ≤ dist z (a j) := (Set.mem_iInter.mp hz.2) j
    rw [hj, dist_self] at h1
    linarith
  have hsub : equilibria q a ⊆ K := by
    intro z hz
    have hgz : coulombGrad q a z = 0 := by rw [← gradient_potential q a hz.1]; exact hz.2
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact hR z hgt hgz
    · change δ ≤ dist z (a j)
      by_contra hlt
      push Not at hlt
      exact hδ z hz.1 ⟨j, hlt⟩ hgz
  have hclosed_in : IsClosed (equilibria q a) := by
    have heq_set : equilibria q a = K ∩ {z : E | coulombGrad q a z = 0} := by
      ext z
      constructor
      · intro hz
        refine ⟨hsub hz, ?_⟩
        show coulombGrad q a z = 0
        rw [← gradient_potential q a hz.1]; exact hz.2
      · rintro ⟨hzK, hgz⟩
        refine ⟨hK_nopole z hzK, ?_⟩
        rw [gradient_potential q a (hK_nopole z hzK)]
        exact hgz
    rw [heq_set]
    have hcontK : ContinuousOn (coulombGrad q a) K := fun z hz =>
      (contDiffAt_coulombGrad q a (hK_nopole z hz)).continuousAt.continuousWithinAt
    exact hcontK.preimage_isClosed_of_isClosed hK_closed isClosed_singleton
  have hcomp_eq : IsCompact (equilibria q a) := hK_comp.of_isClosed_subset hclosed_in hsub
  have hiso : ∀ z : equilibria q a, ∃ r : ℝ, 0 < r ∧ Metric.ball z.1 r ∩ equilibria q a = {z.1} :=
    fun z => equilibria_isolated q a z.2 (hmorse z.1 z.2)
  choose r hr_pos hr_iso using hiso
  have hcov : equilibria q a ⊆ ⋃ z : equilibria q a, Metric.ball z.1 (r z) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hcomp_eq.elim_finite_subcover (fun z : equilibria q a => Metric.ball z.1 (r z))
    (fun _ => Metric.isOpen_ball) hcov
  have hsub_fin : equilibria q a ⊆ (t.image Subtype.val : Set E) := by
    intro x hx
    have hxU := ht hx
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨z, hz_t, hx_ball⟩ := hxU
    have hx_eq : x = z.1 := by
      have : x ∈ Metric.ball z.1 (r z) ∩ equilibria q a := ⟨hx_ball, hx⟩
      rw [hr_iso z] at this
      exact Set.mem_singleton_iff.mp this
    subst hx_eq
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hz_t)
  exact (t.image Subtype.val).finite_toSet.subset hsub_fin
private lemma primitive_contDiff_three (f : ℝ → ℝ) (a : ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 3 (fun t => ∫ s in a..t, f s) := by
  have hdiff : Differentiable ℝ (fun t => ∫ s in a..t, f s) := fun t =>
    (hf.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
  have hderiv : deriv (fun t => ∫ s in a..t, f s) = f := by
    funext t
    exact hf.continuous.deriv_integral f a t
  have hthree : ContDiff ℝ ((2 : ℕ∞ω) + 1) (fun t => ∫ s in a..t, f s) := by
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨hdiff, ?_, ?_⟩
    · simp
    · rw [hderiv]
      exact hf
  have hnum : (2 : ℕ∞ω) + 1 = 3 := by norm_num
  rw [hnum] at hthree
  exact hthree
private lemma contDiffOn_three_slab_integral {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (htotal : (∑ j, q j) ≠ 0)
    {c b : ℝ} (hreg : ∀ t ∈ Set.Ioo c b, t ≠ 0 ∧ t ∉ potential q a '' equilibria q a) :
    ContDiffOn ℝ 3 (fun t : ℝ => ∫ x : E, slabIntegrand q a t x) (Set.Ioo c b) := by
  intro t ht
  obtain ⟨ht0, htr⟩ := hreg t ht
  obtain ⟨f, hf, heq⟩ := regular_level_density n hn q a ha hq htotal t ht0 htr
  have hcd : ContDiff ℝ 3 (fun s => (∫ x : E, slabIntegrand q a t x) + ∫ z in t..s, f z) :=
    contDiff_const.add (primitive_contDiff_three f t hf)
  exact (hcd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt
private lemma integral_partial_eq_zero (j : Fin 3) (H Hj : E → ℝ)
    (hcs : HasCompactSupport H) (hcont : Continuous Hj)
    (hderiv : ∀ y : E, HasDerivAt (fun s : ℝ => H (y + s • eb j)) (Hj y) 0) :
    ∫ y : E, Hj y = 0 := by
  obtain ⟨R₀, hR₀⟩ := hcs.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hH_zero : ∀ y : E, R < ‖y‖ → H y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ Metric.closedBall (0 : E) R₀ := hR₀ (subset_tsupport H hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left R₀ 1]
  have hHj_cs : HasCompactSupport Hj := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (R + 1)) ?_
    intro y hy
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right] at hnot
    push Not at hnot
    have hev : (fun s : ℝ => H (y + s • eb j)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      apply hH_zero
      have h1 : ‖y‖ - ‖s • eb j‖ ≤ ‖y + s • eb j‖ := by
        simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le y (-(s • eb j))
      rw [norm_smul, norm_eb, mul_one, Real.norm_eq_abs] at h1
      linarith
    have h0 : HasDerivAt (fun s : ℝ => H (y + s • eb j)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    exact hy ((hderiv y).unique h0)
  have hHj_int : Integrable Hj volume := hcont.integrable_of_hasCompactSupport hHj_cs
  let eqj : E ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hmp : MeasurePreserving eqj volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have hHj_int_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => Hj (eqj.symm p))
      (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb eqj.measurableEmbedding]
    simpa [Function.comp_def] using hHj_int
  have h_eq : ∫ y : E, Hj y = ∫ p : ℝ × (Fin 2 → ℝ), Hj (eqj.symm p) ∂(volume.prod volume) := by
    rw [← hmp.integral_comp eqj.measurableEmbedding]
    simp
  rw [h_eq, MeasureTheory.integral_prod_symm _ hHj_int_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => ?_)
  have hshift : ∀ s t : ℝ, eqj.symm (s + t, u) = eqj.symm (s, u) + t • eb j := by
    intro s t
    ext i
    simp only [eqj, MeasurableEquiv.trans_symm, MeasurableEquiv.coe_trans, Function.comp_apply,
      MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eb, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [Fin.succAbove_ne]
  have hline_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => H (eqj.symm (t, u))) (Hj (eqj.symm (s, u))) s := by
    intro s
    have hsub_d : HasDerivAt (fun t : ℝ => t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hcomp : HasDerivAt
        ((fun t : ℝ => H (eqj.symm (s, u) + t • eb j)) ∘ (fun t : ℝ => t - s))
        (Hj (eqj.symm (s, u)) * 1) s :=
      HasDerivAt.comp s (by simpa using hderiv (eqj.symm (s, u))) hsub_d
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
    have : s + (t - s) = t := by ring
    dsimp only [Function.comp_def]
    rw [← hshift s (t - s), this]
  have hline_zero_H : ∀ s : ℝ, R + 1 ≤ |s| → H (eqj.symm (s, u)) = 0 := by
    intro s hs
    apply hH_zero
    have hcoord : |s| ≤ ‖eqj.symm (s, u)‖ := by
      have h1 := PiLp.norm_apply_le (eqj.symm (s, u)) j
      have hval : (eqj.symm (s, u)).ofLp j = s := by
        simp [eqj]
      simpa [hval, Real.norm_eq_abs] using h1
    linarith
  have hline_zero_Hj : ∀ s : ℝ, R + 2 ≤ |s| → Hj (eqj.symm (s, u)) = 0 := by
    intro s hs
    have hev : (fun t : ℝ => H (eqj.symm (t, u))) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds s zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      apply hline_zero_H
      have h1 := abs_sub_abs_le_abs_sub s t
      rw [abs_sub_comm] at h1
      linarith
    have h0 : HasDerivAt (fun t : ℝ => H (eqj.symm (t, u))) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hline_deriv s).unique h0
  let M : ℝ := R + 2
  have hM_pos : 0 < M := by positivity
  have hint_eq : ∫ s : ℝ, Hj (eqj.symm (s, u)) =
      ∫ s in (-M)..M, Hj (eqj.symm (s, u)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext s
    by_cases hs : s ∈ Set.Ioc (-M) M
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      apply hline_zero_Hj
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  dsimp only [Pi.zero_apply]
  rw [hint_eq]
  have hcont_line : Continuous (fun s : ℝ => Hj (eqj.symm (s, u))) := by
    have heqj_cont : Continuous (fun s : ℝ => eqj.symm (s, u)) := by
      have heq : (fun s : ℝ => eqj.symm (s, u)) = fun s => eqj.symm (0, u) + s • eb j := by
        funext s; simpa using hshift 0 s
      rw [heq]; fun_prop
    exact hcont.comp heqj_cont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hline_deriv s)
    (hcont_line.intervalIntegrable (-M) M)]
  rw [hline_zero_H M (by rw [abs_of_pos hM_pos]; dsimp [M]; linarith),
    hline_zero_H (-M) (by rw [abs_neg, abs_of_pos hM_pos]; dsimp [M]; linarith), sub_self]
private lemma deriv_eq_zero_of_notMem_Ioo {g : ℝ → ℝ} {α β : ℝ}
    (hg : tsupport g ⊆ Set.Ioo α β) {t : ℝ} (ht : t ∉ Set.Ioo α β) :
    deriv g t = 0 := by
  have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hnot : t ∉ tsupport g := fun h => ht (hg h)
  have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hnot] with s hs
    by_contra hne
    exact hs (subset_tsupport g hne)
  rw [hev.deriv_eq]; simp
private lemma ibp_1d_open (f g : ℝ → ℝ) {c b α β : ℝ} (hcα : c < α) (hαβ : α < β) (hβb : β < b)
    (hf : ContDiffOn ℝ 1 f (Set.Ioo c b)) (hg : ContDiff ℝ 1 g)
    (hg_supp : tsupport g ⊆ Set.Ioo α β) :
    ∫ t : ℝ, f t * deriv g t = -(∫ t : ℝ, deriv f t * g t) := by
  have hg_zero : ∀ t, t ∉ Set.Ioo α β → g t = 0 := fun t ht => by
    by_contra hne; exact ht (hg_supp (subset_tsupport g hne))
  have hg_zero_a : g α = 0 := hg_zero α (fun h => lt_irrefl α h.1)
  have hg_zero_b : g β = 0 := hg_zero β (fun h => lt_irrefl β h.2)
  have hlhs : ∫ t : ℝ, f t * deriv g t = ∫ t in α..β, f t * deriv g t := by
    rw [intervalIntegral.integral_of_le hαβ.le, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc α β
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht,
        deriv_eq_zero_of_notMem_Ioo hg_supp (fun h => ht ⟨h.1, h.2.le⟩), mul_zero]
  have hrhs : ∫ t : ℝ, deriv f t * g t = ∫ t in α..β, deriv f t * g t := by
    rw [intervalIntegral.integral_of_le hαβ.le, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc α β
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hg_zero t (fun h => ht ⟨h.1, h.2.le⟩), mul_zero]
  rw [hlhs, hrhs]
  have hsub : Set.uIcc α β ⊆ Set.Ioo c b := by
    rw [Set.uIcc_of_le hαβ.le]
    intro t ht; exact ⟨lt_of_lt_of_le hcα ht.1, lt_of_le_of_lt ht.2 hβb⟩
  have hf_diff : ∀ t ∈ Set.uIcc α β, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hf.differentiableOn (by simp) t (hsub ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht))).hasDerivAt
  have hg_diff : ∀ t ∈ Set.uIcc α β, HasDerivAt g (deriv g t) t := fun t _ =>
    (hg.differentiable (by simp) t).hasDerivAt
  have hprod_deriv : ∀ t ∈ Set.uIcc α β,
      HasDerivAt (fun s => f s * g s) (deriv f t * g t + f t * deriv g t) t := fun t ht =>
    (hf_diff t ht).mul (hg_diff t ht)
  have hf_cont : ContinuousOn f (Set.uIcc α β) := hf.continuousOn.mono hsub
  have hdf_cont : ContinuousOn (deriv f) (Set.uIcc α β) :=
    (hf.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hsub
  have hg_cont : ContinuousOn g (Set.uIcc α β) := hg.continuous.continuousOn
  have hdg_cont : ContinuousOn (deriv g) (Set.uIcc α β) :=
    (hg.continuous_deriv (by simp)).continuousOn
  have hint1 : IntervalIntegrable (fun t => deriv f t * g t) volume α β :=
    (hdf_cont.mul hg_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => f t * deriv g t) volume α β :=
    (hf_cont.mul hdg_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, hg_zero_b, hg_zero_a, mul_zero, mul_zero,
    sub_self] at hftc
  linarith
private lemma ibp_1d_three (I φ : ℝ → ℝ) {c b α β : ℝ} (hcα : c < α) (hαβ : α < β) (hβb : β < b)
    (hI : ContDiffOn ℝ 3 I (Set.Ioo c b)) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : tsupport φ ⊆ Set.Ioo α β) :
    ∫ t : ℝ, I t * deriv (deriv (deriv φ)) t = -(∫ t : ℝ, deriv (deriv (deriv I)) t * φ t) := by
  have hsupp1 : tsupport (deriv φ) ⊆ Set.Ioo α β :=
    (tsupport_deriv_subset (f := φ)).trans hφ_supp
  have hsupp2 : tsupport (deriv (deriv φ)) ⊆ Set.Ioo α β :=
    (tsupport_deriv_subset (f := deriv φ)).trans hsupp1
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) :=
    contDiffOn_univ.mp (hφ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hφ2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) :=
    contDiffOn_univ.mp (hφ1.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hI1 : ContDiffOn ℝ 2 (deriv I) (Set.Ioo c b) :=
    hI.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hI2 : ContDiffOn ℝ 1 (deriv (deriv I)) (Set.Ioo c b) :=
    hI1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hstep1 := ibp_1d_open I (deriv (deriv φ)) hcα hαβ hβb
    (hI.of_le (by norm_num)) (hφ2.of_le (by simp)) hsupp2
  have hstep2 := ibp_1d_open (deriv I) (deriv φ) hcα hαβ hβb
    (hI1.of_le (by norm_num)) (hφ1.of_le (by simp)) hsupp1
  have hstep3 := ibp_1d_open (deriv (deriv I)) φ hcα hαβ hβb
    hI2 (hφ.of_le (by simp)) hφ_supp
  linarith
private lemma fubini_slab_deriv {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {α β : ℝ} (hαβ : α < β) (hsign : 0 < α ∨ β < 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : tsupport ψ ⊆ Set.Ioo α β) :
    ∫ t : ℝ, (∫ x : E, slabIntegrand q a t x) * deriv ψ t =
      -(∫ x : E, if x ∈ Set.range a then 0 else ψ (potential q a x) * ‖coulombGrad q a x‖ ^ 3) := by
  have hψ_zero : ∀ t, t ∉ Set.Ioo α β → ψ t = 0 := fun t ht => by
    by_contra hne; exact ht (hψ_supp (subset_tsupport ψ hne))
  have hdψ_zero : ∀ t, t ∉ Set.Ioo α β → deriv ψ t = 0 := fun t ht =>
    deriv_eq_zero_of_notMem_Ioo hψ_supp ht
  have hdψ_cs : HasCompactSupport (deriv ψ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun t ht => by
      by_contra hnot
      exact ht (hdψ_zero t (fun h => hnot ⟨h.1.le, h.2.le⟩)))
  have hdψ_int : Integrable (fun t : ℝ => |deriv ψ t|) volume :=
    (hψ.continuous_deriv (by simp)).abs.integrable_of_hasCompactSupport
      (hdψ_cs.comp_left abs_zero)
  let domX : E → ℝ := fun x =>
    if 0 < α then |slabIntegrand q a β x| else |slabIntegrand q a α x|
  have hdomX_int : Integrable domX volume := by
    by_cases hpos : 0 < α
    · simpa [domX, hpos] using (integrable_slabIntegrand hn q a ha hq β).abs
    · simpa [domX, hpos] using (integrable_slabIntegrand hn q a ha hq α).abs
  have hprod_dom : Integrable (fun p : ℝ × E => |deriv ψ p.1| * domX p.2) (volume.prod volume) :=
    hdψ_int.mul_prod hdomX_int
  have hV_meas : Measurable (potential q a) := by unfold potential; fun_prop
  have hcg_meas : Measurable (fun x : E => ‖coulombGrad q a x‖ ^ 3) := by
    have h1 : Measurable (coulombGrad q a) := by unfold coulombGrad gradTerm; fun_prop
    exact h1.norm.pow_const 3
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × E => slabIntegrand q a p.1 p.2 * deriv ψ p.1) (volume.prod volume) := by
    let g0 : ℝ × E → ℝ := fun p =>
      (let u := potential q a p.2
       let w := ‖coulombGrad q a p.2‖ ^ 3
       if 0 < u ∧ u ≤ p.1 then w else if p.1 < u ∧ u ≤ 0 then -w else 0) * deriv ψ p.1
    have hg0_meas : Measurable g0 := by
      have hV2 : Measurable (fun p : ℝ × E => potential q a p.2) := hV_meas.comp measurable_snd
      have hw2 : Measurable (fun p : ℝ × E => ‖coulombGrad q a p.2‖ ^ 3) :=
        hcg_meas.comp measurable_snd
      have h1 : Measurable (fun p : ℝ × E =>
          if 0 < potential q a p.2 ∧ potential q a p.2 ≤ p.1 then ‖coulombGrad q a p.2‖ ^ 3
          else if p.1 < potential q a p.2 ∧ potential q a p.2 ≤ 0 then -(‖coulombGrad q a p.2‖ ^ 3)
          else 0) :=
        Measurable.ite ((measurableSet_lt measurable_const hV2).inter (measurableSet_le hV2 measurable_fst))
          hw2 (Measurable.ite
            ((measurableSet_lt measurable_fst hV2).inter (measurableSet_le hV2 measurable_const))
            hw2.neg measurable_const)
      exact h1.mul ((hψ.continuous_deriv (by simp)).measurable.comp measurable_fst)
    refine hg0_meas.aestronglyMeasurable.congr ?_
    have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
    have hzero_prod : ((volume : MeasureTheory.Measure ℝ).prod (volume : MeasureTheory.Measure E))
        ((Set.univ : Set ℝ) ×ˢ Set.range a) = 0 := by
      rw [MeasureTheory.Measure.prod_prod, hzero, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hzero_prod] with p hp
    have hx : p.2 ∉ Set.range a := fun h => hp ⟨Set.mem_univ _, h⟩
    simp only [g0, slabIntegrand, norm_fderiv_potential q a hx]
  have hprod_int : Integrable (fun p : ℝ × E => slabIntegrand q a p.1 p.2 * deriv ψ p.1)
      (volume.prod volume) := by
    refine hprod_dom.mono' hmeas_prod (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    by_cases ht : p.1 ∈ Set.Ioo α β
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases hsign with hpos | hneg
      · simp only [domX, if_pos hpos, slabIntegrand]
        have h1 : ¬ (p.1 < potential q a p.2 ∧ potential q a p.2 ≤ 0) := fun h => by linarith [ht.1]
        have h2 : ¬ (β < potential q a p.2 ∧ potential q a p.2 ≤ 0) := fun h => by linarith
        rw [if_neg h1, if_neg h2]
        split_ifs with ha1 hb1
        · exact le_rfl
        · exfalso; exact hb1 ⟨ha1.1, ha1.2.trans ht.2.le⟩
        · rw [abs_zero]; exact abs_nonneg _
        · exact le_rfl
      · have hnot : ¬ (0 < α) := by linarith
        simp only [domX, if_neg hnot, slabIntegrand]
        have h1 : ¬ (0 < potential q a p.2 ∧ potential q a p.2 ≤ p.1) := fun h => by linarith [ht.2]
        have h2 : ¬ (0 < potential q a p.2 ∧ potential q a p.2 ≤ α) := fun h => by linarith
        rw [if_neg h1, if_neg h2]
        split_ifs with ha1 hb1
        · exact le_rfl
        · exfalso; exact hb1 ⟨ht.1.trans ha1.1, ha1.2⟩
        · rw [abs_zero]; exact abs_nonneg _
        · exact le_rfl
    · rw [hdψ_zero p.1 ht, abs_zero, zero_mul]
      exact mul_nonneg (le_rfl) (by unfold domX; split_ifs <;> exact abs_nonneg _)
  have hlhs : ∫ t : ℝ, (∫ x : E, slabIntegrand q a t x) * deriv ψ t =
      ∫ t : ℝ, ∫ x : E, slabIntegrand q a t x * deriv ψ t := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const]
  rw [hlhs, MeasureTheory.integral_integral_swap hprod_int, ← MeasureTheory.integral_neg]
  have hzero : volume (Set.range a) = 0 := (Set.finite_range a).measure_zero volume
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  rw [if_neg hx]
  set u := potential q a x with hu_def
  set w := ‖coulombGrad q a x‖ ^ 3
  have hw_eq : ‖fderiv ℝ (potential q a) x‖ ^ 3 = w := by rw [norm_fderiv_potential q a hx]
  have hψ_diff : ∀ t : ℝ, HasDerivAt ψ (deriv ψ t) t := fun t =>
    (hψ.differentiable (by simp) t).hasDerivAt
  have hdψ_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ_a : ψ α = 0 := hψ_zero α (fun h => lt_irrefl α h.1)
  have hψ_b : ψ β = 0 := hψ_zero β (fun h => lt_irrefl β h.2)
  rcases hsign with hpos | hneg
  · by_cases hu : u ∈ Set.Ioo α β
    · have hcongr : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) =
          Set.indicator (Set.Icc u β) (fun t => w * deriv ψ t) := by
        ext t
        by_cases ht : t ∈ Set.Icc u β
        · have ht_pos : 0 < u ∧ u ≤ t := ⟨hpos.trans hu.1, ht.1⟩
          rw [Set.indicator_of_mem ht]
          dsimp only [slabIntegrand]
          rw [← hu_def, hw_eq, if_pos ht_pos]
        · rw [Set.indicator_of_notMem ht]
          by_cases ht_oo : t ∈ Set.Ioo α β
          · have htu : ¬ (0 < u ∧ u ≤ t) := fun h => ht ⟨h.2, ht_oo.2.le⟩
            have hneg_u : ¬ (t < u ∧ u ≤ 0) := fun h => by linarith [hpos, hu.1]
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_neg htu, if_neg hneg_u, zero_mul]
          · rw [hdψ_zero t ht_oo, mul_zero]
      rw [hcongr, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.2.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ_diff t)
          (hdψ_cont.intervalIntegrable u β), hψ_b]
      ring
    · rw [hψ_zero u hu, zero_mul, neg_zero]
      by_cases hu_mid : 0 < u ∧ u ≤ α
      · have hcongr : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) =
            Set.indicator (Set.Icc α β) (fun t => w * deriv ψ t) := by
          ext t
          by_cases ht : t ∈ Set.Icc α β
          · have ht_pos : 0 < u ∧ u ≤ t := ⟨hu_mid.1, hu_mid.2.trans ht.1⟩
            rw [Set.indicator_of_mem ht]
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_pos ht_pos]
          · rw [Set.indicator_of_notMem ht,
              hdψ_zero t (fun h => ht ⟨h.1.le, h.2.le⟩), mul_zero]
        rw [hcongr, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ.le,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ_diff t)
            (hdψ_cont.intervalIntegrable α β), hψ_b, hψ_a]
        ring
      · have hzero_fn : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) = fun _ => 0 := by
          ext t
          by_cases ht : t ∈ Set.Ioo α β
          · have h1 : ¬ (0 < u ∧ u ≤ t) := fun h => by
              by_cases hua : u ≤ α
              · exact hu_mid ⟨h.1, hua⟩
              · exact hu ⟨lt_of_not_ge hua, h.2.trans_lt ht.2⟩
            have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => by linarith [hpos, ht.1]
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_neg h1, if_neg h2, zero_mul]
          · rw [hdψ_zero t ht, mul_zero]
        rw [hzero_fn, MeasureTheory.integral_zero]
  · by_cases hu : u ∈ Set.Ioo α β
    · have hcongr : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) =
          Set.indicator (Set.Ioo α u) (fun t => (-w) * deriv ψ t) := by
        ext t
        by_cases ht : t ∈ Set.Ioo α u
        · have h1 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith [hu.2, hneg]
          have h2 : t < u ∧ u ≤ 0 := ⟨ht.2, (hu.2.trans hneg).le⟩
          rw [Set.indicator_of_mem ht]
          dsimp only [slabIntegrand]
          rw [← hu_def, hw_eq, if_neg h1, if_pos h2]
        · rw [Set.indicator_of_notMem ht]
          by_cases ht_oo : t ∈ Set.Ioo α β
          · have h1 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith [hu.2, hneg]
            have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => ht ⟨ht_oo.1, h.1⟩
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_neg h1, if_neg h2, zero_mul]
          · rw [hdψ_zero t ht_oo, mul_zero]
      rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hu.1.le,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ_diff t)
          (hdψ_cont.intervalIntegrable α u), hψ_a]
      ring
    · rw [hψ_zero u hu, zero_mul, neg_zero]
      by_cases hu_mid : β ≤ u ∧ u ≤ 0
      · have hcongr : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) =
            Set.indicator (Set.Ioo α β) (fun t => (-w) * deriv ψ t) := by
          ext t
          by_cases ht : t ∈ Set.Ioo α β
          · have h1 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith [hu_mid.2]
            have h2 : t < u ∧ u ≤ 0 := ⟨ht.2.trans_le hu_mid.1, hu_mid.2⟩
            rw [Set.indicator_of_mem ht]
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_neg h1, if_pos h2]
          · rw [Set.indicator_of_notMem ht, hdψ_zero t ht, mul_zero]
        rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioo,
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hαβ.le,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ_diff t)
            (hdψ_cont.intervalIntegrable α β), hψ_b, hψ_a]
        ring
      · have hzero_fn : (fun t : ℝ => slabIntegrand q a t x * deriv ψ t) = fun _ => 0 := by
          ext t
          by_cases ht : t ∈ Set.Ioo α β
          · have h1 : ¬ (0 < u ∧ u ≤ t) := fun h => by linarith [ht.2, hneg]
            have h2 : ¬ (t < u ∧ u ≤ 0) := fun h => by
              by_cases hub : β ≤ u
              · exact hu_mid ⟨hub, h.2⟩
              · exact hu ⟨ht.1.trans h.1, lt_of_not_ge hub⟩
            dsimp only [slabIntegrand]
            rw [← hu_def, hw_eq, if_neg h1, if_neg h2, zero_mul]
          · rw [hdψ_zero t ht, mul_zero]
        rw [hzero_fn, MeasureTheory.integral_zero]
private lemma compact_potential_slab {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {α β : ℝ} (hαβ : α < β) (hsign : 0 < α ∨ β < 0) :
    IsCompact {x : E | x ∉ Set.range a ∧ potential q a x ∈ Set.Icc α β} := by
  let m₀ : ℝ := min |α| |β|
  let M₀ : ℝ := max |α| |β|
  have hm₀_pos : 0 < m₀ := lt_min
    (abs_pos.mpr (by rcases hsign with h | h <;> linarith))
    (abs_pos.mpr (by rcases hsign with h | h <;> linarith))
  obtain ⟨R₀, _, hR₀⟩ := exists_radius_potential_small q a hm₀_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pole_potential_large hn q a ha hq (M₀ + 1)
  let K₀ : Set E := Metric.closedBall (0 : E) R₀ ∩ ⋂ j : Fin n, {x : E | δ₀ ≤ dist x (a j)}
  have hK₀_closed : IsClosed K₀ :=
    Metric.isClosed_closedBall.inter (isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall (0 : E) R₀).of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hK₀_nopole : ∀ x ∈ K₀, x ∉ Set.range a := by
    intro x hx ⟨j, hj⟩
    have h1 : δ₀ ≤ dist x (a j) := (Set.mem_iInter.mp hx.2) j
    rw [hj, dist_self] at h1
    linarith
  have habs_bounds : ∀ u ∈ Set.Icc α β, m₀ ≤ |u| ∧ |u| ≤ M₀ := by
    intro u hu
    rcases hsign with hpos | hneg
    · have hu_pos : 0 < u := lt_of_lt_of_le hpos hu.1
      rw [abs_of_pos hu_pos]
      refine ⟨(min_le_left |α| |β|).trans ?_, ?_⟩
      · rw [abs_of_pos hpos]; exact hu.1
      · exact hu.2.trans ((by rw [abs_of_pos (hpos.trans hαβ)] : β = |β|).le.trans (le_max_right |α| |β|))
    · have hu_neg : u < 0 := lt_of_le_of_lt hu.2 hneg
      rw [abs_of_neg hu_neg]
      refine ⟨(min_le_right |α| |β|).trans ?_, ?_⟩
      · rw [abs_of_neg hneg]; linarith [hu.2]
      · have h1 : -u ≤ -α := by linarith [hu.1]
        have h2 : -α = |α| := (abs_of_neg (hαβ.trans hneg)).symm
        linarith [le_max_left |α| |β|]
  have hsub : {x : E | x ∉ Set.range a ∧ potential q a x ∈ Set.Icc α β} ⊆ K₀ := by
    intro x ⟨hx_np, hx_cc⟩
    obtain ⟨hlo, hhi⟩ := habs_bounds (potential q a x) hx_cc
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have := hR₀ x hgt
      linarith
    · change δ₀ ≤ dist x (a j)
      by_contra hlt
      push Not at hlt
      have := hδ₀ x hx_np ⟨j, hlt⟩
      linarith
  have heq : {x : E | x ∉ Set.range a ∧ potential q a x ∈ Set.Icc α β} =
      K₀ ∩ (potential q a ⁻¹' Set.Icc α β) := by
    ext x
    constructor
    · intro hx; exact ⟨hsub hx, hx.2⟩
    · rintro ⟨hxK, hxV⟩; exact ⟨hK₀_nopole x hxK, hxV⟩
  rw [heq]
  have hcont : ContinuousOn (potential q a) K₀ := fun x hx =>
    (contDiffAt_potential q a (hK₀_nopole x hx)).continuousAt.continuousWithinAt
  exact hK₀_comp.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hK₀_closed isClosed_Icc) Set.inter_subset_left
private lemma distributional_ibp_3d {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0)
    {c b α β : ℝ} (hcα : c < α) (hαβ : α < β) (hβb : β < b)
    (hreg : ∀ t ∈ Set.Ioo c b, t ≠ 0 ∧ t ∉ potential q a '' equilibria q a)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Set.Ioo α β) :
    ∫ x : E, (if x ∈ Set.range a then 0
        else deriv (deriv φ) (potential q a x) * ‖coulombGrad q a x‖ ^ 3) =
      ∫ x : E, (if x ∉ Set.range a ∧ coulombGrad q a x ≠ 0
        then φ (potential q a x) * katoVal q a x else 0) := by
  have hsign : 0 < α ∨ β < 0 := by
    by_contra hnot
    push Not at hnot
    have h0_mem : (0 : ℝ) ∈ Set.Ioo c b := ⟨lt_of_lt_of_le hcα hnot.1, lt_of_le_of_lt hnot.2 hβb⟩
    exact (hreg 0 h0_mem).1 rfl
  let V : E → ℝ := potential q a
  let G : E → E := coulombGrad q a
  let H : E → (E →L[ℝ] E) := coulombHess q a
  let Ureg : Set E := {x : E | x ∉ Set.range a ∧ G x ≠ 0}
  have hUreg_open : IsOpen Ureg := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hy_np, hy_g⟩
    have h1 : (Set.range a)ᶜ ∈ 𝓝 y := ((Set.finite_range a).isClosed.isOpen_compl).mem_nhds hy_np
    have h2 : ∀ᶠ z in 𝓝 y, G z ≠ 0 :=
      (contDiffAt_coulombGrad q a hy_np).continuousAt.eventually (isOpen_ne.mem_nhds hy_g)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  let K : Set E := {x : E | x ∉ Set.range a ∧ V x ∈ Set.Icc α β}
  have hK_comp : IsCompact K := compact_potential_slab hn q a ha hq hαβ hsign
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hK_sub_Ureg : K ⊆ Ureg := by
    intro y ⟨hy_np, hy_cc⟩
    refine ⟨hy_np, fun hg0 => ?_⟩
    have hy_eq : y ∈ equilibria q a := ⟨hy_np, by rw [gradient_potential q a hy_np]; exact hg0⟩
    have hVy_oo : V y ∈ Set.Ioo c b := ⟨lt_of_lt_of_le hcα hy_cc.1, lt_of_le_of_lt hy_cc.2 hβb⟩
    exact (hreg (V y) hVy_oo).2 ⟨y, hy_eq, rfl⟩
  let φ1 : ℝ → ℝ := deriv φ
  let φ2 : ℝ → ℝ := deriv φ1
  have hφ1_cd : ContDiff ℝ (⊤ : ℕ∞) φ1 :=
    contDiffOn_univ.mp (hφ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hφ2_cd : ContDiff ℝ (⊤ : ℕ∞) φ2 :=
    contDiffOn_univ.mp (hφ1_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hφ_zero : ∀ t, t ∉ Set.Ioo α β → φ t = 0 := fun t ht => by
    by_contra hne; exact ht (hφ_supp (subset_tsupport φ hne))
  have hφ1_supp : tsupport φ1 ⊆ Set.Ioo α β := (tsupport_deriv_subset (f := φ)).trans hφ_supp
  have hφ2_supp : tsupport φ2 ⊆ Set.Ioo α β := (tsupport_deriv_subset (f := φ1)).trans hφ1_supp
  have hφ1_zero : ∀ t, t ∉ Set.Ioo α β → φ1 t = 0 := fun t ht => by
    by_contra hne; exact ht (hφ1_supp (subset_tsupport φ1 hne))
  have hφ2_zero : ∀ t, t ∉ Set.Ioo α β → φ2 t = 0 := fun t ht => by
    by_contra hne; exact ht (hφ2_supp (subset_tsupport φ2 hne))
  have hzero_near : ∀ (F : E → ℝ), (∀ y, y ∉ K → F y = 0) →
      ∀ y, y ∉ K → F =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    intro F hF y hy
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hy] with z hz
    exact hF z hz
  have hcomp_V_deriv : ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → ∀ y ∈ Ureg, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => η (V (y + s • eb j))) (deriv η (V y) * (G y).ofLp j) 0 := by
    intro η hη y hy j
    have hy0 : y + (0 : ℝ) • eb j = y := by simp
    have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb j)).const_add y
    have hV_d : HasDerivAt (fun s : ℝ => V (y + s • eb j)) ((G y).ofLp j) 0 := by
      have hfp : HasFDerivAt V (innerSL ℝ (G y)) (y + (0 : ℝ) • eb j) := by
        rw [hy0]; exact hasFDerivAt_potential q a hy.1
      have h1 := hfp.comp_hasDerivAt 0 hline
      exact h1.congr_deriv (by simp [G, inner_eb_right])
    have hη_d : HasDerivAt η (deriv η (V y)) (V (y + (0 : ℝ) • eb j)) := by
      rw [hy0]; exact (hη.differentiable (by simp) (V y)).hasDerivAt
    exact hη_d.comp 0 hV_d
  let W1 (j : Fin 3) (y : E) : ℝ :=
    if y ∈ Ureg then φ1 (V y) * ‖G y‖ * (G y).ofLp j else 0
  let dW1 (j : Fin 3) (y : E) : ℝ :=
    if y ∈ Ureg then
      φ2 (V y) * ‖G y‖ * ((G y).ofLp j) ^ 2 +
      φ1 (V y) * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) * (G y).ofLp j +
      φ1 (V y) * ‖G y‖ * (H y (eb j)).ofLp j
    else 0
  have hW1_out : ∀ j y, y ∉ K → W1 j y = 0 := by
    intro j y hy
    by_cases hU : y ∈ Ureg
    · have hnotcc : V y ∉ Set.Icc α β := fun h => hy ⟨hU.1, h⟩
      simp only [W1, if_pos hU, hφ1_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
    · simp only [W1, if_neg hU]
  have hdW1_out : ∀ j y, y ∉ K → dW1 j y = 0 := by
    intro j y hy
    by_cases hU : y ∈ Ureg
    · have hnotcc : V y ∉ Set.Icc α β := fun h => hy ⟨hU.1, h⟩
      have h1 : φ1 (V y) = 0 := hφ1_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩)
      have h2 : φ2 (V y) = 0 := hφ2_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩)
      simp only [dW1, if_pos hU, h1, h2, zero_mul, add_zero]
    · simp only [dW1, if_neg hU]
  have hW1_cs : ∀ j, HasCompactSupport (W1 j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
      by_contra hnot; exact hy (hW1_out j y hnot)
  have hdW1_cs : ∀ j, HasCompactSupport (dW1 j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
      by_contra hnot; exact hy (hdW1_out j y hnot)
  have hdW1_cont : ∀ j, Continuous (dW1 j) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyK : y ∈ K
    · have hyU : y ∈ Ureg := hK_sub_Ureg hyK
      have hV_c : ContinuousAt V y := (contDiffAt_potential q a hyU.1).continuousAt
      have hG_c : ContinuousAt G y := (contDiffAt_coulombGrad q a hyU.1).continuousAt
      have hH_c : ContinuousAt (fun z => H z (eb j)) y :=
        (ContinuousLinearMap.apply ℝ E (eb j)).continuous.continuousAt.comp
          (continuousAt_coulombHess q a hyU.1)
      have hGj_c : ContinuousAt (fun z => (G z).ofLp j) y := by
        have : (fun z => (G z).ofLp j) = fun z => innerSL ℝ (eb j) (G z) := by
          ext z; simp [inner_eb_left]
        rw [this]; exact (innerSL ℝ (eb j)).continuous.continuousAt.comp hG_c
      have hHj_c : ContinuousAt (fun z => (H z (eb j)).ofLp j) y := by
        have : (fun z => (H z (eb j)).ofLp j) = fun z => innerSL ℝ (eb j) (H z (eb j)) := by
          ext z; simp [inner_eb_left]
        rw [this]; exact (innerSL ℝ (eb j)).continuous.continuousAt.comp hH_c
      have hGne : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
      have h_expr : ContinuousAt (fun z =>
          φ2 (V z) * ‖G z‖ * ((G z).ofLp j) ^ 2 +
          φ1 (V z) * (inner ℝ (G z) (H z (eb j)) / ‖G z‖) * (G z).ofLp j +
          φ1 (V z) * ‖G z‖ * (H z (eb j)).ofLp j) y := by
        refine ((((hφ2_cd.continuous.continuousAt.comp hV_c).mul hG_c.norm).mul (hGj_c.pow 2)).add
          (((hφ1_cd.continuous.continuousAt.comp hV_c).mul
            ((hG_c.inner hH_c).div hG_c.norm hGne)).mul hGj_c)).add
          (((hφ1_cd.continuous.continuousAt.comp hV_c).mul hG_c.norm).mul hHj_c)
      refine h_expr.congr ?_
      filter_upwards [hUreg_open.mem_nhds hyU] with z hz
      simp only [dW1, if_pos hz]
    · exact continuousAt_const.congr (hzero_near (dW1 j) (hdW1_out j) y hyK).symm
  have hW1_deriv : ∀ j y, HasDerivAt (fun s : ℝ => W1 j (y + s • eb j)) (dW1 j y) 0 := by
    intro j y
    by_cases hyK : y ∈ K
    · have hyU : y ∈ Ureg := hK_sub_Ureg hyK
      have hcont_l : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
      have hev_U : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y + s • eb j ∈ Ureg :=
        hcont_l.continuousAt.eventually (hUreg_open.mem_nhds (by simpa using hyU))
      have hφ1_d : HasDerivAt (fun s : ℝ => φ1 (V (y + s • eb j))) (φ2 (V y) * (G y).ofLp j) 0 :=
        hcomp_V_deriv φ1 (hφ1_cd.of_le (by simp)) y hyU j
      have hG_d : HasDerivAt (fun s : ℝ => G (y + s • eb j)) (H y (eb j)) 0 := by
        have := (hasDerivAt_coulombGrad_line q a hyU.1 j).self_of_nhds
        simpa [G, H, zero_smul, add_zero] using this
      have hGnorm_d : HasDerivAt (fun s : ℝ => ‖G (y + s • eb j)‖)
          (inner ℝ (G y) (H y (eb j)) / ‖G y‖) 0 := by
        have hnsq : HasDerivAt (fun s : ℝ => ‖G (y + s • eb j)‖ ^ 2)
            (2 * inner ℝ (G y) (H y (eb j))) 0 := by
          simpa [zero_smul, add_zero, mul_comm, real_inner_comm] using hG_d.norm_sq
        have hpos : 0 < ‖G (y + (0 : ℝ) • eb j)‖ ^ 2 := by
          simpa using sq_pos_of_pos (norm_pos_iff.mpr hyU.2)
        have hsqrt := hnsq.sqrt hpos.ne'
        have heq : (fun s : ℝ => ‖G (y + s • eb j)‖) =
            fun s : ℝ => Real.sqrt (‖G (y + s • eb j)‖ ^ 2) := by
          ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]
        refine hsqrt.congr_deriv ?_
        simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
        have hgn : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
        field_simp [hgn]
      have hGj_d : HasDerivAt (fun s : ℝ => (G (y + s • eb j)).ofLp j) ((H y (eb j)).ofLp j) 0 := by
        have heq : (fun s : ℝ => (G (y + s • eb j)).ofLp j) =
            fun s : ℝ => innerSL ℝ (eb j) (G (y + s • eb j)) := by
          ext s; simp [inner_eb_left]
        rw [heq]
        have hcomp := (innerSL ℝ (eb j)).hasFDerivAt.comp_hasDerivAt 0 hG_d
        exact hcomp.congr_deriv (by simp [inner_eb_left])
      have hprod := (hφ1_d.fun_mul hGnorm_d).fun_mul hGj_d
      refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev_U] with s hs
        simp only [W1, if_pos hs]
      · simp only [dW1, if_pos hyU, zero_smul, add_zero]
        ring
    · have hev_out : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y + s • eb j ∉ K :=
        (show Continuous (fun s : ℝ => y + s • eb j) by fun_prop).continuousAt.eventually
          (hK_closed.isOpen_compl.mem_nhds (by simpa using hyK))
      rw [hdW1_out j y hyK]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev_out] with s hs
      exact hW1_out j (y + s • eb j) hs
  have hIBP1_sum : ∫ y : E, (∑ j : Fin 3, dW1 j y) = 0 := by
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun j _ => (hdW1_cont j).integrable_of_hasCompactSupport (hdW1_cs j))]
    refine Finset.sum_eq_zero fun j _ =>
      integral_partial_eq_zero j (W1 j) (dW1 j) (hW1_cs j) (hdW1_cont j) (hW1_deriv j)
  let G2 (j : Fin 3) (y : E) : E :=
    ∑ k : Fin n, q k •
      ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
        (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)
  let W2 (j : Fin 3) (y : E) : ℝ :=
    if y ∈ Ureg then φ (V y) * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) else 0
  let dW2 (j : Fin 3) (y : E) : ℝ :=
    if y ∈ Ureg then
      φ1 (V y) * (G y).ofLp j * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) +
      φ (V y) * ((inner ℝ (G y) (G2 j y) + ‖H y (eb j)‖ ^ 2) / ‖G y‖ -
        (inner ℝ (G y) (H y (eb j))) ^ 2 / ‖G y‖ ^ 3)
    else 0
  have hW2_out : ∀ j y, y ∉ K → W2 j y = 0 := by
    intro j y hy
    by_cases hU : y ∈ Ureg
    · have hnotcc : V y ∉ Set.Icc α β := fun h => hy ⟨hU.1, h⟩
      simp only [W2, if_pos hU, hφ_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
    · simp only [W2, if_neg hU]
  have hdW2_out : ∀ j y, y ∉ K → dW2 j y = 0 := by
    intro j y hy
    by_cases hU : y ∈ Ureg
    · have hnotcc : V y ∉ Set.Icc α β := fun h => hy ⟨hU.1, h⟩
      have h0 : φ (V y) = 0 := hφ_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩)
      have h1 : φ1 (V y) = 0 := hφ1_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩)
      simp only [dW2, if_pos hU, h0, h1, zero_mul, add_zero]
    · simp only [dW2, if_neg hU]
  have hW2_cs : ∀ j, HasCompactSupport (W2 j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
      by_contra hnot; exact hy (hW2_out j y hnot)
  have hdW2_cs : ∀ j, HasCompactSupport (dW2 j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
      by_contra hnot; exact hy (hdW2_out j y hnot)
  have hG2_cont : ∀ j y, y ∉ Set.range a → ContinuousAt (G2 j) y := by
    intro j y hy
    have hne : ∀ k : Fin n, ‖y - a k‖ ≠ 0 := fun k =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hk => hy ⟨k, hk.symm⟩)
    have hterm : ∀ k : Fin n, ContinuousAt (fun z : E => q k •
        ((-15 * (‖z - a k‖ ^ 7)⁻¹ * ((z - a k).ofLp j) ^ 2 + 3 * (‖z - a k‖ ^ 5)⁻¹) • (z - a k) +
          (6 * (‖z - a k‖ ^ 5)⁻¹ * (z - a k).ofLp j) • eb j)) y := by
      intro k
      have hsub : ContinuousAt (fun z : E => z - a k) y := continuousAt_id.sub continuousAt_const
      have hnorm : ContinuousAt (fun z : E => ‖z - a k‖) y := hsub.norm
      have hcoord : ContinuousAt (fun z : E => (z - a k).ofLp j) y := by
        have : (fun z : E => (z - a k).ofLp j) = fun z => innerSL ℝ (eb j) (z - a k) := by
          ext z; simp [inner_eb_left]
        rw [this]; exact (innerSL ℝ (eb j)).continuous.continuousAt.comp hsub
      have hinv7 : ContinuousAt (fun z : E => (‖z - a k‖ ^ 7)⁻¹) y :=
        (hnorm.pow 7).inv₀ (pow_ne_zero 7 (hne k))
      have hinv5 : ContinuousAt (fun z : E => (‖z - a k‖ ^ 5)⁻¹) y :=
        (hnorm.pow 5).inv₀ (pow_ne_zero 5 (hne k))
      have hc1 : ContinuousAt (fun z : E =>
          -15 * (‖z - a k‖ ^ 7)⁻¹ * ((z - a k).ofLp j) ^ 2 + 3 * (‖z - a k‖ ^ 5)⁻¹) y :=
        ((continuousAt_const.mul hinv7).mul (hcoord.pow 2)).add (continuousAt_const.mul hinv5)
      have hc2 : ContinuousAt (fun z : E => 6 * (‖z - a k‖ ^ 5)⁻¹ * (z - a k).ofLp j) y :=
        (continuousAt_const.mul hinv5).mul hcoord
      exact (continuousAt_const (y := q k)).smul
        ((hc1.smul hsub).add (hc2.smul (continuousAt_const (y := eb j))))
    have hsum : ∀ s : Finset (Fin n), ContinuousAt (fun z : E => ∑ k ∈ s, q k •
        ((-15 * (‖z - a k‖ ^ 7)⁻¹ * ((z - a k).ofLp j) ^ 2 + 3 * (‖z - a k‖ ^ 5)⁻¹) • (z - a k) +
          (6 * (‖z - a k‖ ^ 5)⁻¹ * (z - a k).ofLp j) • eb j)) y := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons k s _ ih => simp_rw [Finset.sum_cons]; exact (hterm k).add ih
    exact hsum Finset.univ
  have hdW2_cont : ∀ j, Continuous (dW2 j) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyK : y ∈ K
    · have hyU : y ∈ Ureg := hK_sub_Ureg hyK
      have hV_c : ContinuousAt V y := (contDiffAt_potential q a hyU.1).continuousAt
      have hG_c : ContinuousAt G y := (contDiffAt_coulombGrad q a hyU.1).continuousAt
      have hH_c : ContinuousAt (fun z => H z (eb j)) y :=
        (ContinuousLinearMap.apply ℝ E (eb j)).continuous.continuousAt.comp
          (continuousAt_coulombHess q a hyU.1)
      have hGj_c : ContinuousAt (fun z => (G z).ofLp j) y := by
        have : (fun z => (G z).ofLp j) = fun z => innerSL ℝ (eb j) (G z) := by
          ext z; simp [inner_eb_left]
        rw [this]; exact (innerSL ℝ (eb j)).continuous.continuousAt.comp hG_c
      have hGne : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
      have h_expr : ContinuousAt (fun z =>
          φ1 (V z) * (G z).ofLp j * (inner ℝ (G z) (H z (eb j)) / ‖G z‖) +
          φ (V z) * ((inner ℝ (G z) (G2 j z) + ‖H z (eb j)‖ ^ 2) / ‖G z‖ -
            (inner ℝ (G z) (H z (eb j))) ^ 2 / ‖G z‖ ^ 3)) y := by
        refine (((hφ1_cd.continuous.continuousAt.comp hV_c).mul hGj_c).mul
          ((hG_c.inner hH_c).div hG_c.norm hGne)).add
          ((hφ.continuous.continuousAt.comp hV_c).mul
            ((((hG_c.inner (hG2_cont j y hyU.1)).add (hH_c.norm.pow 2)).div hG_c.norm hGne).sub
              (((hG_c.inner hH_c).pow 2).div (hG_c.norm.pow 3) (pow_ne_zero 3 hGne))))
      refine h_expr.congr ?_
      filter_upwards [hUreg_open.mem_nhds hyU] with z hz
      simp only [dW2, if_pos hz]
    · exact continuousAt_const.congr (hzero_near (dW2 j) (hdW2_out j) y hyK).symm
  have hW2_deriv : ∀ j y, HasDerivAt (fun s : ℝ => W2 j (y + s • eb j)) (dW2 j y) 0 := by
    intro j y
    by_cases hyK : y ∈ K
    · have hyU : y ∈ Ureg := hK_sub_Ureg hyK
      have hcont_l : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
      have hev_U : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y + s • eb j ∈ Ureg :=
        hcont_l.continuousAt.eventually (hUreg_open.mem_nhds (by simpa using hyU))
      have hφ_d : HasDerivAt (fun s : ℝ => φ (V (y + s • eb j))) (φ1 (V y) * (G y).ofLp j) 0 :=
        hcomp_V_deriv φ (hφ.of_le (by simp)) y hyU j
      have hG_d : HasDerivAt (fun s : ℝ => G (y + s • eb j)) (H y (eb j)) 0 := by
        have := (hasDerivAt_coulombGrad_line q a hyU.1 j).self_of_nhds
        simpa [G, H, zero_smul, add_zero] using this
      have hH_d : HasDerivAt (fun s : ℝ => H (y + s • eb j) (eb j)) (G2 j y) 0 :=
        hasDerivAt_coulombHess_line q a hyU.1 j
      have hnum_d : HasDerivAt (fun s : ℝ => inner ℝ (G (y + s • eb j)) (H (y + s • eb j) (eb j)))
          (inner ℝ (G y) (G2 j y) + ‖H y (eb j)‖ ^ 2) 0 := by
        simpa [zero_smul, add_zero, real_inner_self_eq_norm_sq, add_comm] using hG_d.inner ℝ hH_d
      have hden_d : HasDerivAt (fun s : ℝ => ‖G (y + s • eb j)‖)
          (inner ℝ (G y) (H y (eb j)) / ‖G y‖) 0 := by
        have hnsq : HasDerivAt (fun s : ℝ => ‖G (y + s • eb j)‖ ^ 2)
            (2 * inner ℝ (G y) (H y (eb j))) 0 := by
          simpa [zero_smul, add_zero, mul_comm, real_inner_comm] using hG_d.norm_sq
        have hpos : 0 < ‖G (y + (0 : ℝ) • eb j)‖ ^ 2 := by
          simpa using sq_pos_of_pos (norm_pos_iff.mpr hyU.2)
        have hsqrt := hnsq.sqrt hpos.ne'
        have heq : (fun s : ℝ => ‖G (y + s • eb j)‖) =
            fun s : ℝ => Real.sqrt (‖G (y + s • eb j)‖ ^ 2) := by
          ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]
        refine hsqrt.congr_deriv ?_
        simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
        have hgn : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
        field_simp [hgn]
      have hgn : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
      have hquot_d : HasDerivAt
          (fun s : ℝ => inner ℝ (G (y + s • eb j)) (H (y + s • eb j) (eb j)) / ‖G (y + s • eb j)‖)
          ((inner ℝ (G y) (G2 j y) + ‖H y (eb j)‖ ^ 2) / ‖G y‖ -
            (inner ℝ (G y) (H y (eb j))) ^ 2 / ‖G y‖ ^ 3) 0 := by
        have hdiv := hnum_d.fun_div hden_d (by simpa using hgn)
        refine hdiv.congr_deriv ?_
        simp only [zero_smul, add_zero]
        field_simp [hgn]
      have hprod := hφ_d.fun_mul hquot_d
      refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [hev_U] with s hs
        simp only [W2, if_pos hs]
      · simp only [dW2, if_pos hyU, zero_smul, add_zero]
    · have hev_out : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y + s • eb j ∉ K :=
        (show Continuous (fun s : ℝ => y + s • eb j) by fun_prop).continuousAt.eventually
          (hK_closed.isOpen_compl.mem_nhds (by simpa using hyK))
      rw [hdW2_out j y hyK]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev_out] with s hs
      exact hW2_out j (y + s • eb j) hs
  have hIBP2_sum : ∫ y : E, (∑ j : Fin 3, dW2 j y) = 0 := by
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun j _ => (hdW2_cont j).integrable_of_hasCompactSupport (hdW2_cs j))]
    refine Finset.sum_eq_zero fun j _ =>
      integral_partial_eq_zero j (W2 j) (dW2 j) (hW2_cs j) (hdW2_cont j) (hW2_deriv j)
  let crossTerm (y : E) : ℝ :=
    if y ∈ Ureg then φ1 (V y) * ∑ j : Fin 3, (G y).ofLp j * (inner ℝ (G y) (H y (eb j)) / ‖G y‖)
    else 0
  let lhsFn (y : E) : ℝ := if y ∈ Set.range a then 0 else φ2 (V y) * ‖G y‖ ^ 3
  let rhsFn (y : E) : ℝ := if y ∈ Ureg then φ (V y) * katoVal q a y else 0
  have hsum1_eq : ∀ y : E, ∑ j : Fin 3, dW1 j y = lhsFn y + crossTerm y := by
    intro y
    by_cases hyU : y ∈ Ureg
    · have htr : ∑ j : Fin 3, (H y (eb j)).ofLp j = 0 := by
        simpa only [inner_eb_right] using coulombHess_trace_zero q a hyU.1
      simp only [dW1, lhsFn, crossTerm, if_pos hyU, if_neg hyU.1, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hsq : ∑ j : Fin 3, (G y).ofLp j ^ 2 = ‖G y‖ ^ 2 := sum_sq_coord (G y)
      rw [hsq, htr, mul_zero, add_zero]
      have hmid : ∑ j : Fin 3, φ1 (V y) * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) * (G y).ofLp j =
          φ1 (V y) * ∑ j : Fin 3, (G y).ofLp j * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmid]
      ring
    · simp only [dW1, crossTerm, if_neg hyU, Finset.sum_const_zero, add_zero]
      by_cases hy_np : y ∈ Set.range a
      · simp only [lhsFn, if_pos hy_np]
      · have hg0 : G y = 0 := by
          by_contra hne; exact hyU ⟨hy_np, hne⟩
        simp only [lhsFn, if_neg hy_np, hg0, norm_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero]
  have hsum2_eq : ∀ y : E, ∑ j : Fin 3, dW2 j y = crossTerm y + rhsFn y := by
    intro y
    by_cases hyU : y ∈ Ureg
    · simp only [dW2, crossTerm, rhsFn, if_pos hyU, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 3, φ1 (V y) * (G y).ofLp j * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) =
          φ1 (V y) * ∑ j : Fin 3, (G y).ofLp j * (inner ℝ (G y) (H y (eb j)) / ‖G y‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hG2_sum : ∑ j : Fin 3, G2 j y = 0 := by
        simp only [G2]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : y ≠ a k := fun h => hyU.1 ⟨k, h.symm⟩
        rw [← Finset.smul_sum, sum_deriv_hessTerm_zero hne, smul_zero]
      have h2 : ∑ j : Fin 3, φ (V y) * ((inner ℝ (G y) (G2 j y) + ‖H y (eb j)‖ ^ 2) / ‖G y‖ -
            (inner ℝ (G y) (H y (eb j))) ^ 2 / ‖G y‖ ^ 3) = φ (V y) * katoVal q a y := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← inner_sum,
          hG2_sum, inner_zero_right, zero_add]
        have hparseval : ∑ j : Fin 3, (inner ℝ (G y) (H y (eb j))) ^ 2 = ‖H y (G y)‖ ^ 2 := by
          rw [← sum_sq_coord (H y (G y))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← inner_eb_right]
          exact congrArg (· ^ 2) (coulombHess_isSymmetric q a y (G y) (eb j)).symm
        rw [← Finset.sum_div, hparseval]
        unfold katoVal
        have hgn : ‖G y‖ ≠ 0 := norm_ne_zero_iff.mpr hyU.2
        change _ - ‖H y (G y)‖ ^ 2 / ‖G y‖ ^ 3 =
          ((∑ j : Fin 3, ‖H y (eb j)‖ ^ 2) - ‖H y ((‖G y‖)⁻¹ • G y)‖ ^ 2) / ‖G y‖
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow, sub_div]
        congr 1
        field_simp [hgn]
      rw [h1, h2]
    · simp only [dW2, crossTerm, rhsFn, if_neg hyU, Finset.sum_const_zero, add_zero]
  have hlhs_int : Integrable lhsFn volume := by
    have hcs : HasCompactSupport lhsFn :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
        by_contra hnot
        apply hy
        by_cases hnp : y ∈ Set.range a
        · simp only [lhsFn, if_pos hnp]
        · have hnotcc : V y ∉ Set.Icc α β := fun h => hnot ⟨hnp, h⟩
          simp only [lhsFn, if_neg hnp, hφ2_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
    have hcont : Continuous lhsFn := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hyK : y ∈ K
      · have hy_np : y ∉ Set.range a := hyK.1
        have hc : ContinuousAt (fun z => φ2 (V z) * ‖G z‖ ^ 3) y :=
          (hφ2_cd.continuous.continuousAt.comp (contDiffAt_potential q a hy_np).continuousAt).mul
            (((contDiffAt_coulombGrad q a hy_np).continuousAt.norm).pow 3)
        refine hc.congr ?_
        filter_upwards [((Set.finite_range a).isClosed.isOpen_compl).mem_nhds hy_np] with z hz
        simp only [lhsFn, if_neg hz]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        symm
        by_cases hnp : z ∈ Set.range a
        · simp only [lhsFn, if_pos hnp]
        · have hnotcc : V z ∉ Set.Icc α β := fun h => hz ⟨hnp, h⟩
          simp only [lhsFn, if_neg hnp, hφ2_zero (V z) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hrhs_int : Integrable rhsFn volume := by
    have hcs : HasCompactSupport rhsFn :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
        by_contra hnot
        apply hy
        by_cases hU : y ∈ Ureg
        · have hnotcc : V y ∉ Set.Icc α β := fun h => hnot ⟨hU.1, h⟩
          simp only [rhsFn, if_pos hU, hφ_zero (V y) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
        · simp only [rhsFn, if_neg hU]
    have hcont : Continuous rhsFn := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hyK : y ∈ K
      · have hyU : y ∈ Ureg := hK_sub_Ureg hyK
        have hc : ContinuousAt (fun z => φ (V z) * katoVal q a z) y :=
          (hφ.continuous.continuousAt.comp (contDiffAt_potential q a hyU.1).continuousAt).mul
            (continuousAt_katoVal q a hyU.1 hyU.2)
        refine hc.congr ?_
        filter_upwards [hUreg_open.mem_nhds hyU] with z hz
        simp only [rhsFn, if_pos hz]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        symm
        by_cases hU : z ∈ Ureg
        · have hnotcc : V z ∉ Set.Icc α β := fun h => hz ⟨hU.1, h⟩
          simp only [rhsFn, if_pos hU, hφ_zero (V z) (fun h => hnotcc ⟨h.1.le, h.2.le⟩), zero_mul]
        · simp only [rhsFn, if_neg hU]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hcross_int : Integrable crossTerm volume := by
    have hsum1_int : Integrable (fun y => ∑ j : Fin 3, dW1 j y) volume :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
        (hdW1_cont j).integrable_of_hasCompactSupport (hdW1_cs j)
    have hsub : crossTerm = fun y => (∑ j : Fin 3, dW1 j y) - lhsFn y := by
      ext y; linarith [hsum1_eq y]
    rw [hsub]
    exact hsum1_int.sub hlhs_int
  have h1_int : (∫ y : E, lhsFn y) + (∫ y : E, crossTerm y) = 0 := by
    rw [← MeasureTheory.integral_add hlhs_int hcross_int]
    simpa only [← hsum1_eq] using hIBP1_sum
  have h2_int : (∫ y : E, crossTerm y) + (∫ y : E, rhsFn y) = 0 := by
    rw [← MeasureTheory.integral_add hcross_int hrhs_int]
    simpa only [← hsum2_eq] using hIBP2_sum
  change ∫ y : E, lhsFn y = ∫ y : E, rhsFn y
  linarith
private lemma distributional_identity {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (htotal : (∑ j, q j) ≠ 0)
    {c b α β : ℝ} (hcα : c < α) (hαβ : α < β) (hβb : β < b)
    (hreg : ∀ t ∈ Set.Ioo c b, t ≠ 0 ∧ t ∉ potential q a '' equilibria q a)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : tsupport φ ⊆ Set.Ioo α β) :
    let I (t : ℝ) := ∫ x : E, slabIntegrand q a t x
    let F := deriv (deriv I)
    ∫ t : ℝ, deriv F t * φ t =
      ∫ x : E, if x ∉ Set.range a ∧ coulombGrad q a x ≠ 0
        then φ (potential q a x) * katoVal q a x else 0 := by
  have hsign : 0 < α ∨ β < 0 := by
    by_contra hnot
    push Not at hnot
    have h0_mem : (0 : ℝ) ∈ Set.Ioo c b := ⟨lt_of_lt_of_le hcα hnot.1, lt_of_le_of_lt hnot.2 hβb⟩
    exact (hreg 0 h0_mem).1 rfl
  let I (t : ℝ) := ∫ x : E, slabIntegrand q a t x
  have hI3 : ContDiffOn ℝ 3 I (Set.Ioo c b) :=
    contDiffOn_three_slab_integral hn q a ha hq htotal hreg
  have h1d := ibp_1d_three I φ hcα hαβ hβb hI3 hφ hφ_supp
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) :=
    contDiffOn_univ.mp (hφ.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hφ2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) :=
    contDiffOn_univ.mp (hφ1.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hsupp2 : tsupport (deriv (deriv φ)) ⊆ Set.Ioo α β :=
    (tsupport_deriv_subset (f := deriv φ)).trans
      ((tsupport_deriv_subset (f := φ)).trans hφ_supp)
  have hfub := fubini_slab_deriv hn q a ha hq hαβ hsign (deriv (deriv φ))
    (hφ2.of_le (by simp)) hsupp2
  have h3d := distributional_ibp_3d hn q a ha hq hcα hαβ hβb hreg φ hφ hφ_supp
  dsimp only
  change ∫ t : ℝ, deriv (deriv (deriv I)) t * φ t = _
  linarith
private lemma deriv_F_nonneg {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → E)
    (ha : Function.Injective a) (hq : ∀ j, q j ≠ 0) (htotal : (∑ j, q j) ≠ 0)
    {c b : ℝ} (hreg : ∀ t ∈ Set.Ioo c b, t ≠ 0 ∧ t ∉ potential q a '' equilibria q a) :
    let I (t : ℝ) := ∫ x : E, slabIntegrand q a t x
    let F := deriv (deriv I)
    ∀ t ∈ Set.Ioo c b, 0 ≤ deriv F t := by
  intro I F t₀ ht₀
  by_contra hneg
  push Not at hneg
  have hI3 : ContDiffOn ℝ 3 I (Set.Ioo c b) :=
    contDiffOn_three_slab_integral hn q a ha hq htotal hreg
  have hI2 : ContDiffOn ℝ 2 (deriv I) (Set.Ioo c b) :=
    hI3.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F (Set.Ioo c b) :=
    hI2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdF_cont : ContinuousAt (deriv F) t₀ :=
    (hF1.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp) t₀ ht₀).continuousAt
      (isOpen_Ioo.mem_nhds ht₀)
  have hev_neg : ∀ᶠ t in 𝓝 t₀, deriv F t < 0 :=
    hdF_cont.eventually (isOpen_Iio.mem_nhds hneg)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff_ball.mp hev_neg
  let r : ℝ := min (r₁ / 2) (min ((t₀ - c) / 2) ((b - t₀) / 2))
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (lt_min (half_pos (sub_pos.mpr ht₀.1))
    (half_pos (sub_pos.mpr ht₀.2)))
  let φ : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr_pos, by linarith⟩
  let α : ℝ := t₀ - 3 * r / 2
  let β : ℝ := t₀ + 3 * r / 2
  have hcα : c < α := by
    have : r ≤ (t₀ - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [α]; linarith
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hβb : β < b := by
    have : r ≤ (b - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [β]; linarith
  have hφ_supp : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo α β := by
    rw [φ.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    exact ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩
  have hid := distributional_identity hn q a ha hq htotal hcα hαβ hβb hreg φ φ.contDiff hφ_supp
  have hrhs_nn : 0 ≤ ∫ x : E, if x ∉ Set.range a ∧ coulombGrad q a x ≠ 0
      then φ (potential q a x) * katoVal q a x else 0 := by
    refine MeasureTheory.integral_nonneg fun x => ?_
    split_ifs
    · exact mul_nonneg (φ.nonneg' _) (katoVal_nonneg q a x)
    · exact le_rfl
  have hneg_ball : ∀ t ∈ Metric.closedBall t₀ r, deriv F t < 0 := fun t ht =>
    hr₁ t (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      have : r ≤ r₁ / 2 := min_le_left _ _
      linarith)
  have hcomp_cb : IsCompact (Metric.closedBall t₀ (r / 2)) := isCompact_closedBall t₀ (r / 2)
  have hne_cb : (Metric.closedBall t₀ (r / 2)).Nonempty :=
    ⟨t₀, Metric.mem_closedBall_self (half_pos hr_pos).le⟩
  have hcont_cb : ContinuousOn (deriv F) (Metric.closedBall t₀ (r / 2)) := by
    refine (hF1.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono fun t ht => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    have h1 : r ≤ (t₀ - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r ≤ (b - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := hcomp_cb.exists_isMaxOn hne_cb hcont_cb
  have hm_neg : deriv F t_max < 0 := hneg_ball t_max (Metric.closedBall_subset_closedBall (by linarith) ht_max_mem)
  have hle_ind : ∀ t : ℝ, deriv F t * φ t ≤
      Set.indicator (Set.Icc (t₀ - r / 2) (t₀ + r / 2)) (fun _ => deriv F t_max) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (t₀ - r / 2) (t₀ + r / 2)
    · rw [Set.indicator_of_mem ht]
      have ht_cb : t ∈ Metric.closedBall t₀ (r / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
      rw [φ.one_of_mem_closedBall ht_cb, mul_one]
      exact ht_max ht_cb
    · rw [Set.indicator_of_notMem ht]
      by_cases htr : t ∈ Metric.closedBall t₀ r
      · exact mul_nonpos_of_nonpos_of_nonneg (hneg_ball t htr).le (φ.nonneg' t)
      · have h0 : φ t = 0 := by
          by_contra hne
          exact htr (by rw [← φ.tsupport_eq]; exact subset_tsupport _ hne)
        rw [h0, mul_zero]
  have hint_lhs : Integrable (fun t : ℝ => deriv F t * φ t) volume := by
    have hcs : HasCompactSupport (fun t : ℝ => deriv F t * φ t) :=
      φ.hasCompactSupport.mul_left
    have hcont : Continuous (fun t : ℝ => deriv F t * φ t) := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t ∈ Set.Ioo c b
      · exact ((hF1.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp) t ht).continuousAt
          (isOpen_Ioo.mem_nhds ht)).mul φ.continuous.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport (φ : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
        have hnot : t ∉ tsupport (φ : ℝ → ℝ) := fun h =>
          ht ⟨hcα.trans (hφ_supp h).1, (hφ_supp h).2.trans hβb⟩
        filter_upwards [hopen.mem_nhds hnot] with s hs
        have h0 : φ s = 0 := by by_contra hne; exact hs (subset_tsupport _ hne)
        simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_ind : Integrable (Set.indicator (Set.Icc (t₀ - r / 2) (t₀ + r / 2))
      (fun _ => deriv F t_max)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hlhs_le := MeasureTheory.integral_mono hint_lhs hint_ind hle_ind
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    MeasureTheory.Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul] at hlhs_le
  have hneg_prod : ((t₀ + r / 2) - (t₀ - r / 2)) * deriv F t_max < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hm_neg
  dsimp only [I, F] at hid
  linarith
theorem secant_dominates_local_slab :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn q a ha hq htotal hmorse _hdistinct
  dsimp only
  let V : E → ℝ := potential q a
  let I (t : ℝ) : ℝ := ∫ x : E, slabIntegrand q a t x
  let F : ℝ → ℝ := deriv (deriv I)
  let D (y : E) : ENNReal :=
    ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
      ‖fderiv ℝ V (y + t • eb j)‖)) 0)
  intro x hx
  have hx_np : x ∉ Set.range a := hx.1
  have hopen_np : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_np x hx_np
  have hdisj : Disjoint (Metric.ball x ρ) (Set.range a) :=
    Set.disjoint_left.mpr fun y hy => hρ_sub hy
  let c : ℝ := V x
  let Scrit : Set ℝ := insert 0 (V '' equilibria q a)
  have hScrit_fin : Scrit.Finite :=
    ((equilibria_finite hn q a ha hq htotal hmorse).image V).insert 0
  have hc_not : c ∉ Scrit \ {c} := fun h => h.2 rfl
  have hopen_c := (hScrit_fin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds hc_not
  obtain ⟨rb, hrb_pos, hrb_ball⟩ := Metric.mem_nhds_iff.mp hopen_c
  let b : ℝ := c + rb
  have hcb : c < b := by dsimp [b]; linarith
  have hreg : ∀ t ∈ Set.Ioo c b, t ≠ 0 ∧ t ∉ V '' equilibria q a := by
    intro t ht
    have ht_ball : t ∈ Metric.ball c rb := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      dsimp [b] at ht; linarith [ht.2]
    have ht_out : t ∉ Scrit := fun h => hrb_ball ht_ball ⟨h, ht.1.ne'⟩
    exact ⟨fun h => ht_out (Or.inl h), fun h => ht_out (Or.inr h)⟩
  have hI3 : ContDiffOn ℝ 3 I (Set.Ioo c b) :=
    contDiffOn_three_slab_integral hn q a ha hq htotal hreg
  have hI2 : ContDiffOn ℝ 2 (deriv I) (Set.Ioo c b) :=
    hI3.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F (Set.Ioo c b) :=
    hI2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdF_nn : ∀ t ∈ Set.Ioo c b, 0 ≤ deriv F t :=
    deriv_F_nonneg hn q a ha hq htotal hreg
  refine ⟨ρ, b, hρ_pos, hdisj, hcb, ?_⟩
  intro u v hcu huv hvb
  let S : Set E := Metric.ball x ρ ∩ {y : E | u < V y ∧ V y ≤ v}
  let δ₀ : ℝ := min ((v - u) / 2) ((b - v) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos (sub_pos.mpr huv)) (half_pos (sub_pos.mpr hvb))
  let δ : ℕ → ℝ := fun k => δ₀ / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => div_pos hδ₀_pos (by positivity)
  have hδ_le : ∀ k : ℕ, δ k ≤ δ₀ := fun k =>
    div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let cB : ℕ → ℝ := fun k => (u + δ k + v) / 2
  let bump (k : ℕ) : ContDiffBump (cB k) :=
    ⟨(v - u - δ k) / 2, (v - u + δ k / 2) / 2,
      by have := (hδ_le k).trans (min_le_left _ _); linarith,
      by have := hδ_pos k; linarith⟩
  let g (k : ℕ) (y : E) : ENNReal :=
    ENNReal.ofReal ((bump k : ℝ → ℝ) (V y) * katoVal q a y)
  have hS_reg : ∀ y ∈ S, y ∉ Set.range a ∧ coulombGrad q a y ≠ 0 := by
    intro y ⟨hy_ball, hy_slab⟩
    have hy_np : y ∉ Set.range a := Set.disjoint_left.mp hdisj hy_ball
    refine ⟨hy_np, fun hg0 => ?_⟩
    have hy_eq : y ∈ equilibria q a := ⟨hy_np, by rw [gradient_potential q a hy_np]; exact hg0⟩
    have hVy_oo : V y ∈ Set.Ioo c b := ⟨hcu.trans hy_slab.1, hy_slab.2.trans_lt hvb⟩
    exact (hreg (V y) hVy_oo).2 ⟨y, hy_eq, rfl⟩
  have hD_eq_kato : ∀ y ∈ S, D y = ENNReal.ofReal (katoVal q a y) := by
    intro y hyS
    obtain ⟨hy_np, hy_g⟩ := hS_reg y hyS
    dsimp only [D]
    congr 1
    exact kato_identity q a hy_np hy_g
  have hstep_k : ∀ k : ℕ,
      ∫⁻ y in S, g k y ≤ ENNReal.ofReal (F (v + δ k) - F u) := by
    intro k
    have hdk_pos : 0 < δ k := hδ_pos k
    have hdk_uv : δ k ≤ (v - u) / 2 := (hδ_le k).trans (min_le_left _ _)
    have hdk_vb : δ k ≤ (b - v) / 2 := (hδ_le k).trans (min_le_right _ _)
    have huvk : u < v + δ k := by linarith
    have hvkb : v + δ k < b := by linarith
    have hsupp_k : tsupport (bump k : ℝ → ℝ) ⊆ Set.Ioo u (v + δ k) := by
      rw [(bump k).tsupport_eq]
      intro t ht
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
      dsimp only [bump, cB] at ht
      exact ⟨by linarith, by linarith⟩
    have hid := distributional_identity hn q a ha hq htotal hcu huvk hvkb hreg
      (bump k) (bump k).contDiff hsupp_k
    have hsub_oo : Set.Icc u (v + δ k) ⊆ Set.Ioo c b := fun t ht =>
      ⟨lt_of_lt_of_le hcu ht.1, lt_of_le_of_lt ht.2 hvkb⟩
    have hF_diff : ∀ t ∈ Set.uIcc u (v + δ k), HasDerivAt F (deriv F t) t := fun t ht => by
      rw [Set.uIcc_of_le huvk.le] at ht
      exact ((hF1.differentiableOn (by simp) t (hsub_oo ht)).differentiableAt
        (isOpen_Ioo.mem_nhds (hsub_oo ht))).hasDerivAt
    have hdF_cont_cc : ContinuousOn (deriv F) (Set.uIcc u (v + δ k)) := by
      rw [Set.uIcc_of_le huvk.le]
      exact (hF1.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono hsub_oo
    have hftc : ∫ t in u..(v + δ k), deriv F t = F (v + δ k) - F u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_diff hdF_cont_cc.intervalIntegrable
    have hlhs_eq : ∫ t : ℝ, deriv F t * (bump k) t =
        ∫ t in u..(v + δ k), deriv F t * (bump k) t := by
      rw [intervalIntegral.integral_of_le huvk.le, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc u (v + δ k)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have h0 : (bump k) t = 0 := by
          by_contra hne
          have hm := hsupp_k (subset_tsupport _ hne)
          exact ht ⟨hm.1, hm.2.le⟩
        rw [h0, mul_zero]
    have hlhs_le : ∫ t : ℝ, deriv F t * (bump k) t ≤ F (v + δ k) - F u := by
      rw [hlhs_eq, ← hftc]
      have hprod_int : IntervalIntegrable (fun t => deriv F t * (bump k) t) volume u (v + δ k) :=
        (hdF_cont_cc.mul (bump k).continuous.continuousOn).intervalIntegrable
      refine intervalIntegral.integral_mono_on huvk.le hprod_int hdF_cont_cc.intervalIntegrable
        fun t ht => ?_
      have hnn : 0 ≤ deriv F t := hdF_nn t (hsub_oo ht)
      have hle1 : (bump k) t ≤ 1 := (bump k).le_one
      nlinarith
    let rhsK (y : E) : ℝ :=
      if y ∉ Set.range a ∧ coulombGrad q a y ≠ 0 then (bump k) (V y) * katoVal q a y else 0
    have hrhsK_nn : ∀ y : E, 0 ≤ rhsK y := fun y => by
      dsimp only [rhsK]; split_ifs
      · exact mul_nonneg ((bump k).nonneg' _) (katoVal_nonneg q a y)
      · exact le_rfl
    have hsign_k : 0 < u ∨ v + δ k < 0 := by
      by_contra hnot
      push Not at hnot
      have h0_mem : (0 : ℝ) ∈ Set.Ioo c b := ⟨lt_of_lt_of_le hcu hnot.1, lt_of_le_of_lt hnot.2 hvkb⟩
      exact (hreg 0 h0_mem).1 rfl
    have hK_comp : IsCompact {y : E | y ∉ Set.range a ∧ V y ∈ Set.Icc u (v + δ k)} :=
      compact_potential_slab hn q a ha hq huvk hsign_k
    have hrhsK_int : Integrable rhsK volume := by
      have hcs : HasCompactSupport rhsK :=
        HasCompactSupport.of_support_subset_isCompact hK_comp fun y hy => by
          by_contra hnot
          apply hy
          dsimp only [rhsK]
          split_ifs with hU
          · have hnotcc : V y ∉ Set.Icc u (v + δ k) := fun h => hnot ⟨hU.1, h⟩
            have h0 : (bump k) (V y) = 0 := by
              by_contra hne
              have hm := hsupp_k (subset_tsupport _ hne)
              exact hnotcc ⟨hm.1.le, hm.2.le⟩
            rw [h0, zero_mul]
          · rfl
      have hcont : Continuous rhsK := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hyK : y ∈ {z : E | z ∉ Set.range a ∧ V z ∈ Set.Icc u (v + δ k)}
        · have hyU : y ∉ Set.range a ∧ coulombGrad q a y ≠ 0 := by
            refine ⟨hyK.1, fun hg0 => ?_⟩
            have hy_eq : y ∈ equilibria q a := ⟨hyK.1, by rw [gradient_potential q a hyK.1]; exact hg0⟩
            exact (hreg (V y) (hsub_oo hyK.2)).2 ⟨y, hy_eq, rfl⟩
          have hU_open : IsOpen {z : E | z ∉ Set.range a ∧ coulombGrad q a z ≠ 0} := by
            rw [isOpen_iff_mem_nhds]
            intro z ⟨hz1, hz2⟩
            filter_upwards [hopen_np.mem_nhds hz1,
              (contDiffAt_coulombGrad q a hz1).continuousAt.eventually (isOpen_ne.mem_nhds hz2)] with w hw1 hw2
            exact ⟨hw1, hw2⟩
          have hc : ContinuousAt (fun z => (bump k) (V z) * katoVal q a z) y :=
            ((bump k).continuous.continuousAt.comp (contDiffAt_potential q a hyU.1).continuousAt).mul
              (continuousAt_katoVal q a hyU.1 hyU.2)
          refine hc.congr ?_
          filter_upwards [hU_open.mem_nhds hyU] with z hz
          simp only [rhsK, if_pos hz]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz
          symm
          dsimp only [rhsK]
          split_ifs with hU
          · have hnotcc : V z ∉ Set.Icc u (v + δ k) := fun h => hz ⟨hU.1, h⟩
            have h0 : (bump k) (V z) = 0 := by
              by_contra hne
              have hm := hsupp_k (subset_tsupport _ hne)
              exact hnotcc ⟨hm.1.le, hm.2.le⟩
            rw [h0, zero_mul]
          · rfl
      exact hcont.integrable_of_hasCompactSupport hcs
    have hlint_eq : ENNReal.ofReal (∫ y : E, rhsK y) = ∫⁻ y : E, ENNReal.ofReal (rhsK y) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrhsK_int (Filter.Eventually.of_forall hrhsK_nn)
    have hS_le : ∫⁻ y in S, g k y ≤ ∫⁻ y : E, ENNReal.ofReal (rhsK y) := by
      have h1 : ∫⁻ y in S, g k y = ∫⁻ y in S, ENNReal.ofReal (rhsK y) := by
        refine MeasureTheory.setLIntegral_congr_fun ?_ (fun y hy => ?_)
        · have hV_meas : Measurable V := by unfold V potential; fun_prop
          exact Metric.isOpen_ball.measurableSet.inter
            ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
        · simp only [g, rhsK, if_pos (hS_reg y hy)]
      rw [h1]
      exact MeasureTheory.setLIntegral_le_lintegral S _
    calc ∫⁻ y in S, g k y
        ≤ ∫⁻ y : E, ENNReal.ofReal (rhsK y) := hS_le
      _ = ENNReal.ofReal (∫ y : E, rhsK y) := hlint_eq.symm
      _ = ENNReal.ofReal (∫ t : ℝ, deriv F t * (bump k) t) := by
          dsimp only [I, F] at hid
          rw [← hid]
      _ ≤ ENNReal.ofReal (F (v + δ k) - F u) := ENNReal.ofReal_le_ofReal hlhs_le
  have hS_meas : MeasurableSet S := by
    have hV_meas : Measurable V := by unfold V potential; fun_prop
    exact Metric.isOpen_ball.measurableSet.inter
      ((measurableSet_lt measurable_const hV_meas).inter (measurableSet_le hV_meas measurable_const))
  have hg_aemeas : ∀ k : ℕ, AEMeasurable (g k) (volume.restrict S) := by
    intro k
    have hV_meas : Measurable V := by unfold V potential; fun_prop
    have hcg_meas : Measurable (coulombGrad q a) := by unfold coulombGrad gradTerm; fun_prop
    have hch_meas : ∀ w : E, Measurable (fun y : E => coulombHess q a y w) := by
      intro w
      have heq_w : (fun y : E => coulombHess q a y w) = fun y =>
          ∑ k : Fin n, q k • (((3 / ‖y - a k‖ ^ 5) * inner ℝ (y - a k) w) • (y - a k) -
            (‖y - a k‖ ^ 3)⁻¹ • w) := by
        funext y
        simp only [coulombHess, hessTerm, FunLike.coe_sum, FunLike.coe_smul,
          FunLike.coe_sub, ContinuousLinearMap.coe_id', Finset.sum_apply,
          Pi.smul_apply, Pi.sub_apply, id_eq, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, smul_smul]
      rw [heq_w]
      refine Finset.measurable_sum Finset.univ fun k _ => ?_
      have hsub : Measurable (fun y : E => y - a k) := measurable_id.sub measurable_const
      have hnorm : Measurable (fun y : E => ‖y - a k‖) := hsub.norm
      have hinn : Measurable (fun y : E => inner ℝ (y - a k) w) := by
        have : (fun y : E => inner ℝ (y - a k) w) = fun y => innerSL ℝ w (y - a k) := by
          funext y; simp [real_inner_comm]
        rw [this]
        exact (innerSL ℝ w).continuous.measurable.comp hsub
      have h1 : Measurable (fun y : E => ((3 / ‖y - a k‖ ^ 5) * inner ℝ (y - a k) w) • (y - a k)) :=
        ((measurable_const.div (hnorm.pow_const 5)).mul hinn).smul hsub
      have h2 : Measurable (fun y : E => (‖y - a k‖ ^ 3)⁻¹ • w) :=
        ((hnorm.pow_const 3).inv).smul measurable_const
      exact (h1.sub h2).const_smul (q k)
    have hkato_meas : Measurable (katoVal q a) := by
      unfold katoVal
      have h1 : Measurable (fun y : E => ∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) :=
        Finset.measurable_sum Finset.univ fun j _ => (hch_meas (eb j)).norm.pow_const 2
      have h2 : Measurable (fun y : E =>
          ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2) := by
        have heq_pt : ∀ y : E, coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y) =
            ∑ j : Fin 3, (((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y).ofLp j) •
              coulombHess q a y (eb j) := by
          intro y
          conv_lhs => rw [← sum_coord_smul_eb ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [map_smul]
        simp_rw [heq_pt]
        have hsum : Measurable (fun y : E => ∑ j : Fin 3,
            (((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y).ofLp j) • coulombHess q a y (eb j)) := by
          refine Finset.measurable_sum Finset.univ fun j _ => ?_
          have hcoord : Measurable (fun y : E =>
              ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y).ofLp j) := by
            have : (fun y : E => ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y).ofLp j) =
                fun y => innerSL ℝ (eb j) ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y) := by
              ext y; simp [inner_eb_left]
            rw [this]
            exact (innerSL ℝ (eb j)).continuous.measurable.comp ((hcg_meas.norm.inv).smul hcg_meas)
          exact hcoord.smul (hch_meas (eb j))
        exact hsum.norm.pow_const 2
      exact (h1.sub h2).div hcg_meas.norm
    exact (ENNReal.measurable_ofReal.comp
      (((bump k).continuous.measurable.comp hV_meas).mul hkato_meas)).aemeasurable
  have hpointwise : ∀ y ∈ S, D y ≤ Filter.liminf (fun k => g k y) Filter.atTop := by
    intro y hyS
    rw [hD_eq_kato y hyS]
    have hVy_gt : 0 < V y - u := sub_pos.mpr hyS.2.1
    have hev_eq : ∀ᶠ k : ℕ in Filter.atTop, g k y = ENNReal.ofReal (katoVal q a y) := by
      have htend : Filter.Tendsto δ Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      filter_upwards [htend.eventually (Iio_mem_nhds hVy_gt)] with k hk
      have hcb_mem : V y ∈ Metric.closedBall (cB k) (bump k).rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp only [bump, cB]
        have hlt : δ k < V y - u := Set.mem_Iio.mp hk
        exact ⟨by linarith, by linarith [hyS.2.2]⟩
      simp only [g, (bump k).one_of_mem_closedBall hcb_mem, one_mul]
    exact le_of_eq (Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev_eq.mono fun k h => h.symm))).symm
  have hD_le_liminf : ∫⁻ y in S, D y ≤
      ∫⁻ y in S, Filter.liminf (fun k => g k y) Filter.atTop := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hS_meas] with y hy
    exact hpointwise y hy
  have hfatou : ∫⁻ y in S, Filter.liminf (fun k => g k y) Filter.atTop ≤
      Filter.liminf (fun k => ∫⁻ y in S, g k y) Filter.atTop :=
    MeasureTheory.lintegral_liminf_le' hg_aemeas
  have hlim_le : Filter.liminf (fun k => ∫⁻ y in S, g k y) Filter.atTop ≤
      ENNReal.ofReal (F v - F u) := by
    have hδ_tend : Filter.Tendsto δ Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hF_cont_v : ContinuousAt F v :=
      (hF1.continuousOn v ⟨hcu.trans huv, hvb⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hcu.trans huv, hvb⟩)
    have htend_rhs : Filter.Tendsto (fun k => ENNReal.ofReal (F (v + δ k) - F u))
        Filter.atTop (𝓝 (ENNReal.ofReal (F v - F u))) := by
      have hv_tend : Filter.Tendsto (fun k => v + δ k) Filter.atTop (𝓝 v) := by
        simpa using tendsto_const_nhds.add hδ_tend
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((hF_cont_v.tendsto.comp hv_tend).sub tendsto_const_nhds)
    rw [← htend_rhs.liminf_eq]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hstep_k)
  exact (hD_le_liminf.trans hfatou).trans hlim_le
end MaxwellSecantPush
theorem sub_H1_db901c11 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H1 :=
  MaxwellSecantPush.secant_dominates_local_slab
end
section
namespace MaxwellLocalKato
open Arxiv.«2607.27197» MeasureTheory Set Filter
open scoped BigOperators Topology Gradient
abbrev E := EuclideanSpace ℝ (Fin 3)
private noncomputable def eb (j : Fin 3) : E :=
  EuclideanSpace.single j (1 : ℝ)
private lemma inner_eb_right (v : E) (j : Fin 3) : inner ℝ v (eb j) = v.ofLp j := by
  simp [eb, EuclideanSpace.inner_single_right]
private lemma inner_eb_left (v : E) (j : Fin 3) : inner ℝ (eb j) v = v.ofLp j := by
  rw [real_inner_comm, inner_eb_right]
private lemma sum_sq_coord (v : E) : ∑ j : Fin 3, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
private lemma sum_coord_smul_eb (v : E) : ∑ j : Fin 3, (v.ofLp j) • eb j = v := by
  ext i
  simp [eb, Pi.single_apply]
private lemma norm_eb (j : Fin 3) : ‖eb j‖ = 1 := by
  simp [eb]
private noncomputable def gradTerm (p y : E) : E :=
  -(‖y - p‖ ^ 3)⁻¹ • (y - p)
private noncomputable def hessTerm (p y : E) : E →L[ℝ] E :=
  (3 / ‖y - p‖ ^ 5) • ((innerSL ℝ (y - p)).smulRight (y - p)) -
    (‖y - p‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E
private noncomputable def coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ k, q k • gradTerm (a k) y
private noncomputable def coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E →L[ℝ] E :=
  ∑ k, q k • hessTerm (a k) y
private lemma hasFDerivAt_norm_sq_sub (p y : E) :
    HasFDerivAt (fun z : E => ‖z - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - p)) y := by
  have h1 : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  refine h1.norm_sq.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_id, two_smul, add_apply]
private lemma hasDerivAt_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma hasDerivAt_rpow_neg_three_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (-(3 / 2 : ℝ) * s ^ (-(5 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma hasDerivAt_rpow_neg_five_halves {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t ^ (-(5 / 2 : ℝ))) (-(5 / 2 : ℝ) * s ^ (-(7 / 2 : ℝ))) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hs.ne')
  convert h using 2
  norm_num
private lemma sq_rpow_neg_half {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
  exact Real.rpow_neg_one r
private lemma sq_rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma sq_rpow_neg_five_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(5 / 2 : ℝ)) = (r ^ 5)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma sq_rpow_neg_seven_halves {r : ℝ} (hr : 0 < r) :
    (r ^ 2) ^ (-(7 / 2 : ℝ)) = (r ^ 7)⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
  norm_num
private lemma hasFDerivAt_inv_dist {p y : E} (h : y ≠ p) :
    HasFDerivAt (fun z : E => (dist z p)⁻¹) (innerSL ℝ (gradTerm p y)) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (hasDerivAt_rpow_neg_half hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have heq : (fun z : E => (dist z p)⁻¹) =ᶠ[𝓝 y] (fun z : E => (‖z - p‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [dist_eq_norm, sq_rpow_neg_half hzpos]
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gradTerm, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  rw [sq_rpow_neg_three_halves hpos]
  ring
private lemma hasFDerivAt_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (potential q a) (innerSL ℝ (coulombGrad q a y)) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum : HasFDerivAt (fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹)
      (∑ k : Fin n, q k • innerSL ℝ (gradTerm (a k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_inv_dist (hne k)).const_mul (q k)
  have hpot : potential q a = fun z : E => ∑ k : Fin n, q k * (dist z (a k))⁻¹ := by
    ext z; simp [potential, div_eq_mul_inv]
  rw [hpot]
  refine hsum.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [coulombGrad]
private lemma fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    fderiv ℝ (potential q a) y = innerSL ℝ (coulombGrad q a y) :=
  (hasFDerivAt_potential q a hy).fderiv
private lemma norm_fderiv_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ‖fderiv ℝ (potential q a) y‖ = ‖coulombGrad q a y‖ := by
  rw [fderiv_potential q a hy]
  exact LinearIsometry.norm_map (InnerProductSpace.toDual ℝ E).toLinearIsometry _
private lemma gradient_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∇ (potential q a) y = coulombGrad q a y := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_potential q a hy]
  rfl
private lemma hasFDerivAt_gradTerm {p y : E} (h : y ≠ p) :
    HasFDerivAt (gradTerm p) (hessTerm p y) y := by
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp : HasFDerivAt (fun z : E => (‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p))) y := by
    simpa [Function.comp_def] using
      (hasDerivAt_rpow_neg_three_halves hsq).comp_hasFDerivAt y (hasFDerivAt_norm_sq_sub p y)
  have hscalar : HasFDerivAt (fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))))
      (-((-(3 / 2 : ℝ) * (‖y - p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((2 : ℝ) • innerSL ℝ (y - p)))) y :=
    hcomp.fun_neg
  have hvec : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const p
  have hsmul := hscalar.fun_smul hvec
  have heq : gradTerm p =ᶠ[𝓝 y] fun z : E => -((‖z - p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • (z - p) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    have hzpos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    simp only [gradTerm, sq_rpow_neg_three_halves hzpos]
  refine (hsmul.congr_of_eventuallyEq heq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
    FunLike.coe_add, FunLike.coe_neg, ContinuousLinearMap.coe_id',
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [sq_rpow_neg_three_halves hpos, sq_rpow_neg_five_halves hpos]
  simp only [neg_smul, smul_eq_mul, neg_mul, neg_neg, sub_eq_add_neg]
  rw [add_comm]
  congr 1
  rw [← smul_assoc]
  congr 1
  simp only [smul_eq_mul]
  ring
private lemma hasFDerivAt_coulombGrad {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    HasFDerivAt (coulombGrad q a) (coulombHess q a y) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  exact HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_gradTerm (hne k)).const_smul (q k)
private lemma continuousAt_coulombHess {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ContinuousAt (coulombHess q a) y := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hhess : ∀ k : Fin n, ContinuousAt (hessTerm (a k)) y := by
    intro k
    unfold hessTerm
    have hsub : ContinuousAt (fun z : E => z - a k) y := continuousAt_id.sub continuousAt_const
    have hnorm : ContinuousAt (fun z : E => ‖z - a k‖) y := hsub.norm
    have hnz : ‖y - a k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k))
    have h1 : ContinuousAt (fun z : E => 3 / ‖z - a k‖ ^ 5) y :=
      continuousAt_const.div (hnorm.pow 5) (pow_ne_zero 5 hnz)
    have h2 : ContinuousAt (fun z : E => (innerSL ℝ (z - a k)).smulRight (z - a k)) y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      set v : E := y - a k
      set δ₀ : ℝ := min 1 (ε / (2 * ‖v‖ + 2))
      have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (div_pos hε (by linarith only [norm_nonneg v]))
      refine ⟨δ₀, hδ₀, fun z hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      set u : E := z - a k
      have huv : u - v = z - y := by dsimp [u, v]; abel
      have hu_le : ‖u‖ ≤ ‖v‖ + 1 := by
        have h1 : ‖z - y‖ < 1 := hz.trans_le (min_le_left _ _)
        calc ‖u‖ = ‖(u - v) + v‖ := by congr 1; abel
          _ ≤ ‖u - v‖ + ‖v‖ := norm_add_le _ _
          _ = ‖z - y‖ + ‖v‖ := by rw [huv]
          _ ≤ ‖v‖ + 1 := by linarith only [h1]
      have hop : ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖ ≤
          (‖u‖ + ‖v‖) * ‖z - y‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        have hde : ((innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v) w =
            inner ℝ u w • (u - v) + inner ℝ (u - v) w • v := by
          simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, smul_sub, inner_sub_left, sub_smul]
          abel
        rw [hde]
        calc ‖inner ℝ u w • (u - v) + inner ℝ (u - v) w • v‖
            ≤ ‖inner ℝ u w • (u - v)‖ + ‖inner ℝ (u - v) w • v‖ := norm_add_le _ _
          _ = |inner ℝ u w| * ‖u - v‖ + |inner ℝ (u - v) w| * ‖v‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ (‖u‖ * ‖w‖) * ‖u - v‖ + (‖u - v‖ * ‖w‖) * ‖v‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (u - v) w) (norm_nonneg _))
          _ = (‖u‖ + ‖v‖) * ‖z - y‖ * ‖w‖ := by rw [huv]; ring
      have hsum_le : ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith only [hu_le]
      have hlt : ‖z - y‖ < ε / (2 * ‖v‖ + 2) := hz.trans_le (min_le_right _ _)
      have hpos : 0 < 2 * ‖v‖ + 2 := by linarith only [norm_nonneg v]
      have hmul : (2 * ‖v‖ + 2) * ‖z - y‖ < ε := by
        have := (lt_div_iff₀ hpos).mp hlt
        linarith only [this]
      calc ‖(innerSL ℝ u).smulRight u - (innerSL ℝ v).smulRight v‖
          ≤ (‖u‖ + ‖v‖) * ‖z - y‖ := hop
        _ ≤ (2 * ‖v‖ + 2) * ‖z - y‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hsum_le]) (norm_nonneg _)
        _ < ε := hmul
    have h3 : ContinuousAt (fun z : E => (‖z - a k‖ ^ 3)⁻¹) y :=
      (hnorm.pow 3).inv₀ (pow_ne_zero 3 hnz)
    exact (h1.smul h2).sub (h3.smul continuousAt_const)
  have hsum : ∀ s : Finset (Fin n),
      ContinuousAt (fun z : E => ∑ k ∈ s, q k • hessTerm (a k) z) y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons k s _ ih =>
      simp_rw [Finset.sum_cons]
      exact ((hhess k).const_smul (q k)).add ih
  exact hsum Finset.univ
private lemma coulombHess_isSymmetric {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    (coulombHess q a y).toLinearMap.IsSymmetric := by
  intro v w
  simp only [coulombHess, ContinuousLinearMap.coe_coe, FunLike.coe_sum,
    FunLike.coe_smul, hessTerm, FunLike.coe_sub,
    ContinuousLinearMap.coe_id', Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_comm v y, real_inner_comm v (a k)]
  ring
private lemma coulombHess_trace_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) :
    ∑ j : Fin 3, inner ℝ (coulombHess q a y (eb j)) (eb j) = 0 := by
  have hne : ∀ k : Fin n, ‖y - a k‖ ≠ 0 := fun k =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hk => hy ⟨k, hk.symm⟩)
  simp only [coulombHess, FunLike.coe_sum, FunLike.coe_smul,
    hessTerm, FunLike.coe_sub, ContinuousLinearMap.coe_id',
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_smul_left,
    inner_sub_left, RCLike.conj_to_real, inner_eb_right, real_inner_self_eq_norm_sq,
    norm_eb, one_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ∑ i : Fin 3, (y.ofLp i - (a k).ofLp i) * (y.ofLp i - (a k).ofLp i) =
      ‖y - a k‖ ^ 2 := by
    simpa only [sq, PiLp.sub_apply] using sum_sq_coord (y - a k)
  rw [hsq]
  have hk := hne k
  field_simp [hk]
  ring
private lemma iteratedFDeriv_two_potential {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (v w : E) :
    iteratedFDeriv ℝ 2 (potential q a) y ![v, w] = inner ℝ (coulombHess q a y v) w := by
  rw [iteratedFDeriv_two_apply]
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have heq : fderiv ℝ (potential q a) =ᶠ[𝓝 y] fun z => innerSL ℝ (coulombGrad q a z) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact fderiv_potential q a hz
  have hcomp : HasFDerivAt (fun z => innerSL ℝ (coulombGrad q a z))
      ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp (coulombHess q a y)) y :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.hasFDerivAt.comp y
      (hasFDerivAt_coulombGrad q a hy)
  have hf := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [hf]
  simp
private lemma hasDerivAt_gradTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => gradTerm p (y + s • eb j))
        (hessTerm p (y + t • eb j) (eb j)) t := by
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
    hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
  filter_upwards [hmem] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_gradTerm ht).comp_hasDerivAt t hline
private lemma hasDerivAt_hessTerm_line {p y : E} (h : y ≠ p) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => hessTerm p (y + t • eb j) (eb j))
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) 0 := by
  set z : E := y - p with hz_def
  have hz : z ≠ 0 := sub_ne_zero.mpr h
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hr
  have hev : (fun t : ℝ => hessTerm p (y + t • eb j) (eb j)) =ᶠ[𝓝 0]
      fun t : ℝ =>
        (3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t)) •
            (z + t • eb j) -
          ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ))) • eb j := by
    have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • eb j ≠ p :=
      hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h))
    filter_upwards [hmem] with t ht
    have htpos : 0 < ‖y + t • eb j - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
    have heq1 : y + t • eb j - p = z + t • eb j := by dsimp [z]; abel
    have hnormsq : ‖y + t • eb j - p‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2 := by
      rw [heq1, norm_add_sq_real, norm_smul, norm_eb, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, inner_eb_right]
      ring
    have hinner : inner ℝ (y + t • eb j - p) (eb j) = z.ofLp j + t := by
      rw [heq1, inner_add_left, inner_eb_right, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eb]
      simp
    simp only [hessTerm, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.coe_id', Pi.sub_apply, Pi.smul_apply, id_eq,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [hinner, ← hnormsq, sq_rpow_neg_five_halves htpos, sq_rpow_neg_three_halves htpos,
      heq1, div_eq_mul_inv, smul_smul]
  have hpoly : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) (2 * z.ofLp j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 + 2 * z.ofLp j * t) (2 * z.ofLp j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.ofLp j)).const_add (‖z‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (0 : ℝ) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    simpa using h1.fun_add h2
  have hval0 : ‖z‖ ^ 2 + 2 * z.ofLp j * (0 : ℝ) + (0 : ℝ) ^ 2 = ‖z‖ ^ 2 := by ring
  have hpow5 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ)))
      (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(5 / 2 : ℝ)))
        (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_five_halves hsq
    exact houter.comp 0 hpoly
  have hpow3 : HasDerivAt (fun t : ℝ => (‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (2 * z.ofLp j)) 0 := by
    have houter : HasDerivAt (fun s : ℝ => s ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))) (‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) := by
      rw [hval0]; exact hasDerivAt_rpow_neg_three_halves hsq
    exact houter.comp 0 hpoly
  have hlin : HasDerivAt (fun t : ℝ => z.ofLp j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ofLp j)
  have hcoeff1 : HasDerivAt
      (fun t : ℝ => 3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * t + t ^ 2) ^ (-(5 / 2 : ℝ))) * (z.ofLp j + t))
      (3 * (-(5 / 2 : ℝ) * (‖z‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (2 * z.ofLp j)) * (z.ofLp j + 0) +
        3 * ((‖z‖ ^ 2 + 2 * z.ofLp j * 0 + 0 ^ 2) ^ (-(5 / 2 : ℝ))) * 1) 0 :=
    (hpow5.const_mul 3).fun_mul hlin
  have hvec : HasDerivAt (fun t : ℝ => z + t • eb j) (eb j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eb j)).const_add z
  have hfull := (hcoeff1.fun_smul hvec).fun_sub (hpow3.smul_const (eb j))
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [hval0, zero_smul, add_zero, sq_rpow_neg_seven_halves hr, sq_rpow_neg_five_halves hr]
  rw [sub_eq_add_neg, ← neg_smul]
  have hrear : ∀ (a b c : ℝ) (u v : E), a • v + b • u + c • v = b • u + (a + c) • v := by
    intro a b c u v; rw [add_smul]; abel
  rw [hrear]
  congr 1
  · congr 1; ring
  · congr 1; ring
private lemma sum_deriv_hessTerm_zero {p y : E} (h : y ≠ p) :
    ∑ j : Fin 3,
      ((-15 * (‖y - p‖ ^ 7)⁻¹ * ((y - p).ofLp j) ^ 2 + 3 * (‖y - p‖ ^ 5)⁻¹) • (y - p) +
        (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j) = 0 := by
  have hr : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have h1 : (∑ j : Fin 3, (-15 * (‖y - p‖ ^ 7)⁻¹ * (y - p).ofLp j ^ 2 +
      3 * (‖y - p‖ ^ 5)⁻¹)) = -(6 * (‖y - p‖ ^ 5)⁻¹) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_coord, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr]
    ring
  have h2 : ∑ j : Fin 3, (6 * (‖y - p‖ ^ 5)⁻¹ * (y - p).ofLp j) • eb j =
      (6 * (‖y - p‖ ^ 5)⁻¹) • (y - p) := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_coord_smul_eb]
  rw [h1, h2, neg_smul, neg_add_cancel]
private lemma hasDerivAt_coulombGrad_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => coulombGrad q a (y + s • eb j))
        (coulombHess q a (y + t • eb j) (eb j)) t := by
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hcont : Continuous (fun s : ℝ => y + s • eb j) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
  have hline : HasDerivAt (fun s : ℝ => y + s • eb j) (eb j) t := by
    simpa using ((hasDerivAt_id t).smul_const (eb j)).const_add y
  exact (hasFDerivAt_coulombGrad q a ht).comp_hasDerivAt t hline
private lemma hasDerivAt_coulombHess_line {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => coulombHess q a (y + t • eb j) (eb j))
      (∑ k : Fin n, q k •
        ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
          (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)) 0 := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
    (hasDerivAt_hessTerm_line (hne k) j).const_smul (q k)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp [coulombHess]
private lemma second_deriv_norm_curve {γ γ' : ℝ → E} {γ'' : E}
    (hγ : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' γ'' 0)
    (h0 : γ 0 ≠ 0) :
    deriv (deriv (fun t : ℝ => ‖γ t‖)) 0 =
      (inner ℝ (γ 0) γ'' + ‖γ' 0‖ ^ 2) / ‖γ 0‖ -
        (inner ℝ (γ 0) (γ' 0)) ^ 2 / ‖γ 0‖ ^ 3 := by
  have hdγ0 : HasDerivAt γ (γ' 0) 0 := hγ.self_of_nhds
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 0 :=
    hdγ0.continuousAt.eventually (isOpen_ne.mem_nhds h0)
  have h1ev : deriv (fun t : ℝ => ‖γ t‖) =ᶠ[𝓝 0]
      fun t => inner ℝ (γ t) (γ' t) / ‖γ t‖ := by
    filter_upwards [hγ, hne] with t hdt hnt
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t := by
      simpa [mul_comm, real_inner_comm] using hdt.norm_sq
    have hpos : 0 < ‖γ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnt)
    have hsqrt : HasDerivAt (fun s => Real.sqrt (‖γ s‖ ^ 2))
        ((2 * inner ℝ (γ t) (γ' t)) / (2 * Real.sqrt (‖γ t‖ ^ 2))) t :=
      hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq, hsqrt.deriv, Real.sqrt_sq (norm_nonneg _)]
    have hnt' : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hnt
    field_simp [hnt']
  rw [h1ev.deriv_eq]
  have hnum : HasDerivAt (fun t => inner ℝ (γ t) (γ' t))
      (inner ℝ (γ 0) γ'' + inner ℝ (γ' 0) (γ' 0)) 0 := by
    simpa [add_comm] using hdγ0.inner ℝ hγ'
  have hden : HasDerivAt (fun t => ‖γ t‖) (inner ℝ (γ 0) (γ' 0) / ‖γ 0‖) 0 := by
    have hnsq : HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ 0) (γ' 0)) 0 := by
      simpa [mul_comm, real_inner_comm] using hdγ0.norm_sq
    have hpos : 0 < ‖γ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hsqrt := hnsq.sqrt hpos.ne'
    have heq : (fun s => ‖γ s‖) = (fun s => Real.sqrt (‖γ s‖ ^ 2)) := by
      ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    refine hsqrt.congr_deriv ?_
    rw [Real.sqrt_sq (norm_nonneg _)]
    have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp [h0']
  have h0' : ‖γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hdiv := hnum.fun_div hden h0'
  rw [hdiv.deriv, real_inner_self_eq_norm_sq]
  field_simp [h0']
private lemma kato_identity {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {y : E} (hy : y ∉ Set.range a) (hg : coulombGrad q a y ≠ 0) :
    (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0) =
      ((∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) -
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2) /
          ‖coulombGrad q a y‖ := by
  have hne : ∀ k : Fin n, y ≠ a k := fun k hk => hy ⟨k, hk.symm⟩
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  let G2 : Fin 3 → E := fun j =>
    ∑ k : Fin n, q k •
      ((-15 * (‖y - a k‖ ^ 7)⁻¹ * ((y - a k).ofLp j) ^ 2 + 3 * (‖y - a k‖ ^ 5)⁻¹) • (y - a k) +
        (6 * (‖y - a k‖ ^ 5)⁻¹ * (y - a k).ofLp j) • eb j)
  have hG2_sum : ∑ j : Fin 3, G2 j = 0 := by
    simp only [G2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.smul_sum, sum_deriv_hessTerm_zero (hne k), smul_zero]
  have hterm : ∀ j : Fin 3,
      deriv (deriv (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖)) 0 =
        (inner ℝ (coulombGrad q a y) (G2 j) +
          ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ -
          (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 / ‖coulombGrad q a y‖ ^ 3 := by
    intro j
    have heq : (fun t : ℝ => ‖fderiv ℝ (potential q a) (y + t • eb j)‖) =ᶠ[𝓝 0]
        (fun t : ℝ => ‖coulombGrad q a (y + t • eb j)‖) := by
      have hcont : Continuous (fun t : ℝ => y + t • eb j) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds (by simpa using hy))] with t ht
      exact norm_fderiv_potential q a ht
    rw [heq.deriv.deriv_eq]
    have h0 : coulombGrad q a (y + (0 : ℝ) • eb j) ≠ 0 := by simpa using hg
    have hsec := second_deriv_norm_curve
      (hasDerivAt_coulombGrad_line q a hy j)
      (hasDerivAt_coulombHess_line q a hy j)
      h0
    simpa [G2] using hsec
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsum1 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (G2 j) +
        ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ =
      (∑ j : Fin 3, ‖coulombHess q a y (eb j)‖ ^ 2) / ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← inner_sum, hG2_sum, inner_zero_right, zero_add]
  have hsum2 :
      ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 /
          ‖coulombGrad q a y‖ ^ 3 =
        ‖coulombHess q a y ((‖coulombGrad q a y‖)⁻¹ • coulombGrad q a y)‖ ^ 2 /
          ‖coulombGrad q a y‖ := by
    rw [← Finset.sum_div]
    have hparseval :
        ∑ j : Fin 3, (inner ℝ (coulombGrad q a y) (coulombHess q a y (eb j))) ^ 2 =
          ‖coulombHess q a y (coulombGrad q a y)‖ ^ 2 := by
      rw [← sum_sq_coord (coulombHess q a y (coulombGrad q a y))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_eb_right]
      exact congrArg (· ^ 2) (coulombHess_isSymmetric q a y (coulombGrad q a y) (eb j)).symm
    rw [hparseval, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow]
    have hg' : ‖coulombGrad q a y‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp [hg']
  rw [hsum1, hsum2, sub_div]
private lemma finrank_E : Module.finrank ℝ E = 3 := by
  simp [E, finrank_euclideanSpace]
private lemma frobenius_orthonormal_eq (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin 3) ℝ E) :
    ∑ j : Fin 3, ‖T (eb j)‖ ^ 2 = ∑ i : Fin 3, ‖T (b i)‖ ^ 2 := by
  have expand_norm : ∀ v : E, ‖v‖ ^ 2 = ∑ j : Fin 3, (inner ℝ v (eb j)) ^ 2 := by
    intro v; simp_rw [inner_eb_right]; exact (sum_sq_coord v).symm
  have expand_b : ∀ v : E, ‖v‖ ^ 2 = ∑ i : Fin 3, (inner ℝ (b i) v) ^ 2 := by
    intro v
    have h := b.sum_sq_norm_inner_right v
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  calc ∑ j : Fin 3, ‖T (eb j)‖ ^ 2
      = ∑ j : Fin 3, ∑ i : Fin 3, (inner ℝ (b i) (T (eb j))) ^ 2 :=
        Finset.sum_congr rfl fun j _ => expand_b (T (eb j))
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (b i) (T (eb j))) ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (inner ℝ (T (b i)) (eb j)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs := hT (b i) (eb j)
        exact congrArg (· ^ 2) hs.symm
    _ = ∑ i : Fin 3, ‖T (b i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (expand_norm (T (b i))).symm
private lemma trace_eigenvalues_eq (T : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Fin 3 → ℝ) (heig : ∀ i, T (b i) = μ i • b i) :
    ∑ j : Fin 3, inner ℝ (T (eb j)) (eb j) = ∑ i : Fin 3, μ i := by
  have hterm : ∀ j : Fin 3,
      inner ℝ (T (eb j)) (eb j) = ∑ i : Fin 3, μ i * (inner ℝ (b i) (eb j)) ^ 2 := by
    intro j
    have hrepr : ∑ i : Fin 3, inner ℝ (b i) (eb j) • b i = eb j := b.sum_repr' (eb j)
    have hTeb : T (eb j) = ∑ i : Fin 3, (inner ℝ (b i) (eb j) * μ i) • b i := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig i, smul_smul]
    rw [hTeb, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have hnorm : ∑ j : Fin 3, (inner ℝ (b i) (eb j)) ^ 2 = 1 := by
    simp_rw [inner_eb_right]
    rw [sum_sq_coord, b.orthonormal.1 i, one_pow]
  rw [hnorm, mul_one]
private lemma spectral_gap_lower_bound (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin 3) ℝ E) (μ : Fin 3 → ℝ) (heig : ∀ i, T (b i) = μ i • b i)
    (u : E) (hu : ‖u‖ = 1) :
    2 * min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2)) ≤
      (∑ j : Fin 3, ‖T (eb j)‖ ^ 2) - ‖T u‖ ^ 2 := by
  set msq := min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2))
  have hmsq : ∀ i : Fin 3, msq ≤ (μ i) ^ 2 := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hfrob : ∑ j : Fin 3, ‖T (eb j)‖ ^ 2 = ∑ i : Fin 3, (μ i) ^ 2 := by
    rw [frobenius_orthonormal_eq T hT b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hcsum : ∑ i : Fin 3, (inner ℝ (b i) u) ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right u
    simpa [Real.norm_eq_abs, sq_abs, hu] using h
  have hTu : ‖T u‖ ^ 2 = ∑ i : Fin 3, (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2 := by
    have hrepr : ∑ i : Fin 3, inner ℝ (b i) u • b i = u := b.sum_repr' u
    have hTu_eq : T u = ∑ i : Fin 3, (inner ℝ (b i) u * μ i) • b i := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, heig i, smul_smul]
    have h := b.sum_sq_norm_inner_right (T u)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hTu_eq, inner_sum]
    have hinner : ∑ k : Fin 3, inner ℝ (b i) ((inner ℝ (b k) u * μ k) • b k) =
        inner ℝ (b i) u * μ i := by
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · intro k _ hki
        rw [inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [hfrob, hTu, ← Finset.sum_sub_distrib]
  have hle : ∑ i : Fin 3, (1 - (inner ℝ (b i) u) ^ 2) * msq ≤
      ∑ i : Fin 3, ((μ i) ^ 2 - (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hci : (inner ℝ (b i) u) ^ 2 ≤ 1 := by
      rw [← hcsum]
      exact Finset.single_le_sum (f := fun k : Fin 3 => (inner ℝ (b k) u) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ 1 - (inner ℝ (b i) u) ^ 2 := sub_nonneg.mpr hci
    calc (1 - (inner ℝ (b i) u) ^ 2) * msq
        ≤ (1 - (inner ℝ (b i) u) ^ 2) * (μ i) ^ 2 := mul_le_mul_of_nonneg_left (hmsq i) h1
      _ = (μ i) ^ 2 - (inner ℝ (b i) u) ^ 2 * (μ i) ^ 2 := by ring
  refine le_trans ?_ hle
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hcsum]
  norm_num
private lemma exists_pos_neg_third {μ : Fin 3 → ℝ} (hne : ∀ i, μ i ≠ 0)
    (hsum : ∑ i : Fin 3, μ i = 0) :
    ∃ (ip im i3 : Fin 3), ip ≠ im ∧ ip ≠ i3 ∧ im ≠ i3 ∧ 0 < μ ip ∧ μ im < 0 := by
  have h3 : μ 0 + μ 1 + μ 2 = 0 := by
    simpa [Fin.sum_univ_three] using hsum
  have hpos : ∃ ip : Fin 3, 0 < μ ip := by
    by_contra hall
    push Not at hall
    have hlt : ∀ i : Fin 3, μ i < 0 := fun i => lt_of_le_of_ne (hall i) (hne i)
    linarith [hlt 0, hlt 1, hlt 2]
  have hneg : ∃ im : Fin 3, μ im < 0 := by
    by_contra hall
    push Not at hall
    have hgt : ∀ i : Fin 3, 0 < μ i := fun i => lt_of_le_of_ne (hall i) (hne i).symm
    linarith [hgt 0, hgt 1, hgt 2]
  obtain ⟨ip, hip⟩ := hpos
  obtain ⟨im, him⟩ := hneg
  have hpm : ip ≠ im := fun h => by subst h; linarith
  have hex3 : ∃ i3 : Fin 3, i3 ≠ ip ∧ i3 ≠ im := by
    have hcard : ({ip, im} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
      rw [Finset.card_pair hpm, Finset.card_univ, Fintype.card_fin]
      norm_num
    obtain ⟨i3, -, hi3⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi3
    exact ⟨i3, hi3.1, hi3.2⟩
  obtain ⟨i3, h3p, h3m⟩ := hex3
  exact ⟨ip, im, i3, hpm, h3p.symm, h3m.symm, hip, him⟩
private lemma exists_null_frame (H₀ : E →L[ℝ] E) (b : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Fin 3 → ℝ) (heig : ∀ i, H₀ (b i) = μ i • b i)
    {ip im i3 : Fin 3} (hpm : ip ≠ im) (hp3 : ip ≠ i3) (hm3 : im ≠ i3)
    (hip : 0 < μ ip) (him : μ im < 0) :
    ∃ (α : ℝ) (Φ : E ≃ₗᵢ[ℝ] E), 0 < α ∧
      H₀ (Φ (eb 1)) = α • Φ (eb 0) ∧
      inner ℝ (H₀ (Φ (eb 1))) (Φ (eb 1)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 1))) (Φ (eb 2)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 2))) (Φ (eb 1)) = 0 ∧
      inner ℝ (H₀ (Φ (eb 2))) (Φ (eb 2)) = μ i3 := by
  set μp := μ ip
  set μm := μ im
  have hdenom : 0 < μp - μm := by linarith
  have hprod : 0 < -μp * μm := by nlinarith
  set α := Real.sqrt (-μp * μm)
  have hα : 0 < α := Real.sqrt_pos.mpr hprod
  have hα_sq : α ^ 2 = -μp * μm := Real.sq_sqrt hprod.le
  set cp := Real.sqrt (-μm / (μp - μm))
  set cm := Real.sqrt (μp / (μp - μm))
  have hcp_sq : cp ^ 2 = -μm / (μp - μm) := Real.sq_sqrt (div_nonneg (by linarith) hdenom.le)
  have hcm_sq : cm ^ 2 = μp / (μp - μm) := Real.sq_sqrt (div_nonneg hip.le hdenom.le)
  have hsum_sq : cp ^ 2 + cm ^ 2 = 1 := by
    rw [hcp_sq, hcm_sq]; field_simp [hdenom.ne']; ring
  have hnull_eq : μp * cp ^ 2 + μm * cm ^ 2 = 0 := by
    rw [hcp_sq, hcm_sq]; field_simp [hdenom.ne']; ring
  have hnorm_Hω_sq : (μp * cp) ^ 2 + (μm * cm) ^ 2 = α ^ 2 := by
    rw [mul_pow, mul_pow, hcp_sq, hcm_sq, hα_sq]; field_simp [hdenom.ne']; ring
  set ω₀ : E := cp • b ip + cm • b im
  set e₃ : E := b i3
  have hHω : H₀ ω₀ = (μp * cp) • b ip + (μm * cm) • b im := by
    simp only [ω₀, map_add, map_smul, heig, smul_smul]
    congr 1 <;> congr 1 <;> ring
  set v₀ : E := α⁻¹ • H₀ ω₀
  have hbip : inner ℝ (b ip) (b ip) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 ip, one_pow]
  have hbim : inner ℝ (b im) (b im) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 im, one_pow]
  have hbi3 : inner ℝ (b i3) (b i3) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i3, one_pow]
  have hpm0 : inner ℝ (b ip) (b im) = 0 := b.orthonormal.2 hpm
  have hmp0 : inner ℝ (b im) (b ip) = 0 := b.orthonormal.2 hpm.symm
  have hp30 : inner ℝ (b ip) (b i3) = 0 := b.orthonormal.2 hp3
  have hm30 : inner ℝ (b im) (b i3) = 0 := b.orthonormal.2 hm3
  have hωω : inner ℝ ω₀ ω₀ = 1 := by
    simp only [ω₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hsum_sq]
  have hHω_ω : inner ℝ (H₀ ω₀) ω₀ = 0 := by
    simp only [hHω, ω₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hnull_eq]
  have hHω_Hω : inner ℝ (H₀ ω₀) (H₀ ω₀) = α ^ 2 := by
    simp only [hHω, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hbip, hbim, hpm0, hmp0]
    nlinarith only [hnorm_Hω_sq]
  have hv₀v₀ : inner ℝ v₀ v₀ = 1 := by
    simp only [v₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hHω_Hω]
    field_simp [hα.ne']
  have hv₀ω : inner ℝ v₀ ω₀ = 0 := by
    simp only [v₀, inner_smul_left, RCLike.conj_to_real, hHω_ω, mul_zero]
  have hωv₀ : inner ℝ ω₀ v₀ = 0 := by rw [real_inner_comm, hv₀ω]
  have hHω_e3 : inner ℝ (H₀ ω₀) e₃ = 0 := by
    simp only [hHω, e₃, inner_add_left, inner_smul_left, RCLike.conj_to_real, hp30, hm30,
      mul_zero, add_zero]
  have hv₀e3 : inner ℝ v₀ e₃ = 0 := by
    simp only [v₀, inner_smul_left, RCLike.conj_to_real, hHω_e3, mul_zero]
  have he3v₀ : inner ℝ e₃ v₀ = 0 := by rw [real_inner_comm, hv₀e3]
  have hωe3 : inner ℝ ω₀ e₃ = 0 := by
    simp only [ω₀, e₃, inner_add_left, inner_smul_left, RCLike.conj_to_real, hp30, hm30,
      mul_zero, add_zero]
  have he3ω : inner ℝ e₃ ω₀ = 0 := by rw [real_inner_comm, hωe3]
  have he3e3 : inner ℝ e₃ e₃ = 1 := hbi3
  let L : E →ₗ[ℝ] E :=
    { toFun := fun t => t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃
      map_add' := fun s t => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c t => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hnormL : ∀ t : E, ‖L t‖ = ‖t‖ := by
    intro t
    have hsq : ‖L t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← sum_sq_coord t, Fin.sum_univ_three]
      change inner ℝ (t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃)
          (t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃) = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hv₀v₀, hωω, he3e3, hv₀ω, hωv₀, hv₀e3, he3v₀, hωe3, he3ω]
      ring
    nlinarith only [hsq, norm_nonneg (L t), norm_nonneg t]
  have hinjL : Function.Injective L := by
    intro s t hst
    have h0 : L (s - t) = 0 := by rw [map_sub, hst, sub_self]
    have hn : ‖s - t‖ = 0 := by rw [← hnormL (s - t), h0, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hsurjL : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinjL
  let Φ : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinjL, hsurjL⟩
      norm_map' := hnormL }
  have hΦ_apply : ∀ t : E, Φ t = t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃ :=
    fun _ => rfl
  have hΦ0 : Φ (eb 0) = v₀ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  have hΦ1 : Φ (eb 1) = ω₀ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  have hΦ2 : Φ (eb 2) = e₃ := by
    rw [hΦ_apply]
    simp [eb, EuclideanSpace.single]
  refine ⟨α, Φ, hα, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΦ0, hΦ1]
    simp only [v₀, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  · rw [hΦ1]; exact hHω_ω
  · rw [hΦ1, hΦ2]; exact hHω_e3
  · rw [hΦ1, hΦ2]
    simp only [e₃, heig i3, inner_smul_left, RCLike.conj_to_real, he3ω, mul_zero]
  · rw [hΦ2]
    simp only [e₃, heig i3, inner_smul_left, RCLike.conj_to_real, hbi3, mul_one]
private lemma grad_taylor_bound {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {r₁ ε₁ : ℝ} (_hε₁ : 0 ≤ ε₁)
    (hdisj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hgrad0 : coulombGrad q a x = 0)
    (hHbound : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    {w : E} (hw : ‖w‖ < r₁) :
    ‖coulombGrad q a (x + w) - coulombHess q a x w‖ ≤ ε₁ * ‖w‖ := by
  set H₀ := coulombHess q a x
  let f : ℝ → E := fun s => coulombGrad q a (x + s • w) - s • H₀ w
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ Metric.ball x r₁ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((coulombHess q a (x + s • w) - H₀) w) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hasFDerivAt_coulombGrad q a (hdisj (hball s hs))).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => t • H₀ w) (H₀ w) s := by
      simpa using (hasDerivAt_id s).smul_const (H₀ w)
    exact (h1.fun_sub h2).congr_deriv rfl
  have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(coulombHess q a (x + s • w) - H₀) w‖ ≤ ε₁ * ‖w‖ := by
    intro s hs
    calc ‖(coulombHess q a (x + s • w) - H₀) w‖
        ≤ ‖coulombHess q a (x + s • w) - H₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε₁ * ‖w‖ := mul_le_mul_of_nonneg_right (hHbound _ (hball s hs)) (norm_nonneg w)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => hnorm_deriv s hs)
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have hf0 : f 0 = 0 := by simp [f, hgrad0]
  have hf1 : f 1 = coulombGrad q a (x + w) - H₀ w := by simp [f]
  rw [hf1, hf0, sub_zero, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt
private lemma potential_taylor_bound {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {r₁ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hdisj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hgrad0 : coulombGrad q a x = 0)
    (hHbound : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    {w : E} (hw : ‖w‖ < r₁) :
    |potential q a (x + w) - potential q a x - (1 / 2 : ℝ) * inner ℝ (coulombHess q a x w) w| ≤
      ε₁ * ‖w‖ ^ 2 := by
  set H₀ := coulombHess q a x
  let φ : ℝ → ℝ := fun s =>
    potential q a (x + s • w) - potential q a x - (s ^ 2 / 2) * inner ℝ (H₀ w) w
  have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • w ∈ Metric.ball x r₁ := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have h1 := (hasFDerivAt_potential q a (hdisj (hball s hs))).comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) * inner ℝ (H₀ w) w)
        (s * inner ℝ (H₀ w) w) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
        refine ((hasDerivAt_pow 2 s).div_const 2).congr_deriv ?_
        norm_num
      simpa using hsq.mul_const (inner ℝ (H₀ w) w)
    refine ((h1.sub_const (potential q a x)).fun_sub h2).congr_deriv ?_
    simp only [innerSL_apply_apply, map_smul, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real]
  have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w‖ ≤ ε₁ * ‖w‖ ^ 2 := by
    intro s hs
    have hsw : ‖s • w‖ < r₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw
    have hg := grad_taylor_bound q a hε₁ hdisj hgrad0 hHbound hsw
    calc ‖inner ℝ (coulombGrad q a (x + s • w) - H₀ (s • w)) w‖
        ≤ ‖coulombGrad q a (x + s • w) - H₀ (s • w)‖ * ‖w‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε₁ * ‖s • w‖) * ‖w‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg w)
      _ ≤ (ε₁ * ‖w‖) * ‖w‖ := by
          have : ‖s • w‖ ≤ ‖w‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg w) hs.2
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hε₁) (norm_nonneg w)
      _ = ε₁ * ‖w‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt)
    (fun s hs => hnorm_deriv s hs)
    (convex_Icc (0 : ℝ) 1)
    (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = potential q a (x + w) - potential q a x -
      (1 / 2 : ℝ) * inner ℝ (H₀ w) w := by
    simp [φ]
  rw [hφ1, hφ0, sub_zero, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
  exact hmvt
private lemma kato_num_perturb {H₀ H' : E →L[ℝ] E} {ε₁ c₀ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₁_le : ε₁ ≤ 1)
    (hH : ‖H' - H₀‖ ≤ ε₁)
    (hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - ‖H₀ u‖ ^ 2)
    (hsmall : 4 * ε₁ * (2 * ‖H₀‖ + 1) ≤ c₀ / 2)
    {u : E} (hu : ‖u‖ = 1) :
    c₀ / 2 ≤ (∑ j : Fin 3, ‖H' (eb j)‖ ^ 2) - ‖H' u‖ ^ 2 := by
  have hdiff : ∀ v : E, ‖v‖ = 1 →
      |‖H' v‖ ^ 2 - ‖H₀ v‖ ^ 2| ≤ ε₁ * (2 * ‖H₀‖ + 1) := by
    intro v hv
    have h1 : |‖H' v‖ - ‖H₀ v‖| ≤ ε₁ := by
      calc |‖H' v‖ - ‖H₀ v‖|
          ≤ ‖H' v - H₀ v‖ := abs_norm_sub_norm_le _ _
        _ = ‖(H' - H₀) v‖ := rfl
        _ ≤ ‖H' - H₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε₁ * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right hH zero_le_one
        _ = ε₁ := mul_one ε₁
    have hH0v : ‖H₀ v‖ ≤ ‖H₀‖ := by
      simpa [hv] using ContinuousLinearMap.le_opNorm H₀ v
    have hH'v : ‖H' v‖ ≤ ‖H₀‖ + ε₁ := by
      linarith [(abs_le.mp h1).2]
    have hsum : ‖H' v‖ + ‖H₀ v‖ ≤ 2 * ‖H₀‖ + 1 := by linarith
    have heq : ‖H' v‖ ^ 2 - ‖H₀ v‖ ^ 2 = (‖H' v‖ - ‖H₀ v‖) * (‖H' v‖ + ‖H₀ v‖) := by ring
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul h1 hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) hε₁
  have hj : ∀ j : Fin 3, ‖H₀ (eb j)‖ ^ 2 - ε₁ * (2 * ‖H₀‖ + 1) ≤ ‖H' (eb j)‖ ^ 2 := by
    intro j
    linarith [(abs_le.mp (hdiff (eb j) (norm_eb j))).1]
  have hu' : ‖H' u‖ ^ 2 ≤ ‖H₀ u‖ ^ 2 + ε₁ * (2 * ‖H₀‖ + 1) := by
    linarith [(abs_le.mp (hdiff u hu)).2]
  have hsum_j : (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - 3 * (ε₁ * (2 * ‖H₀‖ + 1)) ≤
      ∑ j : Fin 3, ‖H' (eb j)‖ ^ 2 := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hj j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at h
    linarith
  linarith [hgap u hu]
private lemma norm_le_sum_abs_coords (t : E) :
    ‖t‖ ≤ |t.ofLp 0| + |t.ofLp 1| + |t.ofLp 2| := by
  have hsq : ‖t‖ ^ 2 ≤ (|t.ofLp 0| + |t.ofLp 1| + |t.ofLp 2|) ^ 2 := by
    rw [← sum_sq_coord t, Fin.sum_univ_three]
    have h0 : (t.ofLp 0) ^ 2 = |t.ofLp 0| ^ 2 := (sq_abs _).symm
    have h1 : (t.ofLp 1) ^ 2 = |t.ofLp 1| ^ 2 := (sq_abs _).symm
    have h2 : (t.ofLp 2) ^ 2 = |t.ofLp 2| ^ 2 := (sq_abs _).symm
    rw [h0, h1, h2]
    nlinarith only [abs_nonneg (t.ofLp 0), abs_nonneg (t.ofLp 1), abs_nonneg (t.ofLp 2)]
  nlinarith only [hsq, norm_nonneg t, abs_nonneg (t.ofLp 0), abs_nonneg (t.ofLp 1),
    abs_nonneg (t.ofLp 2)]
private lemma slice_measure_lower_bound {ψ : ℝ → ℝ} {L m_lo m_hi u v : ℝ}
    (hL : 0 < L) (hm_lo : 0 < m_lo) (hm_hi : 0 < m_hi) (huv : u < v)
    (hderiv : ∀ s ∈ Set.Icc (-L) L, ∃ d, HasDerivAt ψ d s ∧ m_lo ≤ d ∧ d ≤ m_hi)
    (hlo : ψ (-L) < u) (hhi : v < ψ L) :
    ENNReal.ofReal ((v - u) / m_hi) ≤
      volume {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} := by
  have hcont : ContinuousOn ψ (Set.Icc (-L) L) := fun s hs => by
    obtain ⟨d, hd, _, _⟩ := hderiv s hs
    exact hd.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn ψ (Set.Icc (-L) L) := by
    intro a ha b hb hab
    have hsub : Set.Icc a b ⊆ Set.Icc (-L) L :=
      Set.Icc_subset_Icc ha.1 hb.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
      (fun s => if hs : s ∈ Set.Icc (-L) L then (hderiv s hs).choose else 0)
      hab (hcont.mono hsub) (fun s hs => by
        have hs' : s ∈ Set.Icc (-L) L := hsub (Set.Ioo_subset_Icc_self hs)
        simp only [dif_pos hs']
        exact (hderiv s hs').choose_spec.1)
    have hc' : c ∈ Set.Icc (-L) L := hsub (Set.Ioo_subset_Icc_self hc)
    have hc_pos : 0 < (hderiv c hc').choose :=
      lt_of_lt_of_le hm_lo (hderiv c hc').choose_spec.2.1
    have hpos : 0 < (ψ b - ψ a) / (b - a) := by
      rw [← hslope, dif_pos hc']
      exact hc_pos
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith [(div_pos_iff_of_pos_right hba).mp hpos]
  have hu_mem : u ∈ Set.Icc (ψ (-L)) (ψ L) := ⟨hlo.le, (huv.trans hhi).le⟩
  have hv_mem : v ∈ Set.Icc (ψ (-L)) (ψ L) := ⟨(hlo.trans huv).le, hhi.le⟩
  obtain ⟨su, hsu, hψu⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hcont hu_mem
  obtain ⟨sv, hsv, hψv⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hcont hv_mem
  have hsu_lt_sv : su < sv := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hmono hsv hsu hlt
      linarith
  have hsub_slice : Set.Ioc su sv ⊆ {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} := by
    intro s hs
    have hs_mem : s ∈ Set.Icc (-L) L := ⟨hsu.1.trans hs.1.le, hs.2.trans hsv.2⟩
    refine ⟨hs_mem, ?_, ?_⟩
    · rw [← hψu]; exact hmono hsu hs_mem hs.1
    · rw [← hψv]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hmono hs_mem hsv hlt).le
  have hsub_uv : Set.Icc su sv ⊆ Set.Icc (-L) L := Set.Icc_subset_Icc hsu.1 hsv.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun s => if hs : s ∈ Set.Icc (-L) L then (hderiv s hs).choose else 0)
    hsu_lt_sv (hcont.mono hsub_uv) (fun s hs => by
      have hs' : s ∈ Set.Icc (-L) L := hsub_uv (Set.Ioo_subset_Icc_self hs)
      simp only [dif_pos hs']
      exact (hderiv s hs').choose_spec.1)
  have hc' : c ∈ Set.Icc (-L) L := hsub_uv (Set.Ioo_subset_Icc_self hc)
  have hslope_le : (v - u) / (sv - su) ≤ m_hi := by
    rw [← hψv, ← hψu, ← hslope, dif_pos hc']
    exact (hderiv c hc').choose_spec.2.2
  have hdiff : (v - u) / m_hi ≤ sv - su := by
    have hpos : 0 < sv - su := sub_pos.mpr hsu_lt_sv
    have h1 : v - u ≤ m_hi * (sv - su) := (div_le_iff₀ hpos).mp hslope_le
    exact (div_le_iff₀ hm_hi).mpr (by linarith)
  calc ENNReal.ofReal ((v - u) / m_hi)
      ≤ ENNReal.ofReal (sv - su) := ENNReal.ofReal_le_ofReal hdiff
    _ = volume (Set.Ioc su sv) := (Real.volume_Ioc (a := su) (b := sv)).symm
    _ ≤ volume {s : ℝ | s ∈ Set.Icc (-L) L ∧ u < ψ s ∧ ψ s ≤ v} :=
        measure_mono hsub_slice
private noncomputable def coordEquiv : E ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow))
private lemma measurePreserving_coordEquiv :
    MeasurePreserving coordEquiv volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)
private lemma coordEquiv_apply (t : E) :
    coordEquiv t = (t.ofLp 0, (t.ofLp 1, t.ofLp 2)) := rfl
private lemma coordEquiv_symm_apply (s t₁ t₂ : ℝ) :
    coordEquiv.symm (s, (t₁, t₂)) = WithLp.toLp 2 ![s, t₁, t₂] := by
  apply coordEquiv.injective
  rw [coordEquiv.apply_symm_apply, coordEquiv_apply]
  simp
private lemma volume_box_slice_lower_bound {S : Set E} (hS : MeasurableSet S)
    {a₁ b₁ a₂ b₂ c : ℝ} (hab₁ : a₁ ≤ b₁) (_hab₂ : a₂ ≤ b₂) (hc : 0 ≤ c)
    (hslice : ∀ t₁ ∈ Set.Icc a₁ b₁, ∀ t₂ ∈ Set.Icc a₂ b₂,
      ENNReal.ofReal c ≤ volume {s : ℝ | WithLp.toLp 2 ![s, t₁, t₂] ∈ S}) :
    ENNReal.ofReal (c * (b₁ - a₁) * (b₂ - a₂)) ≤ volume S := by
  let T : Set (ℝ × (ℝ × ℝ)) := coordEquiv.symm ⁻¹' S
  have hT : MeasurableSet T := coordEquiv.symm.measurable hS
  have hvolS : volume S = (volume.prod (volume.prod volume)) T := by
    have hpre : coordEquiv ⁻¹' T = S := by
      ext t; simp [T]
    rw [← hpre, measurePreserving_coordEquiv.measure_preimage hT.nullMeasurableSet]
  rw [hvolS, MeasureTheory.Measure.prod_apply_symm hT]
  let B : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hBmeas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hge : ∫⁻ _ in B, ENNReal.ofReal c ≤
      ∫⁻ p : ℝ × ℝ, volume ((fun s => (s, p)) ⁻¹' T) := by
    refine le_trans ?_ (setLIntegral_le_lintegral B _)
    refine setLIntegral_mono' hBmeas fun p hp => ?_
    rcases p with ⟨t₁, t₂⟩
    have heq : ((fun s => (s, (t₁, t₂))) ⁻¹' T) = {s : ℝ | WithLp.toLp 2 ![s, t₁, t₂] ∈ S} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, coordEquiv_symm_apply]
    rw [heq]
    exact hslice t₁ hp.1 t₂ hp.2
  refine le_trans ?_ hge
  rw [setLIntegral_const]
  dsimp only [B]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab₁), ← ENNReal.ofReal_mul hc]
  ring_nf
  exact le_rfl
private lemma dyadic_boxes_for_m {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E)
    {x : E} {ρ r₁ c₀ α μ3 δ δ' ε₁ : ℝ} {Φ : E ≃ₗᵢ[ℝ] E}
    (hr₁_pos : 0 < r₁) (hc₀ : 0 < c₀) (hα : 0 < α)
    (hδ_pos : 0 < δ) (hδ_le_eighth : δ ≤ 1 / 8)
    (hδ_H₀ : 2 * δ * ‖coulombHess q a x‖ ≤ α / 4)
    (hδ'_pos : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_quad : (1 / 2 : ℝ) * |μ3| * δ' ^ 2 ≤ α * δ / 8)
    (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1)
    (hε₁_grad : 2 * ε₁ ≤ α / 4) (hε₁_pot : 4 * ε₁ ≤ α * δ / 8)
    (hε₁_kato : 4 * ε₁ * (2 * ‖coulombHess q a x‖ + 1) ≤ c₀ / 2)
    (hgrad0 : coulombGrad q a x = 0)
    (hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖coulombHess q a x (eb j)‖ ^ 2) - ‖coulombHess q a x u‖ ^ 2)
    (hHω : coulombHess q a x (Φ (eb 1)) = α • Φ (eb 0))
    (hHωω : inner ℝ (coulombHess q a x (Φ (eb 1))) (Φ (eb 1)) = 0)
    (hHωe3 : inner ℝ (coulombHess q a x (Φ (eb 1))) (Φ (eb 2)) = 0)
    (hHe3ω : inner ℝ (coulombHess q a x (Φ (eb 2))) (Φ (eb 1)) = 0)
    (hHe3e3 : inner ℝ (coulombHess q a x (Φ (eb 2))) (Φ (eb 2)) = μ3)
    (hr₁_disj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ)
    (hr₁_rho : Metric.ball x r₁ ⊆ Metric.ball x ρ)
    (hr₁_H : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - coulombHess q a x‖ ≤ ε₁)
    (m : ℕ) :
    ∃ (b : ℝ) (A : Fin m → Set E),
      potential q a x < b ∧ (∀ j, MeasurableSet (A j)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ j, A j ⊆ Metric.ball x ρ) ∧
      ∀ u v : ℝ, potential q a x < u → u < v → v < b → ∀ j,
        ENNReal.ofReal ((2 * c₀ * δ' ^ 2 / (3 * α * (‖coulombHess q a x‖ + ε₁))) * (v - u)) ≤
          ∫⁻ y in A j ∩ {y | u < potential q a y ∧ potential q a y ≤ v},
            ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
              ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
  set H₀ := coulombHess q a x
  set v₀ := Φ (eb 0)
  set ω₀ := Φ (eb 1)
  set e₃ := Φ (eb 2)
  set M₁ : ℝ := ‖H₀‖ + ε₁
  have hM₁_pos : 0 < M₁ := by linarith only [norm_nonneg H₀, hε₁_pos]
  have hδ'_le_eighth : δ' ≤ 1 / 8 := hδ'_le_δ.trans hδ_le_eighth
  have hΦ_expand : ∀ t : E, Φ t = t.ofLp 0 • v₀ + t.ofLp 1 • ω₀ + t.ofLp 2 • e₃ := by
    intro t
    have ht := sum_coord_smul_eb t
    rw [Fin.sum_univ_three] at ht
    conv_lhs => rw [← ht]
    simp [v₀, ω₀, e₃, map_add, map_smul]
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, norm_eb]
  set rmax : ℝ := r₁ / 2
  have hrmax_pos : 0 < rmax := by positivity
  let r : Fin m → ℝ := fun j => rmax * (2 : ℝ)⁻¹ ^ (j : ℕ)
  have hr_pos : ∀ j : Fin m, 0 < r j := fun j => by positivity
  have hr_le : ∀ j : Fin m, r j ≤ rmax := fun j => by
    have hpow : (2 : ℝ)⁻¹ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_right hrmax_pos.le hpow
  have hr_ge_min : ∀ j : Fin m, rmax * (2 : ℝ)⁻¹ ^ m ≤ r j := fun j => by
    refine mul_le_mul_of_nonneg_left ?_ hrmax_pos.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt j.isLt)
  let Ψ : E → E := fun t => x + Φ t
  let hΨ_homeo : E ≃ₜ E := Φ.toHomeomorph.trans (Homeomorph.addLeft x)
  have hΨ_eq : (hΨ_homeo : E → E) = Ψ := by
    funext t
    simp [hΨ_homeo, Ψ]
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (measurePreserving_add_left volume x).comp Φ.measurePreserving
  let Q : Fin m → Set E := fun j =>
    {t : E | t.ofLp 0 ∈ Set.Icc (-δ * r j) (δ * r j) ∧
      t.ofLp 1 ∈ Set.Icc (r j - δ' * r j) (r j + δ' * r j) ∧
      t.ofLp 2 ∈ Set.Icc (-δ' * r j) (δ' * r j)}
  let A : Fin m → Set E := fun j => Ψ '' Q j
  set b_val : ℝ := potential q a x + (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2
  have hb_gt : potential q a x < b_val := by
    have hpos : 0 < (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 := by positivity
    dsimp [b_val]; linarith only [hpos]
  have hQ_norm : ∀ j : Fin m, ∀ t ∈ Q j, ‖t‖ < 2 * r j := by
    intro j t ht
    have hrj := hr_pos j
    have h0 : |t.ofLp 0| ≤ δ * r j := abs_le.mpr ⟨by linarith only [ht.1.1], ht.1.2⟩
    have h1 : |t.ofLp 1| ≤ (1 + δ') * r j := by
      have hδr : 0 ≤ δ' * r j := mul_nonneg hδ'_pos.le hrj.le
      have hδ8 : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth hrj.le
      rw [abs_le]
      constructor <;> linarith only [ht.2.1.1, ht.2.1.2, hrj, hδr, hδ8]
    have h2 : |t.ofLp 2| ≤ δ' * r j := abs_le.mpr ⟨by linarith only [ht.2.2.1], ht.2.2.2⟩
    have hsum := norm_le_sum_abs_coords t
    have hδr : δ * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ_le_eighth hrj.le
    have hδ'r : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth hrj.le
    linarith only [hsum, h0, h1, h2, hδr, hδ'r, hrj]
  have hQ_ball : ∀ j : Fin m, ∀ t ∈ Q j, Ψ t ∈ Metric.ball x r₁ := by
    intro j t ht
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [Ψ, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    calc ‖t‖ < 2 * r j := hQ_norm j t ht
      _ ≤ 2 * rmax := by linarith only [hr_le j]
      _ = r₁ := by dsimp [rmax]; ring
  have hQ_closed : ∀ j : Fin m, IsClosed (Q j) := by
    intro j
    have hc0 : Continuous (fun t : E => t.ofLp 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
    have hc1 : Continuous (fun t : E => t.ofLp 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
    have hc2 : Continuous (fun t : E => t.ofLp 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (isClosed_Icc.preimage hc0).inter
      ((isClosed_Icc.preimage hc1).inter (isClosed_Icc.preimage hc2))
  have hA_meas : ∀ j : Fin m, MeasurableSet (A j) := by
    intro j
    have hcl : IsClosed (A j) := by
      simpa [A, hΨ_eq] using hΨ_homeo.isClosed_image.mpr (hQ_closed j)
    exact hcl.measurableSet
  have hA_disj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    have hQ_disj : Disjoint (Q i) (Q j) := by
      rw [Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hstep : r j ≤ r i / 2 := by
          have hpow : (2 : ℝ)⁻¹ ^ (j : ℕ) ≤ (2 : ℝ)⁻¹ ^ ((i : ℕ) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
          simp only [r]
          calc rmax * (2 : ℝ)⁻¹ ^ (j : ℕ)
              ≤ rmax * (2 : ℝ)⁻¹ ^ ((i : ℕ) + 1) := mul_le_mul_of_nonneg_left hpow hrmax_pos.le
            _ = rmax * (2 : ℝ)⁻¹ ^ (i : ℕ) / 2 := by rw [pow_succ]; ring
        have hdi : δ' * r i ≤ (1 / 8) * r i := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos i).le
        have hdj : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos j).le
        linarith only [hti.2.1.1, htj.2.1.2, hstep, hdi, hdj, hr_pos i, hr_pos j]
      · have hstep : r i ≤ r j / 2 := by
          have hpow : (2 : ℝ)⁻¹ ^ (i : ℕ) ≤ (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
          simp only [r]
          calc rmax * (2 : ℝ)⁻¹ ^ (i : ℕ)
              ≤ rmax * (2 : ℝ)⁻¹ ^ ((j : ℕ) + 1) := mul_le_mul_of_nonneg_left hpow hrmax_pos.le
            _ = rmax * (2 : ℝ)⁻¹ ^ (j : ℕ) / 2 := by rw [pow_succ]; ring
        have hdi : δ' * r i ≤ (1 / 8) * r i := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos i).le
        have hdj : δ' * r j ≤ (1 / 8) * r j := mul_le_mul_of_nonneg_right hδ'_le_eighth (hr_pos j).le
        linarith only [htj.2.1.1, hti.2.1.2, hstep, hdi, hdj, hr_pos i, hr_pos j]
    rw [Set.disjoint_left]
    rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h2⟩
    have h12 : t₁ = t₂ := hΨ_homeo.injective (by simpa [hΨ_eq] using h2.symm)
    exact Set.disjoint_left.mp hQ_disj ht₁ (h12 ▸ ht₂)
  have hA_sub : ∀ j : Fin m, A j ⊆ Metric.ball x ρ := by
    intro j y hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact hr₁_rho (hQ_ball j t ht)
  have hgrad_v0 : ∀ j : Fin m, ∀ t ∈ Q j,
      (α / 2) * r j ≤ inner ℝ (coulombGrad q a (Ψ t)) v₀ ∧
      inner ℝ (coulombGrad q a (Ψ t)) v₀ ≤ (3 * α / 2) * r j := by
    intro j t ht
    have hrj := hr_pos j
    have htnorm : ‖Φ t‖ < r₁ := by
      rw [LinearIsometryEquiv.norm_map]
      exact (hQ_norm j t ht).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
    have hg1 : ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ ≤ (α / 4) * r j := by
      have h := grad_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H htnorm
      rw [LinearIsometryEquiv.norm_map] at h
      calc ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖
          ≤ ε₁ * ‖t‖ := h
        _ ≤ ε₁ * (2 * r j) := mul_le_mul_of_nonneg_left (hQ_norm j t ht).le hε₁_pos.le
        _ = (2 * ε₁) * r j := by ring
        _ ≤ (α / 4) * r j := mul_le_mul_of_nonneg_right hε₁_grad hrj.le
    let Δt : E := t - r j • eb 1
    have hΔt_norm : ‖Δt‖ ≤ 2 * δ * r j := by
      have hsq : ‖Δt‖ ^ 2 ≤ (2 * δ * r j) ^ 2 := by
        rw [← sum_sq_coord Δt, Fin.sum_univ_three]
        have hd0 : Δt.ofLp 0 = t.ofLp 0 := by simp [Δt, eb, EuclideanSpace.single]
        have hd1 : Δt.ofLp 1 = t.ofLp 1 - r j := by simp [Δt, eb, EuclideanSpace.single]
        have hd2 : Δt.ofLp 2 = t.ofLp 2 := by simp [Δt, eb, EuclideanSpace.single]
        rw [hd0, hd1, hd2]
        have hδr_nn : 0 ≤ δ * r j := mul_nonneg hδ_pos.le hrj.le
        have ha0 : (t.ofLp 0) ^ 2 ≤ (δ * r j) ^ 2 := by
          have habs : |t.ofLp 0| ≤ δ * r j := abs_le.mpr ⟨by linarith only [ht.1.1], ht.1.2⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 0), hδr_nn]
        have ha1 : (t.ofLp 1 - r j) ^ 2 ≤ (δ * r j) ^ 2 := by
          have hδ'le : δ' * r j ≤ δ * r j := mul_le_mul_of_nonneg_right hδ'_le_δ hrj.le
          have habs : |t.ofLp 1 - r j| ≤ δ * r j :=
            abs_le.mpr ⟨by linarith only [ht.2.1.1, hδ'le], by linarith only [ht.2.1.2, hδ'le]⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 1 - r j), hδr_nn]
        have ha2 : (t.ofLp 2) ^ 2 ≤ (δ * r j) ^ 2 := by
          have hδ'le : δ' * r j ≤ δ * r j := mul_le_mul_of_nonneg_right hδ'_le_δ hrj.le
          have habs : |t.ofLp 2| ≤ δ * r j :=
            abs_le.mpr ⟨by linarith only [ht.2.2.1, hδ'le], by linarith only [ht.2.2.2, hδ'le]⟩
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg (t.ofLp 2), hδr_nn]
        nlinarith only [ha0, ha1, ha2, sq_nonneg (δ * r j)]
      nlinarith only [hsq, norm_nonneg Δt, mul_pos hδ_pos hrj]
    have hg2 : ‖H₀ (Φ t) - (α * r j) • v₀‖ ≤ (α / 4) * r j := by
      have heq : H₀ (Φ t) - (α * r j) • v₀ = H₀ (Φ Δt) := by
        simp only [Δt, map_sub, map_smul, ω₀, hHω, smul_smul]
        congr 1; congr 1; ring
      rw [heq]
      calc ‖H₀ (Φ Δt)‖ ≤ ‖H₀‖ * ‖Φ Δt‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖H₀‖ * ‖Δt‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖H₀‖ * (2 * δ * r j) := mul_le_mul_of_nonneg_left hΔt_norm (norm_nonneg H₀)
        _ = (2 * δ * ‖H₀‖) * r j := by ring
        _ ≤ (α / 4) * r j := mul_le_mul_of_nonneg_right hδ_H₀ hrj.le
    have hdiff_norm : ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖ ≤ (α / 2) * r j := by
      calc ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖
          = ‖(coulombGrad q a (Ψ t) - H₀ (Φ t)) + (H₀ (Φ t) - (α * r j) • v₀)‖ := by
            congr 1; abel
        _ ≤ ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ + ‖H₀ (Φ t) - (α * r j) • v₀‖ := norm_add_le _ _
        _ ≤ (α / 4) * r j + (α / 4) * r j := add_le_add hg1 hg2
        _ = (α / 2) * r j := by ring
    have hinner_diff : |inner ℝ (coulombGrad q a (Ψ t)) v₀ - α * r j| ≤ (α / 2) * r j := by
      have heq : inner ℝ (coulombGrad q a (Ψ t)) v₀ - α * r j =
          inner ℝ (coulombGrad q a (Ψ t) - (α * r j) • v₀) v₀ := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hv₀_norm, one_pow, mul_one]
      rw [heq]
      calc |inner ℝ (coulombGrad q a (Ψ t) - (α * r j) • v₀) v₀|
          ≤ ‖coulombGrad q a (Ψ t) - (α * r j) • v₀‖ * ‖v₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (α / 2) * r j * 1 := by
            rw [hv₀_norm]; exact mul_le_mul_of_nonneg_right hdiff_norm zero_le_one
        _ = (α / 2) * r j := mul_one _
    constructor <;> linarith only [(abs_le.mp hinner_diff).1, (abs_le.mp hinner_diff).2]
  have hD_lower : ∀ j : Fin m, ∀ y ∈ A j,
      ENNReal.ofReal (c₀ / (4 * M₁ * r j)) ≤
        ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
          ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
    intro j y hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hball : Ψ t ∈ Metric.ball x r₁ := hQ_ball j t ht
    have hnotpole : Ψ t ∉ Set.range a := hr₁_disj hball
    have hgv0 := (hgrad_v0 j t ht).1
    have hgnz : coulombGrad q a (Ψ t) ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hgv0
      have hpos : 0 < (α / 2) * r j := mul_pos (half_pos hα) (hr_pos j)
      linarith only [hgv0, hpos]
    have hkato := kato_identity q a hnotpole hgnz
    change ENNReal.ofReal (c₀ / (4 * M₁ * r j)) ≤ ENNReal.ofReal (∑ k : Fin 3,
      deriv (deriv (fun s : ℝ => ‖fderiv ℝ (potential q a) (Ψ t + s • eb k)‖)) 0)
    rw [hkato]
    refine ENNReal.ofReal_le_ofReal ?_
    set u : E := (‖coulombGrad q a (Ψ t)‖)⁻¹ • coulombGrad q a (Ψ t)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgnz)]
    have hnum : c₀ / 2 ≤ (∑ k : Fin 3, ‖coulombHess q a (Ψ t) (eb k)‖ ^ 2) -
        ‖coulombHess q a (Ψ t) u‖ ^ 2 :=
      kato_num_perturb hε₁_pos.le hε₁_le1 (hr₁_H _ hball) hgap hε₁_kato hu_norm
    have hgnorm_pos : 0 < ‖coulombGrad q a (Ψ t)‖ := norm_pos_iff.mpr hgnz
    have hgnorm_le : ‖coulombGrad q a (Ψ t)‖ ≤ 2 * M₁ * r j := by
      have htnorm : ‖Φ t‖ < r₁ := by
        rw [LinearIsometryEquiv.norm_map]
        exact (hQ_norm j t ht).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
      have hg := grad_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H htnorm
      have h1 : ‖coulombGrad q a (Ψ t)‖ ≤ ‖H₀ (Φ t)‖ + ε₁ * ‖Φ t‖ := by
        calc ‖coulombGrad q a (Ψ t)‖
            = ‖(coulombGrad q a (Ψ t) - H₀ (Φ t)) + H₀ (Φ t)‖ := by congr 1; abel
          _ ≤ ‖coulombGrad q a (Ψ t) - H₀ (Φ t)‖ + ‖H₀ (Φ t)‖ := norm_add_le _ _
          _ ≤ ε₁ * ‖Φ t‖ + ‖H₀ (Φ t)‖ := by linarith only [hg]
          _ = ‖H₀ (Φ t)‖ + ε₁ * ‖Φ t‖ := by ring
      have h2 : ‖H₀ (Φ t)‖ ≤ ‖H₀‖ * ‖Φ t‖ := ContinuousLinearMap.le_opNorm _ _
      rw [LinearIsometryEquiv.norm_map] at h1 h2
      calc ‖coulombGrad q a (Ψ t)‖ ≤ M₁ * ‖t‖ := by dsimp [M₁]; linarith only [h1, h2]
        _ ≤ M₁ * (2 * r j) := mul_le_mul_of_nonneg_left (hQ_norm j t ht).le hM₁_pos.le
        _ = 2 * M₁ * r j := by ring
    calc c₀ / (4 * M₁ * r j)
        = (c₀ / 2) / (2 * M₁ * r j) := by ring
      _ ≤ (c₀ / 2) / ‖coulombGrad q a (Ψ t)‖ :=
          div_le_div_of_nonneg_left (by linarith only [hc₀]) hgnorm_pos hgnorm_le
      _ ≤ ((∑ k : Fin 3, ‖coulombHess q a (Ψ t) (eb k)‖ ^ 2) - ‖coulombHess q a (Ψ t) u‖ ^ 2) /
            ‖coulombGrad q a (Ψ t)‖ :=
          div_le_div_of_nonneg_right hnum hgnorm_pos.le
  refine ⟨b_val, A, hb_gt, hA_meas, hA_disj, hA_sub, ?_⟩
  intro u v hu huv hv j
  have hrj := hr_pos j
  let slab : Set E := {y | u < potential q a y ∧ potential q a y ≤ v}
  have hU_meas : Measurable (potential q a) := by
    unfold potential
    fun_prop
  have hslab_meas : MeasurableSet slab :=
    (measurableSet_lt measurable_const hU_meas).inter (measurableSet_le hU_meas measurable_const)
  have hAS_meas : MeasurableSet (A j ∩ slab) := (hA_meas j).inter hslab_meas
  have hint_lower : ENNReal.ofReal (c₀ / (4 * M₁ * r j)) * volume (A j ∩ slab) ≤
      ∫⁻ y in A j ∩ slab, ENNReal.ofReal (∑ k : Fin 3, deriv (deriv (fun s : ℝ =>
        ‖fderiv ℝ (potential q a) (y + s • EuclideanSpace.single k (1 : ℝ))‖)) 0) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hAS_meas fun y hy => hD_lower j y hy.1
  have hvol_eq : volume (A j ∩ slab) = volume (Q j ∩ Ψ ⁻¹' slab) := by
    have hpre : Ψ ⁻¹' (A j ∩ slab) = Q j ∩ Ψ ⁻¹' slab := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, A]
      constructor
      · rintro ⟨⟨s, hs, hst⟩, hsl⟩
        have : s = t := hΨ_homeo.injective (by simpa [hΨ_eq] using hst)
        exact ⟨this ▸ hs, hsl⟩
      · rintro ⟨ht, hsl⟩
        exact ⟨⟨t, ht, rfl⟩, hsl⟩
    rw [← hpre, hΨ_mp.measure_preimage hAS_meas.nullMeasurableSet]
  have hΨ_meas : Measurable Ψ := hΨ_eq ▸ hΨ_homeo.continuous.measurable
  have hQslab_meas : MeasurableSet (Q j ∩ Ψ ⁻¹' slab) :=
    (hQ_closed j).measurableSet.inter (hΨ_meas hslab_meas)
  have hvol_lower :
      ENNReal.ofReal ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j)) ≤
        volume (Q j ∩ Ψ ⁻¹' slab) := by
    have hδ'r_pos : 0 < δ' * r j := mul_pos hδ'_pos hrj
    have hvol := volume_box_slice_lower_bound hQslab_meas
      (a₁ := r j - δ' * r j) (b₁ := r j + δ' * r j)
      (a₂ := -δ' * r j) (b₂ := δ' * r j)
      (c := (v - u) / ((3 * α / 2) * r j))
      (by linarith only [hδ'r_pos])
      (by linarith only [hδ'r_pos])
      (by positivity)
      (fun t₁ ht₁ t₂ ht₂ => by
        let ψ : ℝ → ℝ := fun s => potential q a (Ψ (WithLp.toLp 2 ![s, t₁, t₂]))
        have hmemQ : ∀ s ∈ Set.Icc (-δ * r j) (δ * r j), WithLp.toLp 2 ![s, t₁, t₂] ∈ Q j := by
          intro s hs; exact ⟨hs, ht₁, ht₂⟩
        have hderiv_ψ : ∀ s ∈ Set.Icc (-δ * r j) (δ * r j),
            ∃ d, HasDerivAt ψ d s ∧ (α / 2) * r j ≤ d ∧ d ≤ (3 * α / 2) * r j := by
          intro s hs
          have htQ := hmemQ s hs
          refine ⟨inner ℝ (coulombGrad q a (Ψ (WithLp.toLp 2 ![s, t₁, t₂]))) v₀, ?_,
            (hgrad_v0 j _ htQ).1, (hgrad_v0 j _ htQ).2⟩
          have hcurve : (fun z : ℝ => Ψ (WithLp.toLp 2 ![z, t₁, t₂])) =
              fun z : ℝ => (x + t₁ • ω₀ + t₂ • e₃) + z • v₀ := by
            ext z
            simp only [Ψ, hΦ_expand]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            abel
          have hline : HasDerivAt (fun z : ℝ => Ψ (WithLp.toLp 2 ![z, t₁, t₂])) v₀ s := by
            rw [hcurve]
            simpa using ((hasDerivAt_id s).smul_const v₀).const_add (x + t₁ • ω₀ + t₂ • e₃)
          have hpot := (hasFDerivAt_potential q a (hr₁_disj (hQ_ball j _ htQ))).comp_hasDerivAt s hline
          simpa [ψ, Function.comp_def, innerSL_apply_apply] using hpot
        have hδr_pos : 0 < δ * r j := mul_pos hδ_pos hrj
        have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ * r j) (δ * r j) :=
          ⟨by linarith only [hδr_pos], hδr_pos.le⟩
        have hψ0_bound : |ψ 0 - potential q a x| ≤ (α * δ / 4) * r j ^ 2 := by
          set t0 : E := WithLp.toLp 2 ![(0 : ℝ), t₁, t₂]
          have ht0Q : t0 ∈ Q j := hmemQ 0 h0_mem
          have ht0norm : ‖Φ t0‖ < r₁ := by
            rw [LinearIsometryEquiv.norm_map]
            exact (hQ_norm j t0 ht0Q).trans_le (by linarith only [hr_le j, show 2 * rmax = r₁ by dsimp [rmax]; ring])
          have htay := potential_taylor_bound q a hε₁_pos.le hr₁_disj hgrad0 hr₁_H ht0norm
          have hquad : inner ℝ (H₀ (Φ t0)) (Φ t0) = μ3 * t₂ ^ 2 := by
            have hΦt0 : Φ t0 = t₁ • ω₀ + t₂ • e₃ := by
              rw [hΦ_expand t0]; simp [t0]
            rw [hΦt0, map_add, map_smul, map_smul]
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hHωω, hHωe3, hHe3ω, hHe3e3]
            ring
          have hq_abs : |(1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| ≤ (α * δ / 8) * r j ^ 2 := by
            rw [hquad, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (sq_nonneg t₂), ← mul_assoc]
            have ht2_abs : |t₂| ≤ δ' * r j := abs_le.mpr ⟨by linarith only [ht₂.1], ht₂.2⟩
            have ht2_sq : t₂ ^ 2 ≤ (δ' * r j) ^ 2 := by
              rw [← sq_abs]; nlinarith only [ht2_abs, abs_nonneg t₂, hδ'r_pos]
            calc (1 / 2 : ℝ) * |μ3| * t₂ ^ 2
                ≤ (1 / 2 : ℝ) * |μ3| * (δ' * r j) ^ 2 :=
                  mul_le_mul_of_nonneg_left ht2_sq (by positivity)
              _ = ((1 / 2 : ℝ) * |μ3| * δ' ^ 2) * r j ^ 2 := by ring
              _ ≤ (α * δ / 8) * r j ^ 2 :=
                  mul_le_mul_of_nonneg_right hδ'_quad (sq_nonneg _)
          have herr : ε₁ * ‖Φ t0‖ ^ 2 ≤ (α * δ / 8) * r j ^ 2 := by
            rw [LinearIsometryEquiv.norm_map]
            have hnsq : ‖t0‖ ^ 2 ≤ (2 * r j) ^ 2 :=
              by nlinarith only [hQ_norm j t0 ht0Q, norm_nonneg t0, hrj]
            calc ε₁ * ‖t0‖ ^ 2 ≤ ε₁ * (2 * r j) ^ 2 := mul_le_mul_of_nonneg_left hnsq hε₁_pos.le
              _ = (4 * ε₁) * r j ^ 2 := by ring
              _ ≤ (α * δ / 8) * r j ^ 2 := mul_le_mul_of_nonneg_right hε₁_pot (sq_nonneg _)
          have hψ0_eq : ψ 0 = potential q a (x + Φ t0) := rfl
          rw [hψ0_eq]
          have htri : |potential q a (x + Φ t0) - potential q a x| ≤
              |potential q a (x + Φ t0) - potential q a x - (1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| +
                |(1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)| := by
            have := abs_add_le (potential q a (x + Φ t0) - potential q a x -
              (1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0)) ((1 / 2 : ℝ) * inner ℝ (H₀ (Φ t0)) (Φ t0))
            simpa [sub_add_cancel] using this
          linarith only [htri, htay, hq_abs, herr]
        have hcont_ψ : ContinuousOn ψ (Set.Icc (-δ * r j) (δ * r j)) := fun s hs => by
          obtain ⟨d, hd, _, _⟩ := hderiv_ψ s hs
          exact hd.continuousAt.continuousWithinAt
        have hlo : ψ (-δ * r j) < u := by
          have hsub : Set.Icc (-δ * r j) 0 ⊆ Set.Icc (-δ * r j) (δ * r j) :=
            Set.Icc_subset_Icc le_rfl hδr_pos.le
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
            (fun s => if hs : s ∈ Set.Icc (-δ * r j) (δ * r j) then (hderiv_ψ s hs).choose else 0)
            (by linarith only [hδr_pos] : -δ * r j < 0)
            (hcont_ψ.mono hsub)
            (fun s hs => by
              have hs' := hsub (Set.Ioo_subset_Icc_self hs)
              simp only [dif_pos hs']
              exact (hderiv_ψ s hs').choose_spec.1)
          have hc' := hsub (Set.Ioo_subset_Icc_self hc)
          have hge : (α / 2) * r j ≤ (ψ 0 - ψ (-δ * r j)) / (0 - (-δ * r j)) := by
            rw [← hslope, dif_pos hc']
            exact (hderiv_ψ c hc').choose_spec.2.1
          have hpos : 0 < 0 - (-δ * r j) := by linarith only [hδr_pos]
          have hinc : (α * δ / 2) * r j ^ 2 ≤ ψ 0 - ψ (-δ * r j) := by
            have h1 := (le_div_iff₀ hpos).mp hge
            have h2 : (α / 2) * r j * (0 - (-δ * r j)) = (α * δ / 2) * r j ^ 2 := by ring
            linarith only [h1, h2]
          have hψ0_le : ψ 0 ≤ potential q a x + (α * δ / 4) * r j ^ 2 := by
            linarith only [(abs_le.mp hψ0_bound).2]
          have hqpos : 0 < (α * δ / 4) * r j ^ 2 := by positivity
          linarith only [hu, hinc, hψ0_le, hqpos]
        have hhi : v < ψ (δ * r j) := by
          have hsub : Set.Icc 0 (δ * r j) ⊆ Set.Icc (-δ * r j) (δ * r j) :=
            Set.Icc_subset_Icc (by linarith only [hδr_pos]) le_rfl
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
            (fun s => if hs : s ∈ Set.Icc (-δ * r j) (δ * r j) then (hderiv_ψ s hs).choose else 0)
            hδr_pos
            (hcont_ψ.mono hsub)
            (fun s hs => by
              have hs' := hsub (Set.Ioo_subset_Icc_self hs)
              simp only [dif_pos hs']
              exact (hderiv_ψ s hs').choose_spec.1)
          have hc' := hsub (Set.Ioo_subset_Icc_self hc)
          have hge : (α / 2) * r j ≤ (ψ (δ * r j) - ψ 0) / (δ * r j - 0) := by
            rw [← hslope, dif_pos hc']
            exact (hderiv_ψ c hc').choose_spec.2.1
          have hinc : (α * δ / 2) * r j ^ 2 ≤ ψ (δ * r j) - ψ 0 := by
            have h1 := (le_div_iff₀ (by linarith only [hδr_pos] : 0 < δ * r j - 0)).mp hge
            have h2 : (α / 2) * r j * (δ * r j - 0) = (α * δ / 2) * r j ^ 2 := by ring
            linarith only [h1, h2]
          have hψ0_ge : potential q a x - (α * δ / 4) * r j ^ 2 ≤ ψ 0 := by
            linarith only [(abs_le.mp hψ0_bound).1]
          have hrj_sq : (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 ≤ r j ^ 2 := by
            have hmin_nn : 0 ≤ rmax * (2 : ℝ)⁻¹ ^ m := by positivity
            nlinarith only [hr_ge_min j, hmin_nn, hrj]
          have hmul : (α * δ / 4) * (rmax * (2 : ℝ)⁻¹ ^ m) ^ 2 ≤ (α * δ / 4) * r j ^ 2 :=
            mul_le_mul_of_nonneg_left hrj_sq (by positivity)
          dsimp [b_val] at hv
          linarith only [hv, hinc, hψ0_ge, hmul]
        have hslice := slice_measure_lower_bound (m_lo := (α / 2) * r j) (m_hi := (3 * α / 2) * r j)
          hδr_pos (by positivity) (by positivity) huv
          (by simpa [neg_mul] using hderiv_ψ)
          (by simpa [neg_mul] using hlo) hhi
        refine hslice.trans (measure_mono fun s hs => ?_)
        exact ⟨hmemQ s (by simpa [neg_mul] using hs.1), hs.2⟩)
    convert hvol using 2
    ring
  refine le_trans ?_ hint_lower
  rw [hvol_eq]
  calc ENNReal.ofReal ((2 * c₀ * δ' ^ 2 / (3 * α * M₁)) * (v - u))
      = ENNReal.ofReal ((c₀ / (4 * M₁ * r j)) *
          ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j))) := by
        congr 1
        have hrj' : r j ≠ 0 := hrj.ne'
        field_simp [hrj', hα.ne', hM₁_pos.ne']
        ring
    _ = ENNReal.ofReal (c₀ / (4 * M₁ * r j)) *
          ENNReal.ofReal ((2 * (v - u) / (3 * α * r j)) * (2 * δ' * r j) * (2 * δ' * r j)) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (c₀ / (4 * M₁ * r j)) * volume (Q j ∩ Ψ ⁻¹' slab) :=
        mul_le_mul_of_nonneg_left hvol_lower zero_le
private theorem local_kato_bound :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H2 := by
  intro n _hn q a _ha _hq _htotal hmorse _hdistinct
  dsimp only
  intro x hx ρ hρ
  have hx_not_pole : x ∉ Set.range a := hx.1
  have hgrad0 : coulombGrad q a x = 0 := by
    rw [← gradient_potential q a hx_not_pole]
    exact hx.2
  have hnondeg : HasNondegenerateHessianAt (potential q a) x := hmorse x hx
  set H₀ := coulombHess q a x
  have hsym : H₀.toLinearMap.IsSymmetric := coulombHess_isSymmetric q a x
  let b : OrthonormalBasis (Fin 3) ℝ E := hsym.eigenvectorBasis finrank_E
  let μ : Fin 3 → ℝ := hsym.eigenvalues finrank_E
  have heig : ∀ i : Fin 3, H₀ (b i) = μ i • b i := fun i =>
    hsym.apply_eigenvectorBasis finrank_E i
  have hμ_ne : ∀ i : Fin 3, μ i ≠ 0 := by
    intro i h0
    have hbi_ne : b i ≠ 0 := by
      intro hbi0
      have := b.orthonormal.1 i
      rw [hbi0, norm_zero] at this
      norm_num at this
    obtain ⟨w, hw⟩ := hnondeg (b i) hbi_ne
    rw [iteratedFDeriv_two_potential q a hx_not_pole, heig i, h0, zero_smul, inner_zero_left] at hw
    exact hw rfl
  have hμ_sum : ∑ i : Fin 3, μ i = 0 := by
    rw [← trace_eigenvalues_eq H₀ b μ heig]
    exact coulombHess_trace_zero q a hx_not_pole
  obtain ⟨ip, im, i3, hpm, hp3, hm3, hip, him⟩ := exists_pos_neg_third hμ_ne hμ_sum
  obtain ⟨α, Φ, hα, hHω, hHωω, hHωe3, hHe3ω, hHe3e3⟩ :=
    exists_null_frame H₀ b μ heig hpm hp3 hm3 hip him
  set c₀ : ℝ := 2 * min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2))
  have hc₀ : 0 < c₀ := by
    have h0 : 0 < (μ 0) ^ 2 := sq_pos_of_ne_zero (hμ_ne 0)
    have h1 : 0 < (μ 1) ^ 2 := sq_pos_of_ne_zero (hμ_ne 1)
    have h2 : 0 < (μ 2) ^ 2 := sq_pos_of_ne_zero (hμ_ne 2)
    have hm : 0 < min ((μ 0) ^ 2) (min ((μ 1) ^ 2) ((μ 2) ^ 2)) :=
      lt_min h0 (lt_min h1 h2)
    dsimp [c₀]; linarith only [hm]
  have hgap : ∀ u : E, ‖u‖ = 1 → c₀ ≤ (∑ j : Fin 3, ‖H₀ (eb j)‖ ^ 2) - ‖H₀ u‖ ^ 2 :=
    fun u hu => spectral_gap_lower_bound H₀ hsym b μ heig u hu
  set δ : ℝ := min (1 / 8 : ℝ) (α / (8 * (‖H₀‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hα (by linarith only [norm_nonneg H₀]))
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_H₀ : 2 * δ * ‖H₀‖ ≤ α / 4 := by
    have h1 : δ ≤ α / (8 * (‖H₀‖ + 1)) := min_le_right _ _
    have h3 : δ * (8 * (‖H₀‖ + 1)) ≤ α := (le_div_iff₀ (by linarith only [norm_nonneg H₀])).mp h1
    nlinarith only [h3, hδ_pos]
  set δ' : ℝ := min δ (Real.sqrt (α * δ / (4 * (|μ i3| + 1))))
  have hδ'_pos : 0 < δ' := by
    refine lt_min hδ_pos (Real.sqrt_pos.mpr (div_pos (mul_pos hα hδ_pos) ?_))
    linarith only [abs_nonneg (μ i3)]
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_quad : (1 / 2 : ℝ) * |μ i3| * δ' ^ 2 ≤ α * δ / 8 := by
    have h1 : δ' ≤ Real.sqrt (α * δ / (4 * (|μ i3| + 1))) := min_le_right _ _
    have hpos_d : 0 < 4 * (|μ i3| + 1) := by linarith only [abs_nonneg (μ i3)]
    have hsq_rt : (Real.sqrt (α * δ / (4 * (|μ i3| + 1)))) ^ 2 = α * δ / (4 * (|μ i3| + 1)) :=
      Real.sq_sqrt (div_nonneg (mul_pos hα hδ_pos).le hpos_d.le)
    have hsq : δ' ^ 2 ≤ α * δ / (4 * (|μ i3| + 1)) := by
      nlinarith only [h1, hδ'_pos, Real.sqrt_nonneg (α * δ / (4 * (|μ i3| + 1))), hsq_rt]
    have h2 : δ' ^ 2 * (4 * (|μ i3| + 1)) ≤ α * δ := (le_div_iff₀ hpos_d).mp hsq
    nlinarith only [h2, sq_nonneg δ']
  set ε₁ : ℝ := min 1 (min (α / 8) (min (α * δ / 32) (c₀ / (8 * (2 * ‖H₀‖ + 1)))))
  have hε₁_pos : 0 < ε₁ := by
    refine lt_min zero_lt_one (lt_min (by linarith only [hα]) (lt_min (by positivity) ?_))
    exact div_pos hc₀ (by linarith only [norm_nonneg H₀])
  have hε₁_le1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁_grad : 2 * ε₁ ≤ α / 4 := by
    have h : ε₁ ≤ α / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hε₁_pot : 4 * ε₁ ≤ α * δ / 8 := by
    have h : ε₁ ≤ α * δ / 32 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h]
  have hε₁_kato : 4 * ε₁ * (2 * ‖H₀‖ + 1) ≤ c₀ / 2 := by
    have h1 : ε₁ ≤ c₀ / (8 * (2 * ‖H₀‖ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₁ * (8 * (2 * ‖H₀‖ + 1)) ≤ c₀ :=
      (le_div_iff₀ (by linarith only [norm_nonneg H₀])).mp h1
    linarith only [h2]
  have hopen_pole : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hcontH : ContinuousAt (coulombHess q a) x := continuousAt_coulombHess q a hx_not_pole
  have hev_ball : ∀ᶠ y in 𝓝 x, y ∈ (Set.range a)ᶜ ∧ y ∈ Metric.ball x ρ ∧
      ‖coulombHess q a y - H₀‖ < ε₁ := by
    refine Filter.Eventually.and (hopen_pole.mem_nhds hx_not_pole)
      (Filter.Eventually.and (Metric.ball_mem_nhds x hρ) ?_)
    have hnhds := Metric.ball_mem_nhds H₀ hε₁_pos
    filter_upwards [hcontH hnhds] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev_ball
  have hr₁_disj : Metric.ball x r₁ ⊆ (Set.range a)ᶜ := fun y hy => (hr₁_prop y hy).1
  have hr₁_rho : Metric.ball x r₁ ⊆ Metric.ball x ρ := fun y hy => (hr₁_prop y hy).2.1
  have hr₁_H : ∀ y ∈ Metric.ball x r₁, ‖coulombHess q a y - H₀‖ ≤ ε₁ :=
    fun y hy => (hr₁_prop y hy).2.2.le
  have hM₁_pos : 0 < ‖H₀‖ + ε₁ := by linarith only [norm_nonneg H₀, hε₁_pos]
  refine ⟨2 * c₀ * δ' ^ 2 / (3 * α * (‖H₀‖ + ε₁)), by positivity, fun m => ?_⟩
  exact dyadic_boxes_for_m q a hr₁_pos hc₀ hα hδ_pos hδ_le_eighth hδ_H₀
    hδ'_pos hδ'_le_δ hδ'_quad hε₁_pos hε₁_le1 hε₁_grad hε₁_pot hε₁_kato
    hgrad0 hgap hHω hHωω hHωe3 hHe3ω hHe3e3 hr₁_disj hr₁_rho hr₁_H m
end MaxwellLocalKato
theorem sub_H2_db901c11 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H2 :=
  MaxwellLocalKato.local_kato_bound
end
theorem sub_H2_1605a68a : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.H2 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.main sub_H1_db901c11 sub_H2_db901c11
end
theorem sub_H2 : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.H2 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1.main sub_H1_1605a68a sub_H2_1605a68a
end
theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7.H1 :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1.main sub_H1 sub_H2
