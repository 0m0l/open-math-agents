import OMAStatements.S_mo_453486

/-!
# Calculus at a minimum

Restrict the spatial function to lines through the minimum and sum its
second derivatives over an orthonormal basis. For a boundary minimum,
use the inward direction given by a local defining function. Multiplying
that function by a smooth cutoff preserves its derivative at the point.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

lemma line_derivative (x v : Space n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

lemma laplacian_at_min (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) :
    0 ≤ Δ f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonneg
  intro i _
  rw [iteratedFDeriv_two_apply]
  let v := stdOrthonormalBasis ℝ (Space n) i
  let a := fun t : ℝ => x + t • v
  have ha : a 0 = x := by simp [a]
  have hc : Tendsto a (𝓝 0) (𝓝 x) := ha ▸ (line_derivative x v 0).continuousAt
  have hmin : IsLocalMin (f ∘ a) 0 := by
    show ∀ᶠ t in 𝓝 (0 : ℝ), f (a 0) ≤ f (a t)
    rw [ha]
    exact hc.eventually hm
  have hD : deriv (f ∘ a) =ᶠ[𝓝 0] fun t => fderiv ℝ f (a t) v := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (line_derivative x v t)).deriv
  have h2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    ).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative x v 0) ha.symm
  have h3 : HasDerivAt (deriv (f ∘ a)) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hD
    simpa [Function.comp_def, a] using h2.clm_apply (hasDerivAt_const (0 : ℝ) v)
  change 0 ≤ fderiv ℝ (fderiv ℝ f) x v v
  rw [← h3.deriv]
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hmin.deriv_eq_zero
    (hf.continuousAt.comp_of_eq (line_derivative x v 0).continuousAt ha)
  have heq : f ∘ a =ᶠ[𝓝 0] fun _ => f (a 0) :=
    (hmax.and hmin).mono fun _ h => le_antisymm h.1 h.2
  simp [heq.deriv.deriv.eq_of_nhds] at hn

lemma continuous_lap (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    (by simp)).clm_apply continuous_const).clm_apply continuous_const

lemma time_slope {a d : ℝ} {w : ℝ → ℝ} (ha : 0 < a)
    (h : HasDerivAt w d a) (hm : ∀ s ∈ Icc 0 a, w a ≤ w s) : d ≤ 0 := by
  apply le_of_tendsto h.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (show -a < 0 by linarith)] with s hs
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs.2.le)
    (sub_nonneg.mpr (hm _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))

lemma inward {ρ : Space n → ℝ} (h : DefinesBoundaryAt U z ρ) :
    -gradient ρ z ∈ posTangentConeAt (closure U) z := by
  let v := -gradient ρ z
  have hd : fderiv ℝ ρ z v < 0 := by
    rw [← inner_gradient_left]
    exact (inner_neg_right _ _).trans_lt (neg_neg_of_pos (real_inner_self_pos.mpr h.2.2.1))
  have ha := (h.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_derivative z v 0) (by simp)
  have ht : Tendsto (fun s : ℝ => z + s • v) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((line_derivative z v 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [ht.eventually h.2.2.2, ha.tendsto_slope_zero_right.eventually
    (gt_mem_nhds hd), self_mem_nhdsWithin] with t he hs hp
  apply subset_closure
  apply he.mpr
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, h.2.1, sub_zero,
    smul_eq_mul] at hs
  exact neg_of_mul_neg_right hs (inv_nonneg.mpr (le_of_lt hp))

lemma local_barrier {ρ : Space n → ℝ} (ho : IsOpen U) (h : DefinesBoundaryAt U z ρ) :
    ∃ b : Space n → ℝ, ContDiff ℝ 2 b ∧ (∀ w ∈ frontier U, 0 ≤ b w) ∧
      b z = 0 ∧ fderiv ℝ b z (-gradient ρ z) < 0 := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    ((h.1.eventually (by simp)).and h.2.2.2)
  let χ : ContDiffBump z := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let b := fun w => χ w * ρ w
  have he : b =ᶠ[𝓝 z] ρ := by
    filter_upwards [χ.eventuallyEq_one] with w hw
    simp [b, hw]
  refine ⟨b, contDiff_iff_contDiffAt.mpr ?_, ?_, he.eq_of_nhds.trans h.2.1, ?_⟩
  · intro w
    by_cases hw : w ∈ ball z r
    · exact χ.contDiffAt.mul (hr' hw).1
    · have hlt : χ.rOut < dist w z := by
        change r / 2 < _
        linarith [not_lt.mp (mt mem_ball.mpr hw)]
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.dist continuousAt_const |>.eventually
        (lt_mem_nhds hlt)] with y hy
      change χ.rOut < dist y z at hy
      simp [b, χ.zero_of_le_dist hy.le]
  · intro w hw
    by_cases hwr : w ∈ ball z r
    · exact mul_nonneg χ.nonneg (not_lt.mp fun hn =>
        (show w ∉ U from (ho.frontier_eq ▸ hw : w ∈ closure U \ U).2) ((hr' hwr).2.mpr hn))
    · have hh : χ.rOut ≤ dist w z := by
        change r / 2 ≤ _
        linarith [not_lt.mp (mt mem_ball.mpr hwr)]
      simp [b, χ.zero_of_le_dist hh]
  · rw [he.fderiv_eq, ← inner_gradient_left]
    exact (inner_neg_right _ _).trans_lt (neg_neg_of_pos (real_inner_self_pos.mpr h.2.2.1))

end Heat453486
end

/-!
# Comparison on a bounded cylinder

The boundary may include an artificial wall where the function is already
nonnegative. Only a negative boundary minimum needs a regular defining
function. Perturb the solution by a small multiple of a cutoff chosen
after locating that minimum.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {T : ℝ}

def InteriorBound (U : Set (Space n)) (u : ℝ → Space n → ℝ) (T e : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ y ∈ U, ContDiffAt ℝ 2 (u t) y ∧
    ∃ d, HasDerivAt (fun s => u s y) d t ∧ Δ (u t) y + e ≤ d

def FluxBound (U : Set (Space n)) (u : ℝ → Space n → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ z ∈ frontier U, ∀ ρ, DefinesBoundaryAt U z ρ →
    ∃ L : Space n →L[ℝ] ℝ, HasFDerivWithinAt (u t) L (closure U) z ∧
      L (-gradient ρ z) ≤ 0

lemma boundary_min (ho : IsOpen U) (hk : IsCompact (closure U))
    (hc : ContinuousOn (fun q : ℝ × Space n => u q.1 q.2) (Icc 0 T ×ˢ closure U))
    {e m : ℝ} (he : 0 < e) (hi : InteriorBound U u T e)
    (h0 : ∀ y ∈ closure U, m < u 0 y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ closure U) (hl : u t x ≤ m) :
    ∃ a ∈ Ioc 0 T, ∃ y ∈ frontier U, u a y ≤ m ∧
      ∀ b ∈ Icc 0 T, ∀ w ∈ closure U, u a y ≤ u b w := by
  obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, hmin⟩ := (isCompact_Icc.prod hk).exists_isMinOn
    ⟨(t, x), ht, hx⟩ hc
  have hm : ∀ b ∈ Icc 0 T, ∀ w ∈ closure U, u a y ≤ u b w :=
    fun b hb w hw => isMinOn_iff.mp hmin (b, w) ⟨hb, hw⟩
  have hle := (hm t ht x hx).trans hl
  have ha' : a ∈ Ioc 0 T := ⟨ha.1.lt_of_ne (by
    rintro rfl
    exact (h0 y hy).not_ge hle), ha.2⟩
  refine ⟨a, ha', y, ?_, hle, hm⟩
  rw [ho.frontier_eq]
  refine ⟨hy, fun h => ?_⟩
  obtain ⟨hd, d, hd', hd''⟩ := hi a ha' y h
  have hml : IsMinOn (u a) U y :=
    isMinOn_iff.mpr fun w hw => hm a ha w (subset_closure hw)
  have hd0 := laplacian_at_min hd (hml.isLocalMin (ho.mem_nhds h))
  have hn := time_slope ha'.1 hd' fun s hs => hm s ⟨hs.1, hs.2.trans ha.2⟩ y hy
  linarith

lemma small_scale {a b m e : ℝ} (hm : m < 0) (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ m < r * a ∧ r * b < e := by
  have ha : ContinuousAt (fun r : ℝ => r * a) 0 := by fun_prop
  have hb : ContinuousAt (fun r : ℝ => r * b) 0 := by fun_prop
  exact ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (((ha.eventually (lt_mem_nhds (by simpa using hm : m < 0 * a))).and
      (hb.eventually (gt_mem_nhds (by simpa using he : 0 * b < e)))).filter_mono
        nhdsWithin_le_nhds)).exists

def MixedFlux (U : Set (Space n)) (u : ℝ → Space n → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ z ∈ frontier U, u t z < 0 → ∃ ρ, DefinesBoundaryAt U z ρ ∧
    ∃ L : Space n →L[ℝ] ℝ, HasFDerivWithinAt (u t) L (closure U) z ∧
      L (-gradient ρ z) ≤ 0

lemma mixed_strict (ho : IsOpen U) (hk : IsCompact (closure U))
    (hc : ContinuousOn (fun q : ℝ × Space n => u q.1 q.2) (Icc 0 T ×ˢ closure U))
    {e : ℝ} (he : 0 < e) (hi : InteriorBound U u T e) (hf : MixedFlux U u T)
    (h0 : ∀ y ∈ closure U, 0 ≤ u 0 y) (hT : 0 ≤ T) (hx : x ∈ closure U) :
    0 ≤ u T x := by
  by_contra! hn
  obtain ⟨t, ht, z, hz, hneg, hmin⟩ := boundary_min ho hk hc he hi
    (fun w hw => hn.trans_le (h0 w hw)) (right_mem_Icc.mpr hT) hx le_rfl
  obtain ⟨ρ, hρ, L, hL, hsign⟩ := hf t ht z hz (hneg.trans_lt hn)
  obtain ⟨b, hbc, hbf, hbz, hdb⟩ := local_barrier ho hρ
  obtain ⟨A, hA⟩ := hk.bddBelow_image hbc.continuous.continuousOn
  obtain ⟨B, hB⟩ := hk.bddAbove_image (continuous_lap hbc).continuousOn
  obtain ⟨r, hr, hrA, hrB⟩ := small_scale (a := A) (b := B) (hneg.trans_lt hn) he
  let w := fun s => u s + r • b
  have hcw : ContinuousOn (fun q : ℝ × Space n => w q.1 q.2) (Icc 0 T ×ˢ closure U) :=
    hc.add (continuous_const.mul (hbc.continuous.comp continuous_snd)).continuousOn
  have hiw : InteriorBound U w T (e - r * B) := by
    intro s hs y hy
    obtain ⟨hu, d, hd, hle⟩ := hi s hs y hy
    have hbr : ContDiffAt ℝ 2 (r • b) y := hbc.contDiffAt.const_smul r
    refine ⟨hu.add hbr, d, hd.add_const _, ?_⟩
    dsimp only [w]
    rw [hu.laplacian_add hbr, InnerProductSpace.laplacian_smul r hbc.contDiffAt,
      smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (show Δ b y ≤ B from hB
      (mem_image_of_mem _ (subset_closure hy))) hr.le]
  have hw0 : ∀ y ∈ closure U, u t z < w 0 y := by
    intro y hy
    change u t z < u 0 y + r * b y
    exact hrA.trans_le ((mul_le_mul_of_nonneg_left (hA (mem_image_of_mem _ hy))
      hr.le).trans (le_add_of_nonneg_left (h0 y hy)))
  have htz : w t z ≤ u t z := by simp [w, hbz]
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  obtain ⟨s, hs, y, hy, _, hm⟩ := boundary_min ho hk hcw (sub_pos.mpr hrB)
    hiw hw0 ht' (frontier_subset_closure hz) htz
  have hle : u t z ≤ w s y := (hmin s ⟨hs.1.le, hs.2⟩ y
    (frontier_subset_closure hy)).trans (le_add_of_nonneg_right (mul_nonneg hr.le (hbf y hy)))
  have hmw : IsMinOn (w t) (closure U) z :=
    isMinOn_iff.mpr fun j hj => htz.trans (hle.trans (hm t ht' j hj))
  have hder := hL.add (((hbc.differentiable (by simp) z).hasFDerivAt.const_smul r
    ).hasFDerivWithinAt)
  have hp := hmw.localize.hasFDerivWithinAt_nonneg hder (inward hρ)
  simp only [add_apply, smul_apply, smul_eq_mul] at hp
  exact (add_neg_of_nonpos_of_neg hsign (mul_neg_of_pos_of_neg hr hdb)).not_ge hp

lemma mixed_comparison (ho : IsOpen U) (hk : IsCompact (closure U))
    (hc : ContinuousOn (fun q : ℝ × Space n => u q.1 q.2) (Icc 0 T ×ˢ closure U))
    (hi : InteriorBound U u T 0) (hf : MixedFlux U u T)
    (h0 : ∀ y ∈ closure U, 0 ≤ u 0 y) (hT : 0 ≤ T) (hx : x ∈ closure U) :
    0 ≤ u T x := by
  by_contra! hn
  obtain ⟨r, hr, _, hrt⟩ := small_scale (a := 0) (b := T) hn (neg_pos.mpr hn)
  let w := fun t y => u t y + r * t
  have hw : ContinuousOn (fun q : ℝ × Space n => w q.1 q.2) (Icc 0 T ×ˢ closure U) :=
    hc.add (continuous_const.mul continuous_fst).continuousOn
  have hiw : InteriorBound U w T r := by
    intro t ht y hy
    obtain ⟨hu, d, hd, hle⟩ := hi t ht y hy
    have hk' : ContDiffAt ℝ 2 (fun _ : Space n => r * t) y := contDiffAt_const
    refine ⟨hu.add hk', d + r * 1, hd.add ((hasDerivAt_id' t).const_mul r), ?_⟩
    change Δ (u t + (fun _ : Space n => r * t)) y + r ≤ _
    rw [hu.laplacian_add hk', InnerProductSpace.laplacian_const, Pi.zero_apply]
    linarith
  have hfw : MixedFlux U w T := by
    intro t ht y hy hn'
    have hlt := (le_add_of_nonneg_right (a := u t y) (mul_nonneg hr.le ht.1.le)).trans_lt hn'
    obtain ⟨ρ, hρ, L, hL, hsign⟩ := hf t ht y hy hlt
    exact ⟨ρ, hρ, L, hL.add_const _, hsign⟩
  have h := mixed_strict ho hk hw hr hiw hfw
    (fun y hy => by simpa [w] using h0 y hy) hT hx
  change 0 ≤ u T x + r * T at h
  linarith

lemma comparison (ho : IsOpen U) (hk : IsCompact (closure U)) (hb : HasC2Boundary U)
    (hc : ContinuousOn (fun q : ℝ × Space n => u q.1 q.2) (Icc 0 T ×ˢ closure U))
    (hi : InteriorBound U u T 0) (hf : FluxBound U u T)
    (h0 : ∀ y ∈ closure U, 0 ≤ u 0 y) (hT : 0 ≤ T) (hx : x ∈ closure U) :
    0 ≤ u T x := by
  apply mixed_comparison ho hk hc hi _ h0 hT hx
  intro t ht z hz _
  obtain ⟨ρ, hρ⟩ := hb z hz
  exact ⟨ρ, hρ, hf t ht z hz ρ hρ⟩

end Heat453486
end

/-!
# Consequences of comparison

Comparison applied to the difference of two solutions gives uniqueness.
Apply this first to constant data and then to a time shift. The resulting
semigroup law holds on continuous data without any regularity assumption
on the kernel in the first spatial variable.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {t s : ℝ}

lemma solution_order (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hu : NeumannHeatSolution U f u) (hv : NeumannHeatSolution U g v)
    (hfg : ∀ y ∈ closure U, f y ≤ g y) (ht : 0 ≤ t) (hx : x ∈ closure U) :
    u t x ≤ v t x := by
  let w := fun s => v s - u s
  have hc : ContinuousOn (fun q : ℝ × Space n => w q.1 q.2) (Icc 0 t ×ˢ closure U) :=
    (hv.1.sub hu.1).mono (prod_mono Icc_subset_Ici_self Subset.rfl)
  have hi : InteriorBound U w t 0 := by
    intro a ha y hy
    obtain ⟨_, hdu, htu, _⟩ := hu.2.2 a ha.1
    obtain ⟨_, hdv, htv, _⟩ := hv.2.2 a ha.1
    have h1 := hdv.contDiffAt (ho.mem_nhds hy)
    have h2 := hdu.contDiffAt (ho.mem_nhds hy)
    refine ⟨h1.sub h2, _, (htv y hy).sub (htu y hy), ?_⟩
    dsimp only [w]
    rw [h1.laplacian_sub h2, add_zero]
  have hf : FluxBound U w t := by
    intro a ha y hy ρ hρ
    obtain ⟨hdu, _, _, hfu⟩ := hu.2.2 a ha.1
    obtain ⟨hdv, _, _, hfv⟩ := hv.2.2 a ha.1
    have hl := hdv.differentiableOn (by simp) y (frontier_subset_closure hy)
    have hr := hdu.differentiableOn (by simp) y (frontier_subset_closure hy)
    refine ⟨_, hl.hasFDerivWithinAt.sub hr.hasFDerivWithinAt, ?_⟩
    simp [sub_apply, hfu y hy ρ hρ, hfv y hy ρ hρ]
  have h0 : ∀ y ∈ closure U, 0 ≤ w 0 y := by
    intro y hy
    simpa [w, hu.2.1 hy, hv.2.1 hy] using hfg y hy
  exact sub_nonneg.mp (comparison ho hk.isCompact_closure hb hc hi hf h0 ht hx)

lemma unique (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hu : NeumannHeatSolution U f u) (hv : NeumannHeatSolution U f v)
    (ht : 0 ≤ t) (hx : x ∈ closure U) : u t x = v t x :=
  le_antisymm (solution_order ho hk hb hu hv (fun _ _ => le_rfl) ht hx)
    (solution_order ho hk hb hv hu (fun _ _ => le_rfl) ht hx)

lemma constant_solution (U : Set (Space n)) (c : ℝ) :
    NeumannHeatSolution U (fun _ => c) (fun _ _ => c) := by
  refine ⟨continuousOn_const, fun _ _ => rfl, fun a _ =>
    ⟨contDiffOn_const, contDiffOn_const, ?_, ?_⟩⟩
  · intro y _
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply]
    exact hasDerivAt_const a c
  · intro y _ ρ _
    simp

lemma nonnegative (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hu : NeumannHeatSolution U f u) (hf : ∀ y ∈ closure U, 0 ≤ f y)
    (ht : 0 ≤ t) (hx : x ∈ closure U) : 0 ≤ u t x :=
  solution_order ho hk hb (constant_solution U 0) hu hf ht hx

lemma mass (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (ht : 0 < t) :
    IntegrableOn (fun y => p x y t) U ∧ (∫ y in U, p x y t) = 1 := by
  obtain ⟨w, hw, hw'⟩ := hp.2 (fun _ => 1) continuousOn_const
  obtain ⟨hi, he⟩ := hw' x hx t ht
  rw [unique ho hk hb hw (constant_solution U 1) ht.le (subset_closure hx)] at he
  simpa using And.intro hi he.symm

lemma zero_dimension (U : Set (Space 0)) (ho : IsOpen U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) (p : Space 0 → Space 0 → ℝ → ℝ) (hp : IsNeumannHeatKernel U p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ (((0 : ℕ) : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t := by
  classical
  refine ⟨1, one_pos, fun a ha b _ t ht => ?_⟩
  have hm := (mass ho hk hb hp ha ht).2
  have hz : (0 : Space 0) ∈ U := Subsingleton.elim a 0 ▸ ha
  rw [volume_euclideanSpace_eq_dirac (Fin 0), setIntegral_dirac, if_pos hz] at hm
  rw [Subsingleton.elim b (0 : Space 0), hm]
  simpa using Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (sq_nonneg (innerDistance U a 0))) ht.le)

lemma shift (hu : NeumannHeatSolution U f u) (hs : 0 ≤ s) :
    NeumannHeatSolution U (u s) (fun a => u (a + s)) := by
  refine ⟨hu.1.comp (f := fun q : ℝ × Space n => (q.1 + s, q.2))
    (by fun_prop) (fun q hq => ⟨add_nonneg hq.1 hs, hq.2⟩), ?_, ?_⟩
  · intro y _
    simp
  intro a ha
  obtain ⟨h1, h2, h3, h4⟩ := hu.2.2 (a + s) (add_pos_of_pos_of_nonneg ha hs)
  refine ⟨h1, h2, ?_, h4⟩
  intro y hy
  simpa [Function.comp_def] using (h3 y hy).comp a ((hasDerivAt_id' a).add_const s)

lemma slice (hu : NeumannHeatSolution U f u) (hs : 0 ≤ s) :
    ContinuousOn (u s) (closure U) :=
  hu.1.comp (f := fun y => (s, y)) (by fun_prop) (fun _ h => ⟨hs, h⟩)

lemma representation (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hf : ContinuousOn f (closure U))
    (hu : NeumannHeatSolution U f u) (hx : x ∈ U) (ht : 0 < t) :
    IntegrableOn (fun y => p x y t * f y) U ∧ u t x = ∫ y in U, p x y t * f y := by
  obtain ⟨w, hw, hw'⟩ := hp.2 f hf
  rw [unique ho hk hb hu hw ht.le (subset_closure hx)]
  exact hw' x hx t ht

lemma evolve (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hu : NeumannHeatSolution U f u)
    (hx : x ∈ U) (ht : 0 < t) (hs : 0 ≤ s) :
    IntegrableOn (fun y => p x y t * u s y) U ∧
      u (t + s) x = ∫ y in U, p x y t * u s y :=
  representation ho hk hb hp (slice hu hs) (shift hu hs) hx ht

lemma semigroup (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hf : ContinuousOn f (closure U))
    (hx : x ∈ U) (ht : 0 < t) (hs : 0 < s) :
    (∫ y in U, p x y (t + s) * f y) =
      ∫ z in U, p x z t * ∫ y in U, p z y s * f y := by
  obtain ⟨w, hw, hw'⟩ := hp.2 f hf
  rw [← (hw' x hx _ (add_pos ht hs)).2, (evolve ho hk hb hp hw hx ht hs.le).2]
  exact setIntegral_congr_fun ho.measurableSet fun y hy => by rw [(hw' y hy _ hs).2]

end Heat453486
end

/-!
# Testing against continuous functions

A bump supported near the integration point detects any strict violation
of a proposed lower bound. This also transfers a lower bound through one
semigroup step by integrating over a measurable intermediate set.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {s t a b : ℝ} {y : Space n} {B : Set (Space n)}

lemma test_lower (ho : IsOpen U) (hk : Bornology.IsBounded U) (hp : IsNeumannHeatKernel U p)
    (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t) {V : Set (Space n)} (hV : V ∈ 𝓝 y)
    (h : ∀ f : Space n → ℝ, Continuous f → (∀ w, 0 ≤ f w) → Function.support f ⊆ V →
      a * (∫ w in U, f w) ≤ ∫ w in U, p x w t * f w) : a ≤ p x y t := by
  by_contra! hn
  have hc := (hp.1 x hx t ht).continuousAt (ho.mem_nhds hy)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hV (ho.mem_nhds hy)) (hc.eventually (gt_mem_nhds hn)))
  let χ : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : Function.support χ = ball y r := χ.support_eq
  have hi : Integrable χ (volume.restrict U) :=
    (χ.continuous.continuousOn.integrableOn_compact hk.isCompact_closure).mono_set subset_closure
  obtain ⟨_, _, hχ⟩ := hp.2 χ χ.continuous.continuousOn
  have hχi : Integrable (fun w => p x w t * χ w) (volume.restrict U) := (hχ x hx t ht).1
  let g := fun w => a * χ w - p x w t * χ w
  have hg : ∀ w ∈ ball y r, 0 < g w := by
    intro w hw
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (hsub hw).2 (χ.pos_of_mem_ball hw))
  have hg0 : 0 ≤ g := by
    intro w
    by_cases hw : w ∈ ball y r
    · exact (hg w hw).le
    · have he : χ w = 0 := not_ne_iff.mp (fun hne => hw (hs ▸ Function.mem_support.mpr hne))
      simp [g, he]
  have hpos : 0 < ∫ w in U, g w := by
    apply (integral_pos_iff_support_of_nonneg hg0 ((hi.const_mul a).sub hχi)).mpr
    rw [Measure.restrict_apply' ho.measurableSet]
    exact (isOpen_ball.measure_pos volume ⟨y, mem_ball_self hr⟩).trans_le
      (measure_mono fun w hw => ⟨(hg w hw).ne', (hsub hw).1.2⟩)
  have hle := h χ χ.continuous χ.nonneg' (hs.subset.trans (fun _ hw => (hsub hw).1.1))
  dsimp only [g] at hpos
  rw [integral_sub (hi.const_mul a) hχi, integral_const_mul] at hpos
  exact (sub_pos.mp hpos).not_ge hle

lemma positive_kernel (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t) :
    0 ≤ p x y t := by
  apply test_lower ho hk hp hx hy ht (ho.mem_nhds hy)
  intro f hf h0 _
  obtain ⟨w, hw, hw'⟩ := hp.2 f hf.continuousOn
  rw [zero_mul, ← (hw' x hx t ht).2]
  exact nonnegative ho hk hb hw (fun z _ => h0 z) ht.le (subset_closure hx)

lemma transfer (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (hs : 0 < s) (hB : B ⊆ U) (hm : MeasurableSet B) (hb0 : 0 ≤ b)
    (ha : a ≤ ∫ z in B, p x z t)
    (hl : ∀ᶠ w in 𝓝 y, ∀ z ∈ B, b ≤ p z w s) :
    a * b ≤ p x y (t + s) := by
  apply test_lower ho hk hp hx hy (add_pos ht hs)
    (V := {w | ∀ z ∈ B, b ≤ p z w s}) hl
  intro f hf h0 hsup
  obtain ⟨w, hw, hw'⟩ := hp.2 f hf.continuousOn
  have hfi : Integrable f (volume.restrict U) :=
    (hf.continuousOn.integrableOn_compact hk.isCompact_closure).mono_set subset_closure
  have hw0 {j} (hj : j ∈ closure U) : 0 ≤ w s j := nonnegative ho hk hb hw (fun z _ => h0 z) hs.le hj
  have hlow : ∀ z ∈ B, b * (∫ j in U, f j) ≤ w s z := by
    intro z hz
    obtain ⟨hi, he⟩ := hw' z (hB hz) s hs
    rw [he, ← integral_const_mul]
    apply setIntegral_mono_on (hfi.const_mul b) hi ho.measurableSet
    intro j _
    by_cases hj : f j = 0
    · simp [hj]
    exact mul_le_mul_of_nonneg_right (hsup (Function.mem_support.mpr hj) z hz) (h0 j)
  obtain ⟨hi, he⟩ := evolve ho hk hb hp hw hx ht hs.le
  rw [← (hw' x hx _ (add_pos ht hs)).2, he, mul_assoc]
  let c := b * ∫ j in U, f j
  have hc : 0 ≤ c := mul_nonneg hb0 (setIntegral_nonneg ho.measurableSet fun j _ => h0 j)
  have hpi : Integrable (fun z => p x z t) (volume.restrict B) :=
    (mass ho hk hb hp hx ht).1.mono_set hB
  calc
    _ ≤ (∫ z in B, p x z t) * c := mul_le_mul_of_nonneg_right ha hc
    _ = ∫ z in B, p x z t * c := (integral_mul_const c _).symm
    _ ≤ ∫ z in B, p x z t * w s z :=
      setIntegral_mono_on (hpi.mul_const c) (hi.mono_set hB) hm fun z hz =>
        mul_le_mul_of_nonneg_left (hlow z hz) (positive_kernel ho hk hb hp hx (hB hz) ht)
    _ ≤ _ := setIntegral_mono_set hi (ae_restrict_of_forall_mem ho.measurableSet
      fun z hz => mul_nonneg (positive_kernel ho hk hb hp hx hz ht)
        (hw0 (subset_closure hz))) (Eventually.of_forall fun _ => @hB _)

lemma propagate (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (hs : 0 < s) (hB : B ⊆ U) (hm : MeasurableSet B) (hb0 : 0 ≤ b)
    (ha : ∀ z ∈ B, a ≤ p x z t)
    (hl : ∀ᶠ w in 𝓝 y, ∀ z ∈ B, b ≤ p z w s) :
    volume.real B * a * b ≤ p x y (t + s) := by
  apply transfer ho hk hb hp hx hy ht hs hB hm hb0 _ hl
  rw [← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (hk.subset hB).measure_lt_top.ne)
    ((mass ho hk hb hp hx ht).1.mono_set hB) hm ha

lemma persist (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (hy : y ∈ U) (ht : s < t)
    (hs : 0 < s) (hb0 : 0 ≤ b) (hl : ∀ z ∈ U, ∀ w ∈ U, b ≤ p z w s) :
    b ≤ p x y t := by
  have hh := transfer ho hk hb hp hx hy (sub_pos.mpr ht) hs Subset.rfl ho.measurableSet
    hb0 (mass ho hk hb hp hx (sub_pos.mpr ht)).2.ge
    (show ∀ᶠ w in 𝓝 y, ∀ z ∈ U, b ≤ p z w s from
      (eventually_mem_set.mpr (ho.mem_nhds hy)).mono fun w hw z hz => hl z hz w hw)
  simpa using hh

end Heat453486
end

/-!
# Concentration of Euclidean Gaussian initial data

The mass on the entire space is independent of the scale. Away from the
center the Gaussian tends uniformly to zero as the scale tends to zero.
Together these facts allow a pointwise test of the kernel.

For the test, separate the integration region into a small neighborhood
where the kernel has a strict upper bound and its complement where the
Gaussian is small. The kernel has unit mass, so its behavior near the
boundary of the domain needs no additional estimate.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {y : Space n} {t s a : ℝ}

def bell (y : Space n) (s : ℝ) (x : Space n) : ℝ :=
  (s ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-(dist x y ^ 2) / (4 * s))

def weight (n : ℕ) := (4 * Real.pi) ^ ((n : ℝ) / 2)

lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

lemma bell_pos (y : Space n) (hs : 0 < s) (x : Space n) : 0 < bell y s x := by
  unfold bell
  positivity

lemma bell_continuous (y : Space n) (_hs : 0 < s) : Continuous (bell y s) := by
  unfold bell
  fun_prop (disch := positivity)

lemma bell_integral (y : Space n) (hs : 0 < s) :
    ∫ x, bell y s x = weight n := by
  let b := (4 * s)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have he : bell y s = fun x =>
      (s ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-b * ‖x - y‖ ^ 2) := by
    funext x
    rw [bell, dist_eq_norm]
    unfold b
    ring_nf
  rw [he, integral_const_mul, integral_sub_right_eq_self
    (fun x => Real.exp (-b * ‖x‖ ^ 2)) y,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have hf : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hf, show Real.pi / b = s * (4 * Real.pi) by unfold b; rw [div_inv_eq_mul]; ring,
    Real.mul_rpow hs.le (by positivity), inv_mul_cancel_left₀ (by positivity)]
  rfl

lemma bell_upper (y : Space n) (hs : 0 < s) :
    (∫ x in U, bell y s x) ≤ weight n := by
  have hi : Integrable (bell y s) :=
    Integrable.of_integral_ne_zero ((bell_integral y hs).trans_ne (weight_pos n).ne')
  exact (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    (bell_pos y hs x).le)).trans_eq (bell_integral y hs)

lemma bell_tail (y : Space n) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, r ≤ dist x y → bell y s x ≤ a := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2)
    (r ^ 2 / 4) (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds ha)] with s hs hh x hx
  have hs' : 0 < s := hs
  simp only [Function.comp_apply, Real.inv_rpow hs'.le] at hh
  apply le_trans _ hh.le
  unfold bell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, show -(r ^ 2 / 4) * s⁻¹ = -(r ^ 2) / (4 * s) by ring]
  exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hr.le hx 2)) (by positivity)

lemma bell_test (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (hl : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v, NeumannHeatSolution U (bell y s) v → a ≤ v t x) :
    a / weight n ≤ p x y t := by
  by_contra! hn
  obtain ⟨b, hb1, hb2⟩ := exists_between hn
  have hb0 := (positive_kernel ho hk hb hp hx hy ht).trans hb1.le
  let e := (a - b * weight n) / 2
  have he : 0 < e := half_pos (sub_pos.mpr ((lt_div_iff₀ (weight_pos n)).mp hb2))
  have hc := (hp.1 x hx t ht).continuousAt (ho.mem_nhds hy)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hc.eventually (gt_mem_nhds hb1))
  obtain ⟨s, hs, hl', htail⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from
    self_mem_nhdsWithin).and (hl.and (bell_tail y hr he))).exists
  obtain ⟨v, hv, hv'⟩ := hp.2 (bell y s) (bell_continuous y hs).continuousOn
  obtain ⟨hi, hvx⟩ := hv' x hx t ht
  obtain ⟨hpi, hm⟩ := mass ho hk hb hp hx ht
  have hi' : Integrable (bell y s) (volume.restrict U) :=
    ((bell_continuous y hs).continuousOn.integrableOn_compact hk.isCompact_closure
      ).mono_set subset_closure
  have hpi' : Integrable (fun w => p x w t) (volume.restrict U) := hpi
  have hu : v t x ≤ b * weight n + e := by
    rw [hvx]
    apply le_trans (setIntegral_mono_on hi ((hi'.const_mul b).add (hpi'.mul_const e))
      ho.measurableSet ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (hi'.const_mul b) (hpi'.mul_const e), integral_const_mul,
        integral_mul_const, hm, one_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (bell_upper y hs) hb0) _
    intro w hw
    have hw0 := positive_kernel ho hk hb hp hx hw ht
    have hf0 := (bell_pos y hs w).le
    by_cases hwr : dist w y < r
    · have hw' : p x w t < b := hr' hwr
      exact (mul_le_mul_of_nonneg_right hw'.le hf0).trans
        (le_add_of_nonneg_right (mul_nonneg hw0 he.le))
    exact (mul_le_mul_of_nonneg_left (htail w (not_lt.mp hwr)) hw0).trans
      (le_add_of_nonneg_left (mul_nonneg hb0 hf0))
  unfold e at he hu
  linarith [hl' v hv]

end Heat453486
end

/-!
# Local subsolutions and the kernel

Intersect the domain with a ball centered at the source. Subtract one
from the shifted subsolution to control the spherical part of the boundary.
On the rest use the defining function of the original domain.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {y : Space n} {t s r T : ℝ}

/-- Conditions for a local subsolution with a Gaussian upper envelope. -/
structure LocalLower (U : Set (Space n)) (y : Space n) (r T : ℝ)
    (g : ℝ → Space n → ℝ) : Prop where
  cont : ContinuousOn (fun q : ℝ × Space n => g q.1 q.2)
    (Ioc 0 T ×ˢ (closure U ∩ closedBall y r))
  upper : ∀ a ∈ Ioc 0 T, ∀ z ∈ closure U ∩ closedBall y r, g a z ≤ bell y a z
  side : ∀ a ∈ Ioc 0 T, ∀ z ∈ closure U, dist z y = r → g a z ≤ 1
  interior : ∀ a ∈ Ioc 0 T, ∀ z ∈ U ∩ ball y r, ContDiffAt ℝ 2 (g a) z ∧
    ∃ d, HasDerivAt (fun j => g j z) d a ∧ d ≤ Δ (g a) z
  flux : ∀ a ∈ Ioc 0 T, ∀ z ∈ frontier U ∩ ball y r, ∃ ρ, DefinesBoundaryAt U z ρ ∧
    ∃ L : Space n →L[ℝ] ℝ, HasFDerivAt (g a) L z ∧ 0 ≤ L (-gradient ρ z)

lemma compare_local (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hu : NeumannHeatSolution U (bell y s) u) (hl : LocalLower U y r T v)
    (hs : 0 < s) (ht : 0 < t) (hT : t + s ≤ T) (hx : x ∈ U ∩ ball y r) :
    v (t + s) x - 1 ≤ u t x := by
  let V := U ∩ ball y r
  have hVo : IsOpen V := ho.inter isOpen_ball
  have hVU : V ⊆ U := inter_subset_left
  have hsub : closure V ⊆ closure U ∩ closedBall y r :=
    (closure_inter_subset_inter_closure _ _).trans
      (inter_subset_inter Subset.rfl closure_ball_subset_closedBall)
  have htime : ∀ a ∈ Icc 0 t, a + s ∈ Ioc 0 T :=
    fun a ha => ⟨add_pos_of_nonneg_of_pos ha.1 hs, (add_le_add_left ha.2 _).trans hT⟩
  let w := fun a => u a - v (a + s) + fun _ => (1 : ℝ)
  have hc : ContinuousOn (fun q : ℝ × Space n => w q.1 q.2) (Icc 0 t ×ˢ closure V) := by
    have hcu := hu.1.mono (prod_mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self) (closure_mono hVU))
    have hcv := hl.cont.comp' (s := Icc 0 t ×ˢ closure V)
      (f := fun q : ℝ × Space n => (q.1 + s, q.2)) (by fun_prop)
      (fun _ h => ⟨htime _ h.1, hsub h.2⟩)
    exact (hcu.sub hcv).add continuousOn_const
  have hi : InteriorBound V w t 0 := by
    intro a ha z hz
    obtain ⟨_, hu2, htu, _⟩ := hu.2.2 a ha.1
    have hu' := hu2.contDiffAt (ho.mem_nhds hz.1)
    obtain ⟨hv, d, hd, he⟩ := hl.interior _ (htime a ⟨ha.1.le, ha.2⟩) z hz
    have hd' : HasDerivAt (fun j => v (j + s) z) d a := by
      simpa [Function.comp_def] using hd.comp a ((hasDerivAt_id' a).add_const s)
    have hone : ContDiffAt ℝ 2 (fun _ : Space n => (1 : ℝ)) z := contDiffAt_const
    have hdiff : ContDiffAt ℝ 2 (u a - v (a + s)) z := hu'.sub hv
    refine ⟨hdiff.add hone, _, ((htu z hz.1).sub hd').add_const 1, ?_⟩
    dsimp only [w]
    rw [hdiff.laplacian_add hone, hu'.laplacian_sub hv, InnerProductSpace.laplacian_const,
      Pi.zero_apply]
    linarith
  have hf : MixedFlux V w t := by
    intro a ha z hz hn
    have hzc := hsub (frontier_subset_closure hz)
    have has := htime a ⟨ha.1.le, ha.2⟩
    have hzb : z ∈ ball y r := by
      by_contra h
      have he := le_antisymm (show dist z y ≤ r from hzc.2) (not_lt.mp h)
      have hv := hl.side _ has z hzc.1 he
      have hu0 := nonnegative ho hk hb hu (fun j _ => (bell_pos y hs j).le) ha.1.le hzc.1
      change u a z - v (a + s) z + 1 < 0 at hn
      linarith
    have hzU : z ∈ frontier U := by
      rw [ho.frontier_eq]
      rw [hVo.frontier_eq] at hz
      exact ⟨hzc.1, fun h => hz.2 ⟨h, hzb⟩⟩
    obtain ⟨ρ, hρ, L, hL, hl'⟩ := hl.flux _ has z ⟨hzU, hzb⟩
    have hρ' : DefinesBoundaryAt V z ρ := by
      refine ⟨hρ.1, hρ.2.1, hρ.2.2.1, ?_⟩
      filter_upwards [hρ.2.2.2, isOpen_ball.mem_nhds hzb] with j hj hj'
      simp [V, hj, hj']
    obtain ⟨hd, _, _, hfu⟩ := hu.2.2 a ha.1
    have hdu := (hd.differentiableOn (by simp) _ hzc.1).hasFDerivWithinAt.mono (closure_mono hVU)
    refine ⟨ρ, hρ', _, (hdu.sub hL.hasFDerivWithinAt).add_const 1, ?_⟩
    rw [sub_apply, map_neg, hfu z hzU ρ hρ, neg_zero]
    exact sub_nonpos.mpr hl'
  have h0 : ∀ z ∈ closure V, 0 ≤ w 0 z := by
    intro z hz
    change 0 ≤ u 0 z - v (0 + s) z + 1
    rw [hu.2.1 (hsub hz).1, zero_add]
    exact add_nonneg (sub_nonneg.mpr (hl.upper _ ⟨hs, by linarith⟩ _ (hsub hz))) one_pos.le
  have h := mixed_comparison hVo (hk.subset hVU).isCompact_closure hc hi hf h0 ht.le
    (subset_closure hx)
  change 0 ≤ u t x - v (t + s) x + 1 at h
  linarith

lemma local_kernel_bound (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hl : LocalLower U y r T v)
    (ht : 0 < t) (hT : t < T) (hx : x ∈ U ∩ ball y r) (hy : y ∈ U) :
    (v t x - 1) / weight n ≤ p x y t := by
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have hlt := (lt_div_iff₀ (weight_pos n)).mp ha
  have hcont : ContinuousAt (fun s => v (t + s) x - 1) 0 := by
    have hc := hl.cont.comp' (f := fun s : ℝ => (t + s, x))
      (s := Ioo (-t) (T - t)) (by fun_prop)
      (by
        intro s hs
        exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
          subset_closure hx.1, ball_subset_closedBall hx.2⟩)
    exact (hc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).sub continuousAt_const
  have hlt' : a * weight n < v (t + 0) x - 1 := by simpa using hlt
  rw [← mul_div_cancel_right₀ a (weight_pos n).ne']
  apply bell_test ho hk hb hp hx.1 hy ht
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < T - t by linarith),
    (hcont.eventually (lt_mem_nhds hlt')).filter_mono nhdsWithin_le_nhds] with s hs hs' hh
  intro w hw
  exact hh.le.trans (compare_local ho hk hb hw hl hs ht (by linarith [hs'.2]) hx)

end Heat453486
end

/-!
# Finite intrinsic lengths

Bound variation on each half of a concatenation separately. The relation
of being joined by a finite length path is locally true and transitive.
Connectedness then gives finiteness before conversion to real lengths.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

open scoped unitInterval
variable {y : Space n}

lemma segment_length (x y : Space n) :
    eVariationOn (Path.segment x y) univ ≤ ENNReal.ofReal (dist x y) := by
  let g := fun t : ℝ => t • (y - x) + x
  have hl : LipschitzWith (nndist x y) g := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (a • (y - x) + x) (b • (y - x) + x) ≤ dist x y * dist a b
    rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, norm_sub_rev y x,
      ← dist_eq_norm, ← dist_eq_norm, mul_comm]
  have hc : eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal (dist x y) := by
    have hh := hl.lipschitzOnWith.comp_eVariationOn_le (g := id)
      (s := Icc 0 1) (mapsTo_univ id _)
    rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.coe_nnreal_eq] at hh
    exact hh
  have he : ⇑(Path.segment x y) = g ∘ (Subtype.val : I → ℝ) := by
    ext t
    rw [Path.segment_apply, AffineMap.lineMap_apply_module']
    rfl
  rw [he]
  exact (eVariationOn.comp_le_of_monotoneOn g (Subtype.val : I → ℝ) (t := univ) (s := Icc 0 1) (fun _ _ _ _ h => h)
    (fun t _ => t.property)).trans hc

lemma trans_length (a : Path x y) (b : Path y z) :
    eVariationOn (a.trans b) univ ≤ eVariationOn a univ + eVariationOn b univ := by
  let m : I := ⟨1/2, by constructor <;> norm_num⟩
  let l := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t.val)
  let r := fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * t.val - 1)
  have hl : Monotone l := fun _ _ h => monotone_projIcc _ (by gcongr)
  have hr : Monotone r := fun _ _ h => monotone_projIcc _ (by gcongr)
  have h1 : EqOn (a.trans b) (a ∘ l) (Icc ⊥ m) := by
    intro t ht
    have hh : t.val ≤ 1 / 2 := ht.2
    rw [Path.trans_apply, dif_pos hh, Function.comp_apply]
    dsimp only [l]
    rw [projIcc_of_mem _ (show 2 * t.val ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [t.property.1], by linarith⟩)]
  have h2 : EqOn (a.trans b) (b ∘ r) (Icc m ⊤) := by
    intro t ht
    have hh : 1 / 2 ≤ t.val := ht.1
    rw [Path.trans_apply, Function.comp_apply]
    dsimp only [r]
    rw [projIcc_of_mem _ (show 2 * t.val - 1 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith [t.property.2]⟩)]
    split
    · rename_i he
      have he1 : (⟨2 * t.val, by constructor <;> linarith⟩ : I) = 1 :=
        Subtype.ext (show 2 * t.val = 1 by linarith)
      have he0 : (⟨2 * t.val - 1, by constructor <;> linarith⟩ : I) = 0 :=
        Subtype.ext (show 2 * t.val - 1 = 0 by linarith)
      rw [he1, he0, a.target, b.source]
    · rfl
  have he := eVariationOn.Icc_add_Icc (a.trans b) (bot_le : ⊥ ≤ m) le_top (mem_univ m)
  simp only [univ_inter, Icc_bot_top] at he
  rw [← he, eVariationOn.congr h1, eVariationOn.congr h2]
  exact add_le_add (eVariationOn.comp_le_of_monotoneOn a l (hl.monotoneOn _) (mapsTo_univ _ _))
    (eVariationOn.comp_le_of_monotoneOn b r (hr.monotoneOn _) (mapsTo_univ _ _))

def Route (U : Set (Space n)) (x y : Space n) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ γ : Path x y, range γ ⊆ U ∧ eVariationOn γ univ ≤ ENNReal.ofReal L

lemma route_segment (h : segment ℝ x y ⊆ U) : Route U x y (dist x y) :=
  ⟨dist_nonneg, Path.segment x y, by rwa [Path.range_segment], segment_length x y⟩

lemma Route.join {L M : ℝ} (ha : Route U x y L) (hb : Route U y z M) :
    Route U x z (L + M) := by
  obtain ⟨hl, a, h1, h2⟩ := ha
  obtain ⟨hm, b, h3, h4⟩ := hb
  refine ⟨add_nonneg hl hm, a.trans b, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset h1 h3
  · rw [ENNReal.ofReal_add hl hm]
    exact (trans_length a b).trans (add_le_add h2 h4)

lemma has_route (ho : IsOpen U) (hc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ L, Route U x y L := by
  apply hc.isPreconnected.induction₂' (fun a b => ∃ L, Route U a b L) _ _ hx hy
  · intro a ha
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho a ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
    have hs := ((convex_ball a r).segment_subset (mem_ball_self hr) hb).trans hsub
    exact ⟨⟨_, route_segment hs⟩, ⟨_, route_segment (by rwa [segment_symm])⟩⟩
  · rintro a b c _ _ _ ⟨L, hL⟩ ⟨M, hM⟩
    exact ⟨_, hL.join hM⟩

lemma Route.bound {L : ℝ} (h : Route U x y L) : innerDistance U x y ≤ L := by
  obtain ⟨hl, γ, hγ, hv⟩ := h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)).trans hv)).trans_eq
      (ENNReal.toReal_ofReal hl)

lemma close_route (ho : IsOpen U) (hc : IsConnected U) (hx : x ∈ U) (hy : y ∈ U)
    {L : ℝ} (hl : innerDistance U x y < L) : Route U x y L := by
  obtain ⟨M, _, γ, hγ, hv⟩ := has_route ho hc hx hy
  let D := ⨅ (a : Path x y) (_ : range a ⊆ U), eVariationOn a univ
  have hd : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (iInf_le_of_le γ (iInf_le_of_le hγ hv))
  have hlt : D < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr hl
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hs, hh⟩ := iInf_lt_iff.mp hb
  exact ⟨(ENNReal.toReal_nonneg.trans hl.le), b, hs, hh.le⟩

end Heat453486
end

/-!
# Chaining along paths of bounded variation

Find the first step by crossing a sphere of radius $r$ or by taking the
endpoint if it is close enough. Variation on the remaining interval
decreases by at least $r$ in the crossing case.

Allow both endpoints of the kernel estimate to move by less than $r$.
This leaves an open neighborhood for testing the last integration variable.
Each step uses the near-diagonal estimate up to distance $3r$.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

open scoped unitInterval
variable {y : Space n} {r L s a c : ℝ}

lemma split_path (γ : Path x y) (i : I) (hr : 0 < r) (hL : 0 ≤ L)
    (hv : eVariationOn γ (Icc i 1) ≤ ENNReal.ofReal (r + L)) :
    ∃ j : I, dist (γ i) (γ j) ≤ r ∧ eVariationOn γ (Icc j 1) ≤ ENNReal.ofReal L := by
  by_cases h : dist (γ i) (γ 1) ≤ r
  · refine ⟨1, h, ?_⟩
    simp only [Icc_self]
    simp
  have hi : i ≤ 1 := i.property.2
  obtain ⟨j, hj, he⟩ := intermediate_value_Icc hi
    (f := fun j => dist (γ i) (γ j))
    (continuous_const.dist γ.continuous |>.continuousOn)
    (show r ∈ Icc (dist (γ i) (γ i)) (dist (γ i) (γ 1)) from
      ⟨by simpa using hr.le, (not_le.mp h).le⟩)
  refine ⟨j, he.le, ?_⟩
  have hh := eVariationOn.Icc_add_Icc γ hj.1 hj.2 (mem_univ j)
  simp only [univ_inter] at hh
  have hd := eVariationOn.edist_le γ (left_mem_Icc.mpr hj.1) (right_mem_Icc.mpr hj.1)
  change dist (γ i) (γ j) = r at he
  rw [edist_dist, he] at hd
  rw [ENNReal.ofReal_add hr.le hL, ← hh] at hv
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    ((add_le_add_left hd _).trans hv)

lemma chain_step (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hp : IsNeumannHeatKernel U p) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hc : 0 < c)
    (hvol : ∀ z ∈ U, c ≤ volume.real (U ∩ ball z r))
    (hnear : ∀ w ∈ U, ∀ z ∈ U, dist w z ≤ 3 * r → a ≤ p w z s)
    (γ : Path x y) (hγ : range γ ⊆ U) (k : ℕ) (i : I)
    (hv : eVariationOn γ (Icc i 1) ≤ ENNReal.ofReal (((k : ℝ) + 1) * r))
    (hx : z ∈ U) (hz : dist z (γ i) < r) {w : Space n} (hy : w ∈ U) (hw : dist w y < r) :
    a * (c * a) ^ k ≤ p z w (((k : ℝ) + 1) * s) := by
  induction k generalizing i z w with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] at hv ⊢
    have hd := eVariationOn.edist_le γ (left_mem_Icc.mpr (show i ≤ 1 from i.property.2))
      (right_mem_Icc.mpr (show i ≤ 1 from i.property.2))
    rw [γ.target, edist_dist] at hd
    have he := (ENNReal.ofReal_le_ofReal_iff hr.le).mp (hd.trans hv)
    exact hnear z hx w hy (by linarith [dist_triangle z (γ i) y, dist_triangle z y w, dist_comm w y])
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm] at hv
    obtain ⟨j, hj, hv'⟩ := split_path γ i hr (by positivity) hv
    have hjU := hγ (mem_range_self j)
    let B := U ∩ ball (γ j) r
    have hB : B ⊆ U := inter_subset_left
    have hBm := ho.measurableSet.inter (measurableSet_ball (x := γ j) (ε := r))
    have hfirst : ∀ v ∈ B, a ≤ p z v s := by
      intro v hvB
      apply hnear z hx v hvB.1
      have hd : dist v (γ j) < r := hvB.2
      linarith [dist_triangle z (γ i) (γ j), dist_triangle z (γ j) v, dist_comm v (γ j)]
    have hlast : ∀ᶠ w in 𝓝 w, ∀ v ∈ B, a * (c * a) ^ k ≤ p v w (((k : ℝ) + 1) * s) := by
      filter_upwards [ho.mem_nhds hy, isOpen_ball.mem_nhds (show w ∈ ball y r from hw)] with w hw hwy v hvB
      exact ih j hv' hvB.1 hvB.2 hw hwy
    have hstep := propagate ho hk hb hp hx hy hs (by positivity) hB hBm (by positivity)
      hfirst hlast
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (((k : ℝ) + 1) * s)]
    refine le_trans ?_ hstep
    calc
      _ = c * a * (a * (c * a) ^ k) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; exact hvol _ hjU

lemma chain (ho : IsOpen U) (hcon : IsConnected U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) (hp : IsNeumannHeatKernel U p)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hc : 0 < c)
    (hvol : ∀ z ∈ U, c ≤ volume.real (U ∩ ball z r))
    (hnear : ∀ w ∈ U, ∀ z ∈ U, dist w z ≤ 3 * r → a ≤ p w z s)
    (hx : x ∈ U) (hy : y ∈ U) (k : ℕ)
    (hl : innerDistance U x y < ((k : ℝ) + 1) * r) :
    a * (c * a) ^ k ≤ p x y (((k : ℝ) + 1) * s) := by
  obtain ⟨_, γ, hγ, hv⟩ := close_route ho hcon hx hy hl
  have he : Icc (0 : I) 1 = univ := Icc_bot_top
  exact chain_step ho hk hb hp hr hs ha hc hvol hnear γ hγ k 0
    (he.symm ▸ hv) hx (by simpa using hr) hy (by simpa using hr)

lemma choose_steps {t D R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ∃ (k : ℕ) (s : ℝ), 0 < s ∧ s ≤ t ∧ ((k : ℝ) + 1) * s = t ∧
      D < ((k : ℝ) + 1) * (R * Real.sqrt s) ∧ (k : ℝ) ≤ D ^ 2 / (R ^ 2 * t) + 1 := by
  let k := ⌈D ^ 2 / (R ^ 2 * t)⌉₊
  let s := t / ((k : ℝ) + 1)
  have hp : 0 < (k : ℝ) + 1 := by positivity
  have hs : 0 < s := div_pos ht hp
  have he : ((k : ℝ) + 1) * s = t := mul_div_cancel₀ t hp.ne'
  refine ⟨k, s, hs, ?_, he, ?_, (Nat.ceil_lt_add_one (by positivity)).le⟩
  · exact (div_le_self ht.le (by simp))
  have hd : D ^ 2 < ((k : ℝ) + 1) * (R ^ 2 * t) :=
    (div_lt_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans_lt (lt_add_one _))
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ < ((k : ℝ) + 1) * (R ^ 2 * t) := hd
    _ = _ := by rw [← he, mul_pow, mul_pow, Real.sq_sqrt hs.le]; ring

end Heat453486
end

/-!
# Cones and intrinsic diameter

A strict inward direction works for all nearby points and directions.
Each sufficiently small neighborhood admits a common interior point
visible by segments. Compactness bounds the cost of joining pairs.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

lemma local_cone (ho : IsOpen U) (hb : HasC2Boundary U) (hz : z ∈ closure U) :
    ∃ (v : Space n) (e : ℝ), 0 < e ∧
      ∀ᶠ x in 𝓝 z, x ∈ U → ∀ w ∈ ball v e, ∀ t ∈ Icc (0 : ℝ) e, x + t • w ∈ U := by
  obtain ⟨ρ, v, hρ, hneg⟩ : ∃ (ρ : Space n → ℝ) (v : Space n),
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 ρ y ∧ (y ∈ U ↔ ρ y < 0)) ∧
      fderiv ℝ ρ z v ≤ 0 ∧ (v = 0 ∧ ρ = (fun _ => -1) ∨ fderiv ℝ ρ z v < 0) := by
    by_cases h : z ∈ U
    · refine ⟨fun _ => -1, 0, ?_, by simp⟩
      filter_upwards [ho.mem_nhds h] with y hy
      exact ⟨contDiffAt_const, by simp [hy]⟩
    obtain ⟨ρ, hρ⟩ := hb z (by rw [ho.frontier_eq]; exact ⟨hz, h⟩)
    have hn : fderiv ℝ ρ z (-gradient ρ z) < 0 := by
      rw [← inner_gradient_left, inner_neg_right]
      exact neg_neg_of_pos (real_inner_self_pos.mpr hρ.2.2.1)
    exact ⟨ρ, _, (hρ.1.eventually (by simp)).and hρ.2.2.2, hn.le, Or.inr hn⟩
  let a := fun q : Space n × Space n × ℝ => q.1 + q.2.2 • q.2.1
  have ha : Continuous a := by unfold a; fun_prop
  have he : a (z, v, 0) = z := by simp [a]
  have ht : Tendsto a (𝓝 (z, v, 0)) (𝓝 z) := by
    simpa only [he] using ha.tendsto (z, v, (0 : ℝ))
  have hder : ∀ᶠ q : Space n × Space n × ℝ in 𝓝 (z, v, 0),
      fderiv ℝ ρ (a q) q.2.1 ≤ 0 := by
    rcases hneg.2 with ⟨_, rfl⟩ | hn
    · simp
    have hc : ContinuousAt (fun q : Space n × Space n × ℝ =>
        fderiv ℝ ρ (a q) q.2.1) (z, v, 0) :=
      (((hρ.self_of_nhds.1.continuousAt_fderiv (by simp)).comp_of_eq
        ha.continuousAt he)).clm_apply (by fun_prop)
    exact (hc.eventually (gt_mem_nhds (by simpa [he] using hn :
      fderiv ℝ ρ (a (z, v, 0)) v < 0))).mono fun _ h => h.le
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_nhds_prod_iff.mp ((ht.eventually hρ).and hder)
  obtain ⟨A, hA, B, hB, hab⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp hB
  let e := min r (s / 2)
  refine ⟨v, e, by unfold e; positivity, ?_⟩
  filter_upwards [hV, hρ] with x hx hdx
  intro hxu w hw t ht'
  have hwA := hr' (ball_subset_ball (min_le_left _ _) hw)
  have hline : ∀ j ∈ Icc (0 : ℝ) e, (ContDiffAt ℝ 2 ρ (x + j • w) ∧
      (x + j • w ∈ U ↔ ρ (x + j • w) < 0)) ∧ fderiv ℝ ρ (x + j • w) w ≤ 0 := by
    intro j hj
    have hjB : j ∈ B := by
      apply hs'
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hj.1]
      exact hj.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hs))
    exact hsub (show (x, w, j) ∈ V ×ˢ W from ⟨hx, hab ⟨hwA, hjB⟩⟩)
  let g := fun j : ℝ => ρ (x + j • w)
  have hd : ∀ j ∈ Icc (0 : ℝ) e, HasDerivAt g (fderiv ℝ ρ (x + j • w) w) j :=
    fun j hj => ((hline j hj).1.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt j
      (line_derivative x w j)
  have hm : AntitoneOn g (Icc 0 e) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun j hj => (hd j hj).continuousAt.continuousWithinAt
    · exact fun j hj => (hd j (interior_subset hj)).differentiableAt.differentiableWithinAt
    · intro j hj
      rw [(hd j (interior_subset hj)).deriv]
      exact (hline j (interior_subset hj)).2
  exact (hline t ht').1.2.mpr ((hm (left_mem_Icc.mpr (ht'.1.trans ht'.2)) ht' ht'.1).trans_lt
    (by simpa [g] using hdx.2.mp hxu))

lemma local_star (ho : IsOpen U) (hb : HasC2Boundary U) (hz : z ∈ closure U) :
    ∃ a ∈ U, ∀ᶠ x in 𝓝 z, x ∈ U → segment ℝ x a ⊆ U := by
  obtain ⟨v, e, he, hc⟩ := local_cone ho hb hz
  let a := z + e • v
  let w := fun x => e⁻¹ • (a - x)
  have hw : w z = v := by simp [w, a, inv_smul_smul₀ he.ne']
  have h : ∀ᶠ x in 𝓝 z, x ∈ U → segment ℝ x a ⊆ U := by
    have hct : Continuous w := by unfold w; fun_prop
    filter_upwards [hc, hct.continuousAt.eventually
      (ball_mem_nhds (w z) he)] with x hx hwx
    rw [hw] at hwx
    intro hxu
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have hh := hx hxu (w x) hwx (t * e)
      ⟨mul_nonneg ht.1 he.le, mul_le_of_le_one_left he.le ht.2⟩
    simpa [w, mul_smul, smul_inv_smul₀ he.ne'] using hh
  obtain ⟨x, hx, hxu⟩ := mem_closure_iff_nhds.mp hz _ h
  exact ⟨a, hx hxu (right_mem_segment ℝ x a), h⟩

lemma diameter (ho : IsOpen U) (hc : IsConnected U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) :
    ∃ D : ℝ, ∀ x ∈ U, ∀ y ∈ U, innerDistance U x y ≤ D := by
  let P := fun s : Set (Space n × Space n) =>
    ∃ D : ℝ, ∀ q ∈ s, q.1 ∈ U → q.2 ∈ U → innerDistance U q.1 q.2 ≤ D
  have h : P (closure U ×ˢ closure U) := by
    refine (hk.isCompact_closure.prod hk.isCompact_closure).induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨0, by simp⟩
    · rintro s t hst ⟨D, hD⟩
      exact ⟨D, fun q hq => hD q (hst hq)⟩
    · rintro s t ⟨D, hD⟩ ⟨E, hE⟩
      exact ⟨max D E, fun q hq hx hy => hq.elim
        (fun hq => (hD q hq hx hy).trans (le_max_left _ _))
        (fun hq => (hE q hq hx hy).trans (le_max_right _ _))⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨a, ha, hsa⟩ := local_star ho hb hx
      obtain ⟨b, hb', hsb⟩ := local_star ho hb hy
      obtain ⟨L, hL⟩ := has_route ho hc ha hb'
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hsa hsb),
        2 * diam U + L, ?_⟩
      rintro ⟨j, k⟩ ⟨hj, hk'⟩ hju hku
      have hh := ((route_segment (hj hju)).join hL).join
        (route_segment (by rw [segment_symm]; exact hk' hku))
      apply hh.bound.trans
      linarith [dist_le_diam_of_mem hk hju ha, dist_le_diam_of_mem hk hb' hku]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, fun x hx y hy => hD (x, y) ⟨subset_closure hx, subset_closure hy⟩ hx hy⟩

end Heat453486
end

/-!
# Uniform volume inside small balls

For a point $x$ near a fixed boundary chart, the cone of allowed
directions contains a ball of radius $e$ about a vector $v$. At time $t$
along these directions, the reachable points contain a ball of radius
$te$ about $x+tv$. All those points lie within $t(e+‖v‖)$ of $x$.

Scale $t$ linearly with the desired radius. Translation invariance and
homogeneity give a multiple of the Euclidean ball volume. This argument
also covers interior neighborhoods where the direction can be zero.

Compact induction over the closure takes minima of the local constants
and the admissible radii. The final form puts the radius on the diffusion
scale used in the chaining estimate.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

/-- The image of the direction ball at time $t$ stays in the prescribed neighborhood. -/
lemma cone_ball {v : Space n} {e t : ℝ} (ht : 0 < t)
    (ht' : t ≤ e) (hc : ∀ w ∈ ball v e, ∀ s ∈ Icc (0 : ℝ) e, x + s • w ∈ U) :
    ball (x + t • v) (t * e) ⊆ U ∩ ball x (t * (e + ‖v‖)) := by
  intro y hy
  have hd : dist y (x + t • v) < t * e := hy
  constructor
  · let w := t⁻¹ • (y - x)
    have hw : x + t • w = y := by simp [w, smul_inv_smul₀ ht.ne']
    have hw' : w ∈ ball v e := by
      rw [mem_ball, ← mul_lt_mul_iff_right₀ ht, ← abs_of_pos ht, ← Real.norm_eq_abs,
        ← dist_smul₀, ← dist_add_left x, hw]
      simpa [abs_of_pos ht] using hd
    exact hw ▸ hc w hw' t ⟨ht.le, ht'⟩
  · rw [mem_ball, mul_add]
    have h := dist_triangle y (x + t • v) x
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    linarith

/-- Translate and rescale the unit ball.
The formula also applies in dimension zero. -/
lemma ball_volume (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : Space n) 1) := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Space, Measure.real_def]

/-- One pair of constants works for every nearby interior center. -/
lemma local_volume (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    (hz : z ∈ closure U) :
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ x in 𝓝 z, x ∈ U → ∀ r ∈ Ioc (0 : ℝ) d,
      c * r ^ n ≤ volume.real (U ∩ ball x r) := by
  obtain ⟨v, e, he, hc⟩ := local_cone ho hb hz
  let L := e + ‖v‖
  have hL : 0 < L := by unfold L; positivity
  have hvol : 0 < volume.real (ball (0 : Space n) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨_, mem_ball_self one_pos⟩).ne'
    (measure_ball_lt_top.ne)
  refine ⟨(e / L) ^ n * volume.real (ball (0 : Space n) 1), by positivity,
    e * L, by positivity, ?_⟩
  filter_upwards [hc] with x hx
  intro hxu r hr
  have ht := div_pos hr.1 hL
  have hv := cone_ball ht ((div_le_iff₀ hL).mpr hr.2) (hx hxu)
  change ball _ _ ⊆ U ∩ ball x (r / L * L) at hv
  rw [div_mul_cancel₀ _ hL.ne'] at hv
  refine le_trans ?_ (measureReal_mono hv (hk.subset inter_subset_left).measure_lt_top.ne)
  rw [ball_volume _ (mul_pos ht he), show r / L * e = e / L * r by ring, mul_pow]
  exact le_of_eq (by ring)

/-- Take common constants over the compact closure. -/
lemma volume_lower (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U) :
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ x ∈ U, ∀ r ∈ Ioc (0 : ℝ) d,
      c * r ^ n ≤ volume.real (U ∩ ball x r) := by
  let P := fun s : Set (Space n) => ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∀ x ∈ s, x ∈ U →
    ∀ r ∈ Ioc (0 : ℝ) d, c * r ^ n ≤ volume.real (U ∩ ball x r)
  have hall : P (closure U) := by
    refine hk.isCompact_closure.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 1, one_pos, by simp⟩
    · rintro s t hst ⟨c, hc, d, hd, h⟩
      exact ⟨c, hc, d, hd, fun x hx => h x (hst hx)⟩
    · rintro s t ⟨c, hc, d, hd, h⟩ ⟨a, ha, b, hb', h'⟩
      refine ⟨min c a, lt_min hc ha, min d b, lt_min hd hb', ?_⟩
      rintro x (hx | hx) hu r ⟨hr, hr'⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (h x hx hu r ⟨hr, hr'.trans (min_le_left _ _)⟩)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          (h' x hx hu r ⟨hr, hr'.trans (min_le_right _ _)⟩)
    · intro x hx
      obtain ⟨c, hc, d, hd, h⟩ := local_volume ho hk hb hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, c, hc, d, hd, fun _ hy => hy⟩
  obtain ⟨c, hc, d, hd, h⟩ := hall
  exact ⟨c, hc, d, hd, fun x hx => h x (subset_closure hx) hx⟩

/-- Rescale the lower bound to balls of radius $R√s$. -/
lemma volume_parabolic (ho : IsOpen U) (hk : Bornology.IsBounded U) (hb : HasC2Boundary U)
    {R : ℝ} (hR : 0 < R) :
    ∃ c > (0 : ℝ), ∃ T > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) T, ∀ x ∈ U,
      c * s ^ ((n : ℝ) / 2) ≤ volume.real (U ∩ ball x (R * Real.sqrt s)) := by
  obtain ⟨c, hc, d, hd, h⟩ := volume_lower ho hk hb
  refine ⟨c * R ^ n, by positivity, (d / R) ^ 2, by positivity, ?_⟩
  rintro s ⟨hs, hs'⟩ x hx
  have hr := Real.sqrt_le_sqrt hs'
  rw [Real.sqrt_sq (by positivity)] at hr
  have he : R * Real.sqrt s ≤ d := by rw [mul_comm]; exact (le_div_iff₀ hR).mp hr
  refine le_trans ?_ (h x hx _ ⟨by positivity, he⟩)
  rw [mul_pow, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul hs.le, show 1 / (2 : ℝ) * n = n / 2 by ring]

end Heat453486
end

/-!
# From the near-diagonal estimate to all times

The ceiling in the step count costs one fixed factor in the prefactor.
At a fixed positive time, bounded intrinsic diameter gives a uniform
positive lower bound. Conservation of mass preserves that bound thereafter.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

def Near (U : Set (Space n)) (p : Space n → Space n → ℝ → ℝ) : Prop :=
  ∃ R > (0 : ℝ), ∃ a > (0 : ℝ), ∃ T > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) T,
    ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ 3 * (R * Real.sqrt s) →
      a / s ^ ((n : ℝ) / 2) ≤ p x y s

lemma step_loss {q R D t : ℝ} {k : ℕ} (hq : 0 < q) (hq' : q ≤ 1) (hR : 0 < R)
    (ht : 0 < t) (hk : (k : ℝ) ≤ D ^ 2 / (R ^ 2 * t) + 1) :
    q * Real.exp (-((-Real.log q / R ^ 2) * D ^ 2) / t) ≤ q ^ k := by
  calc
    _ = Real.exp ((D ^ 2 / (R ^ 2 * t) + 1) * Real.log q) := by
      rw [add_mul, one_mul, add_comm, Real.exp_add, Real.exp_log hq]
      congr 2
      field_simp
    _ ≤ Real.exp (k * Real.log q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk (Real.log_nonpos hq.le hq'))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hq]

lemma short_bound (ho : IsOpen U) (hcon : IsConnected U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) (hp : IsNeumannHeatKernel U p) (hn : Near U p) :
    ∃ A > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∃ T > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) T,
      ∀ x ∈ U, ∀ y ∈ U, A / t ^ ((n : ℝ) / 2) *
        Real.exp (-(H * innerDistance U x y ^ 2) / t) ≤ p x y t := by
  obtain ⟨R, hR, a, ha, T, hT, hnear⟩ := hn
  obtain ⟨c, hc, S, hS, hvol⟩ := volume_parabolic ho hk hb hR
  let q := min (c * a) 1
  have hq : 0 < q := lt_min (mul_pos hc ha) one_pos
  have hq' : q ≤ 1 := min_le_right _ _
  refine ⟨a * q, mul_pos ha hq, -Real.log q / R ^ 2,
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hq.le hq')) (sq_nonneg _),
    min T S, lt_min hT hS, ?_⟩
  rintro t ⟨ht, ht'⟩ x hx y hy
  obtain ⟨k, s, hs, hst, he, hd, hk'⟩ := choose_steps (D := innerDistance U x y) ht hR
  let d := (n : ℝ) / 2
  have hsd : 0 < s ^ d := Real.rpow_pos_of_pos hs _
  have hstep := chain ho hcon hk hb hp (mul_pos hR (Real.sqrt_pos_of_pos hs)) hs
    (div_pos ha hsd) (mul_pos hc hsd)
    (hvol s ⟨hs, hst.trans (ht'.trans (min_le_right _ _))⟩)
    (hnear s ⟨hs, hst.trans (ht'.trans (min_le_left _ _))⟩) hx hy k hd
  rw [he, show c * s ^ d * (a / s ^ d) = c * a by field_simp] at hstep
  have hpow := Real.rpow_le_rpow hs.le hst (show 0 ≤ d by unfold d; positivity)
  have hqk := step_loss hq hq' hR ht hk'
  refine le_trans ?_ hstep
  rw [mul_div_right_comm, mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_left ha.le hsd hpow)
    (hqk.trans (pow_le_pow_left₀ hq.le (min_le_left _ _) k))
    (by positivity) (by positivity)

lemma all_times (ho : IsOpen U) (hcon : IsConnected U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) (hp : IsNeumannHeatKernel U p) (hn : Near U p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ ((n : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t := by
  obtain ⟨A, hA, H, hH, T, hT, hshort⟩ := short_bound ho hcon hk hb hp hn
  obtain ⟨M, hM⟩ := diameter ho hcon hk hb
  let b := A * Real.exp (-(H * M ^ 2) / T)
  have hb' : 0 < b := by unfold b; positivity
  have hba : b ≤ A := mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hT.le))
  let C := max H (1 / b)
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  have hcb : 1 / C ≤ b := by
    have h := one_div_le_one_div_of_le (show 0 < 1 / b by positivity) (le_max_right H (1 / b))
    simpa [C] using h
  let d := (n : ℝ) / 2
  have hdn : 0 ≤ d := by unfold d; positivity
  refine ⟨C, hC, fun x hx y hy t ht => ?_⟩
  rw [div_mul_eq_div_div]
  rcases le_or_gt t T with h | h
  · apply le_trans _ (hshort t ⟨ht, h⟩ x hx y hy)
    apply mul_le_mul (div_le_div_of_nonneg_right (hcb.trans hba) (by positivity)) _
      (by positivity) (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) ht.le)
  have hlow : ∀ z ∈ U, ∀ w ∈ U, b / T ^ d ≤ p z w T := by
    intro z hz w hw
    apply le_trans _ (hshort T ⟨hT, le_rfl⟩ z hz w hw)
    unfold b
    rw [mul_div_right_comm]
    have hd : 0 ≤ innerDistance U z w := ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hd (hM z hz w hw) 2) hH)) hT.le)) (by positivity)
  apply le_trans _ (persist ho hk hb hp hx hy h hT (by positivity) hlow)
  refine le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)) ?_
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le
  · exact div_le_div₀ hb'.le hcb (by positivity) (Real.rpow_le_rpow hT.le h.le hdn)

theorem reduction (near : ∀ (n : ℕ), 0 < n → ∀ (U : Set (Space n)), IsOpen U →
    IsConnected U → Bornology.IsBounded U → HasC2Boundary U →
    ∀ p : Space n → Space n → ℝ → ℝ, IsNeumannHeatKernel U p → Near U p) :
    ∀ (n : ℕ) (U : Set (Space n)), IsOpen U → IsConnected U →
    Bornology.IsBounded U → HasC2Boundary U →
    ∀ p : Space n → Space n → ℝ → ℝ, IsNeumannHeatKernel U p →
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ ((n : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t := by
  intro m V ho hc hk hb P hp
  cases m with
  | zero => exact zero_dimension V ho hk hb P hp
  | succ m => exact all_times ho hc hk hb hp (near _ (Nat.succ_pos m) V ho hc hk hb P hp)

end Heat453486
end

/-!
# Uniform near-diagonal lower bound from local subsolutions

The exponential factor is bounded below whenever the phase is at most
twice the squared distance and the distance is at most three diffusion
lengths. In positive dimension the singular prefactor absorbs the fixed
loss on the artificial boundary. Compactness supplies a common time scale.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {y : Space n} {Q : Space n → ℝ} {K t : ℝ}

def packet (Q : Space n → ℝ) (K t : ℝ) (x : Space n) : ℝ :=
  (t ^ ((n : ℝ) / 2))⁻¹ * Real.exp ((-1 / (4 * t)) * Q x - K * Real.sqrt t)

lemma packet_upper (ht : 0 < t) (hK : 0 ≤ K) (hq : dist x y ^ 2 ≤ Q x) :
    packet Q K t x ≤ bell y t x := by
  unfold packet bell
  gcongr
  apply le_trans (sub_le_self _ (mul_nonneg hK (Real.sqrt_nonneg _)))
  rw [div_mul_eq_mul_div, neg_one_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg hq) (by positivity)

lemma packet_lower (ht : 0 < t) (hK : K * Real.sqrt t ≤ 1)
    (hd : dist x y ≤ 3 * Real.sqrt t) (hq : Q x ≤ 2 * dist x y ^ 2) :
    Real.exp (-6) / t ^ ((n : ℝ) / 2) ≤ packet Q K t x := by
  unfold packet
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, div_mul_eq_mul_div, neg_one_mul]
  have hq' := pow_le_pow_left₀ dist_nonneg hd 2
  rw [mul_pow, Real.sq_sqrt ht.le] at hq'
  have hh : -5 ≤ -Q x / (4 * t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

def PacketDomain (U : Set (Space n)) : Prop :=
  ∀ z ∈ closure U, ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ K ≥ (0 : ℝ),
    ∀ᶠ y in 𝓝 z, y ∈ U → ∃ Q : Space n → ℝ, LocalLower U y r T (packet Q K) ∧
      ∀ x ∈ U ∩ ball y r, Q x ≤ 2 * dist x y ^ 2

lemma packet_time (hn : 0 < n) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) (K : ℝ) :
    ∃ d > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) d, t < T ∧ 3 * Real.sqrt t < r ∧
      K * Real.sqrt t ≤ 1 ∧ t ^ ((n : ℝ) / 2) ≤ Real.exp (-6) / 2 := by
  have hc : ContinuousAt (fun t : ℝ => t ^ ((n : ℝ) / 2)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
  have hl : (0 : ℝ) ^ ((n : ℝ) / 2) < Real.exp (-6) / 2 := by
    rw [Real.zero_rpow (by positivity)]
    positivity
  have h1 : ContinuousAt (fun t : ℝ => 3 * Real.sqrt t) 0 := by fun_prop
  have h2 : ContinuousAt (fun t : ℝ => K * Real.sqrt t) 0 := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), t < T ∧ 3 * Real.sqrt t < r ∧
      K * Real.sqrt t ≤ 1 ∧ t ^ ((n : ℝ) / 2) ≤ Real.exp (-6) / 2 := by
    filter_upwards [gt_mem_nhds hT, h1.eventually (gt_mem_nhds (by simpa using hr :
        3 * Real.sqrt 0 < r)), h2.eventually (gt_mem_nhds (by simp : K * Real.sqrt 0 < 1)),
        hc.eventually (gt_mem_nhds hl)] with t ht htr htk htp
    exact ⟨ht, htr, htk.le, htp.le⟩
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp (hh.filter_mono nhdsWithin_le_nhds)

lemma near_of_packets (hn : 0 < n) (ho : IsOpen U) (hk : Bornology.IsBounded U)
    (hb : HasC2Boundary U) (hp : IsNeumannHeatKernel U p) (h : PacketDomain U) :
    Near U p := by
  let a := Real.exp (-6) / 2 / weight n
  let P := fun S : Set (Space n) => ∃ d > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) d,
    ∀ x ∈ U, ∀ y ∈ S, y ∈ U → dist x y ≤ 3 * Real.sqrt t →
      a / t ^ ((n : ℝ) / 2) ≤ p x y t
  have hall : P (closure U) := by
    refine hk.isCompact_closure.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, by simp⟩
    · rintro s t hst ⟨d, hd, hh⟩
      exact ⟨d, hd, fun j hj x hx y hy => hh j hj x hx y (hst hy)⟩
    · rintro s t ⟨d, hd, hh⟩ ⟨e, he, hh'⟩
      refine ⟨min d e, lt_min hd he, ?_⟩
      rintro j hj x hx y (hy | hy)
      · exact hh j ⟨hj.1, hj.2.trans (min_le_left _ _)⟩ x hx y hy
      · exact hh' j ⟨hj.1, hj.2.trans (min_le_right _ _)⟩ x hx y hy
    intro z hz
    obtain ⟨r, hr, T, hT, K, _, hv⟩ := h z hz
    obtain ⟨d, hd, hd'⟩ := packet_time hn hr hT K
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hv, d, hd, ?_⟩
    intro t ht x hx y hy hyU hdist
    obtain ⟨Q, hl, hq⟩ := hy hyU
    obtain ⟨htT, htr, htk, hts⟩ := hd' t ht
    have hx' : x ∈ U ∩ ball y r := ⟨hx, hdist.trans_lt htr⟩
    have hlow := packet_lower ht.1 htk hdist (hq x hx')
    apply le_trans _ (local_kernel_bound ho hk hb hp hl ht.1 htT hx' hyU)
    unfold a
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (weight_pos n).le
    have ht0 := Real.rpow_pos_of_pos ht.1 ((n : ℝ) / 2)
    rw [div_le_iff₀ ht0, sub_mul, one_mul]
    linarith [(div_le_iff₀ ht0).mp hlow]
  obtain ⟨d, hd, hd'⟩ := hall
  refine ⟨1, one_pos, a, div_pos (by positivity) (weight_pos n), d, hd, ?_⟩
  intro t ht x hx y hy hxy
  exact hd' t ht x hx y (subset_closure hy) hy (by simpa using hxy)

theorem packet_reduction (build : ∀ (n : ℕ), 0 < n → ∀ U : Set (Space n), IsOpen U →
    IsConnected U → Bornology.IsBounded U → HasC2Boundary U → PacketDomain U) :
    ∀ (n : ℕ) (U : Set (Space n)), IsOpen U → IsConnected U →
    Bornology.IsBounded U → HasC2Boundary U →
    ∀ p : Space n → Space n → ℝ → ℝ, IsNeumannHeatKernel U p →
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ ((n : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t :=
  reduction fun m hm V ho hc hk hb _ hp =>
    near_of_packets hm ho hk hb hp (build m hm V ho hc hk hb)

end Heat453486
end

/-!
# Differential inequality for a corrected Gaussian

Differentiate the exponential along straight lines and take the trace.
The leading terms cancel for the squared-distance phase. A cubic surplus
in the squared gradient absorbs the error from the spatial Laplacian
away from the diagonal. At shorter distances the time correction
proportional to the square root of time controls the same error.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {Q : Space n → ℝ} {K t : ℝ}

lemma packet_cd (h : ContDiffAt ℝ 2 Q x) (K t : ℝ) : ContDiffAt ℝ 2 (packet Q K t) x :=
  contDiffAt_const.mul ((contDiffAt_const.mul h).sub contDiffAt_const).exp

lemma packet_diff (h : DifferentiableAt ℝ Q x) (K t : ℝ) :
    fderiv ℝ (packet Q K t) x = (packet Q K t x * (-1 / (4 * t))) • fderiv ℝ Q x := by
  have hh := (((h.hasFDerivAt.const_mul (-1 / (4 * t))).sub_const
    (K * Real.sqrt t)).exp.const_mul (t ^ ((n : ℝ) / 2))⁻¹).fderiv
  unfold packet
  rw [hh, smul_smul, smul_smul]

lemma dir_second (hf : ContDiffAt ℝ 2 f x) (v : Space n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative x v 0) (by simp)
  simpa [Function.comp_def] using h.clm_apply (hasDerivAt_const (0 : ℝ) v)

lemma packet_second (h : ContDiffAt ℝ 2 Q x) (K t : ℝ) (v : Space n) :
    fderiv ℝ (fderiv ℝ (packet Q K t)) x v v =
      packet Q K t x * ((-1 / (4 * t)) ^ 2 * (fderiv ℝ Q x v) ^ 2 +
        (-1 / (4 * t)) * fderiv ℝ (fderiv ℝ Q) x v v) := by
  let a := -1 / (4 * t)
  let g := packet Q K t
  have hd := packet_cd h K t
  have h1 := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_derivative x v 0) (by simp)
  have h2 := (h1.mul_const a).mul (dir_second h v)
  have he : (fun r : ℝ => fderiv ℝ g (x + r • v) v) =ᶠ[𝓝 0]
      fun r : ℝ => g (x + r • v) * a * fderiv ℝ Q (x + r • v) v := by
    have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
      simpa using (line_derivative x v 0).continuousAt.tendsto
    filter_upwards [ht.eventually (h.eventually (by simp))] with r hr
    unfold g
    rw [packet_diff (hr.differentiableAt (by simp)), smul_apply, smul_eq_mul]
  rw [(dir_second hd v).unique (h2.congr_of_eventuallyEq he)]
  simp only [a, packet_diff (h.differentiableAt (by simp)), smul_apply, smul_eq_mul,
    Function.comp_apply, zero_smul, add_zero]
  ring

lemma packet_lap (h : ContDiffAt ℝ 2 Q x) (K t : ℝ) :
    Δ (packet Q K t) x = packet Q K t x *
      ((-1 / (4 * t)) ^ 2 * ‖gradient Q x‖ ^ 2 + (-1 / (4 * t)) * Δ Q x) := by
  let b := stdOrthonormalBasis ℝ (Space n)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Q b,
    ← b.sum_sq_inner_left]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    packet_second h, inner_gradient_left, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma packet_time_deriv (Q : Space n → ℝ) (K : ℝ) (ht : 0 < t) (x : Space n) :
    HasDerivAt (fun s => packet Q K s x)
      (packet Q K t x * (-((n : ℝ) / 2) / t + Q x / (4 * t ^ 2) -
        K / (2 * Real.sqrt t))) t := by
  have hp := Real.rpow_pos_of_pos ht ((n : ℝ) / 2)
  have hs := Real.sqrt_pos_of_pos ht
  have h1 := (Real.hasDerivAt_rpow_const (p := (n : ℝ) / 2)
    (Or.inl ht.ne')).inv hp.ne'
  have h2 := ((hasDerivAt_const t (-1 : ℝ)).div ((hasDerivAt_id' t).const_mul 4)
    (by positivity)).mul_const (Q x)
  have h3 := (h2.sub ((Real.hasDerivAt_sqrt ht.ne').const_mul K)).exp
  convert h1.mul h3 using 1
  all_goals try rfl
  simp only [packet, Pi.sub_apply, Pi.div_apply, Pi.inv_apply, Real.rpow_sub_one ht.ne']
  field_simp
  ring

lemma absorb_error {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (ht : 0 < t) :
    M * d * t ≤ d ^ 3 + 2 * (M * (M + 1)) * t * Real.sqrt t := by
  have hs := Real.sqrt_pos_of_pos ht
  by_cases h : d ≤ (M + 1) * Real.sqrt t
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hM) ht.le
    linarith [show 0 ≤ d ^ 3 by positivity, show 0 ≤ M * (M + 1) * t * Real.sqrt t by positivity]
  · have hh := pow_le_pow_left₀ (by positivity) (not_le.mp h).le 2
    rw [mul_pow, Real.sq_sqrt ht.le] at hh
    have hmt : M * t ≤ d ^ 2 := le_trans
      (mul_le_mul_of_nonneg_right (by nlinarith : M ≤ (M + 1) ^ 2) ht.le) hh
    linarith [mul_le_mul_of_nonneg_right hmt hd,
      show 0 ≤ M * (M + 1) * t * Real.sqrt t by positivity]

lemma packet_heat {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M) (ht : 0 < t)
    (h : ContDiffAt ℝ 2 Q x) (hl : Δ Q x ≤ 2 * n + M * d)
    (hg : 4 * Q x + 4 * d ^ 3 ≤ ‖gradient Q x‖ ^ 2) :
    ∃ D, HasDerivAt (fun s => packet Q (M * (M + 1)) s x) D t ∧
      D ≤ Δ (packet Q (M * (M + 1)) t) x := by
  refine ⟨_, packet_time_deriv _ _ ht _, ?_⟩
  rw [packet_lap h]
  apply mul_le_mul_of_nonneg_left _ (by unfold packet; positivity)
  have hs := Real.sqrt_pos_of_pos ht
  rw [show M * (M + 1) / (2 * Real.sqrt t) =
    M * (M + 1) * Real.sqrt t / (2 * t) by
      field_simp
      rw [Real.sq_sqrt ht.le]]
  field_simp
  linarith [absorb_error hd hM ht, mul_le_mul_of_nonneg_right hl ht.le]

end Heat453486
end

/-!
# Regularity of the cube of the norm

The first derivative factors through the map sending $x$ to $‖x‖x$.
At the origin that map has zero derivative. The bound on its derivative
away from the origin proves continuity there and bounds the trace.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

def radial (x : Space n) := ‖x‖ • x

lemma radial_zero : HasFDerivAt (radial (n := n)) (0 : Space n →L[ℝ] Space n) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [radial, sub_zero, norm_zero, zero_smul, zero_apply,
    norm_smul, Real.norm_eq_abs, abs_norm]
  have hc : Tendsto (fun x : Space n => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Space n))
  apply hc.congr
  intro x
  by_cases hx : x = 0
  · simp [hx]
  rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

lemma radial_bound (x : Space n) : ‖fderiv ℝ radial x‖ ≤ 2 * ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    simp [radial_zero.fderiv]
  have hd := ((differentiableAt_id.norm ℝ hx).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  change ‖fderiv ℝ ((fun x : Space n => ‖id x‖) • id) x‖ ≤ _
  rw [hd]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, id_eq,
    ContinuousLinearMap.smulRight_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_norm]
  have hb : ‖fderiv ℝ (fun x : Space n => ‖x‖) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lipschitzWith_one_norm
  have hv := (fderiv ℝ (fun x : Space n => ‖x‖) x).le_of_opNorm_le hb y
  rw [one_mul] at hv
  linarith [mul_le_mul_of_nonneg_right hv (norm_nonneg x)]

lemma radial_smooth : ContDiff ℝ 1 (radial (n := n)) := by
  have h : ∀ x : Space n, x ≠ 0 → ContDiffAt ℝ 1 radial x :=
    fun _ hx => (contDiffAt_id.norm ℝ hx).smul contDiffAt_id
  rw [contDiff_one_iff_fderiv, continuous_iff_continuousAt]
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x; exact radial_zero.differentiableAt
    exact (h x hx).differentiableAt one_ne_zero
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, radial_zero.fderiv, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) radial_bound
      (by simpa using (show Continuous (fun x : Space n => 2 * ‖x‖) by fun_prop).tendsto 0)
  exact (h x hx).continuousAt_fderiv one_ne_zero

def cube (x : Space n) : ℝ := ‖x‖ ^ 3

lemma cube_deriv (x : Space n) :
    HasFDerivAt cube ((3 : ℝ) • innerSL ℝ (radial x)) x := by
  have h := hasFDerivAt_norm_rpow x (p := 3) (by norm_num)
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h
  unfold cube radial
  rw [map_smul, smul_smul]
  have he : (fun y : Space n => ‖y‖ ^ (3 : ℝ)) = fun y => ‖y‖ ^ 3 := by
    funext y
    norm_cast
  rw [he] at h
  exact h

lemma cube_smooth : ContDiff ℝ 2 (cube (n := n)) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (cube_deriv x).differentiableAt, by simp, ?_⟩
  have he : fderiv ℝ (cube (n := n)) = fun x => (3 : ℝ) • innerSL ℝ (radial x) :=
    funext fun x => (cube_deriv x).fderiv
  rw [he]
  exact ((innerSL ℝ).contDiff.comp radial_smooth).const_smul _

lemma cube_second (x v : Space n) :
    fderiv ℝ (fderiv ℝ cube) x v v = 3 * inner ℝ (fderiv ℝ radial x v) v := by
  have h := (radial_smooth.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_derivative x v 0) (by simp)
  have hh := ((innerSL ℝ).hasFDerivAt.comp_hasDerivAt 0 h).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have h' := hh.const_mul 3
  simp only [map_zero, add_zero] at h'
  apply (dir_second cube_smooth.contDiffAt v).unique
  apply h'.congr_of_eventuallyEq
  filter_upwards with t
  simp [(cube_deriv _).fderiv, smul_apply]
  rfl

lemma cube_lap (x : Space n) : Δ cube x ≤ n * (6 * ‖x‖) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have he : ∑ _i : Fin n, 6 * ‖x‖ = n * (6 * ‖x‖) := by simp
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cube_second]
  have hh := real_inner_le_norm (fderiv ℝ radial x (b i)) (b i)
  have hl := (fderiv ℝ radial x).le_of_opNorm_le (radial_bound x) (b i)
  rw [b.norm_eq_one i, mul_one] at hh hl
  linarith

end Heat453486
end

/-!
# Cubic correction to the squared norm

In coordinates centered at the source, add a homogeneous cubic term
to the squared norm. Its linear factor chooses a preferred direction
$b$ for the normal derivative at a nearby boundary. The radial cubic
term has coefficient $‖b‖+1$, which dominates the signed contribution.

The Laplacian error is at most linear in the distance. For the squared
gradient, expand the nonnegative squared norm of the difference from
the uncorrected gradient $2x$. Homogeneity and the lower bound for the
cubic term then yield a uniform cubic surplus.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

def poly (b x : Space n) := (1 + inner ℝ b x) * ‖x‖ ^ 2

lemma poly_smooth (b : Space n) : ContDiff ℝ 2 (poly b) :=
  (contDiff_const.add (innerSL ℝ b).contDiff).mul (contDiff_norm_sq ℝ)

lemma poly_deriv (b x : Space n) :
    HasFDerivAt (poly b) (((1 + inner ℝ b x) * 2) • innerSL ℝ x +
      ‖x‖ ^ 2 • innerSL ℝ b) x := by
  have h := ((innerSL ℝ b).hasFDerivAt.const_add (1 : ℝ)).mul
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul] at h
  exact h

lemma poly_second (b x v : Space n) :
    fderiv ℝ (fderiv ℝ (poly b)) x v v =
      2 * (1 + inner ℝ b x) * inner ℝ v v + 4 * inner ℝ b v * inner ℝ x v := by
  have h := line_derivative x v 0
  have h1 := ((innerSL ℝ b).hasFDerivAt.comp_hasDerivAt 0 h).const_add (1 : ℝ)
  have h2 := ((innerSL ℝ).hasFDerivAt.comp_hasDerivAt 0 h).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have hh := ((h1.mul_const 2).mul h2).add (h.norm_sq.mul_const (inner ℝ b v))
  have he : (fun t : ℝ => fderiv ℝ (poly b) (x + t • v) v) =ᶠ[𝓝 0]
      (fun t : ℝ => (1 + inner ℝ b (x + t • v)) * 2 * inner ℝ (x + t • v) v +
        ‖x + t • v‖ ^ 2 * inner ℝ b v) := by
    filter_upwards with t
    rw [(poly_deriv _ _).fderiv, add_apply, smul_apply, smul_apply]
    rfl
  rw [(dir_second (poly_smooth b).contDiffAt v).unique (hh.congr_of_eventuallyEq he)]
  simp only [Function.comp_apply, zero_smul, add_zero, map_zero]
  change inner ℝ b v * 2 * inner ℝ x v + (1 + inner ℝ b x) * 2 * inner ℝ v v +
    2 * inner ℝ x v * inner ℝ b v = _
  ring

lemma poly_lap (b x : Space n) : Δ (poly b) x ≤ n * (2 + 6 * ‖b‖ * ‖x‖) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  have he : ∑ _i : Fin n, (2 + 6 * ‖b‖ * ‖x‖) = n * (2 + 6 * ‖b‖ * ‖x‖) := by simp [mul_add]
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, poly_second,
    real_inner_self_eq_norm_sq, e.norm_eq_one]
  have hv : inner ℝ b (e i) * inner ℝ x (e i) ≤ ‖b‖ * ‖x‖ := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (by simpa using abs_real_inner_le_norm b (e i))
      (by simpa using abs_real_inner_le_norm x (e i)) (abs_nonneg _) (norm_nonneg _)
  linarith [real_inner_le_norm b x]

def model (b : Space n) (B : ℝ) := poly b + B • cube

lemma model_cd (b : Space n) (B : ℝ) : ContDiff ℝ 2 (model b B) :=
  (poly_smooth b).add (cube_smooth.const_smul B)

lemma model_value (b : Space n) (B : ℝ) (x : Space n) :
    model b B x = ‖x‖ ^ 2 * (1 + inner ℝ b x + B * ‖x‖) := by
  simp only [model, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cube, poly]
  ring

lemma model_deriv (b : Space n) (B : ℝ) (x v : Space n) :
    fderiv ℝ (model b B) x v =
      (2 + 2 * inner ℝ b x + 3 * B * ‖x‖) * inner ℝ x v + ‖x‖ ^ 2 * inner ℝ b v := by
  have h := (poly_deriv b x).add ((cube_deriv x).const_smul B)
  unfold model
  rw [h.fderiv]
  simp [add_apply, smul_apply, radial]
  ring

lemma model_lap (b : Space n) {B : ℝ} (hB : 0 ≤ B) (x : Space n) :
    Δ (model b B) x ≤ 2 * n + (6 * n * (‖b‖ + B)) * ‖x‖ := by
  have hc : ContDiffAt ℝ 2 (B • cube) x := cube_smooth.contDiffAt.const_smul B
  unfold model
  rw [(poly_smooth b).contDiffAt.laplacian_add hc,
    InnerProductSpace.laplacian_smul B cube_smooth.contDiffAt, smul_eq_mul]
  linarith [poly_lap b x, mul_le_mul_of_nonneg_left (cube_lap x) hB]

lemma model_growth (b : Space n) (x : Space n) :
    ‖x‖ ^ 2 + ‖x‖ ^ 3 ≤ model b (‖b‖ + 1) x := by
  rw [model_value]
  have h := (abs_le.mp (abs_real_inner_le_norm b x)).1
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖)]

/-- The surplus comes from the derivative in the radial direction. -/
lemma model_gradient (b x : Space n) :
    4 * model b (‖b‖ + 1) x + 4 * ‖x‖ ^ 3 ≤ ‖gradient (model b (‖b‖ + 1)) x‖ ^ 2 := by
  have h := sq_nonneg ‖gradient (model b (‖b‖ + 1)) x - (2 : ℝ) • x‖
  rw [norm_sub_sq_real, real_inner_smul_right, inner_gradient_left, model_deriv, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), real_inner_self_eq_norm_sq] at h
  have hh := model_growth b x
  rw [model_value] at hh ⊢
  linarith [show 0 ≤ ‖x‖ ^ 3 by positivity]

end Heat453486
end

/-!
# Geometric conditions for the local comparison argument

A phase $Q$ depends on the source $y$. Write $d$ for the distance to $y$.
The following conditions suffice on a small ball.

* The bounds $d^2 ≤ Q ≤ 2d^2$ control both the initial comparison and the
  value at positive times on the diffusion scale.
* The upper bound $2n+Md$ for the Laplacian of $Q$ and the lower bound
  $4Q+4d^3$ for the squared norm of its gradient imply the heat inequality
  after multiplying by a scalar time correction.
* A nonnegative outward derivative of $Q$ gives a nonpositive outward
  derivative of the exponential subsolution.

The assumed smoothness includes the source. The radius and the error
constant must work for all nearby sources in the domain. The phase
itself can be chosen separately for each such source.

The Gaussian envelope is uniformly small on the spherical wall for
short times. Translation reduces this to the tail estimate at zero.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {y : Space n} {Q : Space n → ℝ} {M r : ℝ}

/-- Sufficient differential bounds for one source and one radius. -/
structure Phase (U : Set (Space n)) (y : Space n) (r M : ℝ) (Q : Space n → ℝ) : Prop where
  smooth : ∀ x ∈ closedBall y r, ContDiffAt ℝ 2 Q x
  lower : ∀ x ∈ closedBall y r, dist x y ^ 2 ≤ Q x
  upper : ∀ x ∈ closedBall y r, Q x ≤ 2 * dist x y ^ 2
  lap : ∀ x ∈ ball y r, Δ Q x ≤ 2 * n + M * dist x y
  grad : ∀ x ∈ ball y r, 4 * Q x + 4 * dist x y ^ 3 ≤ ‖gradient Q x‖ ^ 2
  normal : ∀ x ∈ frontier U ∩ ball y r, ∃ ρ, DefinesBoundaryAt U x ρ ∧
    0 ≤ fderiv ℝ Q x (gradient ρ x)

/-- Local uniformity in the source point.

The constant $M$ bounds the linear error in the Laplacian.
The radius restricts the spatial region for the comparison principle.
-/
def HasPhases (U : Set (Space n)) : Prop :=
  ∀ z ∈ closure U, ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
    ∀ᶠ y in 𝓝 z, y ∈ U → ∃ Q, Phase U y r M Q

/-- Joint continuity is needed only at positive times on the closed spatial patch. -/
lemma packet_continuous {K T : ℝ} (hs : ∀ x ∈ closedBall y r, ContDiffAt ℝ 2 Q x) :
    ContinuousOn (fun q : ℝ × Space n => packet Q K q.1 q.2)
      (Ioc 0 T ×ˢ (closure U ∩ closedBall y r)) := by
  intro q hq
  have ht : 0 < q.1 := hq.1.1
  have hc : ContinuousAt (fun q : ℝ × Space n => Q q.2) q :=
    (hs _ hq.2.2).continuousAt.comp continuousAt_snd
  apply ContinuousAt.continuousWithinAt
  unfold packet
  have hf : ContinuousAt (fun q : ℝ × Space n => q.1 ^ ((n : ℝ) / 2)) q :=
    (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).comp continuousAt_fst
  refine (hf.inv₀ (Real.rpow_pos_of_pos ht _).ne').mul ?_
  have he : ContinuousAt (fun q : ℝ × Space n =>
      -1 / (4 * q.1) * Q q.2 - K * Real.sqrt q.1) q :=
    ((continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
      (by change (4 : ℝ) * q.1 ≠ 0; positivity)).mul hc).sub
      (continuousAt_const.mul continuousAt_fst.sqrt)
  exact Real.continuous_exp.continuousAt.comp he

/-- The bound on the spherical wall is independent of the source. -/
lemma uniform_tail (n : ℕ) (hr : 0 < r) :
    ∃ T > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) T, ∀ y x : Space n, dist x y = r → bell y t x ≤ 1 := by
  obtain ⟨T, hT, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (bell_tail (0 : Space n) hr one_pos)
  refine ⟨T, hT, ?_⟩
  intro t ht y x hxy
  have he : dist (x - y) 0 = dist x y := by rw [dist_zero_right, dist_eq_norm]
  simpa only [bell, he] using hh ht (x - y) (he.trans hxy).ge

/-- Use the phase estimates to establish all local comparison hypotheses. -/
lemma Phase.localLower {T : ℝ} (h : Phase U y r M Q) (hM : 0 ≤ M)
    (htail : ∀ t ∈ Ioc (0 : ℝ) T, ∀ y x : Space n, dist x y = r → bell y t x ≤ 1) :
    LocalLower U y r T (packet Q (M * (M + 1))) := by
  refine ⟨packet_continuous h.smooth, ?_, ?_, ?_, ?_⟩
  · exact fun _ ht _ hx => packet_upper ht.1 (by positivity) (h.lower _ hx.2)
  · intro t ht x _ hxy
    exact (packet_upper ht.1 (by positivity)
      (h.lower x (mem_closedBall.mpr hxy.le))).trans (htail t ht y x hxy)
  · intro t ht x hx
    have hc := h.smooth x (ball_subset_closedBall hx.2)
    exact ⟨packet_cd hc _ _, packet_heat dist_nonneg hM ht.1 hc (h.lap x hx.2) (h.grad x hx.2)⟩
  · intro t ht x hx
    obtain ⟨ρ, hρ, hsign⟩ := h.normal x hx
    have hc := h.smooth x (ball_subset_closedBall hx.2)
    have ht' : 0 < t := ht.1
    refine ⟨ρ, hρ, _, ((packet_cd hc _ _).differentiableAt (by simp)).hasFDerivAt, ?_⟩
    rw [packet_diff (hc.differentiableAt (by simp)), smul_apply, smul_eq_mul, map_neg]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by unfold packet; positivity)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
      (neg_nonpos.mpr hsign)

/-- Choose the time interval once per patch. -/
lemma packets_of_phases (h : HasPhases U) : PacketDomain U := by
  intro z hz
  obtain ⟨r, hr, M, hM, hv⟩ := h z hz
  obtain ⟨T, hT, ht⟩ := uniform_tail n hr
  refine ⟨r, hr, T, hT, M * (M + 1), by positivity, ?_⟩
  filter_upwards [hv] with y hy
  intro hU
  obtain ⟨Q, hQ⟩ := hy hU
  exact ⟨Q, hQ.localLower hM ht, fun x hx => hQ.upper x (ball_subset_closedBall hx.2)⟩

end Heat453486
end

/-!
# A fixed direction on each boundary chart

The derivative of a local defining function is Lipschitz after shrinking
the chart. The mean value bound along a segment controls its Taylor
remainder by a constant times squared distance.

For a boundary point $x$ and an interior source $y$ in the same chart,
the defining function decreases from $x$ to $y$. The Taylor estimate
therefore bounds the negative part of the normal component of $x-y$.
A fixed multiple of the gradient at the chart center has sufficiently
large outward component throughout a smaller chart.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

variable {ρ : Space n → ℝ} {y : Space n} {r : ℝ}

/-- A quadratic supporting inequality from the Lipschitz derivative. -/
lemma support_estimate {K : NNReal} {V : Set (Space n)} (hv : Convex ℝ V)
    (hl : LipschitzOnWith K (fderiv ℝ ρ) V)
    (hd : ∀ w ∈ V, DifferentiableAt ℝ ρ w)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : ρ y < ρ x) :
    -(K : ℝ) * dist x y ^ 2 ≤ fderiv ℝ ρ x (x - y) := by
  have hs := hv.segment_subset hx hy
  have h : ∀ w ∈ segment ℝ x y, ‖fderiv ℝ ρ w - fderiv ℝ ρ x‖ ≤ K * dist x y := by
    intro w hw
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul w (hs hw) x hx).trans
      (mul_le_mul_of_nonneg_left (segment_subset_closedBall_left x y hw) K.coe_nonneg)
  have he := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => hd w (hs hw)) h (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x, ← neg_sub x y, map_neg] at he
  linarith [(abs_le.mp he).1]

lemma regular_near (h : DefinesBoundaryAt U z ρ) :
    ∃ (K : NNReal) (b : Space n) (r : ℝ), 0 < r ∧
      LipschitzOnWith K (fderiv ℝ ρ) (ball z r) ∧
      ∀ x ∈ ball z r, ContDiffAt ℝ 2 ρ x ∧ (x ∈ U ↔ ρ x < 0) ∧
        (∀ᶠ w in 𝓝 x, w ∈ U ↔ ρ w < 0) ∧ 4 * (K : ℝ) < fderiv ℝ ρ x b := by
  obtain ⟨K, V, hv, hl⟩ := (h.1.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  let a := fderiv ℝ ρ z (gradient ρ z)
  have ha : 0 < a := by
    unfold a
    rw [← inner_gradient_left]
    exact real_inner_self_pos.mpr h.2.2.1
  let b := ((4 * (K : ℝ) + 1) / a) • gradient ρ z
  have hb : 4 * (K : ℝ) < fderiv ℝ ρ z b := by
    unfold b
    rw [map_smul, smul_eq_mul]
    change 4 * (K : ℝ) < _ / a * a
    rw [div_mul_cancel₀ _ ha.ne']
    exact lt_add_one _
  have hc : ContinuousAt (fun x => fderiv ℝ ρ x b) z :=
    (h.1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hh : ∀ᶠ x in 𝓝 z, x ∈ V ∧ ContDiffAt ℝ 2 ρ x ∧ (x ∈ U ↔ ρ x < 0) ∧
      4 * (K : ℝ) < fderiv ℝ ρ x b :=
    (eventually_mem_set.mpr hv).and ((h.1.eventually (by simp)).and
      (h.2.2.2.and (hc.eventually (lt_mem_nhds hb))))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨K, b, r, hr, hl.mono (fun _ hw => (hr' hw).1), ?_⟩
  intro x hx
  obtain ⟨_, hd, hu, hh'⟩ := hr' hx
  refine ⟨hd, hu, ?_, hh'⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with w hw
  exact (hr' hw).2.2.1

/-- Obtain uniform control of the normal error for pairs in one chart. -/
lemma local_normals (ho : IsOpen U) (hb : HasC2Boundary U) (hz : z ∈ closure U) :
    ∃ (b : Space n) (r : ℝ), 0 < r ∧ ∀ y ∈ U ∩ ball z r, ∀ x ∈ frontier U ∩ ball y r,
      ∃ ρ, DefinesBoundaryAt U x ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
        -C * dist x y ^ 2 ≤ inner ℝ (x - y) (gradient ρ x) ∧
        4 * C ≤ inner ℝ b (gradient ρ x) := by
  by_cases h : z ∈ U
  · obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho z h
    refine ⟨0, r / 2, half_pos hr, ?_⟩
    rintro y ⟨_, hy⟩ x ⟨hx, hxy⟩
    rw [ho.frontier_eq] at hx
    exact (hx.2 (hs (mem_ball.mpr (by
      linarith [mem_ball.mp hy, mem_ball.mp hxy, dist_triangle x y z])))).elim
  obtain ⟨ρ, hρ⟩ := hb z (by rw [ho.frontier_eq]; exact ⟨hz, h⟩)
  obtain ⟨K, b, r, hr, hl, hh⟩ := regular_near hρ
  refine ⟨b, r / 2, half_pos hr, ?_⟩
  rintro y ⟨hy, hyz⟩ x ⟨hx, hxy⟩
  have hxz : x ∈ ball z r := mem_ball.mpr (by
    linarith [mem_ball.mp hyz, mem_ball.mp hxy, dist_triangle x y z])
  have hyz' := ball_subset_ball (half_lt_self hr).le hyz
  obtain ⟨hd, hu, hnh, hpos⟩ := hh x hxz
  rw [ho.frontier_eq] at hx
  have he : ρ x = 0 := by
    apply le_antisymm _ (not_lt.mp (mt hu.mpr hx.2))
    by_contra! hn
    obtain ⟨w, hw, hw'⟩ := (mem_closure_iff_frequently.mp hx.1).and_eventually
      (hnh.and (hd.continuousAt.eventually (lt_mem_nhds hn))) |>.exists
    exact (hw'.1.mp hw).not_gt hw'.2
  have hne : gradient ρ x ≠ 0 := by
    rw [← inner_gradient_left] at hpos
    intro hg
    rw [hg, inner_zero_left] at hpos
    exact (show 0 ≤ 4 * (K : ℝ) by positivity).not_gt hpos
  refine ⟨ρ, ⟨hd, he, hne, hnh⟩, K, K.coe_nonneg, ?_, ?_⟩
  · rw [real_inner_comm, inner_gradient_left]
    exact support_estimate (convex_ball z r) hl
      (fun w hw => (hh w hw).1.differentiableAt (by simp)) hxz hyz'
      (((hh y hyz').2.1.mp hy).trans_eq he.symm)
  · rw [real_inner_comm, inner_gradient_left]
    exact hpos.le

end Heat453486
end

/-!
# Gaussian lower bound for the Neumann heat kernel

The statement and definitions are those of MathOverflow 453486 in
the imported statement module.

Center the cubic model at the source and use the direction supplied
by the boundary chart. The normal derivative is the sum of two terms.
The radial coefficient multiplying the normal component of $x-y$
lies between zero and four on a sufficiently small ball. The other
term is the squared distance times the outward component of the
chosen direction, which dominates the possible negative contribution.

Translation preserves the gradient and Laplacian estimates. This
constructs the phases used by the local comparison theorem.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Laplacian
namespace Heat453486
open OMA.S_mo_453486

variable {n : ℕ} {U : Set (Space n)} {x z : Space n} {f g : Space n → ℝ}
  {u v : ℝ → Space n → ℝ} {p : Space n → Space n → ℝ → ℝ}

lemma translate_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space n → E} (hF : Differentiable ℝ F) (y : Space n) :
    fderiv ℝ (fun x => F (x - y)) = fun x => fderiv ℝ F (x - y) := by
  funext x
  have h : DifferentiableAt ℝ (fun w : Space n => w - y) x :=
    differentiableAt_id.sub_const _
  rw [show (fun w => F (w - y)) = F ∘ fun w => w - y from rfl, fderiv_comp _ (hF _) h,
    fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.comp_id]

lemma translate_lap (hf : ContDiff ℝ 2 f) (y x : Space n) :
    Δ (fun w => f (w - y)) x = Δ f (x - y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, translate_deriv (hf.differentiable (by simp)),
    translate_deriv ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp))]

lemma translate_gradient (hf : ContDiff ℝ 2 f) (y x : Space n) :
    gradient (fun w => f (w - y)) x = gradient f (x - y) := by
  unfold gradient
  rw [translate_deriv (hf.differentiable (by simp))]

lemma model_small (b w : Space n) (hw : (5 * ‖b‖ + 3) * ‖w‖ ≤ 1) :
    model b (‖b‖ + 1) w ≤ 2 * ‖w‖ ^ 2 ∧
    0 ≤ 2 + 2 * inner ℝ b w + 3 * (‖b‖ + 1) * ‖w‖ ∧
    2 + 2 * inner ℝ b w + 3 * (‖b‖ + 1) * ‖w‖ ≤ 4 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_real_inner_le_norm b w)
  have hp := mul_nonneg (norm_nonneg b) (norm_nonneg w)
  refine ⟨?_, by linarith [norm_nonneg w], by linarith⟩
  rw [model_value, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w]) (sq_nonneg _)

lemma model_normal (b w v : Space n) {C : ℝ} (hc : 0 ≤ C)
    (hw : (5 * ‖b‖ + 3) * ‖w‖ ≤ 1) (h1 : -C * ‖w‖ ^ 2 ≤ inner ℝ w v)
    (h2 : 4 * C ≤ inner ℝ b v) : 0 ≤ fderiv ℝ (model b (‖b‖ + 1)) w v := by
  obtain ⟨_, hl, hu⟩ := model_small b w hw
  rw [model_deriv]
  have hh := mul_le_mul_of_nonneg_left h1 hl
  have hm := mul_le_mul_of_nonneg_right hu (mul_nonneg hc (sq_nonneg ‖w‖))
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w‖)]

/-- Construct a phase for every source in a common neighborhood. -/
lemma phases (ho : IsOpen U) (hb : HasC2Boundary U) : HasPhases U := by
  intro z hz
  obtain ⟨b, r, hr, hnorm⟩ := local_normals ho hb hz
  let R := min r (1 / (5 * ‖b‖ + 3))
  have hR : 0 < R := lt_min hr (by positivity)
  let B := ‖b‖ + 1
  have hB : 0 < B := by unfold B; positivity
  let F := model b B
  have hF : ContDiff ℝ 2 F := model_cd _ _
  refine ⟨R, hR, 6 * n * (‖b‖ + B), by positivity, ?_⟩
  filter_upwards [ball_mem_nhds z hr] with y hyz
  intro hy
  have hsmall : ∀ x ∈ closedBall y R, (5 * ‖b‖ + 3) * ‖x - y‖ ≤ 1 := by
    intro x hx
    rw [mul_comm, ← dist_eq_norm]
    exact (le_div_iff₀ (by positivity)).mp ((mem_closedBall.mp hx).trans (min_le_right _ _))
  refine ⟨fun x => F (x - y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x _ => (hF.comp (contDiff_id.sub contDiff_const)).contDiffAt
  · intro x _
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_right (by positivity)).trans (model_growth b (x - y))
  · intro x hx
    rw [dist_eq_norm]
    exact (model_small b (x - y) (hsmall _ hx)).1
  · intro x _
    rw [translate_lap hF, dist_eq_norm]
    exact model_lap b hB.le (x - y)
  · intro x _
    rw [translate_gradient hF, dist_eq_norm]
    exact model_gradient b (x - y)
  · intro x hx
    have hxr : x ∈ ball y r := ball_subset_ball (min_le_left _ _) hx.2
    obtain ⟨ρ, hρ, C, hc, h1, h2⟩ := hnorm y ⟨hy, hyz⟩ x ⟨hx.1, hxr⟩
    refine ⟨ρ, hρ, ?_⟩
    rw [translate_deriv (hF.differentiable (by simp))]
    rw [dist_eq_norm] at h1
    exact model_normal b (x - y) _ hc (hsmall x (ball_subset_closedBall hx.2)) h1 h2

/-- The Gaussian lower bound in terms of the intrinsic distance. -/
theorem gaussian :
    ∀ (n : ℕ) (U : Set (Space n)), IsOpen U → IsConnected U →
    Bornology.IsBounded U → HasC2Boundary U →
    ∀ p : Space n → Space n → ℝ → ℝ, IsNeumannHeatKernel U p →
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ ((n : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t :=
  packet_reduction fun _ _ _ ho _ _ hb => packets_of_phases (phases ho hb)

end Heat453486
end

theorem OMA.solution : type_of% @OMA.S_mo_453486.main := Heat453486.gaussian
