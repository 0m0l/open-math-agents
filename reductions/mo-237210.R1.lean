import OMAStatements.S_mo_237210

/- Credit: @bigdegenenergy.
The affine chart symmetry acts by pullback on the de Rham complex and
intertwines the pointwise type operators. Its inverse reflects exactness,
so the same pullback preserves independence modulo exact forms. -/

namespace OMA.R_mo_237210_R1

open Set Filter
open scoped ContDiff Topology
open OMA.S_mo_237210 (E Atlas Field Form Darboux standardForm ComplexStructure
  SmoothForm Exact PureClosed HodgeAtLeast)

/-- The chart-permuting affine symplectic conjugacy case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : Atlas n X), Darboux A →
    ∀ J K : Field n X,
      (∃ (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n),
        (∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source) ∧
        (∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) ∧
        (∀ a u v, standardForm (L a u) (L a v) = standardForm u v) ∧
        (∀ a z, z ∈ (A a).target → ∀ v,
          L a (J a z v) = K (e a) (L a z + t a) (L a v))) →
      ∀ p q r : ℕ, HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r

/-- The remaining pairs have no chart-permuting affine symplectic conjugacy. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
      (¬ ∃ (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n),
        (∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source) ∧
        (∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) ∧
        (∀ a u v, standardForm (L a u) (L a v) = standardForm u v) ∧
        (∀ a z, z ∈ (A a).target → ∀ v,
          L a (J a z v) = K (e a) (L a z + t a) (L a v))) →
      ∀ p q r : ℕ, HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r

section
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas n X}
variable {e : X ≃ₜ X} {L : X → E n ≃L[ℝ] E n} {t : X → E n}

private theorem affine_deriv (B : E n ≃L[ℝ] E n) (s z : E n) :
    HasFDerivAt (fun y => B y + s) B.toContinuousLinearMap z :=
  B.toContinuousLinearMap.hasFDerivAt.add_const s

private theorem affine_smooth (B : E n ≃L[ℝ] E n) (s : E n) :
    ContDiff ℝ ∞ (fun y => B y + s) :=
  B.toContinuousLinearMap.contDiff.add contDiff_const

private theorem chart_maps
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (a : X) : MapsTo (fun z => L a z + t a) (A a).target (A (e a)).target := by
  intro z hz
  have hx := (A a).map_target hz
  change L a z + t a ∈ (A (e a)).target
  rw [← (A a).right_inv hz, ← hc a ((A a).symm z) hx]
  exact (A (e a)).map_source ((hs a _).mp hx)

private theorem transition_commutes
    (hA : Darboux A)
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (a b x : X) (ha : x ∈ (A a).source) (hb : x ∈ (A b).source) :
    let D := fderiv ℝ (fun z => A b ((A a).symm z)) (A a x)
    let D' := fderiv ℝ (fun z => A (e b) ((A (e a)).symm z)) (A (e a) (e x))
    ∀ v, L b (D v) = D' (L a v) := by
  let T := fun z => A b ((A a).symm z)
  let T' := fun z => A (e b) ((A (e a)).symm z)
  have hT : ContDiffAt ℝ ∞ T (A a x) := (hA.2 a b x ha hb).1
  have hae := (hs a x).mp ha
  have hbe := (hs b x).mp hb
  have hT' : ContDiffAt ℝ ∞ T' (A (e a) (e x)) := (hA.2 (e a) (e b) (e x) hae hbe).1
  have htgt := (A a).map_source ha
  have heva : ∀ᶠ z in 𝓝 (A a x), z ∈ (A a).target := (A a).open_target.eventually_mem htgt
  have hsymm : ContinuousAt (A a).symm (A a x) :=
    ((A a).symm.continuousOn _ htgt).continuousAt ((A a).open_target.mem_nhds htgt)
  have hevb : ∀ᶠ z in 𝓝 (A a x), (A a).symm z ∈ (A b).source :=
    hsymm ((A b).open_source.mem_nhds (by simpa only [(A a).left_inv ha] using hb))
  have heq : (fun z => L b (T z) + t b) =ᶠ[𝓝 (A a x)]
      (fun z => T' (L a z + t a)) := by
    filter_upwards [heva, hevb] with z hz hzb
    have hza := (A a).map_target hz
    have h1 := hc a ((A a).symm z) hza
    rw [(A a).right_inv hz] at h1
    change L b (A b ((A a).symm z)) + t b = A (e b) ((A (e a)).symm (L a z + t a))
    rw [← h1, (A (e a)).left_inv ((hs a _).mp hza)]
    exact (hc b _ hzb).symm
  have hleft := (affine_deriv (L b) (t b) (T (A a x))).comp (A a x)
    (hT.differentiableAt (by simp)).hasFDerivAt
  have hright := (hT'.differentiableAt (by simp)).hasFDerivAt
  rw [hc a x ha] at hright
  have hr := hright.comp (A a x) (affine_deriv (L a) (t a) (A a x))
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ ((fun z => L b z + t b) ∘ T) (A a x) =
    fderiv ℝ (T' ∘ fun z => L a z + t a) (A a x) at hd
  rw [hleft.fderiv, hr.fderiv, ← hc a x ha] at hd
  exact fun v => congrArg (fun F : E n →L[ℝ] E n => F v) hd

private theorem smooth_pullback {k : ℕ} {f : Form n k X}
    (hA : Darboux A)
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hf : SmoothForm A f) :
    SmoothForm A (fun a z => (f (e a) (L a z + t a)).compContinuousLinearMap
      (L a).toContinuousLinearMap) := by
  constructor
  · intro a
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (L a).toContinuousLinearMap).contDiff.comp_contDiffOn
      ((hf.1 (e a)).comp (affine_smooth (L a) (t a)).contDiffOn (chart_maps hs hc a)))
  · intro a b x ha hb
    have h := hf.2 (e a) (e b) (e x) ((hs a x).mp ha) ((hs b x).mp hb)
    dsimp only at h ⊢
    rw [← hc a x ha, ← hc b x hb, h]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (transition_commutes hA hs hc a b x ha hb (v i)).symm

private theorem deriv_pullback {k : ℕ} {f : Form n k X}
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hf : SmoothForm A f) (a : X) (z : E n) (hz : z ∈ (A a).target) :
    extDeriv (fun y => (f (e a) (L a y + t a)).compContinuousLinearMap
        (L a).toContinuousLinearMap) z =
      (extDeriv (f (e a)) (L a z + t a)).compContinuousLinearMap
        (L a).toContinuousLinearMap := by
  have ht := chart_maps hs hc a hz
  have hdiff := ((hf.1 (e a) _ ht).contDiffAt ((A (e a)).open_target.mem_nhds ht)).differentiableAt
    (by simp)
  have hF (y : E n) := (affine_deriv (L a) (t a) y).fderiv
  have hn : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  simpa only [hF] using extDeriv_pullback (f := fun y => L a y + t a) (x := z)
    hdiff ((affine_smooth (L a) (t a)).contDiffAt) hn

private theorem exact_pullback {k : ℕ} {f : Form n k X}
    (hA : Darboux A)
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hf : Exact A k f) :
    Exact A k (fun a z => (f (e a) (L a z + t a)).compContinuousLinearMap
      (L a).toContinuousLinearMap) := by
  cases k with
  | zero =>
    intro a z hz
    change (f (e a) (L a z + t a)).compContinuousLinearMap (L a).toContinuousLinearMap = 0
    rw [hf (e a) (L a z + t a) (chart_maps hs hc a hz)]
    ext v
    rfl
  | succ k =>
    obtain ⟨b, hb, hdb⟩ := hf
    refine ⟨fun a z => (b (e a) (L a z + t a)).compContinuousLinearMap
      (L a).toContinuousLinearMap, smooth_pullback hA hs hc hb, ?_⟩
    intro a z hz
    rw [deriv_pullback hs hc hb a z hz, hdb (e a) _ (chart_maps hs hc a hz)]

private theorem pure_pullback {J K : Field n X} {p q : ℕ} {f : Form n (p + q) X}
    (hA : Darboux A)
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hJ : ∀ a z, z ∈ (A a).target → ∀ v,
      L a (J a z v) = K (e a) (L a z + t a) (L a v))
    (hf : PureClosed A K p q f) :
    PureClosed A J p q (fun a z => (f (e a) (L a z + t a)).compContinuousLinearMap
      (L a).toContinuousLinearMap) := by
  refine ⟨smooth_pullback hA hs hc hf.1, ?_⟩
  intro a z hz
  obtain ⟨hd, hp⟩ := hf.2 (e a) _ (chart_maps hs hc a hz)
  constructor
  · rw [deriv_pullback hs hc hf.1 a z hz, hd]
    ext v
    rfl
  · intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    dsimp only at hp
    rw [← hp (⇑(L a).toContinuousLinearMap ∘ v)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simpa using hJ a z hz (v i)
    · simp [Function.update_of_ne h]

private theorem inverse_chart
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) :
    (∀ a x, x ∈ (A a).source ↔ e.symm x ∈ (A (e.symm a)).source) ∧
    (∀ a x, x ∈ (A a).source → A (e.symm a) (e.symm x) =
      (L (e.symm a)).symm (A a x) + -(L (e.symm a)).symm (t (e.symm a))) := by
  have hs' (a x : X) : x ∈ (A a).source ↔ e.symm x ∈ (A (e.symm a)).source := by
    simpa using (hs (e.symm a) (e.symm x)).symm
  refine ⟨hs', ?_⟩
  intro a x hx
  have h := hc (e.symm a) (e.symm x) ((hs' a x).mp hx)
  simp only [e.apply_symm_apply] at h
  rw [h, map_add, ContinuousLinearEquiv.symm_apply_apply, add_neg_cancel_right]

private theorem inverse_type {J K : Field n X}
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hJ : ∀ a z, z ∈ (A a).target → ∀ v,
      L a (J a z v) = K (e a) (L a z + t a) (L a v)) :
    ∀ a z, z ∈ (A a).target → ∀ v,
      (L (e.symm a)).symm (K a z v) =
        J (e.symm a) ((L (e.symm a)).symm z + -(L (e.symm a)).symm (t (e.symm a)))
          ((L (e.symm a)).symm v) := by
  obtain ⟨hs', hc'⟩ := inverse_chart hs hc
  intro a z hz v
  let w := (L (e.symm a)).symm z + -(L (e.symm a)).symm (t (e.symm a))
  have hw : w ∈ (A (e.symm a)).target := chart_maps hs' hc' a hz
  have h := hJ (e.symm a) w hw ((L (e.symm a)).symm v)
  have hcoord : L (e.symm a) w + t (e.symm a) = z := by simp [w]
  rw [hcoord, e.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
  simpa using (congrArg (L (e.symm a)).symm h).symm

private theorem hodge_pullback {J K : Field n X} {p q r : ℕ}
    (hA : Darboux A)
    (hs : ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source)
    (hc : ∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a)
    (hJ : ∀ a z, z ∈ (A a).target → ∀ v,
      L a (J a z v) = K (e a) (L a z + t a) (L a v)) :
    HodgeAtLeast A K p q r → HodgeAtLeast A J p q r := by
  obtain ⟨hs', hc'⟩ := inverse_chart hs hc
  rintro ⟨f, hf, hind⟩
  refine ⟨fun i a z => (f i (e a) (L a z + t a)).compContinuousLinearMap
    (L a).toContinuousLinearMap, fun i => pure_pullback hA hs hc hJ (hf i), ?_⟩
  intro c he
  apply hind c
  convert exact_pullback hA hs' hc' he using 2
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, Function.comp_def]

/-- The special case is proved independently of the open remainder. -/
theorem affine_case : H1 := by
  intro n X _ A hA J K h p q r
  obtain ⟨e, L, t, hs, hc, _, hJ⟩ := h
  obtain ⟨hs', hc'⟩ := inverse_chart hs hc
  exact ⟨hodge_pullback hA hs' hc' (inverse_type hs hc hJ), hodge_pullback hA hs hc hJ⟩

end

-- Split on whether the conjugacy exists; no assertion about the remainder is proved here.
theorem main : H1 → H2 → type_of% @OMA.S_mo_237210.main := by
  classical
  intro h1 h2 n X _ _ _ A hA J K hJ hK p q r
  exact Classical.byCases (fun h => h1 n X A hA J K h p q r)
    (fun h => h2 n X A hA J K hJ hK h p q r)

end OMA.R_mo_237210_R1
