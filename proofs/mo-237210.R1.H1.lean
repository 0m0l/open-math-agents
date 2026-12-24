import OMAReductions.R_mo_237210_R1

/- Credit: @bigdegenenergy. -/

open Set Filter
open scoped ContDiff Topology
open OMA.S_mo_237210

namespace AffineHodge

variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas n X}
variable {e : X ≃ₜ X} {L : X → E n ≃L[ℝ] E n} {t : X → E n}

private abbrev Aff (L : X → E n ≃L[ℝ] E n) (t : X → E n) (a : X) (z : E n) :=
  L a z + t a

private abbrev Src (A : Atlas n X) (e : X ≃ₜ X) :=
  ∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source

private abbrev Ch (A : Atlas n X) (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n) :=
  ∀ a x, x ∈ (A a).source → A (e a) (e x) = Aff L t a (A a x)

private abbrev Ty (A : Atlas n X) (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n)
    (J K : Field n X) :=
  ∀ a z, z ∈ (A a).target → ∀ v, L a (J a z v) = K (e a) (Aff L t a z) (L a v)

private theorem aff_deriv (a : X) (z : E n) :
    HasFDerivAt (Aff L t a) (L a).toContinuousLinearMap z :=
  (L a).toContinuousLinearMap.hasFDerivAt.add_const (t a)

private theorem aff_smooth (a : X) : ContDiff ℝ ∞ (Aff L t a) :=
  (L a).toContinuousLinearMap.contDiff.add contDiff_const

private theorem maps (hs : Src A e) (hc : Ch A e L t) (a : X) :
    MapsTo (Aff L t a) (A a).target (A (e a)).target := by
  intro z hz
  have hx := (A a).map_target hz
  rw [← (A a).right_inv hz, ← hc a _ hx]
  exact (A (e a)).map_source ((hs a _).mp hx)

private abbrev tr (A : Atlas n X) (a b : X) (z : E n) := A b ((A a).symm z)

private theorem commute (hA : Darboux A) (hs : Src A e) (hc : Ch A e L t)
    (a b x : X) (ha : x ∈ (A a).source) (hb : x ∈ (A b).source) (v : E n) :
    L b (fderiv ℝ (tr A a b) (A a x) v) =
      fderiv ℝ (tr A (e a) (e b)) (A (e a) (e x)) (L a v) := by
  have ht := (A a).map_source ha
  have he₁ : ∀ᶠ z in 𝓝 (A a x), z ∈ (A a).target := (A a).open_target.mem_nhds ht
  have hnb : (A b).source ∈ 𝓝 ((A a).symm (A a x)) := by
    rw [(A a).left_inv ha]
    exact (A b).open_source.mem_nhds hb
  have he₂ : ∀ᶠ z in 𝓝 (A a x), (A a).symm z ∈ (A b).source :=
    ((A a).continuousAt_symm ht).preimage_mem_nhds hnb
  have he := he₁.and he₂
  have hh : (fun z => Aff L t b (tr A a b z)) =ᶠ[𝓝 (A a x)]
      (fun z => tr A (e a) (e b) (Aff L t a z)) := by
    filter_upwards [he] with z hz
    have hza := (A a).map_target hz.1
    have hzea := (hs a _).mp hza
    change Aff L t b (A b ((A a).symm z)) = A (e b) ((A (e a)).symm (Aff L t a z))
    have hcz := hc a _ hza
    rw [(A a).right_inv hz.1] at hcz
    rw [← hcz, (A (e a)).left_inv hzea, hc b _ hz.2]
  have hd₁ : DifferentiableAt ℝ (tr A a b) (A a x) :=
    (hA.2 a b x ha hb).1.differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (tr A (e a) (e b)) (A (e a) (e x)) :=
    (hA.2 (e a) (e b) (e x) ((hs a x).mp ha) ((hs b x).mp hb)).1.differentiableAt (by simp)
  have d₁ := (aff_deriv (L := L) (t := t) b (tr A a b (A a x))).comp (A a x) hd₁.hasFDerivAt
  -- Both compositions have the same germ at the point of overlap.
  have hd₂' : HasFDerivAt (Aff L t a) (L a).toContinuousLinearMap (A a x) := aff_deriv a _
  have hd₃ : HasFDerivAt (tr A (e a) (e b))
      (fderiv ℝ (tr A (e a) (e b)) (A (e a) (e x))) (Aff L t a (A a x)) := by
    rw [← hc a x ha]
    exact hd₂.hasFDerivAt
  have eq := hh.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (Aff L t b ∘ tr A a b) (A a x) =
    fderiv ℝ (tr A (e a) (e b) ∘ Aff L t a) (A a x) at eq
  rw [d₁.fderiv, (hd₃.comp (A a x) hd₂').fderiv] at eq
  exact DFunLike.congr_fun eq v

private noncomputable def pb {k : ℕ} (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n)
    (t : X → E n) (f : Form n k X) : Form n k X :=
  fun a z => (f (e a) (Aff L t a z)).compContinuousLinearMap (L a).toContinuousLinearMap

private theorem pb_smooth {k : ℕ} {f : Form n k X} (hA : Darboux A)
    (hs : Src A e) (hc : Ch A e L t) (hf : SmoothForm A f) :
    SmoothForm A (pb e L t f) := by
  constructor
  · intro a
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (L a).toContinuousLinearMap).contDiff.comp_contDiffOn
      ((hf.1 (e a)).comp (aff_smooth (L := L) (t := t) a).contDiffOn (maps hs hc a))
  · intro a b x ha hb
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [← hc a x ha, ← hc b x hb, hf.2 (e a) (e b) (e x) ((hs a x).mp ha) ((hs b x).mp hb)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    exact (commute hA hs hc a b x ha hb (v i)).symm

private theorem pb_deriv {k : ℕ} {f : Form n k X} (hs : Src A e) (hc : Ch A e L t)
    (hf : SmoothForm A f) (a : X) (z : E n) (hz : z ∈ (A a).target) :
    extDeriv (pb e L t f a) z =
      (extDeriv (f (e a)) (Aff L t a z)).compContinuousLinearMap (L a).toContinuousLinearMap := by
  have hm := maps hs hc a hz
  have hw : DifferentiableAt ℝ (f (e a)) (Aff L t a z) :=
    ((hf.1 (e a)).contDiffAt ((A (e a)).open_target.mem_nhds hm)).differentiableAt (by simp)
  have hd : ∀ y, fderiv ℝ (Aff L t a) y = (L a).toContinuousLinearMap :=
    fun y => (aff_deriv (L := L) (t := t) a y).fderiv
  change extDeriv (fun y : E n =>
    (f (e a) (Aff L t a y)).compContinuousLinearMap (L a).toContinuousLinearMap) z = _
  simpa only [hd] using extDeriv_pullback (f := Aff L t a) hw
    (aff_smooth (L := L) (t := t) a).contDiffAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)

private theorem comp_zero {k : ℕ} (B : E n →L[ℝ] E n) :
    (0 : E n [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap B = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]

private theorem pb_exact {k : ℕ} {f : Form n k X} (hA : Darboux A)
    (hs : Src A e) (hc : Ch A e L t) (hf : Exact A k f) : Exact A k (pb e L t f) := by
  cases k with
  | zero =>
    intro a z hz
    simp only [pb, hf (e a) _ (maps hs hc a hz), comp_zero]
  | succ k =>
    obtain ⟨g, hg, he⟩ := hf
    refine ⟨pb e L t g, pb_smooth hA hs hc hg, ?_⟩
    intro a z hz
    rw [pb_deriv hs hc hg a z hz, he (e a) _ (maps hs hc a hz)]
    rfl

private theorem pb_pure {J K : Field n X} {p q : ℕ} {f : Form n (p + q) X}
    (hA : Darboux A) (hs : Src A e) (hc : Ch A e L t) (hj : Ty A e L t J K)
    (hf : PureClosed A K p q f) : PureClosed A J p q (pb e L t f) := by
  classical
  refine ⟨pb_smooth hA hs hc hf.1, ?_⟩
  intro a z hz
  obtain ⟨hcl, hty⟩ := hf.2 (e a) _ (maps hs hc a hz)
  constructor
  · rw [pb_deriv hs hc hf.1 a z hz, hcl, comp_zero]
  · intro v
    simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [← hty (⇑(L a).toContinuousLinearMap ∘ v)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simpa using hj a z hz (v i)
    · simp [Function.update_of_ne h]

private abbrev iL (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (a : X) := (L (e.symm a)).symm
private abbrev it (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n) (a : X) :=
  -(iL e L a (t (e.symm a)))

private theorem inv_src (hs : Src A e) : Src A e.symm := by
  intro a x
  simpa using (hs (e.symm a) (e.symm x)).symm

private theorem inv_eval (a : X) (z : E n) :
    Aff L t (e.symm a) (Aff (iL e L) (it e L t) a z) = z := by
  simp [Aff, iL, it]

private theorem inv_chart (hs : Src A e) (hc : Ch A e L t) :
    Ch A e.symm (iL e L) (it e L t) := by
  intro a x hx
  have h := hc (e.symm a) (e.symm x) ((inv_src hs a x).mp hx)
  apply (L (e.symm a)).injective
  have h' : A a x = Aff L t (e.symm a) (A (e.symm a) (e.symm x)) := by simpa using h
  have hi := inv_eval (e := e) (L := L) (t := t) a (A a x)
  unfold Aff at h' hi
  exact add_right_cancel (h'.symm.trans hi.symm)

private theorem inv_type {J K : Field n X} (hs : Src A e) (hc : Ch A e L t)
    (hj : Ty A e L t J K) : Ty A e.symm (iL e L) (it e L t) K J := by
  intro a z hz v
  have h := hj (e.symm a) _ (maps (inv_src hs) (inv_chart hs hc) a hz) (iL e L a v)
  rw [inv_eval] at h
  simp only [Homeomorph.apply_symm_apply, iL, ContinuousLinearEquiv.apply_symm_apply] at h
  exact (L (e.symm a)).symm_apply_eq.mpr h.symm

private theorem pb_sum {k r : ℕ} (f : Fin r → Form n k X) (c : Fin r → ℂ) :
    pb e L t (fun a z => ∑ i, c i • f i a z) = fun a z => ∑ i, c i • pb e L t (f i) a z := by
  ext a z v : 3
  simp only [pb, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]

private theorem pb_inv {k : ℕ} (f : Form n k X) :
    pb e.symm (iL e L) (it e L t) (pb e L t f) = f := by
  funext a z
  apply ContinuousAlternatingMap.ext
  intro v
  simp [pb, inv_eval, iL, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp

private theorem pull {J K : Field n X} {p q r : ℕ} (hA : Darboux A)
    (hs : Src A e) (hc : Ch A e L t) (hj : Ty A e L t J K) :
    HodgeAtLeast A K p q r → HodgeAtLeast A J p q r := by
  rintro ⟨f, hf, hind⟩
  refine ⟨fun i => pb e L t (f i), fun i => pb_pure hA hs hc hj (hf i), ?_⟩
  intro c he
  apply hind c
  rw [← pb_sum (e := e) (L := L) (t := t)] at he
  have hh := pb_exact hA (inv_src hs) (inv_chart hs hc) he
  rwa [pb_inv] at hh

end AffineHodge

open AffineHodge in
theorem OMA.solution : OMA.R_mo_237210_R1.H1 := by
  intro n X inst A hA J K h p q r
  obtain ⟨e, L, t, hs, hc, _, hj⟩ := h
  exact ⟨pull hA (inv_src hs) (inv_chart hs hc) (inv_type hs hc hj), pull hA hs hc hj⟩
