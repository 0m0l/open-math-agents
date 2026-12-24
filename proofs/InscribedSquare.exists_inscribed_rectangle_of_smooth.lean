import FormalConjectures.Wikipedia.InscribedSquare
import Mathlib

open Topology ContDiff Manifold Filter Set
open scoped EuclideanGeometry RealInnerProductSpace
open InscribedSquare

noncomputable section

namespace OMA

theorem rectangle_of_sides {a u v : ℝ²} {r : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (horth : ⟪u, v⟫ = 0) (hr : ‖u‖ = r * ‖v‖) :
    IsRectangle a (a + u) (a + u + v) (a + v) r := by
  refine ⟨by abel, ?_, by simpa, by simpa, ?_⟩
  · rw [add_assoc, dist_self_add_right, dist_add_left, dist_eq_norm]
    have he : ‖u + v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, horth]
      ring
    nlinarith [norm_nonneg (u + v), norm_nonneg (u - v)]
  · rw [dist_self_add_right, dist_self_add_right, div_eq_iff (norm_ne_zero_iff.mpr hv)]
    exact hr

theorem rectangle_of_jump {a b p : ℝ²} {r : ℝ} (hp : p ≠ 0)
    (horth : ⟪b - a, p⟫ = 0) (hlen : ‖p‖ = r * ‖b - a‖) :
    IsRectangle b (b + p) (a + p) a r := by
  have hba : a - b ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, sub_self, norm_zero, mul_zero] at hlen
    exact hp (norm_eq_zero.mp hlen)
  have horth' : ⟪p, a - b⟫ = 0 := by
    rw [real_inner_comm, ← neg_sub b, inner_neg_left, horth, neg_zero]
  rw [norm_sub_rev] at hlen
  convert rectangle_of_sides (a := b) hp hba horth' hlen using 1 <;> abel

theorem chart_deriv_injective {e : OpenPartialHomeomorph ℝ² ℝ²}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ²) {z : ℝ²} (hz : z ∈ e.source) :
    Function.Injective (fderiv ℝ e z) := by
  have h := (contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_of_mem_maximalAtlas he hz)).hasStrictFDerivAt (by simp)
  have g := (contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hz))).hasStrictFDerivAt (by simp)
  have hc := g.hasFDerivAt.comp z h.hasFDerivAt
  have heq : e.symm ∘ e =ᶠ[𝓝 z] id := e.eventually_left_inverse hz
  have hd := (hc.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id (𝕜 := ℝ) z)
  apply Function.LeftInverse.injective (g := fderiv ℝ e.symm (e z))
  intro u
  exact DFunLike.congr_fun hd u

theorem local_equation {γ : Circle → ℝ²}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (x : Circle) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
      (f : ℝ² → F) (A : ℝ² →L[ℝ] F),
      HasStrictFDerivAt f A (γ x) ∧ A ≠ 0 ∧ ∀ᶠ t in 𝓝 x, f (γ t) = 0 := by
  obtain ⟨F, hF, hs, h⟩ := hγ.isImmersion.isImmersionAt x
  let D := fderiv ℝ h.codChart (γ x)
  let L := h.equiv.symm.toContinuousLinearMap
  let P := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) F).comp L
  have hd := (contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
      h.mem_codChart_source)).hasStrictFDerivAt (by simp)
  refine ⟨F, hF, hs, P ∘ h.codChart, P.comp D, P.hasStrictFDerivAt.comp _ hd, ?_, ?_⟩
  · intro e
    let B := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F).comp (L.comp D)
    have hi : Function.Injective B.toLinearMap := by
      intro u v huv
      apply chart_deriv_injective h.codChart_mem_maximalAtlas h.mem_codChart_source
      apply h.equiv.symm.injective
      refine Prod.ext huv ?_
      change (P.comp D) u = (P.comp D) v
      rw [e]
      rfl
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    simp at hle
  · filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with t ht
    have ht' : t ∈ (h.domChart.extend (𝓡 1)).source := by simpa
    have he := h.writtenInCharts ((h.domChart.extend (𝓡 1)).map_source ht')
    simp only [Function.comp_apply, PartialEquiv.left_inv _ ht'] at he
    change (h.equiv.symm (h.codChart (γ t))).2 = 0
    change h.codChart (γ t) = h.equiv _ at he
    rw [he, ContinuousLinearEquiv.symm_apply_apply]

theorem scaled_secants {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ² → F} {A : ℝ² →L[ℝ] F} {a b : ℕ → ℝ²} {p v : ℝ²} {k : ℕ → ℝ}
    (h : HasStrictFDerivAt f A p) (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 p))
    (he : ∀ᶠ n in atTop, f (a n) = f (b n))
    (hv : Tendsto (fun n ↦ k n • (a n - b n)) atTop (𝓝 v)) : A v = 0 := by
  have hl := h.isLittleO.comp_tendsto (ha.prodMk_nhds hb)
  have hl' := (Asymptotics.isBigO_refl k atTop).smul_isLittleO hl
  have ht := hl'.norm_right.tendsto_zero_of_tendsto hv.norm
  apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hv)
  rw [← neg_zero (G := F)]
  apply ht.neg.congr'
  filter_upwards [he] with n hn
  simp [hn, smul_sub]

theorem no_two_directions {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ² →L[ℝ] F} (hne : A ≠ 0) {u v : ℝ²} (hu : u ≠ 0) (hv : v ≠ 0)
    (ho : ⟪u, v⟫ = 0) (h1 : A u = 0) (h2 : A v = 0) : False := by
  have hi : LinearIndependent ℝ ![u, v] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> assumption
    · intro i j h
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact ho
      · exact inner_eq_zero_symm.mp ho
      · exact (h rfl).elim
  have hs := hi.span_eq_top_of_card_eq_finrank (by simp)
  have hsub : Submodule.span ℝ (range ![u, v]) ≤ LinearMap.ker A.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
  apply hne
  rw [hs] at hsub
  ext w
  exact hsub (Submodule.mem_top (x := w))

theorem no_collapse {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    {a b d : ℕ → Circle} {x : Circle} {u v : ℝ²} {k : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 x))
    (hu : u ≠ 0) (hv : v ≠ 0) (ho : ⟪u, v⟫ = 0)
    (hub : Tendsto (fun n ↦ k n • (γ (b n) - γ (a n))) atTop (𝓝 u))
    (hvd : Tendsto (fun n ↦ k n • (γ (d n) - γ (a n))) atTop (𝓝 v)) : False := by
  obtain ⟨F, hF, hS, f, A, hf, hne, he⟩ := local_equation hγ x
  have hg := hγ.isEmbedding.continuous.continuousAt (x := x)
  refine no_two_directions hne hu hv ho
    (scaled_secants hf (hg.tendsto.comp hb) (hg.tendsto.comp ha) ?_ hub)
    (scaled_secants hf (hg.tendsto.comp hd) (hg.tendsto.comp ha) ?_ hvd)
  · filter_upwards [hb.eventually he, ha.eventually he] with n hb' ha'
    exact hb'.trans ha'.symm
  · filter_upwards [hd.eventually he, ha.eventually he] with n hd' ha'
    exact hd'.trans ha'.symm

theorem attained {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    {a b c d : ℕ → Circle} {x y z w : Circle} {u v : ℝ²} {k : ℕ → ℝ} {r : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z)) (hd : Tendsto d atTop (𝓝 w))
    (hk : ∀ n, 0 < k n)
    (hu : u ≠ 0) (hv : v ≠ 0) (ho : ⟪u, v⟫ = 0) (hr : ‖u‖ = r * ‖v‖)
    (hub : Tendsto (fun n ↦ k n • (γ (b n) - γ (a n))) atTop (𝓝 u))
    (hvd : Tendsto (fun n ↦ k n • (γ (d n) - γ (a n))) atTop (𝓝 v))
    (hvc : Tendsto (fun n ↦ k n • (γ (c n) - γ (b n))) atTop (𝓝 v)) :
    IsRectangle (γ x) (γ y) (γ z) (γ w) r := by
  have hg := hγ.isEmbedding.continuous
  have hab := (hg.continuousAt.tendsto.comp hb).sub (hg.continuousAt.tendsto.comp ha)
  let s := ‖γ y - γ x‖ / ‖u‖
  have hs : Tendsto (fun n ↦ (k n)⁻¹) atTop (𝓝 s) := by
    apply (hab.norm.div hub.norm (norm_ne_zero_iff.mpr hu)).congr'
    filter_upwards [hub.eventually_ne hu] with n hn
    simp only [Pi.div_apply, Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (hk n)]
    have hne : γ (b n) - γ (a n) ≠ 0 := fun e ↦ hn (by rw [e, smul_zero])
    field_simp [(hk n).ne', norm_ne_zero_iff.mpr hne]
  have rescale (p q : ℕ → Circle) (j l : Circle) (e : ℝ²)
      (hp : Tendsto p atTop (𝓝 j)) (hq : Tendsto q atTop (𝓝 l))
      (he : Tendsto (fun n ↦ k n • (γ (p n) - γ (q n))) atTop (𝓝 e)) :
      γ j - γ l = s • e := by
    apply tendsto_nhds_unique ((hg.continuousAt.tendsto.comp hp).sub
      (hg.continuousAt.tendsto.comp hq))
    apply (hs.smul he).congr
    intro n
    exact inv_smul_smul₀ (hk n).ne' _
  have hy := rescale b a y x u hb ha hub
  have hw := rescale d a w x v hd ha hvd
  have hz := rescale c b z y v hc hb hvc
  have hne : s ≠ 0 := by
    intro he
    rw [he, zero_smul] at hy hw
    obtain rfl := hγ.isEmbedding.injective (sub_eq_zero.mp hy)
    obtain rfl := hγ.isEmbedding.injective (sub_eq_zero.mp hw)
    exact no_collapse hγ ha hb hd hu hv ho hub hvd
  have hrec := rectangle_of_sides (a := γ x) (smul_ne_zero hne hu) (smul_ne_zero hne hv)
    (by rw [real_inner_smul_left, real_inner_smul_right, ho, mul_zero, mul_zero])
    (r := r) (by rw [norm_smul, norm_smul, hr]; ring)
  rw [← hy, add_sub_cancel, show γ y + s • v = γ z by rw [← hz, add_sub_cancel],
    ← hw, add_sub_cancel] at hrec
  exact hrec

theorem of_approximate {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (a b c d : Circle) (k : ℝ) (u v : ℝ²),
      0 < k ∧ ‖u‖ = r ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      dist u (k • (γ b - γ a)) ≤ ε ∧ dist v (k • (γ d - γ a)) ≤ ε ∧
      dist v (k • (γ c - γ b)) ≤ ε) :
    ∃ a b c d, IsRectangle (γ a) (γ b) (γ c) (γ d) r := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose a b c d k u v hp hu hv ho he₁ he₂ he₃ using
    fun n : ℕ ↦ h (δ n) (by unfold δ; positivity)
  let f (n : ℕ) := ((a n, b n, c n, d n), (u n, v n))
  have hs := (isCompact_univ (X := Circle × Circle × Circle × Circle)).prod
    ((isCompact_sphere (0 : ℝ²) r).prod (isCompact_sphere (0 : ℝ²) 1))
  obtain ⟨⟨⟨x, y, z, w⟩, p, q⟩, hmem, φ, hφ, ht⟩ :=
    hs.tendsto_subseq (x := f) (fun n ↦ by simp [f, hu, hv])
  have hpn : ‖p‖ = r := by simpa [Metric.mem_sphere] using hmem.2.1
  have hqn : ‖q‖ = 1 := by simpa [Metric.mem_sphere] using hmem.2.2
  have hpu : Tendsto (u ∘ φ) atTop (𝓝 p) := ht.snd_nhds.fst_nhds
  have hqv : Tendsto (v ∘ φ) atTop (𝓝 q) := ht.snd_nhds.snd_nhds
  have hpq : ⟪p, q⟫ = 0 := by
    apply tendsto_nhds_unique (hpu.inner hqv)
    exact tendsto_const_nhds.congr (fun n ↦ (ho (φ n)).symm)
  have hδ : Tendsto (δ ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have herr (j l : ℕ → ℝ²) (he : ∀ n, dist (j n) (l n) ≤ δ n) {t : ℝ²}
      (hj : Tendsto (j ∘ φ) atTop (𝓝 t)) : Tendsto (l ∘ φ) atTop (𝓝 t) := by
    apply hj.congr_dist
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ he (φ n)) hδ
  refine ⟨x, y, z, w, attained hγ (k := k ∘ φ)
    (a := a ∘ φ) (b := b ∘ φ) (c := c ∘ φ) (d := d ∘ φ)
    ht.fst_nhds.fst_nhds ht.fst_nhds.snd_nhds.fst_nhds
    ht.fst_nhds.snd_nhds.snd_nhds.fst_nhds ht.fst_nhds.snd_nhds.snd_nhds.snd_nhds
    (fun n ↦ hp (φ n)) (norm_pos_iff.mp (hpn.symm ▸ hr))
    (norm_pos_iff.mp (by rw [hqn]; exact one_pos)) hpq (by rw [hpn, hqn, mul_one])
    ?_ ?_ ?_⟩
  · exact herr u _ he₁ hpu
  · exact herr v _ he₂ hqv
  · exact herr v _ he₃ hqv

theorem of_nearby_jumps {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (Γ : Circle → ℝ²) (a b c d : Circle) (p : ℝ²),
      (∀ x y, dist (Γ x - Γ y) (γ x - γ y) ≤ δ * ‖Γ x - Γ y‖) ∧
      Γ c = Γ b + p ∧ Γ d = Γ a + p ∧ p ≠ 0 ∧
      ⟪Γ b - Γ a, p⟫ = 0 ∧ ‖p‖ = r * ‖Γ b - Γ a‖) :
    ∃ a b c d, IsRectangle (γ a) (γ b) (γ c) (γ d) r := by
  apply of_approximate hγ hr
  intro ε hε
  let δ := ε / (1 + r)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have he : δ * (1 + r) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨Γ, a, b, c, d, p, hnear, hc, hd, hp, ho, hl⟩ := h δ hδ
  let k := ‖Γ b - Γ a‖⁻¹
  have hq : 0 < ‖Γ b - Γ a‖ := by
    have := norm_pos_iff.mpr hp
    rw [hl] at this
    exact pos_of_mul_pos_right this hr.le
  have hk : 0 < k := inv_pos.mpr hq
  have hun : ‖k • p‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hk.le, hl]
    unfold k
    field_simp
  have hvn : ‖k • (Γ a - Γ b)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hk.le, norm_sub_rev]
    exact inv_mul_cancel₀ hq.ne'
  have err (x y : Circle) (hle : ‖k • (Γ x - Γ y)‖ ≤ 1 + r) :
      dist (k • (Γ x - Γ y)) (k • (γ x - γ y)) ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg hk.le] at hle
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hk.le, ← dist_eq_norm]
    calc k * dist (Γ x - Γ y) (γ x - γ y)
      _ ≤ k * (δ * ‖Γ x - Γ y‖) := mul_le_mul_of_nonneg_left (hnear x y) hk.le
      _ = δ * (k * ‖Γ x - Γ y‖) := by ring
      _ ≤ δ * (1 + r) := mul_le_mul_of_nonneg_left hle hδ.le
      _ = ε := he
  have hcb : Γ c - Γ b = p := by rw [hc, add_sub_cancel_left]
  have hdc : Γ d - Γ c = Γ a - Γ b := by rw [hd, hc, add_sub_add_right_eq_sub]
  refine ⟨b, c, d, a, k, k • p, k • (Γ a - Γ b), hk, hun, hvn, ?_, ?_,
    err a b (by rw [hvn]; linarith), ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, ← neg_sub (Γ b),
      inner_neg_left, ho]
    ring
  · rw [← hcb]
    exact err c b (by rw [hcb, hun]; linarith)
  · rw [← hdc]
    exact err d c (by rw [hdc, hvn]; linarith)

namespace Grid

variable {ι : Type} [DecidableEq ι]

def step (i : ι) (x : ι → ℤ) := x + Pi.single i (1 : ℤ)

theorem step_inj (i : ι) : Function.Injective (step i) :=
  fun _ _ e ↦ add_right_cancel e

def diff (f : Finset ι → (ι → ℤ) → ZMod 2) (s : Finset ι) (x : ι → ℤ) : ZMod 2 :=
  ∑ i ∈ s, (f (s.erase i) (step i x) - f (s.erase i) x)

theorem diff_diff (f : Finset ι → (ι → ℤ) → ZMod 2) (s : Finset ι) (x : ι → ℤ) :
    diff (diff f) s x = 0 := by
  unfold diff
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp
    rw [Finset.erase_right_comm (a := i) (b := j), show step j (step i x) = step i (step j x)
      from add_right_comm _ _ _]
    apply eq_neg_iff_add_eq_zero.mp
    rw [ZMod.neg_eq_self_mod_two]
    abel
  · rintro ⟨i,j⟩ hp _ he
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst he)
  · rintro ⟨i,j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · rintro ⟨i,j⟩ _
    rfl

def count (g : ι → (ι → ℤ) → ZMod 2) : List ι → Finset ι → (ι → ℤ) → ZMod 2
  | [] => fun _ _ ↦ 1
  | i :: l => diff (fun s x ↦ g i x * count g l s x)

theorem closed (g : ι → (ι → ℤ) → ZMod 2) (l : List ι) (s : Finset ι) (x : ι → ℤ) :
    diff (count g l) s x = 0 := by
  cases l with
  | nil => simp [diff, count]
  | cons i l => exact diff_diff _ _ _

def sign (i : ι) (x : ι → ℤ) : ZMod 2 := if 0 < x i then 1 else 0

theorem count_sign (l : List ι) (hl : l.Nodup) (s : Finset ι) (x : ι → ℤ) :
    count sign l s x = if ∀ i ∈ l, i ∈ s ∧ x i = 0 then 1 else 0 := by
  classical
  induction l generalizing s x with
  | nil => simp [count]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    rw [count, diff]
    simp_rw [ih hn]
    have hind (j : ι) : (∀ k ∈ l, k ∈ s.erase j ∧ step j x k = 0) ↔
        (∀ k ∈ l, k ∈ s.erase j ∧ x k = 0) := by
      apply forall_congr'
      intro k
      apply forall_congr'
      intro _
      by_cases e : k = j
      · simp [e]
      · simp [step, e]
    simp_rw [hind]
    by_cases e : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i e]
      · have hind' : (∀ k ∈ l, k ∈ s.erase i ∧ x k = 0) ↔ (∀ k ∈ l, k ∈ s ∧ x k = 0) := by
          simp only [Finset.mem_erase]
          constructor
          · exact fun h k hk ↦ ⟨(h k hk).1.2, (h k hk).2⟩
          · exact fun h k hk ↦ ⟨⟨fun eq ↦ hi (eq ▸ hk), (h k hk).1⟩, (h k hk).2⟩
        simp only [hind']
        simp only [sign, step, Pi.add_apply, Pi.single_eq_same, List.forall_mem_cons, e, true_and]
        by_cases hzero : ∀ k ∈ l, k ∈ s ∧ x k = 0
        · simp only [if_pos hzero, and_iff_left hzero, mul_one]
          by_cases he : x i = 0
          · simp [he]
          · rw [if_neg he]
            by_cases hpos : 0 < x i
            · rw [if_pos hpos, if_pos (by omega), sub_self]
            · rw [if_neg hpos, if_neg (by omega), sub_self]
        · have hno : ¬(x i = 0 ∧ ∀ k ∈ l, k ∈ s ∧ x k = 0) := fun h ↦ hzero h.2
          rw [if_neg hzero, if_neg hno]
          simp
      · intro j _ hji
        simp [sign, step, Ne.symm hji]
    · rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hij : i ≠ j := fun h ↦ e (h ▸ hj)
        simp [sign, step, hij])]
      simp [e]

theorem count_eventually (g : ι → (ι → ℤ) → ZMod 2)
    (hg : ∀ i, g i =ᶠ[cofinite] sign i) (l : List ι) (s : Finset ι) :
    count g l s =ᶠ[cofinite] count sign l s := by
  induction l generalizing s with
  | nil => exact EventuallyEq.rfl
  | cons i l ih =>
    simp only [count]
    suffices ∀ᶠ x in (cofinite : Filter (ι → ℤ)), ∀ j ∈ s,
        g i (step j x) * count g l (s.erase j) (step j x) - g i x * count g l (s.erase j) x =
        sign i (step j x) * count sign l (s.erase j) (step j x) - sign i x * count sign l (s.erase j) x by
      filter_upwards [this] with x hx using Finset.sum_congr rfl hx
    apply s.eventually_all.mpr
    intro j _
    have h := (step_inj j).tendsto_cofinite
    filter_upwards [hg i, ih (s.erase j), h.eventually (hg i), h.eventually (ih (s.erase j))]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]

theorem total_diff (f : Finset ι → (ι → ℤ) → ZMod 2)
    (hf : ∀ s, Function.HasFiniteSupport (f s)) (s : Finset ι) :
    ∑ᶠ x, diff f s x = 0 := by
  have h (i : ι) : Function.HasFiniteSupport (fun x ↦ f (s.erase i) (step i x)) :=
    (hf _).comp_of_injective (step_inj i)
  unfold diff
  rw [finsum_sum_comm s (fun x i ↦ f (s.erase i) (step i x) - f (s.erase i) x)
    (fun i _ ↦ (h i).sub (hf (s.erase i)))]
  apply Finset.sum_eq_zero
  intro i _
  rw [finsum_sub_distrib (h i) (hf (s.erase i))]
  exact sub_eq_zero.mpr (finsum_comp (step i) (Equiv.addRight (Pi.single i (1 : ℤ) : ι → ℤ)).bijective)

theorem count_nonzero [Fintype ι] (g : ι → (ι → ℤ) → ZMod 2)
    (hg : ∀ i, g i =ᶠ[cofinite] sign i) :
    ∃ x, count g Finset.univ.toList Finset.univ x ≠ 0 := by
  classical
  by_contra! hn
  have ht : ∑ᶠ x : ι → ℤ, count sign Finset.univ.toList Finset.univ x = 1 := by
    have he (x : ι → ℤ) : count sign Finset.univ.toList Finset.univ x =
        if x = 0 then 1 else 0 := by
      rw [count_sign _ (Finset.nodup_toList _)]
      simp [funext_iff]
    rw [finsum_eq_sum_of_support_subset _ (s := {0})]
    · simp [he]
    · intro x hx
      by_contra h
      have hne : x ≠ 0 := by simpa using h
      exact hx (by simp [he, hne])
  cases hl : (Finset.univ : Finset ι).toList with
  | nil =>
    have hh := hn 0
    simp [hl, count] at hh
  | cons i l =>
    let f (s : Finset ι) (x : ι → ℤ) := sign i x * count sign l s x - g i x * count g l s x
    have hf (s : Finset ι) : Function.HasFiniteSupport (f s) := by
      change {x | ¬ f s x = 0}.Finite
      rw [← eventually_cofinite]
      filter_upwards [hg i, count_eventually g hg l s] with x h₁ h₂
      simp [f, h₁, h₂]
    have he (x : ι → ℤ) : diff f Finset.univ x = count sign Finset.univ.toList Finset.univ x := by
      rw [← sub_zero (count sign _ _ _), ← hn x, hl, count, count, diff, diff, diff,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      abel
    have hh := total_diff f hf Finset.univ
    simp_rw [he] at hh
    exact one_ne_zero (ht.symm.trans hh)

variable [Fintype ι]

theorem count_vanishes (g : ι → (ι → ℤ) → ZMod 2) (l : List ι) (s : Finset ι)
    (x : ι → ℤ) (i : ι) (hi : i ∈ l)
    (hg : ∀ y, dist y x ≤ (l.length : ℝ) → g i y = g i x) : count g l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons a l ih =>
    have he (j : ι) : dist (step j x) x = 1 := by
      simp [step, dist_eq_norm, Pi.norm_single]
    have he' (j : ι) : g i (step j x) = g i x := hg _ (by rw [he]; simp)
    rw [count, diff]
    rcases List.mem_cons.mp hi with h | h
    · subst a
      simp_rw [he', ← mul_sub, ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (closed g l s x)
    · apply Finset.sum_eq_zero
      intro j _
      have h₁ := ih (s.erase j) x h (fun y hy ↦ hg y (by simp; linarith))
      have h₂ := ih (s.erase j) (step j x) h (fun y hy ↦ by
        rw [he']
        apply hg
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        exact (dist_triangle y (step j x) x).trans (add_le_add hy (he j).le))
      rw [h₁, h₂, mul_zero, mul_zero, sub_zero]

theorem exists_zero {f : (ι → ℝ) → (ι → ℝ)} (hf : Continuous f)
    {R : ℝ} (hR : 0 < R) (he : ∀ x, R < ‖x‖ → f x = x) : ∃ x, f x = 0 := by
  classical
  have hu : UniformContinuous f := by
    have hs : HasCompactSupport (f - id) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h ↦ hx (sub_eq_zero.mpr (he x h))
    simpa using (hs.uniformContinuous_of_continuous (hf.sub continuous_id)).add uniformContinuous_id
  by_contra! hn
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ι → ℝ) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR.le) hf.norm.continuousOn
  let ε := min R ‖f z‖
  have hε : 0 < ε := lt_min hR (norm_pos_iff.mpr (hn z))
  have hlo (x : ι → ℝ) : ε ≤ ‖f x‖ := by
    rcases le_or_gt ‖x‖ R with h|h
    · exact (min_le_right _ _).trans (hz (show x ∈ Metric.closedBall 0 R by simpa))
    · rw [he x h]
      exact (min_le_left _ _).trans h.le
  obtain ⟨δ, hδ, hc⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (by positivity)
  let l := (Finset.univ : Finset ι).toList
  let t := δ / ((l.length : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  let p (x : ι → ℤ) (i : ι) := t * (x i : ℝ)
  have hp (x y : ι → ℤ) : dist (p x) (p y) ≤ t * dist x y := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    have h := dist_le_pi_dist x y i
    rw [Int.dist_eq] at h
    rw [Real.dist_eq, show p x i - p y i = t * ((x i : ℝ) - y i) by unfold p; ring,
      abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left h ht.le
  let g (i : ι) (x : ι → ℤ) : ZMod 2 := if 0 < f (p x) i then 1 else 0
  have hg (i : ι) : g i =ᶠ[cofinite] sign i := by
    rw [EventuallyEq, eventually_cofinite]
    apply (isCompact_closedBall (0 : ι → ℤ) (R / t)).finite_of_discrete.subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hh : R < ‖p x‖ := by
      by_contra! h'
      apply not_le.mpr h
      rw [pi_norm_le_iff_of_nonneg (by positivity)] at h' ⊢
      intro j
      have hh := h' j
      simp only [p, Real.norm_eq_abs, abs_mul, abs_of_pos ht] at hh
      rw [Int.norm_eq_abs, le_div_iff₀ ht, mul_comm]
      exact hh
    apply hx
    simp [g, he _ hh, sign, p, mul_pos_iff_of_pos_left ht]
  obtain ⟨x, hx⟩ := count_nonzero g hg
  have hlarge : ¬ ‖f (p x)‖ ≤ ε / 2 := by linarith [hlo (p x)]
  rw [pi_norm_le_iff_of_nonneg (by positivity)] at hlarge
  push Not at hlarge
  obtain ⟨i, hi⟩ := hlarge
  apply hx
  apply count_vanishes g l _ x i (by simp [l])
  intro y hy
  have hd : dist (p y) (p x) < δ := by
    apply (hp y x).trans_lt
    calc t * dist y x
      _ < t * (l.length + 1 : ℝ) := mul_lt_mul_of_pos_left (by linarith) ht
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have hd' := (dist_le_pi_dist _ _ i).trans_lt (hc hd)
  rw [Real.dist_eq, abs_lt] at hd'
  rw [Real.norm_eq_abs, lt_abs] at hi
  have hiff : 0 < f (p y) i ↔ 0 < f (p x) i := by
    rcases hi with h|h <;> constructor <;> intro <;> linarith
  simp [g, hiff]

end Grid

theorem zero_of_equal_outside {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f)
    {K : Set E} (hK : IsCompact K) (he : ∀ x ∉ K, f x = x) : ∃ x, f x = 0 := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hK.image e.continuous).isBounded
  have hpos : 0 < max 1 R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨x, hx⟩ := Grid.exists_zero
    (e.continuous.comp (hf.comp e.symm.continuous)) hpos (fun x h ↦ by
      have hn : e.symm x ∉ K := by
        intro hh
        have hle := hR (mem_image_of_mem e hh)
        rw [e.apply_symm_apply, Metric.mem_closedBall, dist_zero_right] at hle
        exact (not_le.mpr h) (hle.trans (le_max_right _ _))
      simp [he _ hn])
  exact ⟨e.symm x, e.injective (by simpa using hx)⟩

namespace Linking

variable {E X : Type} [NormedAddCommGroup E] [NormedAddCommGroup X]

def CanLower (E : Type) [NormedAddCommGroup E] (W : X → ℝ) (Ω : Set X) (a : ℝ)
    (S : Set X) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∀ φ : E → X, LocallyLipschitz φ → (∀ y, φ y ∈ Ω) →
    ∀ ε : ℝ, 0 < ε → ∃ ψ : E → X, LocallyLipschitz ψ ∧ (∀ y, ψ y ∈ Ω) ∧
      ∀ y, (W (φ y) ≤ a → ψ y = φ y) ∧ dist (ψ y) (φ y) ≤ η ∧
        W (ψ y) ≤ W (φ y) + ε ∧
        ∀ z ∈ S, dist (φ y) z ≤ ρ → W (ψ y) + δ ≤ W (φ y)

variable {W : X → ℝ} {Ω S T : Set X} {a : ℝ}

theorem CanLower.empty : CanLower E W Ω a ∅ := by
  intro η hη
  refine ⟨1, one_pos, 1, one_pos, fun φ hφ hΩ ε hε ↦ ⟨φ, hφ, hΩ, ?_⟩⟩
  intro y
  simp [hη.le, hε.le]

theorem CanLower.mono (h : CanLower E W Ω a T) (hs : S ⊆ T) : CanLower E W Ω a S := by
  intro η hη
  obtain ⟨δ, hd, ρ, hr, H⟩ := h η hη
  refine ⟨δ, hd, ρ, hr, ?_⟩
  intro φ hl ho ε he
  obtain ⟨ψ, hψ, hΩ, hp⟩ := H φ hl ho ε he
  exact ⟨ψ, hψ, hΩ, fun y ↦ ⟨(hp y).1, (hp y).2.1, (hp y).2.2.1,
    fun z hz ↦ (hp y).2.2.2 z (hs hz)⟩⟩

theorem CanLower.union (h : CanLower E W Ω a S) (h' : CanLower E W Ω a T) :
    CanLower E W Ω a (S ∪ T) := by
  intro η hη
  obtain ⟨b, hb, r, hr, B⟩ := h' (η / 2) (by positivity)
  obtain ⟨c, hc, s, hs, C⟩ := h (min (η / 2) (r / 2)) (by positivity)
  let δ := min b c / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hdb : 2 * δ ≤ b := by unfold δ; linarith [min_le_left b c]
  have hdc : 2 * δ ≤ c := by unfold δ; linarith [min_le_right b c]
  refine ⟨δ, hd, min s (r / 2), by positivity, ?_⟩
  intro φ hφ ho ε he
  let τ := min δ (ε / 2)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨ψ, hψ, hΩ, hp⟩ := C φ hφ ho τ ht
  obtain ⟨χ, hχ, hh, hq⟩ := B ψ hψ hΩ τ ht
  refine ⟨χ, hχ, hh, ?_⟩
  intro y
  obtain ⟨hp₁, dp, wp, ps⟩ := hp y
  obtain ⟨hq₁, dq, wq, qt⟩ := hq y
  have ht₁ : τ ≤ δ := min_le_left _ _
  have ht₂ : τ ≤ ε / 2 := min_le_right _ _
  refine ⟨?_, ?_, by linarith, ?_⟩
  · intro hy
    exact (hq₁ (by rw [hp₁ hy]; exact hy)).trans (hp₁ hy)
  · exact (dist_triangle _ (ψ y) _).trans (by linarith [(le_min_iff.mp dp).1])
  · intro z hz hzy
    rcases hz with hz|hz
    · linarith [ps z hz (le_min_iff.mp hzy).1]
    · have hz' : dist (ψ y) z ≤ r := (dist_triangle _ (φ y) _).trans
        (by linarith [(le_min_iff.mp hzy).2, (le_min_iff.mp dp).2])
      linarith [qt z hz hz']

theorem CanLower.of_compact (hS : IsCompact S)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, CanLower E W Ω a U) : CanLower E W Ω a S := by
  apply hS.induction_on (p := CanLower E W Ω a) CanLower.empty
    (fun _ _ hs ht ↦ ht.mono hs) (fun _ _ hs ht ↦ hs.union ht)
  intro x hx
  obtain ⟨U, hu, ht⟩ := h x hx
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, ht⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem obstruction {A L B : ℝ} {K : Set E} {π : X → E} {ι : E → X}
    (hπ : Continuous π) (hι : LocallyLipschitz ι) (hi : ∀ y, ι y ∈ Ω)
    (hK : IsCompact K) (hbase : ∀ y ∉ K, π (ι y) = y ∧ W (ι y) ≤ a)
    (hbound : ∀ y, W (ι y) ≤ B) (hlink : ∀ x ∈ Ω, π x = 0 → L ≤ W x)
    (hgap : A < L) (hS : IsCompact S)
    (hcover : ∀ x ∈ Ω, A ≤ W x → W x ≤ B → x ∈ S ∪ T)
    (hout : CanLower E W Ω a T) :
    ∃ x ∈ S, ∀ U ∈ 𝓝 x, ¬ CanLower E W Ω a U := by
  by_contra! h
  have hh := (CanLower.of_compact hS h).union hout
  obtain ⟨δ, hd, ρ, hr, hp⟩ := hh 1 one_pos
  let V := {t : ℝ | t ≤ B ∧ ∃ φ : E → X, LocallyLipschitz φ ∧ (∀ y, φ y ∈ Ω) ∧
      (∀ y ∉ K, φ y = ι y) ∧ ∀ y, W (φ y) ≤ t}
  have hn : V.Nonempty := ⟨B, le_rfl, ι, hι, hi, fun _ _ ↦ rfl, hbound⟩
  have hlow : L ∈ lowerBounds V := by
    rintro t ⟨_, φ, hl, ho, he, hb⟩
    obtain ⟨y, hy⟩ := zero_of_equal_outside (hπ.comp hl.continuous) hK (fun y hy ↦ by
      rw [Function.comp_apply, he y hy]; exact (hbase y hy).1)
    exact (hlink _ (ho y) hy).trans (hb y)
  have hm := le_csInf hn hlow
  have hb : sInf V ≤ B := csInf_le ⟨L, hlow⟩ (show B ∈ V from
    ⟨le_rfl, ι, hι, hi, fun _ _ ↦ rfl, hbound⟩)
  let ε := min δ (L - A) / 3
  have hε : 0 < ε := by unfold ε; have := sub_pos.mpr hgap; positivity
  have h₁ : 2 * ε ≤ δ := by unfold ε; linarith [min_le_left δ (L - A)]
  have h₂ : 2 * ε ≤ L - A := by unfold ε; linarith [min_le_right δ (L - A)]
  obtain ⟨t, ⟨ht, φ, hl, ho, he, hu⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hn (show sInf V < sInf V + ε by linarith)
  obtain ⟨ψ, hψ, hΩ, hy⟩ := hp φ hl ho ε hε
  have hv : sInf V - ε ∈ V := by
    refine ⟨by linarith, ψ, hψ, hΩ, ?_, ?_⟩
    · intro y hny
      exact ((hy y).1 (by rw [he y hny]; exact (hbase y hny).2)).trans (he y hny)
    · intro y
      rcases le_total (W (φ y)) A with hsmall|hlarge
      · linarith [(hy y).2.2.1]
      · have hs := hcover _ (ho y) hlarge ((hu y).trans ht)
        have hh' := (hy y).2.2.2 _ hs (by simpa using hr.le)
        linarith [hu y]
  exact (not_le.mpr (sub_lt_self _ hε)) (csInf_le ⟨L, hlow⟩ hv)

section Deformation

variable {E X : Type} [NormedAddCommGroup E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : X → ℝ} {Ω : Set X} {a : ℝ}

theorem ll_smul {s : E → ℝ} {u : E → X} (hs : LocallyLipschitz s) (hu : LocallyLipschitz u) :
    LocallyLipschitz (fun y ↦ s y • u y) := by
  have h : ContDiff ℝ 1 (fun p : ℝ × X ↦ p.1 • p.2) := contDiff_fst.smul contDiff_snd
  exact h.locallyLipschitz.comp (hs.prodMk hu)

theorem lower_near {x : X} {c C r : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : 0 < r) (ha : ∀ z, dist z x < r → a < W z)
    (hdir : ∀ φ : E → X, LocallyLipschitz φ → (∀ y, φ y ∈ Ω) →
      ∀ ε : ℝ, 0 < ε → ∃ u : E → X, LocallyLipschitz u ∧ ∀ y, dist (φ y) x < r →
        ‖u y‖ ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → φ y + t • u y ∈ Ω ∧
          W (φ y + t • u y) + c * t ^ 2 ≤ W (φ y) + ε) :
    ∃ U ∈ 𝓝 x, CanLower E W Ω a U := by
  refine ⟨Metric.ball x (r / 4), Metric.ball_mem_nhds x (by positivity), ?_⟩
  intro η hη
  let b := min (r / 2) (η / C)
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ r / 2 := min_le_left _ _
  have hb₂ : b * C ≤ η := (le_div_iff₀ hC).mp (min_le_right _ _)
  let δ := c * b ^ 2 / 2
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, r / 4, by positivity, ?_⟩
  intro φ hφ ho ε he
  obtain ⟨u, hu, hd'⟩ := hdir φ hφ ho (min δ ε) (by positivity)
  let t (y : E) := min b (max 0 (r - dist (φ y) x))
  have ht : LocallyLipschitz t := by
    exact (LocallyLipschitz.const _).min ((LocallyLipschitz.const _).max
      ((LocallyLipschitz.const r).sub ((LipschitzWith.dist_left x).locallyLipschitz.comp hφ)))
  have ht₀ (y : E) : 0 ≤ t y := le_min hb.le (le_max_left _ _)
  have ht₁ (y : E) : t y ≤ b := min_le_left _ _
  have hzero (y : E) (h : ¬dist (φ y) x < r) : t y = 0 := by
    unfold t
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)), min_eq_right hb.le]
  let ψ (y : E) := φ y + t y • u y
  have hΩ (y : E) : ψ y ∈ Ω := by
    by_cases h : dist (φ y) x < r
    · exact ((hd' y h).2 _ (ht₀ y) (by linarith [ht₁ y])).1
    · simpa [ψ, hzero y h] using ho y
  refine ⟨ψ, hφ.add (ll_smul ht hu), hΩ, ?_⟩
  intro y
  have hnear (z : X) (hz : z ∈ Metric.ball x (r / 4)) (hy : dist (φ y) z ≤ r / 4) :
      dist (φ y) x < r / 2 := by
    rw [Metric.mem_ball] at hz
    linarith [dist_triangle (φ y) z x]
  by_cases h : dist (φ y) x < r
  · obtain ⟨hu', hh⟩ := hd' y h
    have hh' := (hh _ (ht₀ y) (by linarith [ht₁ y])).2
    refine ⟨fun hs ↦ (not_le_of_gt (ha _ h) hs).elim, ?_, ?_, ?_⟩
    · unfold ψ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (ht₀ y)]
      exact (mul_le_mul (ht₁ y) hu' (norm_nonneg _) hb.le).trans hb₂
    · unfold ψ
      linarith [min_le_right δ ε, mul_nonneg hc.le (sq_nonneg (t y))]
    · intro z hz hy
      have ht' : t y = b := min_eq_left (le_max_of_le_right (by linarith [hnear z hz hy]))
      change W (ψ y) + c * t y ^ 2 ≤ _ at hh'
      rw [ht'] at hh'
      have : c * b ^ 2 = 2 * δ := by unfold δ; ring
      linarith [min_le_left δ ε]
  · have hp : ψ y = φ y := by simp [ψ, hzero y h]
    refine ⟨fun _ ↦ hp, by simpa [hp] using hη.le, by simpa [hp] using he.le, ?_⟩
    intro z hz hy
    exact (h (by linarith [hnear z hz hy])).elim

theorem lower_regular {x : X} {A : X →L[ℝ] ℝ} (hW : HasStrictFDerivAt W A x)
    (ha : a < W x) {u : X} (hu : A u < 0)
    (hΩ : ∀ᶠ p : X × ℝ in 𝓝 (x, 0), p.1 ∈ Ω → 0 ≤ p.2 → p.1 + p.2 • u ∈ Ω) :
    ∃ U ∈ 𝓝 x, CanLower E W Ω a U := by
  let c := -A u / 2
  have hc : 0 < c := by unfold c; linarith
  have hC : 0 < ‖u‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hu)
  have ht : Tendsto (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.1)) (𝓝 (x, 0)) (𝓝 (x, x)) := by
    have h : Continuous (fun p : X × ℝ ↦ (p.1 + p.2 • u, p.1)) := by fun_prop
    simpa using h.tendsto (x, 0)
  have hb := ht.eventually (hW.isLittleO.bound (div_pos hc hC))
  have hw := (continuous_fst.tendsto (x, (0 : ℝ))).eventually
    (hW.hasFDerivAt.continuousAt.tendsto.eventually (lt_mem_nhds ha))
  obtain ⟨ρ, hp, hρ⟩ := Metric.mem_nhds_iff.mp ((hb.and hw).and hΩ)
  let r := min (ρ / 2) 1
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem (z : X) (hz : dist z x < r) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ r) :
      (z, t) ∈ Metric.ball (x, (0 : ℝ)) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_of_nonneg ht₀]
    exact max_lt (hz.trans hr') (ht₁.trans_lt hr')
  apply lower_near (W := W) hc hC hr (fun z hz ↦ (hρ (hmem z hz 0 le_rfl hr.le)).1.2)
  intro φ _ ho ε he
  refine ⟨fun _ ↦ u, LocallyLipschitz.const _, ?_⟩
  intro y hy
  refine ⟨le_rfl, ?_⟩
  intro t ht₀ ht₁
  obtain ⟨⟨hl, _⟩, h'⟩ := hρ (hmem _ hy t ht₀ ht₁)
  refine ⟨h' (ho _) ht₀, ?_⟩
  change ‖W (φ y + t • u) - W (φ y) - A (φ y + t • u - φ y)‖ ≤
    c / ‖u‖ * ‖φ y + t • u - φ y‖ at hl
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht₀,
    Real.norm_eq_abs, mul_left_comm, div_mul_cancel₀ _ hC.ne'] at hl
  have hh : c * t ^ 2 ≤ c * t :=
    mul_le_mul_of_nonneg_left (sq_le ht₀ (ht₁.trans (min_le_right _ _))) hc.le
  rw [show A u = -2 * c by unfold c; ring] at hl
  linarith [(le_abs_self _).trans hl]

end Deformation

section Index

variable {E X V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : X → ℝ} {Ω : Set X} {a : ℝ}

theorem avoid {m : E → V} (hm : LocallyLipschitz m)
    (hd : Module.finrank ℝ E < Module.finrank ℝ V) {ε : ℝ} (he : 0 < ε) :
    ∃ v, ‖v‖ < ε ∧ ∀ y, m y ≠ v := by
  by_contra! hn
  have hsub : Metric.ball (0 : V) ε ⊆ range m := by
    intro v hv
    exact hn v (by simpa using hv)
  have hint : (interior (range m)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds 0 he) hsub)⟩
  have hdim := dimH_range_le_of_locally_lipschitzOn hm
  rw [Real.dimH_of_nonempty_interior hint, Real.dimH_univ_eq_finrank] at hdim
  exact (not_le_of_gt hd) (by exact_mod_cast hdim)

theorem avoid_direction {m : E → V} (hm : LocallyLipschitz m)
    (hd : Module.finrank ℝ E < Module.finrank ℝ V) {ε : ℝ} (he : 0 < ε) :
    ∃ v : E → V, LocallyLipschitz v ∧ ∀ y, ‖v y‖ = 1 ∧ -ε ≤ ⟪m y, v y⟫ := by
  obtain ⟨b, hb, hne⟩ := avoid hm hd he
  let w (y : E) := m y - b
  have hw : LocallyLipschitz w := hm.sub (LocallyLipschitz.const _)
  have hw' (y : E) : w y ≠ 0 := sub_ne_zero.mpr (hne y)
  let v (y : E) := NormedSpace.normalize (w y)
  have hv (y : E) : ‖v y‖ = 1 := NormedSpace.norm_normalize (hw' y)
  refine ⟨v, ?_, ?_⟩
  · intro y
    have hd' : ContDiffAt ℝ 1 NormedSpace.normalize (w y) :=
      ((contDiffAt_id.norm ℝ (hw' y)).inv (norm_ne_zero_iff.mpr (hw' y))).smul contDiffAt_id
    obtain ⟨C, U, hU, hc⟩ := hd'.exists_lipschitzOnWith
    obtain ⟨D, S, hS, hs⟩ := hw y
    exact ⟨C * D, S ∩ w ⁻¹' U, inter_mem hS (hw.continuous.continuousAt hU),
      hc.comp (hs.mono inter_subset_left) inter_subset_right⟩
  · intro y
    refine ⟨hv y, ?_⟩
    have h₁ : ⟪w y, v y⟫ = ‖w y‖ := by
      calc ⟪w y, v y⟫
        _ = ⟪‖w y‖ • v y, v y⟫ := by rw [show ‖w y‖ • v y = w y from
          NormedSpace.norm_smul_normalize _]
        _ = ‖w y‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring
    have h₂ := norm_inner_le_norm (𝕜 := ℝ) b (v y)
    rw [Real.norm_eq_abs, hv, mul_one] at h₂
    unfold w at h₁
    rw [inner_sub_left] at h₁
    linarith [neg_le_abs ⟪b, v y⟫, norm_nonneg (m y - b)]

theorem lower_many {x : X} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : ∀ z, dist z x < r → a < W z)
    (hd : Module.finrank ℝ E < Module.finrank ℝ V)
    (j : V →L[ℝ] X) {m : X → V} (hm : LocallyLipschitz m)
    (hq : ∀ z ∈ Ω, dist z x < r → ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ r →
      z + t • j v ∈ Ω ∧ W (z + t • j v) + c * t ^ 2 ≤ W z - t * ⟪m z, v⟫) :
    ∃ U ∈ 𝓝 x, CanLower E W Ω a U := by
  apply lower_near (W := W) hc (show 0 < ‖j‖ + 1 by positivity) hr ha
  intro φ hφ ho ε he
  obtain ⟨v, hv, hdir⟩ := avoid_direction (hm.comp hφ) hd (div_pos he hr)
  refine ⟨j ∘ v, j.lipschitz.locallyLipschitz.comp hv, ?_⟩
  intro y hy
  obtain ⟨hn, ha'⟩ := hdir y
  refine ⟨(j.le_opNorm (v y)).trans (by rw [hn]; linarith), ?_⟩
  intro t ht ht'
  obtain ⟨h₁, h₂⟩ := hq _ (ho y) hy _ hn t ht ht'
  refine ⟨h₁, h₂.trans ?_⟩
  have h₃ := mul_le_mul_of_nonneg_left ha' ht
  have h₄ := mul_le_mul_of_nonneg_right ht' (div_pos he hr).le
  rw [mul_div_cancel₀ ε hr.ne'] at h₄
  simp only [Function.comp_apply] at h₃
  linarith

end Index

section Hessian
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Y → ℝ}

def second (G : Y → ℝ) (x u : Y) : ℝ :=
  fderiv ℝ (fderiv ℝ G) x u u

theorem apply_fixed {A : ℝ → Y →L[ℝ] ℝ} {A' : Y →L[ℝ] ℝ} {s : ℝ}
    (h : HasDerivAt A A' s) (u : Y) : HasDerivAt (fun t ↦ A t u) (A' u) s := by
  simpa using h.clm_apply (hasDerivAt_const s u)

theorem quadratic_drop (hg : ContDiff ℝ 2 G) {x u : Y} {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, second G (x + s • u) u < -2 * c) :
    G (x + t • u) + c * t ^ 2 ≤ G x + t * fderiv ℝ G x u := by
  let f (s : ℝ) := G (x + s • u) + c * s ^ 2
  let d (s : ℝ) := fderiv ℝ G (x + s • u) u + c * (2 * s)
  let e (s : ℝ) := second G (x + s • u) u + c * 2
  have hpath (s : ℝ) : HasDerivAt (fun r : ℝ ↦ x + r • u) u s := by
    simpa using (((hasDerivAt_id' s).smul_const u).const_add x)
  have hf (s) : HasDerivAt f (d s) s := by
    have hg' := (hg.differentiable (by decide) (x + s • u)).hasFDerivAt
    have h₂ := ((hasDerivAt_id' s).pow 2).const_mul c
    simpa [f, d, Function.comp_def] using!
      (hg'.comp_hasDerivAt s (hpath s)).add h₂
  have hd (s) : HasDerivAt d (e s) s := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ G) := hg.fderiv_right (by decide)
    have h₂ := (h₁.differentiable one_ne_zero (x + s • u)).hasFDerivAt
    have ht' : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (x + s • u))
        (fderiv ℝ (fderiv ℝ G) (x + s • u) u) s := h₂.comp_hasDerivAt s (hpath s)
    have h₃ := apply_fixed ht' u
    simpa [d, e, second, Function.comp_def] using!
      h₃.add (((hasDerivAt_id' s).const_mul 2).const_mul c)
  rcases ht.eq_or_lt with he|ht'
  · simp [← he]
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope f d ht'
    (fun z _ ↦ (hf z).continuousAt.continuousWithinAt) (fun z _ ↦ hf z)
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope d e hs.1
    (fun z _ ↦ (hd z).continuousAt.continuousWithinAt) (fun z _ ↦ hd z)
  rw [sub_zero, eq_div_iff ht'.ne'] at hs'
  rw [sub_zero, eq_div_iff hs.1.ne'] at hr'
  have he : e r < 0 := by
    unfold e
    linarith [h r ⟨hr.1.le, (hr.2.trans hs.2).le⟩]
  have hs₀ : d s ≤ d 0 := by linarith [mul_neg_of_neg_of_pos he hs.1]
  have hl := mul_le_mul_of_nonneg_right hs₀ ht
  rw [hs'] at hl
  simp [d, f] at hl
  linarith

theorem lower_hessian {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {x : Y} {D : Set Y} {a : ℝ}
    (hg : ContDiff ℝ 2 G) (ha : a < G x) (hx : D ∈ 𝓝 x)
    (hsize : Module.finrank ℝ P < Module.finrank ℝ V)
    (j : V →L[ℝ] Y)
    (hneg : ∀ v : V, v ≠ 0 → second G x (j v) < 0) :
    ∃ U ∈ 𝓝 x, CanLower P G D a U := by
  have hc : ContDiff ℝ 1 (fderiv ℝ G) := hg.fderiv_right (by decide)
  let g (p : (Y × ℝ × ℝ) × V) := p.1.1 + p.1.2.1 • j p.2
  let H (p : (Y × ℝ × ℝ) × V) := second G (g p) (j p.2)
  have hH : Continuous H := by
    have hf := hc.continuous_fderiv one_ne_zero
    unfold H second g
    fun_prop
  let S := {p : (Y × ℝ × ℝ) × V | H p < -2 * p.1.2.2} ∩
    {p | a < G p.1.1} ∩ g ⁻¹' interior D
  have hop : IsOpen S :=
    ((isOpen_lt hH (by fun_prop)).inter (isOpen_lt continuous_const
      (hg.continuous.comp (by fun_prop)))).inter (isOpen_interior.preimage (by unfold g; fun_prop))
  have hs : {(x, (0 : ℝ), (0 : ℝ))} ×ˢ Metric.sphere (0 : V) 1 ⊆ S := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    have hpp : p = (x, 0, 0) := hp
    subst p
    have hne : v ≠ 0 := by intro hv'; simp [hv'] at hv
    simpa [S, H, g] using And.intro (And.intro (hneg v hne) ha)
      (mem_interior_iff_mem_nhds.mpr hx)
  obtain ⟨U, T, hu, _, hx', ht, hsub⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_sphere _ _) hop hs
  obtain ⟨ρ, hr, hρ⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hx' (mem_singleton _)))
  let r := ρ / 2
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r < ρ := by unfold r; linarith
  have bound (z : Y) (hz : dist z x < r) (v : V) (hv : ‖v‖ = 1)
      (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ r) :
      ((z, t, r), v) ∈ S := by
    apply hsub
    refine ⟨hρ ?_, ht (by simpa using hv)⟩
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
      Real.norm_of_nonneg h₀, Real.norm_of_nonneg hr₀.le]
    exact max_lt (hz.trans hr₁) (max_lt (h₁.trans_lt hr₁) hr₁)
  let m (z : Y) := (InnerProductSpace.toDual ℝ V).symm (-(fderiv ℝ G z).comp j)
  have hm : LocallyLipschitz m := by
    have h₁ : ContDiff ℝ 1 (fun z ↦ -(fderiv ℝ G z).comp j) :=
      (hc.clm_comp contDiff_const).neg
    exact (InnerProductSpace.toDual ℝ V).symm.isometry.lipschitz.locallyLipschitz.comp
      h₁.locallyLipschitz
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (lt_of_le_of_lt (Nat.zero_le _) hsize)
  obtain ⟨u, hu'⟩ := exists_ne (0 : V)
  let v₀ := NormedSpace.normalize u
  have hv₀ : ‖v₀‖ = 1 := NormedSpace.norm_normalize hu'
  apply lower_many (W := G) hr₀ hr₀
    (fun z hz ↦ (bound z hz v₀ hv₀ 0 le_rfl hr₀.le).1.2) hsize j hm
  intro z _ hz v hv t h₀ h₁
  refine ⟨interior_subset (bound z hz v hv t h₀ h₁).2, ?_⟩
  simp only [m, InnerProductSpace.toDual_symm_apply, neg_apply,
    ContinuousLinearMap.comp_apply, mul_neg, sub_neg_eq_add]
  exact quadratic_drop hg h₀ (fun s hs ↦ (bound z hz v hv s hs.1 (hs.2.trans h₁)).1.1)

theorem open_negative {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hW : ContDiff ℝ 2 G) {x : Y} (j : V →L[ℝ] Y)
    (hneg : ∀ v : V, v ≠ 0 → second G x (j v) < 0) :
    ∀ᶠ y in 𝓝 x, ∀ v : V, v ≠ 0 → second G y (j v) < 0 := by
  let Q := fun p : Y × V ↦ second G p.1 (j p.2)
  have hQ : Continuous Q := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ G) := hW.fderiv_right (by decide)
    have h₂ := h₁.continuous_fderiv one_ne_zero
    unfold Q second
    fun_prop
  have hsub : {x} ×ˢ Metric.sphere (0 : V) 1 ⊆ {p | Q p < 0} := by
    rintro ⟨w, v⟩ ⟨hw, he⟩
    have hwx : w = x := hw
    subst w
    exact hneg v (by intro h; simp [h] at he)
  obtain ⟨U,T,hu,_,hz,hv',hb⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt hQ continuous_const) hsub
  filter_upwards [hu.mem_nhds (hz (mem_singleton x))] with y hy
  intro v he
  have h₀ : NormedSpace.normalize v ∈ Metric.sphere (0 : V) 1 := by
    simp [he]
  have h' : second G y (j (NormedSpace.normalize v)) < 0 := @hb (y, NormedSpace.normalize v) ⟨hy, hv' h₀⟩
  rw [← NormedSpace.norm_smul_normalize v, map_smul]
  simp only [second, map_smul, smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr he)
    (mul_neg_of_pos_of_neg (norm_pos_iff.mpr he) h')

end Hessian

section Truncation

variable {P Y : Type} [NormedAddCommGroup P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Y → ℝ} {T : Y →L[ℝ] ℝ} {R a : ℝ}

def domain (W : Y → ℝ) (T : Y →L[ℝ] ℝ) (a R : ℝ) :=
  {x | T x ∈ Icc (0 : ℝ) 1 ∧ (‖x‖ ≤ R ∨ W x ≤ a)}

theorem feasible {x v : Y} (ht : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0),
    T p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ p.2 → T (p.1 + p.2 • v) ∈ Icc (0 : ℝ) 1)
    (hr : ‖x‖ < R ∨ ‖x + v‖ < R) (hc : Continuous W) (ha : a < W x) :
    ∀ᶠ p : Y × ℝ in 𝓝 (x, 0), p.1 ∈ domain W T a R → 0 ≤ p.2 →
      p.1 + p.2 • v ∈ domain W T a R := by
  have ht' : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0), a < W p.1 :=
    ((hc.comp continuous_fst).tendsto (x, (0 : ℝ))).eventually (lt_mem_nhds ha)
  rcases hr with h|h
  · have hn : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0), ‖p.1 + p.2 • v‖ < R := by
      have hg : Continuous (fun p : Y × ℝ ↦ ‖p.1 + p.2 • v‖) := by fun_prop
      exact (hg.tendsto (x, 0)).eventually (gt_mem_nhds (by simpa using h :
        ‖(x, (0 : ℝ)).1 + (x, (0 : ℝ)).2 • v‖ < R))
    filter_upwards [ht, hn] with p hp hq using fun hs h₀ ↦ ⟨hp hs.1 h₀, Or.inl hq.le⟩
  · have hn : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0), ‖p.1 + v‖ < R := by
      have hg : Continuous (fun p : Y × ℝ ↦ ‖p.1 + v‖) := by fun_prop
      exact (hg.tendsto (x, 0)).eventually (gt_mem_nhds h)
    have h₁ : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0), p.2 < 1 :=
      (continuous_snd.tendsto _).eventually (gt_mem_nhds one_pos)
    filter_upwards [ht, hn, ht', h₁] with p hp hq hw ht₁
    intro hs h₀
    have hz : ‖p.1‖ ≤ R := hs.2.resolve_right (not_le.mpr hw)
    refine ⟨hp hs.1 h₀, Or.inl ?_⟩
    calc ‖p.1 + p.2 • v‖
      _ = ‖(1 - p.2) • p.1 + p.2 • (p.1 + v)‖ := by
        rw [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel]
      _ ≤ ‖(1 - p.2) • p.1‖ + ‖p.2 • (p.1 + v)‖ := norm_add_le _ _
      _ ≤ (1 - p.2) * R + p.2 * R := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg (by linarith)]
        exact add_le_add (mul_le_mul_of_nonneg_left hz (by linarith))
          (mul_le_mul_of_nonneg_left hq.le h₀)
      _ = R := by ring

theorem nonnegative {x v : Y} (hw : ContDiff ℝ 2 W)
    (ha : a < W x)
    (h : ∀ U ∈ 𝓝 x, ¬ CanLower P W (domain W T a R) a U)
    (ht : ∀ᶠ p : Y × ℝ in 𝓝 (x, 0),
      T p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ p.2 → T (p.1 + p.2 • v) ∈ Icc (0 : ℝ) 1)
    (hr : ‖x‖ < R ∨ ‖x + v‖ < R) : 0 ≤ fderiv ℝ W x v := by
  by_contra! hn
  obtain ⟨U, hU, h'⟩ := lower_regular (E := P)
    (hw.contDiffAt.hasStrictFDerivAt (by decide)) ha hn (feasible ht hr hw.continuous ha)
  exact h U hU h'

theorem truncation_bound {x : Y} (hw : ContDiff ℝ 2 W) (ha : a < W x)
    (h : ∀ U ∈ 𝓝 x, ¬ CanLower P W (domain W T a R) a U)
    (hr : 2 < R) (v : Y) (ht : T v = 0) (hv : ‖x - v‖ ≤ 1)
    {C : ℝ} (hd : -(C * R) ≤ fderiv ℝ W x v) :
    fderiv ℝ W x v ≤ 0 ∧ ∀ u : Y, T u = 0 → ‖u‖ ≤ 1 → fderiv ℝ W x u ≤ 2 * C := by
  have hm (u : Y) (hu : T u = 0) (hn : ‖u‖ ≤ R / 2) :
      0 ≤ fderiv ℝ W x (-u - v) := by
    apply nonnegative hw ha h
    · filter_upwards with p
      intro hs _
      simpa [map_smul, hu, ht] using hs
    · right
      rw [show x + (-u - v) = x - v + -u by abel]
      exact lt_of_le_of_lt (norm_add_le _ _) (by rw [norm_neg]; linarith)
  constructor
  · simpa using hm 0 (map_zero _) (by rw [norm_zero]; linarith)
  · intro u hu hn
    have hp : 0 < R / 2 := by linarith
    have h₁ := hm ((R / 2) • u) (by simp [hu]) (by
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_right hp.le hn)
    rw [map_sub, map_neg, map_smul, smul_eq_mul] at h₁
    apply le_of_mul_le_mul_left _ hp
    linarith

variable [NormedSpace ℝ P] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]

theorem minimax {A L B : ℝ} {K : Set P} {π : Y → P} {ι : P → Y}
    (hw : ContDiff ℝ 2 W) (hπ : Continuous π) (hι : LocallyLipschitz ι)
    (hK : IsCompact K) (hbase : ∀ y ∉ K, π (ι y) = y ∧ W (ι y) ≤ a)
    (ht : ∀ y, T (ι y) ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ y, W (ι y) ≤ B) (hlink : ∀ x, T x ∈ Icc (0 : ℝ) 1 → π x = 0 → L ≤ W x)
    (hgap : A < L) (ha : a < A)
    (hinside : ∀ y ∈ K, ‖ι y‖ ≤ R) :
    ∃ x : Y, T x ∈ Icc (0 : ℝ) 1 ∧ ‖x‖ ≤ R ∧ A ≤ W x ∧ W x ≤ B ∧
      ∀ U ∈ 𝓝 x, ¬ CanLower P W (domain W T a R) a U := by
  let S := (Metric.closedBall (0 : Y) R ∩ T ⁻¹' Icc 0 1) ∩ W ⁻¹' Icc A B
  have hs : IsCompact S := ((isCompact_closedBall _ _).inter_right
    (isClosed_Icc.preimage T.continuous)).inter_right (isClosed_Icc.preimage hw.continuous)
  have hi (y : P) : ι y ∈ domain W T a R :=
    ⟨ht y, (em (y ∈ K)).imp (hinside y) (fun h ↦ (hbase y h).2)⟩
  have hc (x) (hx : x ∈ domain W T a R) (hl : A ≤ W x) (hu : W x ≤ B) : x ∈ S ∪ ∅ := by
    refine Or.inl ⟨⟨?_, hx.1⟩, hl, hu⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.resolve_right (not_le.mpr (ha.trans_le hl))
  obtain ⟨x, ⟨⟨h₁, h₂⟩, hl, hu⟩, h⟩ := obstruction hπ hι hi hK hbase hbound
    (fun x hx ↦ hlink x hx.1) hgap hs hc CanLower.empty
  rw [Metric.mem_closedBall, dist_zero_right] at h₁
  exact ⟨x, h₂, h₁, hl, hu, h⟩

end Truncation

end Linking

namespace SecondVariation

def block (b k R l : ℝ) (x : ℝ × ℝ) : ℝ :=
  b * x.1 ^ 2 - 2 * k * x.2 * x.1 + k * R / l * x.2 ^ 2

def codim (l b : ℝ) : ℕ := if 0 < l then 1 else if b < 0 then 0 else 2

theorem block_identity {b k R l : ℝ} (hl : l ≠ 0) (he : k * l - b * R = 1)
    (w d : ℝ) :
    b * block b k R l (w, d) = (b * w - k * d) ^ 2 - k / l * d ^ 2 := by
  unfold block
  dsimp
  field_simp
  linear_combination -k * d ^ 2 * he

theorem block_constraints {b k R l : ℝ} (hl : l ≠ 0) (hk : 0 < k)
    (he : k * l - b * R = 1) :
    ∃ P : (ℝ × ℝ) →ₗ[ℝ] (Fin (codim l b) → ℝ),
      ∀ x, P x = 0 → x ≠ 0 → block b k R l x < 0 := by
  unfold codim
  by_cases h : 0 < l
  · rw [if_pos h]
    rcases lt_trichotomy b 0 with hb|hb|hb
    · refine ⟨LinearMap.pi (fun _ ↦ LinearMap.snd ℝ ℝ ℝ), ?_⟩
      rintro ⟨w, d⟩ e hn
      have hd : d = 0 := congrFun e 0
      subst d
      have hw : w ≠ 0 := fun h ↦ hn (by simp [h])
      simpa [block] using mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hw)
    · let t := R / (2 * l) + 1
      refine ⟨LinearMap.pi (fun _ ↦ LinearMap.fst ℝ ℝ ℝ - t • LinearMap.snd ℝ ℝ ℝ), ?_⟩
      rintro ⟨w, d⟩ e hn
      have hw : w - t * d = 0 := congrFun e 0
      rw [sub_eq_zero.mp hw] at hn ⊢
      have hd : d ≠ 0 := fun h ↦ hn (by simp [h])
      have eq : block b k R l (t * d, d) = -2 * k * d ^ 2 := by
        simp only [block, hb, t]
        field_simp
        ring
      rw [eq]
      exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hd)
    · refine ⟨LinearMap.pi (fun _ ↦ b • LinearMap.fst ℝ ℝ ℝ - k • LinearMap.snd ℝ ℝ ℝ), ?_⟩
      rintro ⟨w, d⟩ e hn
      have hw : b * w - k * d = 0 := congrFun e 0
      have hd : d ≠ 0 := by
        intro hd
        rw [hd, mul_zero, sub_zero] at hw
        exact hn (by simp [hd, (mul_eq_zero.mp hw).resolve_left hb.ne'])
      apply neg_of_mul_neg_right _ hb.le
      rw [block_identity hl he, hw, zero_pow (by decide), zero_sub]
      exact neg_neg_of_pos (by positivity)
  · rw [if_neg h]
    by_cases hb : b < 0
    · rw [if_pos hb]
      refine ⟨0, ?_⟩
      rintro ⟨w, d⟩ _ hn
      have hm : 0 < b * block b k R l (w, d) := by
        rw [block_identity hl he]
        by_cases hd : d = 0
        · have hw : w ≠ 0 := fun h ↦ hn (by simp [h, hd])
          simpa [hd] using sq_pos_of_ne_zero (mul_ne_zero hb.ne hw)
        · have h' : l < 0 := lt_of_le_of_ne (le_of_not_gt h) hl
          exact sub_pos.mpr ((mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hk h')
            (sq_pos_of_ne_zero hd)).trans_le (sq_nonneg _))
      exact lt_of_not_ge fun e ↦ not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hb.le e) hm
    · rw [if_neg hb]
      refine ⟨LinearMap.pi (fun i ↦ if i = 0 then LinearMap.fst ℝ ℝ ℝ else
        LinearMap.snd ℝ ℝ ℝ), ?_⟩
      intro x e hn
      exfalso
      apply hn
      apply Prod.ext
      · simpa using congrFun e 0
      · simpa using congrFun e 1

theorem telescope_step (a b k R S l u v w : ℝ) (hl : l ≠ 0)
    (h₁ : k * l - b * R = 1) (h₂ : (a + S) * l = k * R) :
    2 * u * v - 2 * k * w * v + a * w ^ 2 + b * v ^ 2 - R * u ^ 2 + S * w ^ 2 =
      block b k R l (v - R * u, w - l * u) := by
  unfold block
  dsimp
  field_simp
  linear_combination (R * u ^ 2 * l - 2 * u * v * l) * h₁ + w ^ 2 * h₂

variable {N : ℕ} [NeZero N]

def form (a b k : Fin N → ℝ) (z : Fin N → ℝ × ℝ) : ℝ :=
  ∑ i, (2 * (z i).1 * (z i).2 - 2 * k i * (z (i+1)).1 * (z i).2 +
    a i * (z (i+1)).1 ^ 2 + b i * (z i).2 ^ 2)

def adjust (R l : Fin N → ℝ) (i : Fin N) : (Fin N → ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun z := ((z i).2 - R i * (z i).1, (z (i+1)).1 - l i * (z i).1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

theorem adjust_nonzero (R l : Fin N → ℝ) (z : Fin N → ℝ × ℝ)
    (h₀ : (z 0).1 = 0) (hz : z ≠ 0) : ∃ i, adjust R l i z ≠ 0 := by
  by_contra! hn
  have he : ∀ i : Fin N, (z i).1 = 0 := by
    cases N with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ n =>
      intro i
      induction i using Fin.induction with
      | zero => exact h₀
      | succ i ih =>
        have h : i.castSucc + 1 = i.succ := Fin.ext (by
          rw [Fin.val_add_one, if_neg i.castSucc_ne_last]; rfl)
        have ht : (z (i.castSucc + 1)).1 - l i.castSucc * (z i.castSucc).1 = 0 :=
          congrArg Prod.snd (hn i.castSucc)
        simpa [h, ih] using ht
  apply hz
  funext i
  refine Prod.ext (he i) ?_
  have ht : (z i).2 - R i * (z i).1 = 0 := congrArg Prod.fst (hn i)
  simpa [he] using ht

theorem telescope (a b k R S l : Fin N → ℝ)
    (hl : ∀ i, l i ≠ 0)
    (h₁ : ∀ i, k i * l i - b i * R i = 1)
    (h₂ : ∀ i, (a i + S i) * l i = k i * R i)
    (hs : ∀ i, i + 1 ≠ 0 → S i = R (i+1))
    (z : Fin N → ℝ × ℝ) (h₀ : (z 0).1 = 0) :
    form a b k z = ∑ i, block (b i) (k i) (R i) (l i) (adjust R l i z) := by
  have he : ∑ i, S i * (z (i+1)).1 ^ 2 = ∑ i, R i * (z i).1 ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i ↦ R i * (z i).1 ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    change _ = R (i+1) * (z (i+1)).1 ^ 2
    by_cases h : i + 1 = 0
    · simp [h, h₀]
    · rw [hs i h]
  simp only [adjust, LinearMap.coe_mk, AddHom.coe_mk,
    ← telescope_step _ _ _ _ _ _ _ _ _ (hl _) (h₁ _) (h₂ _)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, he, sub_add_cancel]
  rfl

theorem negative_space (a b k R S l : Fin N → ℝ)
    (hl : ∀ i, l i ≠ 0) (hk : ∀ i, 0 < k i)
    (h₁ : ∀ i, k i * l i - b i * R i = 1)
    (h₂ : ∀ i, (a i + S i) * l i = k i * R i)
    (hs : ∀ i, i + 1 ≠ 0 → S i = R (i+1))
    (hw : (∑ i, codim (l i) (b i)) + 3 ≤ N) :
    ∃ V : Submodule ℝ (Fin N → ℝ × ℝ), N + 1 < Module.finrank ℝ V ∧
      ∀ z ∈ V, z ≠ 0 → form a b k z < 0 := by
  choose P hP using fun i ↦ block_constraints (hl i) (hk i) (h₁ i)
  let F := (i : Fin N) → Fin (codim (l i) (b i)) → ℝ
  let L : (Fin N → ℝ × ℝ) →ₗ[ℝ] ℝ × F :=
    ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj 0)).prod
      (LinearMap.pi (fun i ↦ (P i).comp (adjust R l i)))
  refine ⟨LinearMap.ker L, ?_, ?_⟩
  · have h := L.finrank_range_add_finrank_ker
    have hle := L.range.finrank_le
    have hf : Module.finrank ℝ F = ∑ i, codim (l i) (b i) := by
      unfold F
      rw [Module.finrank_pi_fintype]
      simp
    rw [Module.finrank_prod, hf, Module.finrank_self] at hle
    rw [Module.finrank_pi_fintype] at h
    simp [Module.finrank_prod] at h
    omega
  · intro z hz hn
    have h₀ : (z 0).1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
    have hp (i : Fin N) : P i (adjust R l i z) = 0 :=
      congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hz)) i
    rw [telescope a b k R S l hl h₁ h₂ hs z h₀]
    apply Finset.sum_neg'
    · intro i _
      by_cases hh : adjust R l i z = 0
      · simp [hh, block]
      · exact (hP i _ (hp i) hh).le
    · obtain ⟨i, hi⟩ := adjust_nonzero R l z h₀ hn
      exact ⟨i, Finset.mem_univ _, hP i _ (hp i) hi⟩

end SecondVariation

namespace Action

variable {N : ℕ} [NeZero N]

def input (e : Fin N → ℝ) (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (i : Fin N) :
    ℝ × ℝ × ℝ :=
  (e i + (1 - 2 * e i) * z.1.1, (z.2 (i+1)).1 + e i * z.1.2.1,
    (z.2 i).2 + e i * z.1.2.2)

def changeInput (e : Fin N → ℝ) (v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (i : Fin N) :
    ℝ × ℝ × ℝ :=
  ((1 - 2 * e i) * v.1.1, (v.2 (i+1)).1 + e i * v.1.2.1, (v.2 i).2 + e i * v.1.2.2)

def value (e : Fin N → ℝ) (S : (ℝ × ℝ × ℝ) → ℝ) (k ε : ℝ)
    (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) : ℝ :=
  (∑ i, ((z.2 i).2 * ((z.2 i).1 - (z.2 (i+1)).1) + S (input e z i))) +
    k * (z.1.2.1 ^ 2 + z.1.2.2 ^ 2) / 2 - ε * (z.1.1 * (1 - z.1.1))

def first (e : Fin N → ℝ) (S : (ℝ × ℝ × ℝ) → ℝ) (k ε : ℝ)
    (z v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) : ℝ :=
  (∑ i, ((v.2 i).2 * ((z.2 i).1 - (z.2 (i+1)).1) +
    (z.2 i).2 * ((v.2 i).1 - (v.2 (i+1)).1) +
    fderiv ℝ S (input e z i) (changeInput e v i))) +
    k * (z.1.2.1 * v.1.2.1 + z.1.2.2 * v.1.2.2) -
    ε * ((1 - 2 * z.1.1) * v.1.1)

variable {e : Fin N → ℝ} {S : (ℝ × ℝ × ℝ) → ℝ} {k ε : ℝ}

theorem smooth (hS : ContDiff ℝ 2 S) : ContDiff ℝ 2 (value e S k ε) := by
  unfold value input
  fun_prop

theorem line {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x u : Y) :
    HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x)

theorem line_comp {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : Y → Z} (x v : Y)
    (h : DifferentiableAt ℝ G x) :
    HasDerivAt (fun t : ℝ ↦ G (x + t • v)) (fderiv ℝ G x v) 0 := by
  have hg : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by simpa using h.hasFDerivAt
  exact hg.comp_hasDerivAt _ (line x v)

theorem input_line (e : Fin N → ℝ) (i : Fin N)
    (z v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (t : ℝ) :
    input e (z + t • v) i = input e z i + t • changeInput e v i := by
  ext <;> simp [input, changeInput] <;> ring

theorem step_line (e : Fin N → ℝ) (i : Fin N) (hS : ContDiff ℝ 2 S)
    (z v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    HasDerivAt (fun t : ℝ ↦ (((z + t • v).2 i).2 *
      (((z + t • v).2 i).1 - ((z + t • v).2 (i+1)).1) + S (input e (z + t • v) i)))
      ((v.2 i).2 * ((z.2 i).1 - (z.2 (i+1)).1) +
      (z.2 i).2 * ((v.2 i).1 - (v.2 (i+1)).1) +
      fderiv ℝ S (input e z i) (changeInput e v i)) 0 := by
  simp_rw [input_line]
  apply HasDerivAt.fun_add
  · simpa using! (line (z.2 i).2 (v.2 i).2).fun_mul
      ((line (z.2 i).1 (v.2 i).1).fun_sub (line (z.2 (i+1)).1 (v.2 (i+1)).1))
  · exact line_comp _ _ (hS.differentiable (by decide) _)

theorem penalty_line (k ε : ℝ) (z v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ k * ((z+t•v).2.1 ^ 2 + (z+t•v).2.2 ^ 2) / 2 -
      ε * ((z+t•v).1 * (1 - (z+t•v).1)))
    (k * (z.2.1 * v.2.1 + z.2.2 * v.2.2) - ε * ((1 - 2 * z.1) * v.1)) 0 := by
  have h := (((((line z.2.1 v.2.1).pow 2).fun_add
    ((line z.2.2 v.2.2).pow 2)).const_mul k).div_const 2).fun_sub
    (((line z.1 v.1).fun_mul ((line z.1 v.1).const_sub 1)).const_mul ε)
  simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  convert! h using 1
  ring

theorem differential (e : Fin N → ℝ) (k ε : ℝ) (hS : ContDiff ℝ 2 S)
    (z v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    fderiv ℝ (value e S k ε) z v = first e S k ε z v := by
  have hh := line_comp z v ((smooth (e := e) (k := k) (ε := ε) hS).differentiable (by decide) _)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ step_line e i hS z v)).fun_add
    (penalty_line k ε z.1 v.1)
  apply hh.unique
  simpa only [value, first, add_sub_assoc] using! h

def et : ℝ × ℝ × ℝ := (1, 0, 0)
def ex : ℝ × ℝ × ℝ := (0, 1, 0)
def ey : ℝ × ℝ × ℝ := (0, 0, 1)

theorem expand (F : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (t x y : ℝ) :
    F (t,x,y) = t * F et + x * F ex + y * F ey := by
  rw [show (t, x, y) = t • et + x • ex + y • ey by ext <;> simp [et, ex, ey]]
  simp

variable {z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)}

theorem cyclic_first (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (v : Fin N → ℝ × ℝ) :
    first e S k ε z (0, v) = ∑ i,
      ((v i).2 * ((z.2 i).1 - (z.2 (i+1)).1 + fderiv ℝ S (input e z i) ey) +
       (v (i+1)).1 * ((z.2 (i+1)).2 - (z.2 i).2 + fderiv ℝ S (input e z i) ex)) := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i ↦ (z.2 i).2 * (v i).1)
  change (∑ i, (z.2 (i+1)).2 * (v (i+1)).1) = _ at h
  simp only [first, changeInput, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero,
    expand, zero_mul, zero_add]
  rw [← add_sub_cancel_right (∑ i, _) (∑ i, (z.2 (i+1)).2 * (v (i+1)).1)]
  conv_lhs => rhs; rw [h]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matching_test {P : ℝ → Prop} (hs : ∀ (i : Fin N) (v : ℝ × ℝ), ‖v‖ = 1 →
    P (first e S k ε z (0, Pi.single i v)))
    (j : Fin N) :
    P ((z.2 (j+1)).2 - (z.2 j).2 + fderiv ℝ S (input e z j) ex) ∧
    P ((z.2 j).1 - (z.2 (j+1)).1 + fderiv ℝ S (input e z j) ey) := by
  constructor
  · have hh := hs (j+1) (1,0) (by simp [Prod.norm_def])
    rw [cyclic_first, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
    · have hz : ((Pi.single (j+1) (1,0) : Fin N → ℝ × ℝ) j).2 = 0 := by
        by_cases h : j = j+1
        · rw [← h, Pi.single_eq_same]
        · simp [h]
      rw [hz] at hh
      simpa using hh
    · intro i _ hij
      have hi : i+1 ≠ j+1 := fun h ↦ hij (add_right_cancel h)
      rw [Pi.single_eq_of_ne hi]
      by_cases h : i = j+1 <;> simp [h]
  · have hh := hs j (0,1) (by simp [Prod.norm_def])
    rw [cyclic_first, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
    · have hz : ((Pi.single j (0,1) : Fin N → ℝ × ℝ) (j+1)).1 = 0 := by
        by_cases h : j+1 = j <;> simp [h]
      rw [hz] at hh
      simpa using hh
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij]
      by_cases h : i+1 = j <;> simp [h]

theorem matching (hs : ∀ v : Fin N → ℝ × ℝ, first e S k ε z (0, v) = 0)
    (j : Fin N) :
    fderiv ℝ S (input e z j) ex = (z.2 j).2 - (z.2 (j+1)).2 ∧
    fderiv ℝ S (input e z j) ey = (z.2 (j+1)).1 - (z.2 j).1 := by
  obtain ⟨h₁,h₂⟩ := matching_test (P := (· = 0)) (e := e) (S := S) (k := k) (ε := ε)
    (z := z) (fun i v _ ↦ hs (Pi.single i v)) j
  constructor <;> linarith

theorem control_first (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ))
    (t u v : ℝ) :
    first e S k ε z ((t,u,v), 0) =
      (∑ i, ((1-2*e i) * t * fderiv ℝ S (input e z i) et +
        e i * u * fderiv ℝ S (input e z i) ex + e i * v * fderiv ℝ S (input e z i) ey)) +
        k * (z.1.2.1 * u + z.1.2.2 * v) - ε * ((1-2*z.1.1)*t) := by
  simp [first, changeInput, expand]

def shifted (m : Fin N) (i : Fin N) : ℝ := if i < m then 0 else 1

theorem shifted_sum (m : Fin N) (f : Fin N → ℝ) :
    ∑ i, shifted m i * (f i - f (i+1)) = f m - f 0 := by
  have he : ∀ i : Fin N, shifted m i = 1 - (if i < m then 1 else 0) := by
    intro i
    unfold shifted
    split <;> simp
  simp_rw [he, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hall : ∑ i, f (i+1) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (1 : Fin N)) f
  have hpref (j : Fin N) :
      ∑ i : Fin N, (if i < j then (1 : ℝ) else 0) * (f i - f (i+1)) = f 0 - f j := by
    cases N with
    | zero => exact Fin.elim0 j
    | succ n =>
      induction j using Fin.induction with
      | zero => simp
      | succ i ih =>
        have ha : i.castSucc + 1 = i.succ :=
          Fin.ext (by rw [Fin.val_add_one, if_neg i.castSucc_ne_last]; rfl)
        have hs (j : Fin (n+1)) : ((if j < i.succ then (1 : ℝ) else 0) * (f j - f (j+1))) =
            (if j < i.castSucc then (1 : ℝ) else 0) * (f j - f (j+1)) +
            (if j = i.castSucc then f i.castSucc - f i.succ else 0) := by
          by_cases hj : j = i.castSucc
          · subst j
            simp [ha]
          · have he : j < i.succ ↔ j < i.castSucc := by
              rw [Fin.lt_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
              have hne : j.val ≠ i.val := fun he ↦ hj (Fin.ext he)
              omega
            simp [he, hj]
        simp_rw [hs]
        rw [Finset.sum_add_distrib, ih]
        simp
  rw [hall, hpref]
  ring

theorem translation (m : Fin N)
    (hs : ∀ v : Fin N → ℝ × ℝ, first (shifted m) S k ε z (0, v) = 0)
    (hx : first (shifted m) S k ε z (ex, 0) = 0)
    (hy : first (shifted m) S k ε z (ey, 0) = 0) :
    k * z.1.2.1 = (z.2 0).2 - (z.2 m).2 ∧ k * z.1.2.2 = (z.2 m).1 - (z.2 0).1 := by
  have ha (i : Fin N) := (matching hs i).1
  have hb (i : Fin N) := (matching hs i).2
  unfold ex at hx
  unfold ey at hy
  rw [control_first] at hx hy
  simp only [ha, hb, mul_zero, mul_one, zero_mul, zero_add, add_zero, sub_zero] at hx hy
  have h₁ := shifted_sum m (fun i ↦ (z.2 i).2)
  have h₂ := shifted_sum m (fun i ↦ (z.2 i).1)
  simp only [mul_sub, Finset.sum_sub_distrib] at h₁ h₂ hx hy
  constructor <;> linarith

def point (u : ℝ × ℝ) : ℝ² := !₂[u.1, u.2]

theorem point_add (x y : ℝ × ℝ) : point (x + y) = point x + point y := by
  ext i
  fin_cases i <;> simp [point]

theorem point_sub (x y : ℝ × ℝ) : point (x - y) = point x - point y := by
  ext i
  fin_cases i <;> simp [point]

theorem point_inner (x y : ℝ × ℝ) : ⟪point x, point y⟫ = x.1*y.1 + x.2*y.2 := by
  simp [point, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem point_jump (m : Fin N) {r : ℝ} (hr : 0 < r)
    (hs : ∀ v : Fin N → ℝ × ℝ, first (shifted m) S r⁻¹ ε z (0, v) = 0)
    (hx : first (shifted m) S r⁻¹ ε z (ex, 0) = 0)
    (hy : first (shifted m) S r⁻¹ ε z (ey, 0) = 0) :
    ⟪point (z.2 m) - point (z.2 0), point z.1.2⟫ = 0 ∧
    ‖point z.1.2‖ = r * ‖point (z.2 m) - point (z.2 0)‖ := by
  obtain ⟨h₁, h₂⟩ := translation m hs hx hy
  rw [inv_mul_eq_div, div_eq_iff hr.ne', mul_comm _ r] at h₁ h₂
  rw [← point_sub]
  constructor
  · rw [point_inner, h₁, h₂]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  · have H : ‖point z.1.2‖ ^ 2 = (r * ‖point (z.2 m - z.2 0)‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        point_inner, point_inner, h₁, h₂]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp H

theorem second_line {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Y → ℝ}
    (hf : ContDiff ℝ 2 F) (y u v : Y) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (y + t • u) v)
      (fderiv ℝ (fderiv ℝ F) y u v) 0 := by
  have hh : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by decide)
  exact Linking.apply_fixed (line_comp y u (hh.differentiable one_ne_zero y)) v

theorem mixed_second (hS : ContDiff ℝ 2 S) (p : ℝ × ℝ × ℝ) (x y : ℝ) :
    fderiv ℝ (fderiv ℝ S) p (0,x,y) (0,x,y) =
      fderiv ℝ (fderiv ℝ S) p ex ex * x ^ 2 +
      2 * fderiv ℝ (fderiv ℝ S) p ex ey * x * y +
      fderiv ℝ (fderiv ℝ S) p ey ey * y ^ 2 := by
  have hs := hS.contDiffAt (x := p) |>.isSymmSndFDerivAt (by simp)
  rw [show ((0 : ℝ), x, y) = x • ex + y • ey by ext <;> simp [ex, ey]]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hs ey ex]
  ring

theorem summand_line (hS : ContDiff ℝ 2 S)
    (w : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (v : Fin N → ℝ × ℝ) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦
      (v i).2 * (((w + t • ((0 : ℝ × ℝ × ℝ),v)).2 i).1 -
        ((w + t • ((0 : ℝ × ℝ × ℝ),v)).2 (i+1)).1) +
      ((w + t • ((0 : ℝ × ℝ × ℝ),v)).2 i).2 * ((v i).1 - (v (i+1)).1) +
      fderiv ℝ S (input e (w + t • (0,v)) i) (changeInput e (0,v) i))
    (2 * (v i).1 * (v i).2 -
      2 * (1 - fderiv ℝ (fderiv ℝ S) (input e w i) ex ey) * (v (i+1)).1 * (v i).2 +
      fderiv ℝ (fderiv ℝ S) (input e w i) ex ex * (v (i+1)).1 ^ 2 +
      fderiv ℝ (fderiv ℝ S) (input e w i) ey ey * (v i).2 ^ 2) 0 := by
  have hd := (((line (w.2 i).1 (v i).1).fun_sub
    (line (w.2 (i+1)).1 (v (i+1)).1)).const_mul (v i).2).fun_add
      ((line (w.2 i).2 (v i).2).mul_const ((v i).1 - (v (i+1)).1))
  have h := hd.fun_add (second_line hS (input e w i) (changeInput e (0,v) i)
    (changeInput e (0,v) i))
  have he : changeInput e (0,v) i = (0,(v (i+1)).1,(v i).2) := by simp [changeInput]
  simp_rw [input_line, he]
  rw [he, mixed_second hS] at h
  convert! h using 1
  ring

theorem hessian (hS : ContDiff ℝ 2 S)
    (w : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (v : Fin N → ℝ × ℝ) :
    Linking.second (value e S k ε) w (0,v) =
    SecondVariation.form (fun i ↦ fderiv ℝ (fderiv ℝ S) (input e w i) ex ex)
      (fun i ↦ fderiv ℝ (fderiv ℝ S) (input e w i) ey ey)
      (fun i ↦ 1 - fderiv ℝ (fderiv ℝ S) (input e w i) ex ey) v := by
  have hg := second_line (smooth (e := e) (k := k) (ε := ε) hS) w (0,v) (0,v)
  simp only [differential e k ε hS, first, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, sub_zero] at hg
  apply hg.unique
  exact HasDerivAt.fun_sum (fun i _ ↦ summand_line hS w v i)

def crossings (e : Fin N → ℝ) (S : (ℝ × ℝ × ℝ) → ℝ)
    (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) : Prop :=
  let H := fun i ↦ fderiv ℝ (fderiv ℝ S) (input e z i)
  ∃ R T l : Fin N → ℝ, (∀ i, l i ≠ 0) ∧ (∀ i, 0 < 1 - H i ex ey) ∧
    (∀ i, (1 - H i ex ey) * l i - H i ey ey * R i = 1) ∧
    (∀ i, (H i ex ex + T i) * l i = (1 - H i ex ey) * R i) ∧
    (∀ i, i + 1 ≠ 0 → T i = R (i+1)) ∧
    (∑ i, SecondVariation.codim (l i) (H i ey ey)) + 3 ≤ N

theorem exclude {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hP : Module.finrank ℝ P = N + 1)
    (hS : ContDiff ℝ 2 S) (hc : crossings e S z) :
    ∀ᶠ y in 𝓝 z, ∀ (k ε a : ℝ) (D : Set ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ))),
      a < value e S k ε y → D ∈ 𝓝 y →
      ∃ U ∈ 𝓝 y, Linking.CanLower P (value e S k ε) D a U := by
  obtain ⟨R, T, l, hl, hk, h₁, h₂, ht, hw⟩ := hc
  let H := fun i ↦ fderiv ℝ (fderiv ℝ S) (input e z i)
  obtain ⟨V, hd, hv⟩ := SecondVariation.negative_space (fun i ↦ H i ex ex)
    (fun i ↦ H i ey ey) (fun i ↦ 1 - H i ex ey) R T l hl hk h₁ h₂ ht hw
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let L : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  let j : E →L[ℝ] (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ) :=
    (0 : E →L[ℝ] ℝ × ℝ × ℝ).prod (V.subtypeL.comp L.toContinuousLinearMap)
  have hd' : Module.finrank ℝ P < Module.finrank ℝ E := by simpa [E, hP] using hd
  let W := value e S 0 0
  have hW : ContDiff ℝ 2 W := smooth hS
  have hneg (v : E) (he : v ≠ 0) : Linking.second W z (j v) < 0 := by
    change Linking.second (value e S 0 0) z (0, (L v).val) < 0
    rw [hessian hS]
    apply hv _ (L v).property
    intro hh
    exact he (L.injective (by rw [map_zero]; exact Subtype.ext hh))
  filter_upwards [Linking.open_negative hW j hneg] with y hny
  intro k ε a D ha hD
  apply Linking.lower_hessian (smooth hS) ha hD hd' j
  intro v he
  have hn := hny v he
  change Linking.second (value e S 0 0) y (0, (L v).val) < 0 at hn
  change Linking.second _ _ (0, (L v).val) < 0
  rw [hessian hS] at hn ⊢
  exact hn

theorem stationary_of_interior {P : Type} [NormedAddCommGroup P]
    {a : ℝ} {D : Set ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ))}
    (hS : ContDiff ℝ 2 S) (ha : a < value e S k ε z) (hz : D ∈ 𝓝 z)
    (hc : ∀ U ∈ 𝓝 z, ¬ Linking.CanLower P (value e S k ε) D a U) :
    ∀ v, first e S k ε z v = 0 := by
  have h := (smooth (e := e) (k := k) (ε := ε) hS).contDiffAt (x := z)
  have hn (u) : 0 ≤ fderiv ℝ (value e S k ε) z u := by
    by_contra! hu
    have hct : Continuous (fun p : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) × ℝ ↦
        p.1 + p.2 • u) := by fun_prop
    have hcv := hct.tendsto (z, (0 : ℝ))
    simp only [zero_smul, add_zero] at hcv
    have hd := Linking.lower_regular (E := P) (Ω := D)
      (h.hasStrictFDerivAt (by decide)) ha hu (by
        filter_upwards [hcv hz] with w hw using fun _ _ ↦ hw)
    obtain ⟨U, hU, h'⟩ := hd
    exact hc U hU h'
  intro v
  rw [← differential e k ε hS z v]
  exact le_antisymm (by simpa using hn (-v)) (hn v)

def timeMap (N : ℕ) : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)

def flag (e : Fin N → ℝ) : Prop :=
  (∀ i, e i = 0 ∨ e i = 1) ∧ ∑ i, e i = N / (2 : ℝ)

theorem good_time (hf : flag e) (ht : z.1.1 ∈ Icc (0 : ℝ) 1) (i : Fin N) :
    (input e z i).1 ∈ Icc (0 : ℝ) 1 := by
  rcases hf.1 i with hi|hi <;> simp only [input, hi, mem_Icc] <;>
    constructor <;> linarith [ht.1, ht.2]

theorem mass (hf : flag e) (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    ∑ i, (input e z i).1 = N / (2 : ℝ) := by
  simp only [input, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hf.2]
  simp
  ring_nf
  simp

structure StepBounds (S : (ℝ × ℝ × ℝ) → ℝ) (H B : ℝ) : Prop where
  smooth : ContDiff ℝ 2 S
  pos : 0 < H
  rad : 1 ≤ B
  bounds : ∀ w : ℝ × ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ S w ∧ S w ≤ w.1 * H
  outside : ∀ w : ℝ × ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → B < ‖w.2‖ →
    S w = 0 ∧ fderiv ℝ S w ex = 0 ∧ fderiv ℝ S w ey = 0
  middle : ∀ w : ℝ × ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → ‖w.2‖ ≤ B⁻¹ → S w = w.1 * H

variable {B H M : ℝ}

theorem range_sum (hs : StepBounds S H B) (hf : flag e)
    (ht : z.1.1 ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑ i, S (input e z i) ∧ ∑ i, S (input e z i) ≤ N / (2 : ℝ) * H := by
  have h i := hs.bounds _ (good_time hf ht i)
  refine ⟨Finset.sum_nonneg (fun i _ ↦ (h i).1), ?_⟩
  rw [← mass hf z, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ (h i).2)

theorem oscillation {f : Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i, |f (i+1) - f i| ≤ c) (m : Fin N) : |f m - f 0| ≤ N * c := by
  rw [← shifted_sum m f]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin N, c := by
      apply Finset.sum_le_sum
      intro i _
      unfold shifted
      split
      · simpa
      · simpa [abs_sub_comm (f i)] using hd i
    _ = _ := by simp

theorem norm_pair {x : ℝ × ℝ} {C : ℝ} :
    ‖x‖ ≤ C ↔ |x.1| ≤ C ∧ |x.2| ≤ C := by
  simp [Prod.norm_def]

def base (M : ℝ) (y : (Fin N → ℝ) × ℝ) (i : Fin N) : ℝ × ℝ :=
  (y.1 i, y.2 + M * (y.1 (i+1) - y.1 i))

def proj (M : ℝ) (z : Fin N → ℝ × ℝ) : (Fin N → ℝ) × ℝ :=
  (fun i ↦ M * ((z (i+1)).1 - (z i).1) + (z i).2, (z 0).1)

def baseMap (M : ℝ) (N : ℕ) [NeZero N] :
    ((Fin N → ℝ) × ℝ) →ₗ[ℝ] ((Fin N → ℝ) × ℝ) where
  toFun y := proj M (base M y)
  map_add' x y := by
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [proj, base]
    ring
  map_smul' r x := by
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [proj, base]
    ring

theorem baseMap_inj (hm : 0 < M) : Function.Injective (baseMap M N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have hy₀ : y.1 0 = 0 := congrArg Prod.snd hy
  have hi (i : Fin N) :
      M * (y.1 (i+1) - y.1 i) + (y.2 + M * (y.1 (i+1) - y.1 i)) = 0 :=
    congrFun (congrArg Prod.fst hy) i
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hi i)
  have hh : ∑ i, y.1 (i+1) = ∑ i, y.1 i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) y.1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hh] at hsum
  have h₂ : y.2 = 0 := by simpa [NeZero.ne N] using hsum
  refine Prod.ext (funext fun i ↦ ?_) h₂
  have hs (j : Fin N) : |y.1 (j+1) - y.1 j| ≤ 0 := by
    have he : M * (y.1 (j+1) - y.1 j) = 0 := by linarith [hi j]
    rw [(mul_eq_zero.mp he).resolve_left hm.ne', abs_zero]
  simpa [hy₀] using oscillation le_rfl hs i

theorem projection (hm : 0 < M) :
    ∃ π : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) → ((Fin N → ℝ) × ℝ), Continuous π ∧
      (∀ z, π z = 0 ↔ proj M z.2 = 0) ∧
      ∀ t y, π (t, base M y) = y := by
  let f := LinearEquiv.ofBijective (baseMap M N)
    ⟨baseMap_inj hm, LinearMap.injective_iff_surjective.mp (baseMap_inj hm)⟩
  refine ⟨fun z ↦ f.symm (proj M z.2), ?_, ?_, ?_⟩
  · apply f.symm.toLinearMap.continuous_of_finiteDimensional.comp
    unfold proj
    fun_prop
  · intro z
    exact map_eq_zero_iff _ f.symm.injective
  · intro t y
    exact f.symm_apply_apply y

theorem value_split (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    value e S k ε z = (∑ i, (z.2 i).2 * ((z.2 i).1 - (z.2 (i+1)).1)) +
      (∑ i, S (input e z i)) + k * (z.1.2.1 ^ 2 + z.1.2.2 ^ 2) / 2 -
      ε * (z.1.1 * (1 - z.1.1)) := by
  rw [value, Finset.sum_add_distrib]

theorem norm_input (hf : flag e) {j : Fin N} {u v d : ℝ}
    (hx : |(z.2 (j+1)).1| ≤ u) (hy : |(z.2 j).2| ≤ v) (hp : ‖z.1.2‖ ≤ d) :
    ‖(input e z j).2‖ ≤ max u v + d := by
  rw [norm_pair] at hp ⊢
  have h₁ := le_max_left u v
  have h₂ := le_max_right u v
  rcases hf.1 j with h|h <;> simp only [input, h, zero_mul, one_mul, add_zero] <;>
    constructor <;> linarith [hp.1, hp.2, abs_nonneg z.1.2.1,
      abs_add_le (z.2 (j+1)).1 z.1.2.1, abs_add_le (z.2 j).2 z.1.2.2]

theorem low_bound (hs : StepBounds S H B) (hf : flag e) (hm : 0 < M) (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ ∀ ε, 0 ≤ ε → ∀ z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ),
      z.1.1 ∈ Icc (0 : ℝ) 1 → proj M z.2 = 0 → L - ε ≤ value e S k ε z := by
  let d := B⁻¹ / (N + M + 1 : ℝ)
  have hB : 0 < B := lt_of_lt_of_le one_pos hs.rad
  have hd : 0 < d := by unfold d; positivity
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let L := min (M * d^2) (min (k * d^2 / 2) (N / (2:ℝ) * H))
  have hh := hs.pos
  refine ⟨L, by unfold L; positivity, ?_⟩
  intro ε hε z ht hp
  have hx : (z.2 0).1 = 0 := congrArg Prod.snd hp
  have hy (i : Fin N) : (z.2 i).2 = -M * ((z.2 (i+1)).1 - (z.2 i).1) := by
    have hi : M * ((z.2 (i+1)).1 - (z.2 i).1) + (z.2 i).2 = 0 :=
      congrFun (congrArg Prod.fst hp) i
    linarith
  let q i := M * ((z.2 (i+1)).1 - (z.2 i).1)^2
  have hq (i) : 0 ≤ q i := by unfold q; positivity
  let p := k * (z.1.2.1^2 + z.1.2.2^2) / 2
  have hqsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg (fun i _ ↦ hq i)
  have hpp : 0 ≤ p := by unfold p; positivity
  have hw : 0 ≤ ∑ i, S (input e z i) := (range_sum hs hf ht).1
  rw [value_split, Finset.sum_congr (s₁ := Finset.univ) (g := q) rfl (fun i _ ↦ by
    rw [hy]; unfold q; ring)]
  have hε' : ε * (z.1.1 * (1 - z.1.1)) ≤ ε :=
    mul_le_of_le_one_right hε (by nlinarith [ht.2, sq_nonneg z.1.1])
  suffices L ≤ (∑ i, q i) + (∑ i, S (input e z i)) + p by unfold p at this; linarith
  by_contra! hc
  have hsmall (i) : |(z.2 (i+1)).1 - (z.2 i).1| ≤ d := by
    have hle : q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ ↦ hq j) (Finset.mem_univ i)
    have hlt : q i < M * d ^ 2 := by linarith [show L ≤ M * d^2 from min_le_left _ _]
    have hlt' := lt_of_mul_lt_mul_left hlt hm.le
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hlt'.le) hd.le
  have hps : ‖z.1.2‖ ≤ d := by
    have hl : L ≤ k * d ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    unfold p at hc
    have hlt : z.1.2.1^2 + z.1.2.2^2 ≤ d^2 :=
      le_of_mul_le_mul_left (by linarith) hk
    rw [norm_pair]
    exact ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg z.1.2.2]) hd.le,
      le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg z.1.2.1]) hd.le⟩
  have hs' (i : Fin N) : S (input e z i) = (input e z i).1 * H := by
    apply hs.middle _ (good_time hf ht i)
    have ha : |(z.2 (i+1)).1| ≤ N * d := by
      simpa [hx] using oscillation (f := fun j ↦ (z.2 j).1) hd.le hsmall (i+1)
    have hb : |(z.2 i).2| ≤ M * d := by
      rw [hy, abs_mul, abs_neg, abs_of_pos hm]
      exact mul_le_mul_of_nonneg_left (hsmall i) hm.le
    apply (norm_input hf ha hb hps).trans
    have he : (N + M + 1 : ℝ) * d = B⁻¹ := mul_div_cancel₀ _ (by positivity)
    rw [← max_add_add_right, max_le_iff]
    constructor <;> nlinarith
  simp_rw [hs'] at hc
  rw [← Finset.sum_mul, mass hf] at hc
  have hle : L ≤ N / (2:ℝ) * H := (min_le_right _ _).trans (min_le_right _ _)
  linarith

def trial (M L D : ℝ) (y : (Fin N → ℝ) × ℝ) :
    (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ) :=
  ((1/2, min D (max 0 (L - ‖y‖)), 0), base M y)

theorem trial_lipschitz (L D : ℝ) : LocallyLipschitz (trial (N := N) M L D) := by
  have h : ContDiff ℝ 1 (base (N := N) M) := by unfold base; fun_prop
  exact ((LocallyLipschitz.const _).prodMk (((LocallyLipschitz.const D).min
    ((LocallyLipschitz.const _).max ((LocallyLipschitz.const L).sub
      lipschitzWith_one_norm.locallyLipschitz))).prodMk (LocallyLipschitz.const _))).prodMk
      h.locallyLipschitz

theorem trial_value (y : (Fin N → ℝ) × ℝ) (L D : ℝ) :
    value e S k ε (trial M L D y) = -(M * (∑ i, (y.1 (i+1) - y.1 i)^2)) +
      (∑ i, S (input e (trial M L D y) i)) +
      k * (min D (max 0 (L - ‖y‖)))^2 / 2 - ε / 4 := by
  have hh : ∑ i, y.1 (i+1) = ∑ i, y.1 i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) y.1
  have he (i : Fin N) : (base M y i).2 * ((base M y i).1 - (base M y (i+1)).1) =
      y.2 * (y.1 i - y.1 (i+1)) - M * (y.1 (i+1) - y.1 i)^2 := by
    simp only [base]
    ring
  rw [value_split]
  change (∑ i, (base M y i).2 * ((base M y i).1 - (base M y (i+1)).1)) + _ + _ - _ = _
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hh]
  simp only [trial]
  ring

theorem trial_close {D L : ℝ} (hs : StepBounds S H B) (hf : flag e)
    (hk : 0 < k) (hd : 0 < D) (he : 0 ≤ ε)
    (hm : (N / (2:ℝ) * H + k * D^2 / 2) * (N:ℝ)^2 < M)
    (y : (Fin N → ℝ) × ℝ) (hu : 0 < value e S k ε (trial M L D y)) :
    (∀ i, |y.1 (i+1) - y.1 i| ≤ (N:ℝ)⁻¹) ∧ ∀ i, |y.1 i - y.1 0| ≤ 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm' : 0 < M := lt_trans (by have := hs.pos; positivity) hm
  have hs' := (range_sum hs hf (z := trial M L D y) (by
    change (1/2 : ℝ) ∈ Icc 0 1; norm_num)).2
  have hsq : k * (min D (max 0 (L - ‖y‖)))^2 ≤ k * D^2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by
      exact le_min (by linarith) ((neg_nonpos.mpr hd.le).trans (le_max_left _ _)))
      (min_le_left _ _)) hk.le
  rw [trial_value] at hu
  have hsmall (i : Fin N) : |y.1 (i+1) - y.1 i| ≤ (N:ℝ)⁻¹ := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin N ↦ (y.1 (j+1)-y.1 j)^2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    have h₂ : M * (y.1 (i+1)-y.1 i)^2 ≤ N / (2:ℝ) * H + k * D^2 / 2 :=
      by linarith [mul_le_mul_of_nonneg_left h₁ hm'.le]
    apply le_of_mul_le_mul_left _ hm'
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (N:ℝ))]
  exact ⟨hsmall, fun i ↦ (oscillation (f := y.1) (by positivity) hsmall i).trans
    (mul_inv_cancel₀ hn.ne').le⟩

theorem trial_mid (M L D : ℝ) (e : Fin N → ℝ) (y : (Fin N → ℝ) × ℝ) (i) :
    (input e (trial M L D y) i).1 = 1/2 := by
  simp only [input, trial]
  ring

theorem trial_active {D L : ℝ} (hb : 0 < B) (hd : 2 * B + 2 < D)
    (hl : 2 * D + B + M + 2 ≤ L) (hm : 0 < M) (hf : flag e)
    (y : (Fin N → ℝ) × ℝ)
    (hstep : ∀ i, |y.1 (i+1) - y.1 i| ≤ (N:ℝ)⁻¹)
    (hclose : ∀ i, |y.1 i - y.1 0| ≤ 1)
    (j : Fin N) (hj : ‖(input e (trial M L D y) j).2‖ ≤ B) :
    ‖y‖ < L ∧ min D (max 0 (L - ‖y‖)) = D := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm₀ : 0 < D := by linarith
  let p := min D (max 0 (L - ‖y‖))
  have hp : 0 ≤ p := le_min hm₀.le (le_max_left _ _)
  have hp' : p ≤ D := min_le_left _ _
  rw [norm_pair] at hj
  change |y.1 (j+1) + e j * p| ≤ B ∧
    |y.2 + M * (y.1 (j+1) - y.1 j) + e j * 0| ≤ B at hj
  rw [mul_zero, add_zero, abs_le, abs_le] at hj
  have hR : ‖y‖ ≤ B + D + M + 2 := by
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by positivity), Real.norm_eq_abs]
    constructor
    · intro i
      rw [Real.norm_eq_abs, abs_le]
      have hi := abs_le.mp (hclose i)
      have hj' := abs_le.mp (hclose (j+1))
      rcases hf.1 j with he|he <;> rw [he] at hj <;> constructor <;> linarith
    · have hs : |y.1 (j+1) - y.1 j| ≤ 1 :=
        (hstep j).trans (inv_le_one_of_one_le₀ hn)
      have hmul := mul_le_mul_of_nonneg_left hs hm.le
      rw [← abs_of_pos hm, ← abs_mul, mul_one, abs_of_pos hm] at hmul
      rw [abs_le] at hmul ⊢
      constructor <;> linarith
  refine ⟨by linarith, min_eq_left (le_max_of_le_right (by linarith))⟩

theorem trial_half {L D : ℝ} (hs : StepBounds S H B) (hf : flag e)
    (hd : 2 * B + 2 < D) (y : (Fin N → ℝ) × ℝ)
    (hp : min D (max 0 (L - ‖y‖)) = D)
    (hclose : ∀ i, |y.1 i - y.1 0| ≤ 1) :
    ∑ i, S (input e (trial M L D y) i) ≤ N / (4:ℝ) * H := by
  let f (i : Fin N) := input e (trial M L D y) i
  have ht (i) : (f i).1 ∈ Icc (0:ℝ) 1 := by unfold f; rw [trial_mid]; norm_num
  have h₁ (i) : S (f i) ≤ H / 2 := by
    apply (hs.bounds _ (ht i)).2.trans
    unfold f
    rw [trial_mid]
    linarith
  have h₂ (i) (h : B < |y.1 (i+1) + e i * D|) : S (f i) = 0 := by
    apply (hs.outside _ (ht i) _).1
    apply lt_of_not_ge
    intro hi
    have hh := (norm_pair.mp hi).1
    change |y.1 (i+1) + e i * min D (max 0 (L - ‖y‖))| ≤ B at hh
    rw [hp] at hh
    exact not_le.mpr h hh
  by_cases h : y.1 0 < -B - 1
  · have h₃ (i) : S (f i) ≤ e i * (H / 2) := by
      rcases hf.1 i with hi|hi
      · have he : B < |y.1 (i+1) + e i * D| := by
          rw [hi, zero_mul, add_zero]
          linarith [abs_le.mp (hclose (i+1)), neg_le_abs (y.1 (i+1))]
        rw [h₂ i he, hi, zero_mul]
      · rw [hi, one_mul]
        exact h₁ i
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h₃ i)).trans
    rw [← Finset.sum_mul, hf.2]
    exact le_of_eq (by ring)
  · have h₃ (i) : S (f i) ≤ (1 - e i) * (H / 2) := by
      rcases hf.1 i with hi|hi
      · rw [hi, sub_zero, one_mul]
        exact h₁ i
      · have he : B < |y.1 (i+1) + e i * D| := by
          rw [hi, one_mul]
          linarith [abs_le.mp (hclose (i+1)), le_abs_self (y.1 (i+1) + D)]
        rw [h₂ i he, hi, sub_self, zero_mul]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h₃ i)).trans
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hf.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem trial_upper {L D : ℝ} (hs : StepBounds S H B) (hf : flag e)
    (hk : 0 < k) (he : 0 ≤ ε)
    (hd : 2 * B + 2 < D) (hl : 2 * D + B + M + 2 ≤ L)
    (hm : (N / (2:ℝ) * H + k * D^2 / 2) * (N:ℝ)^2 < M)
    (y : (Fin N → ℝ) × ℝ) :
    value e S k ε (trial M L D y) ≤ N / (4:ℝ) * H + k * D^2 / 2 ∧
    (L < ‖y‖ → value e S k ε (trial M L D y) ≤ 0) := by
  have hb := zero_lt_one.trans_le hs.rad
  have hd' : 0 < D := by linarith
  have hh := hs.pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm' := lt_trans (by positivity) hm
  rcases le_or_gt (value e S k ε (trial M L D y)) 0 with h|h
  · exact ⟨h.trans (by positivity), fun _ ↦ h⟩
  obtain ⟨ht, hc⟩ := trial_close hs hf hk hd' he hm y h
  let f (i) := input e (trial M L D y) i
  have hq : 0 ≤ M * ∑ i, (y.1 (i+1) - y.1 i) ^ 2 := by positivity
  rw [trial_value] at h ⊢
  by_cases ha : ∃ i, ‖(f i).2‖ ≤ B
  · obtain ⟨i, hi⟩ := ha
    obtain ⟨hyl, hp⟩ := trial_active hb hd hl hm' hf y ht hc i hi
    have hw := trial_half (M := M) hs hf hd y hp hc
    rw [hp]
    exact ⟨by linarith, fun h ↦ (not_lt.mpr hyl.le h).elim⟩
  · push Not at ha
    have hz (i) : S (input e (trial M L D y) i) = 0 :=
      (hs.outside _ (by rw [trial_mid]; norm_num) (ha i)).1
    simp_rw [hz, Finset.sum_const_zero] at h ⊢
    have hs' : k * (min D (max 0 (L - ‖y‖)))^2 ≤ k * D^2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (le_min (by linarith)
        ((neg_nonpos.mpr hd'.le).trans (le_max_left _ _))) (min_le_left _ _)) hk.le
    refine ⟨by linarith [mul_pos hn hh], ?_⟩
    intro hy
    rw [max_eq_left (by linarith : L - ‖y‖ ≤ 0), min_eq_right hd'.le] at h
    linarith

def spatial (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :=
  (((0 : ℝ), z.1.2), z.2)

def radial (S : (ℝ × ℝ × ℝ) → ℝ) (w : ℝ × ℝ × ℝ) :=
  2 * S w - fderiv ℝ S w (0,w.2)

theorem radial_id :
    first e S k ε z (spatial z) =
      2 * (value e S k ε z + ε * (z.1.1 * (1 - z.1.1))) -
        ∑ i, radial S (input e z i) := by
  have hh i : changeInput e (spatial z) i = (0, (input e z i).2) := by
    simp [input, changeInput, spatial]
  simp only [first, hh, value, sub_add_cancel, radial, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold spatial
  dsimp
  ring

theorem estimates (hs : StepBounds S H B) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ × ℝ × ℝ, w.1 ∈ Icc (0:ℝ) 1 →
      |fderiv ℝ S w ex| ≤ C ∧ |fderiv ℝ S w ey| ≤ C ∧ radial S w ≤ C := by
  let F w := max (max |fderiv ℝ S w ex| |fderiv ℝ S w ey|) (radial S w)
  have hc : Continuous F := by
    have hh := hs.smooth.continuous_fderiv (by decide)
    have hh' := hs.smooth.continuous
    unfold F radial
    fun_prop
  have hk := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod
    (isCompact_closedBall (0 : ℝ × ℝ) B)
  obtain ⟨K,hK⟩ := (hk.image hc).bddAbove
  refine ⟨max 1 K, by positivity, ?_⟩
  intro w hw
  rcases le_or_gt ‖w.2‖ B with h|h
  · have hh : F w ≤ K := hK (mem_image_of_mem F ⟨hw, by simpa using h⟩)
    have he := hh.trans (le_max_right 1 K)
    simp only [F, max_le_iff] at he
    exact ⟨he.1.1, he.1.2, he.2⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hs.outside w hw h
    simp [radial, expand (fderiv ℝ S w) 0 w.2.1 w.2.2, h₁, h₂, h₃]

theorem spatial_estimate (hf : flag e) (he : 0 ≤ ε)
    (ht : z.1.1 ∈ Icc (0 : ℝ) 1) (hv : 0 < value e S k ε z) {C : ℝ}
    (hc : ∀ w : ℝ × ℝ × ℝ, w.1 ∈ Icc (0:ℝ) 1 → radial S w ≤ C) :
    -(N * C) ≤ first e S k ε z (spatial z) := by
  have h₁ : ∑ i, radial S (input e z i) ≤ N * C := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ hc _ (good_time hf ht i))
  rw [radial_id]
  have h₂ := mul_nonneg he (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  linarith

theorem active (hs : StepBounds S H B) (hf : flag e) (he : 0 ≤ ε)
    (ht : z.1.1 ∈ Icc (0 : ℝ) 1) (hv : 0 < value e S k ε z)
    (hd : first e S k ε z (spatial z) ≤ 0) :
    ∃ j, ‖(input e z j).2‖ ≤ B := by
  by_contra! hn
  have hz i : radial S (input e z i) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hs.outside _ (good_time hf ht i) (hn i)
    generalize input e z i = w at *
    simp [radial, expand (fderiv ℝ S w) 0 w.2.1 w.2.2, h₁, h₂, h₃]
  rw [radial_id] at hd
  simp_rw [hz, Finset.sum_const_zero] at hd
  linarith [mul_nonneg he (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]

theorem control_estimate {C D : ℝ} (hc : 0 ≤ C) (hf : flag e) (hk : 0 < k)
    (hs : ∀ i, |fderiv ℝ S (input e z i) ex| ≤ C ∧ |fderiv ℝ S (input e z i) ey| ≤ C)
    (hx : |first e S k ε z (ex,0)| ≤ D)
    (hy : |first e S k ε z (ey,0)| ≤ D) :
    ‖z.1.2‖ ≤ (D + N * C) / k := by
  have bound (a : ℝ × ℝ × ℝ) (ha : ∀ i, |fderiv ℝ S (input e z i) a| ≤ C) :
      |∑ i, e i * fderiv ℝ S (input e z i) a| ≤ N * C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin N, C := by
        apply Finset.sum_le_sum
        intro i _
        rcases hf.1 i with hi|hi <;> simp [hi, hc, ha i]
      _ = _ := by simp
  have h₁ := abs_le.mp (bound ex fun i ↦ (hs i).1)
  have h₂ := abs_le.mp (bound ey fun i ↦ (hs i).2)
  unfold ex at hx
  unfold ey at hy
  rw [control_first, abs_le] at hx hy
  simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero, sub_zero] at hx hy
  rw [norm_pair, le_div_iff₀ hk, le_div_iff₀ hk, ← abs_of_pos hk, ← abs_mul, ← abs_mul]
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem cyclic_estimate {C D : ℝ}
    (hs : ∀ i, |fderiv ℝ S (input e z i) ex| ≤ C ∧ |fderiv ℝ S (input e z i) ey| ≤ C)
    (hu : ∀ u, (u : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)).1.1 = 0 → ‖u‖ ≤ 1 →
      |first e S k ε z u| ≤ D)
    (hcd : 0 ≤ D + C) (j : Fin N) :
    ‖z.2 j - z.2 0‖ ≤ N * (D + C) := by
  have he i := matching_test (z := z) (e := e) (S := S) (k := k) (ε := ε)
    (P := fun q ↦ |q| ≤ D)
    (fun i v hv ↦ hu _ rfl (by rw [Prod.norm_def, norm_zero, Pi.norm_single, hv]; norm_num)) i
  have h₁ (i) := abs_le.mp (he i).1
  have h₂ (i) := abs_le.mp (he i).2
  rw [norm_pair]
  refine ⟨oscillation (f := fun i ↦ (z.2 i).1) hcd ?_ j,
    oscillation (f := fun i ↦ (z.2 i).2) hcd ?_ j⟩
  · intro i
    rw [abs_le]
    constructor <;> linarith [h₂ i, abs_le.mp (hs i).2]
  · intro i
    rw [abs_le]
    constructor <;> linarith [h₁ i, abs_le.mp (hs i).1]

theorem full_estimate {P Q : ℝ} (hf : flag e)
    (ht : z.1.1 ∈ Icc (0 : ℝ) 1) (hb : 1 ≤ B)
    (hq : 0 ≤ Q) (hp : ‖z.1.2‖ ≤ P)
    (hcy : ∀ j, ‖z.2 j - z.2 0‖ ≤ Q)
    (ha : ∃ j, ‖(input e z j).2‖ ≤ B) : ‖z‖ ≤ B + P + 2 * Q := by
  obtain ⟨j, hj⟩ := ha
  have hP := (norm_nonneg _).trans hp
  have hxy (i l) : ‖z.2 i - z.2 l‖ ≤ 2 * Q := by
    rw [← dist_eq_norm]
    have h := dist_triangle_right (z.2 i) (z.2 l) (z.2 0)
    simp only [dist_eq_norm] at h ⊢
    linarith [hcy i, hcy l]
  have htime : ‖z.1.1‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff,
    pi_norm_le_iff_of_nonneg (by linarith)]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro i
  have h₁ := abs_le.mp (norm_pair.mp (hxy i (j+1))).1
  have h₂ := abs_le.mp (norm_pair.mp (hxy i j)).2
  have h₃ := abs_le.mp (norm_pair.mp hp).1
  have h₄ := abs_le.mp (norm_pair.mp hp).2
  rw [norm_pair, abs_le, abs_le] at hj ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂
  rcases hf.1 j with he|he <;> simp only [input, he, one_mul, zero_mul] at hj <;>
    constructor <;> constructor <;> linarith

theorem bounded_obstructions (hs : StepBounds S H B) (hf : flag e) (hk : 0 < k) :
    ∃ U : ℝ, ∀ {ε a R : ℝ} {P : Type} [NormedAddCommGroup P]
        {z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)},
      0 ≤ ε → 0 ≤ a → a < value e S k ε z →
      z.1.1 ∈ Icc (0:ℝ) 1 → ‖z‖ ≤ R → 2 < R → U < R →
      (∀ V ∈ 𝓝 z, ¬ Linking.CanLower P (value e S k ε)
        (Linking.domain (value e S k ε) (timeMap N) a R) a V) → ‖z‖ < R := by
  obtain ⟨C, hc, hC⟩ := estimates hs
  let D := 2 * ((N:ℝ) * C)
  refine ⟨B + (D + N * C)/k + 2 * (N * (D + C)), ?_⟩
  intro ε a R P _ z he ha hv ht _ hr hu h
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hw : 0 < value e S k ε z := ha.trans_lt hv
  have hd : -(N * C * R) ≤ fderiv ℝ (value e S k ε) z (spatial z) := by
    rw [differential e k ε hs.smooth]
    exact le_trans (neg_le_neg (le_mul_of_one_le_right (by positivity) (by linarith)))
      (spatial_estimate hf he ht hw (fun w h' ↦ (hC w h').2.2))
  have hsp : ‖z - spatial z‖ ≤ 1 := by
    have hz : z - spatial z = ((z.1.1, (0 : ℝ × ℝ)), 0) := by
      ext <;> simp [spatial]
    rw [hz, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, Real.norm_of_nonneg ht.1]
    exact max_le (max_le ht.2 zero_le_one) zero_le_one
  obtain ⟨hrd, hg⟩ := Linking.truncation_bound (T := timeMap N)
    (smooth hs.smooth) hv h hr (spatial z) rfl hsp hd
  rw [differential e k ε hs.smooth] at hrd
  have hbound (u : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (ht' : u.1.1 = 0) (hn' : ‖u‖ ≤ 1) :
      |first e S k ε z u| ≤ D := by
    have h₁ := hg u ht' hn'
    have h₂ := hg (-u) (by rw [map_neg, show timeMap N u = 0 from ht', neg_zero])
      (by rwa [norm_neg])
    rw [map_neg] at h₂
    rw [← differential e k ε hs.smooth, abs_le]
    exact ⟨neg_le.mp h₂, h₁⟩
  have hs' i := And.intro (hC _ (good_time hf ht i)).1 (hC _ (good_time hf ht i)).2.1
  have hp := control_estimate hc.le hf hk hs' (hbound (ex,0) rfl
    (by simp [ex, Prod.norm_def])) (hbound (ey,0) rfl (by simp [ey, Prod.norm_def]))
  have hcy := cyclic_estimate hs' hbound (by unfold D; positivity)
  exact (full_estimate hf ht hs.rad (by unfold D; positivity) hp hcy
    (active hs hf he ht hw hrd)).trans_lt hu

def spatialCritical (e : Fin N → ℝ) (S : (ℝ × ℝ × ℝ) → ℝ) (k : ℝ)
    (z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :=
  ∀ v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ), v.1.1 = 0 → first e S k 0 z v = 0

def edge (e : Fin N → ℝ) (S : (ℝ × ℝ × ℝ) → ℝ) (k d : ℝ) :=
  ∀ z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ), z.1.1 ∈ Icc (0:ℝ) 1 → spatialCritical e S k z →
    (z.1.1 ≤ d → first e S k 0 z (et, 0) ≤ 0) ∧
    (1 - d ≤ z.1.1 → 0 ≤ first e S k 0 z (et, 0))

theorem inside {R a d : ℝ} {P : Type} [NormedAddCommGroup P]
    (hs : ContDiff ℝ 2 S) (he : 0 < ε)
    (hδ : d < 1/2) (hedge : edge e S k d)
    (ht : z.1.1 ∈ Icc (0:ℝ) 1) (ha : a < value e S k ε z) (hr : ‖z‖ < R)
    (h : ∀ V ∈ 𝓝 z, ¬ Linking.CanLower P (value e S k ε)
      (Linking.domain (value e S k ε) (timeMap N) a R) a V) :
    d < z.1.1 ∧ z.1.1 < 1 - d := by
  have hn (v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ))
      (hp : ∀ᶠ p : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) × ℝ in 𝓝 (z, 0),
        p.1.1.1 ∈ Icc (0:ℝ) 1 → 0 ≤ p.2 → p.1.1.1 + p.2 * v.1.1 ∈ Icc (0:ℝ) 1) :
      0 ≤ fderiv ℝ (value e S k ε) z v :=
    Linking.nonnegative (smooth hs) ha h hp (Or.inl hr)
  have hc : spatialCritical e S k z := by
    have h₁ (v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) (hv : v.1.1 = 0) :
        0 ≤ fderiv ℝ (value e S k ε) z v :=
      hn v (by filter_upwards with p; intro hp _; simpa [hv] using hp)
    intro v hv
    have hh := h₁ (-v) (by simp [hv])
    rw [map_neg] at hh
    have hl := le_antisymm (neg_nonneg.mp hh) (h₁ v hv)
    rw [differential e k ε hs] at hl
    simpa [first, hv] using hl
  have hsign := hedge z ht hc
  have heq : fderiv ℝ (value e S k ε) z (et, 0) =
      first e S k 0 z (et, 0) - ε * (1 - 2 * z.1.1) := by
    rw [differential e k ε hs]
    simp [first, et]
  have htime : ∀ᶠ p : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) × ℝ in 𝓝 (z, 0),
      |p.1.1.1 - z.1.1| < 1/4 ∧ p.2 < 1/4 := by
    have h₁ : Continuous (fun p : ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) × ℝ ↦
        |p.1.1.1 - z.1.1|) := by fun_prop
    exact ((h₁.tendsto (z, 0)).eventually (gt_mem_nhds (by norm_num))).and
      ((continuous_snd.tendsto _).eventually (gt_mem_nhds (by norm_num)))
  constructor
  · by_contra! hx
    have h₁ := hn (et,0) (by
      filter_upwards [htime] with p hp
      intro hh hp₀
      change p.1.1.1 + p.2 * 1 ∈ Icc (0:ℝ) 1
      constructor <;> linarith [hh.1, hp.2, abs_lt.mp hp.1])
    linarith [hsign.1 hx, mul_pos he (show 0 < 1 - 2 * z.1.1 by linarith)]
  · by_contra! hx
    have h₁ := hn (-(et,0)) (by
      filter_upwards [htime] with p hp
      intro hh hp₀
      change p.1.1.1 + p.2 * (-1) ∈ Icc (0:ℝ) 1
      constructor <;> linarith [hh.2, hp.2, abs_lt.mp hp.1])
    rw [map_neg] at h₁
    linarith [hsign.2 hx, mul_neg_of_pos_of_neg he (show 1 - 2 * z.1.1 < 0 by linarith)]

theorem candidates (hs : StepBounds S H B) (hf : flag e) (hk : 0 < k)
    {D d : ℝ} (hd : 2 * B + 2 < D)
    (hd₀ : 0 < d) (hd₁ : d < 1/2) (hedge : edge e S k d) :
    ∃ A R : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ A →
      ∃ z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ), z.1.1 ∈ Icc d (1-d) ∧ ‖z‖ ≤ R ∧
        A ≤ value e S k ε z ∧ value e S k ε z ≤ N / (4:ℝ) * H + k * D^2 / 2 ∧
        (∀ v, first e S k ε z v = 0) ∧
        ∃ Ω ∈ 𝓝 z, ∀ U ∈ 𝓝 z, ¬ Linking.CanLower ((Fin N → ℝ) × ℝ)
          (value e S k ε) Ω 0 U := by
  have hh := hs.pos
  have hB := zero_lt_one.trans_le hs.rad
  have hD : 0 < D := by linarith
  let M := (N / (2:ℝ) * H + k * D ^ 2 / 2) * (N:ℝ)^2 + 1
  have hM : 0 < M := by unfold M; positivity
  let L := 2 * D + B + M + 2
  let K := Metric.closedBall (0 : (Fin N → ℝ) × ℝ) L
  let ι := trial (N := N) M L D
  have hι : LocallyLipschitz ι := trial_lipschitz L D
  obtain ⟨π, hπ, hzero, hbase⟩ := projection (N := N) hM
  obtain ⟨b, hb, hlow⟩ := low_bound hs hf hM hk
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hK.image hι.continuous).isBounded
  obtain ⟨U, hu⟩ := bounded_obstructions hs hf hk
  let R := max (max U r) 2 + 1
  have hR : 2 < R := by unfold R; linarith [le_max_right (max U r) (2:ℝ)]
  have hU : U < R := by
    unfold R
    linarith [le_max_left U r, le_max_left (max U r) (2:ℝ)]
  have hinside (y) (hy : y ∈ K) : ‖ι y‖ ≤ R := by
    have hl := hr (mem_image_of_mem ι hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hl
    unfold R
    linarith [le_max_right U r, le_max_left (max U r) (2:ℝ)]
  refine ⟨b/3, R, by positivity, ?_⟩
  intro ε he hsmall
  have hi (y : (Fin N → ℝ) × ℝ) := trial_upper (M := M) (L := L) hs hf hk he.le hd
    le_rfl (by unfold M; linarith) y
  have h₀ (y) (hy : y ∉ K) : π (ι y) = y ∧ value e S k ε (ι y) ≤ 0 := by
    have hy' : L < ‖y‖ := by simpa [K] using hy
    exact ⟨hbase _ _, (hi y).2 hy'⟩
  have ht (y) : timeMap N (ι y) ∈ Icc (0:ℝ) 1 := by
    change (1/2:ℝ) ∈ Icc 0 1
    norm_num
  have hl (x) (htx : timeMap N x ∈ Icc (0:ℝ) 1) (hx : π x = 0) :
      b - ε ≤ value e S k ε x := hlow ε he.le x htx ((hzero x).mp hx)
  obtain ⟨z, hz, hr', ha, hbound, hobs⟩ := Linking.minimax
    (smooth (e := e) (k := k) (ε := ε) hs.smooth) hπ hι hK h₀ ht
    (fun y ↦ (hi y).1) hl (show b/3 < b - ε by linarith) (by positivity) hinside
  have hv : 0 < value e S k ε z := by linarith
  have hlt := hu he.le le_rfl hv hz hr' hR hU hobs
  obtain ⟨h₁,h₂⟩ := inside hs.smooth he hd₁ hedge hz hv hlt hobs
  let Ω := Linking.domain (value e S k ε) (timeMap N) 0 R
  have hΩ : Ω ∈ 𝓝 z := by
    have hct := (timeMap N).continuous.tendsto z
    have hh : timeMap N z ∈ Ioo (0:ℝ) 1 := ⟨hd₀.trans h₁, h₂.trans (by linarith)⟩
    filter_upwards [hct (isOpen_Ioo.mem_nhds hh),
      (continuous_norm.tendsto z).eventually (gt_mem_nhds hlt)] with y hy hy'
    exact ⟨Ioo_subset_Icc_self hy, Or.inl hy'.le⟩
  exact ⟨z, ⟨h₁.le, h₂.le⟩, hr', ha, hbound,
    stationary_of_interior hs.smooth hv hΩ hobs, Ω, hΩ, hobs⟩

theorem joint_value (hS : Continuous S) :
    Continuous (fun p : ℝ × ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) ↦ value e S k p.1 p.2) := by
  unfold value input
  fun_prop

theorem joint_first (hS : ContDiff ℝ 2 S)
    (v : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) :
    Continuous (fun p : ℝ × ((ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ)) ↦ first e S k p.1 p.2 v) := by
  have hsc := hS.continuous_fderiv (by decide)
  unfold first input
  fun_prop

theorem existence (hs : StepBounds S H B) (hf : flag e) (hk : 0 < k)
    {D d : ℝ} (hd : 2 * B + 2 < D) (hbig : k * D ^ 2 / 2 < N / (4 : ℝ) * H)
    (hd₀ : 0 < d) (hd₁ : d < 1/2) (hedge : edge e S k d) :
    ∃ z : (ℝ × ℝ × ℝ) × (Fin N → ℝ × ℝ), z.1.1 ∈ Ioo (0:ℝ) 1 ∧
      value e S k 0 z ∈ Ioo (0:ℝ) (N / (2:ℝ) * H) ∧
      (∀ v, first e S k 0 z v = 0) ∧ ¬ crossings e S z := by
  obtain ⟨A,R,hA,h⟩ := candidates hs hf hk hd hd₀ hd₁ hedge
  let b (n : ℕ) : ℝ := A * (1 / (n + 1 : ℝ))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using tendsto_const_nhds (x := A) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat
  choose z ht hz hl hu hstat Ω hΩ hn using fun n ↦ h (b n)
    (by unfold b; positivity) (by
      unfold b
      apply mul_le_of_le_one_right hA.le
      exact (div_le_one (by positivity)).mpr (by simp))
  obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_closedBall 0 R).tendsto_subseq (x := z)
    (fun n ↦ by simpa using hz n)
  have hp : Tendsto (fun n ↦ (b (φ n), z (φ n))) atTop (𝓝 ((0 : ℝ), x)) :=
    (hb.comp hφ.tendsto_atTop).prodMk_nhds hx
  have hv := ((joint_value (e := e) (k := k) hs.smooth.continuous).tendsto (0, x)).comp hp
  dsimp only [Function.comp_def] at hv
  have h₁ := ge_of_tendsto' hv (fun n ↦ hl (φ n))
  have h₂ := le_of_tendsto' hv (fun n ↦ hu (φ n))
  have ht' := isClosed_Icc.mem_of_tendsto hx.fst_nhds.fst_nhds
    (Eventually.of_forall (fun n ↦ ht (φ n)))
  refine ⟨x, ⟨hd₀.trans_le ht'.1, ht'.2.trans_lt (by linarith)⟩, ⟨hA.trans_le h₁, ?_⟩, ?_, ?_⟩
  · linarith
  · intro v
    have hh := ((joint_first (e := e) (k := k) hs.smooth v).tendsto (0, x)).comp hp
    dsimp only [Function.comp_def] at hh
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun n ↦ (hstat (φ n) v).symm))
  · intro hcr
    have hP : Module.finrank ℝ ((Fin N → ℝ) × ℝ) = N+1 := by simp [Module.finrank_prod]
    obtain ⟨n, hgood⟩ := (hx.eventually (exclude hP hs.smooth hcr)).exists
    obtain ⟨U,hU,hc⟩ := hgood k (b (φ n)) 0 (Ω (φ n)) (hA.trans_le (hl _)) (hΩ _)
    exact hn (φ n) U hU hc

end Action

namespace Curve

open Real

def xy : ℝ² ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p ↦ (p 0, p 1)
    invFun := Action.point
    left_inv := fun p ↦ by ext i; fin_cases i <;> simp [Action.point]
    right_inv := fun p ↦ by simp [Action.point]
    map_add' := fun p q ↦ by simp
    map_smul' := fun t p ↦ by simp
  }

theorem retract {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (x : Circle) : ∃ f : ℝ² → ℂ, DifferentiableAt ℝ f (γ x) ∧
      ∀ᶠ y in 𝓝 x, f (γ y) = (y : ℂ) := by
  obtain ⟨F, hF, hs, h⟩ := hγ.isImmersion.isImmersionAt x
  let A := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F).comp
    h.equiv.symm.toContinuousLinearMap
  let P := A ∘ h.codChart
  have he : ∀ᶠ t in 𝓝 x, P (γ t) = h.domChart t ∧ t ∈ h.domChart.source := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with t ht
    refine ⟨?_, ht⟩
    have ht' : t ∈ (h.domChart.extend (𝓡 1)).source := by simpa
    have hw := h.writtenInCharts ((h.domChart.extend (𝓡 1)).map_source ht')
    simp only [Function.comp_apply, PartialEquiv.left_inv _ ht'] at hw
    change (h.equiv.symm (h.codChart (γ t))).1 = _
    change h.codChart (γ t) = h.equiv (h.domChart t, 0) at hw
    rw [hw, ContinuousLinearEquiv.symm_apply_apply]
  let c : Circle → ℂ := (↑)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := contMDiff_coe_sphere
  have hd : ContDiffAt ℝ ∞ P (γ x) := A.contDiff.contDiffAt.comp _
    (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_of_mem_maximalAtlas
      h.codChart_mem_maximalAtlas h.mem_codChart_source))
  refine ⟨(c ∘ h.domChart.symm) ∘ P, ?_, ?_⟩
  · have hx : P (γ x) ∈ h.domChart.target := by
      rw [he.self_of_nhds.1]
      exact h.domChart.map_source h.mem_domChart_source
    have hu := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hx
    have hh := contMDiffAt_iff_contDiffAt.mp ((hc _).comp _ hu)
    exact (hh.comp _ hd).differentiableAt (by simp)
  · filter_upwards [he] with y hy
    simp only [Function.comp_apply, hy.1, h.domChart.left_inv hy.2]
    rfl

structure Regular (g : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  periodic : Function.Periodic g (2 * π)
  inject : ∀ t s, g t = g s → Circle.exp t = Circle.exp s
  velocity : ∀ t, deriv g t ≠ 0

theorem regular {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    Regular (xy ∘ γ ∘ Circle.exp) := by
  have hg : ContDiff ℝ ∞ (xy ∘ γ ∘ Circle.exp) :=
    xy.contDiff.comp (contMDiff_iff_contDiff.mp (hγ.contMDiff.comp contMDiff_circleExp))
  refine ⟨hg, Circle.periodic_exp.comp (xy ∘ γ),
    fun _ _ h ↦ hγ.isEmbedding.injective (xy.injective h), ?_⟩
  intro t
  obtain ⟨f, hf, he⟩ := retract hγ (Circle.exp t)
  have hdf : DifferentiableAt ℝ (f ∘ xy.symm) ((xy ∘ γ ∘ Circle.exp) t) := by
    apply DifferentiableAt.comp _ _ xy.symm.differentiableAt
    simpa using hf
  have hh := hdf.hasFDerivAt.comp_hasDerivAt t
    (hg.differentiable (by simp) t).hasDerivAt
  have heq : (fun s : ℝ ↦ Complex.exp (s * Complex.I)) =ᶠ[𝓝 t]
      (f ∘ xy.symm) ∘ (xy ∘ γ ∘ Circle.exp) := by
    filter_upwards [(Circle.exp.continuous.tendsto t).eventually he] with s hs
    simp [hs, Circle.coe_exp]
  have h₁ := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have ht := (hh.congr_of_eventuallyEq heq).unique h₁.cexp
  intro hn
  rw [hn, map_zero] at ht
  simp at ht


variable {g : ℝ → ℝ × ℝ}

def cross (x y : ℝ × ℝ) : ℝ := x.1*y.2 - x.2*y.1
def J (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)
def normSq (v : ℝ × ℝ) := v.1 ^ 2 + v.2 ^ 2

theorem pos_sq {v : ℝ × ℝ} (h : v ≠ 0) : 0 < normSq v := by
  unfold normSq
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun he ↦ h (Prod.ext h₁ he)
    positivity
  · positivity

theorem periodic_deriv (hg : Function.Periodic g (2 * π)) (hs : Differentiable ℝ g) :
    Function.Periodic (deriv g) (2 * π) := by
  intro x
  have h := (hs (x + 2 * π)).hasDerivAt.comp_add_const x (2 * π)
  have h' : HasDerivAt g (deriv g (x + 2 * π)) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hg t).symm)
  exact h'.deriv.symm

theorem smooth_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa)

theorem regular_reverse (hg : Regular g) : Regular (fun t ↦ g (-t)) := by
  refine ⟨hg.smooth.comp (contDiff_id.neg), ?_, ?_, ?_⟩
  · intro t
    simpa [neg_add, sub_eq_add_neg, add_comm] using hg.periodic.sub_eq (-t)
  · intro t u h
    simpa [Circle.exp_neg] using hg.inject _ _ h
  · intro t
    have h := (hg.smooth.differentiable (by simp) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
    change deriv (g ∘ Neg.neg) t ≠ 0
    rw [h.deriv, neg_one_smul, neg_ne_zero]
    exact hg.velocity _

theorem orient (hg : Regular g) :
    ∃ f : ℝ → ℝ × ℝ, Regular f ∧ range f = range g ∧ (∀ t, (f t).1 ≤ (f 0).1) ∧
      (deriv f 0).1 = 0 ∧ 0 < (deriv f 0).2 := by
  have hh : (0:ℝ) < 2 * π := by positivity
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_isMaxOn
    (nonempty_Icc.mpr hh.le) hg.smooth.continuous.fst.continuousOn
  have hmax (x : ℝ) : (g x).1 ≤ (g s).1 := by
    obtain ⟨t,ht,e⟩ := hg.periodic.exists_mem_Ico hh x 0
    rw [zero_add] at ht
    rw [e]
    exact hs (Ico_subset_Icc_self ht)
  have h₀ : (deriv g s).1 = 0 := by
    have hl : IsLocalMax (fun x ↦ (g x).1) s := Eventually.of_forall hmax
    exact hl.hasDerivAt_eq_zero ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
      (hg.smooth.differentiable (by simp) s).hasDerivAt)
  let f (t : ℝ) := g (t+s)
  have hf (t) : deriv f t = deriv g (t+s) :=
    ((hg.smooth.differentiable (by simp) _).hasDerivAt.comp_add_const t s).deriv
  have hreg : Regular f := by
    refine ⟨hg.smooth.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
    · intro x
      unfold f
      rw [add_right_comm, hg.periodic _]
    · intro t u h
      have h₁ := hg.inject (t+s) (u+s) h
      simp only [Circle.exp_add, mul_left_inj] at h₁
      exact h₁
    · intro t
      rw [hf]
      exact hg.velocity _
  have hr : range f = range g := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x+s,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x-s, by simp [f]⟩
  have hh' (t) : (f t).1 ≤ (f 0).1 := by simpa [f] using hmax (t+s)
  have hx : (deriv f 0).1 = 0 := by simpa [hf]
  rcases lt_or_gt_of_ne (show (deriv f 0).2 ≠ 0 from
    fun h ↦ hreg.velocity 0 (Prod.ext hx h)) with h|h
  · refine ⟨fun t ↦ f (-t), regular_reverse hreg, ?_, ?_, ?_⟩
    · rw [← hr]
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨-t, rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨-t, by simp⟩
    · intro t
      simpa using hh' (-t)
    · have h' := (hreg.smooth.differentiable (by simp) (-0)).hasDerivAt.scomp 0 (hasDerivAt_neg 0)
      change (deriv (f ∘ Neg.neg) 0).1 = 0 ∧ 0 < (deriv (f ∘ Neg.neg) 0).2
      simp [h'.deriv, hx,h]
  · exact ⟨f,hreg,hr,hh',hx,h⟩

def normal (g : ℝ → ℝ × ℝ) (t : ℝ) :=
  (normSq (deriv g t))⁻¹ • J (deriv g t)

theorem normal_smooth (hg : Regular g) : ContDiff ℝ ∞ (normal g) := by
  have hd := smooth_deriv hg.smooth
  have hh : ContDiff ℝ ∞ (fun t ↦ normSq (deriv g t)) := by unfold normSq; fun_prop
  exact (hh.inv (fun t ↦ (pos_sq (hg.velocity t)).ne')).smul
    (by unfold J; fun_prop : ContDiff ℝ ∞ (fun t ↦ J (deriv g t)))

theorem normal_period (hg : Regular g) : Function.Periodic (normal g) (2 * π) :=
  (periodic_deriv hg.periodic (hg.smooth.differentiable (by simp))).comp (fun v ↦
    (normSq v)⁻¹ • J v)

theorem normal_cross (hg : Regular g) (t : ℝ) : cross (deriv g t) (normal g t) = 1 := by
  have hn := (pos_sq (hg.velocity t)).ne'
  simp [cross, normal, J]
  field_simp
  unfold normSq
  ring

def curv (g : ℝ → ℝ × ℝ) (t : ℝ) := cross (deriv (normal g) t) (normal g t)
def disc (g : ℝ → ℝ × ℝ) (x : ℝ × ℝ) := 1 + 2 * curv g x.1 * x.2
def offset (g : ℝ → ℝ × ℝ) (x : ℝ × ℝ) := 2 * x.2 / (1 + √(disc g x))
def collar (g : ℝ → ℝ × ℝ) (x : ℝ × ℝ) := g x.1 + offset g x • normal g x.1

theorem base_eq (g : ℝ → ℝ × ℝ) (t : ℝ) : collar g (t,0) = g t := by simp [collar,offset]

theorem collar_period (hg : Regular g) (h : ℝ) :
    Function.Periodic (fun t ↦ collar g (t,h)) (2 * π) := by
  have hn := normal_period hg
  have hd := periodic_deriv hn ((normal_smooth hg).differentiable (by simp))
  intro t
  simp only [collar, offset, disc, curv, hg.periodic t, hn t, hd t]

theorem disc_smooth (hg : Regular g) : ContDiff ℝ ∞ (disc g) := by
  have h₁ := normal_smooth hg
  have h₂ := smooth_deriv h₁
  unfold disc curv cross
  generalize normal g = n at h₁ h₂ ⊢
  fun_prop

theorem offset_smooth (hg : Regular g) {x} (hx : 0 < disc g x) :
    ContDiffAt ℝ ∞ (offset g) x := by
  have hh := (disc_smooth hg).contDiffAt.sqrt hx.ne'
  apply ContDiffAt.div (f := fun p : ℝ × ℝ ↦ 2 * p.2)
    (g := fun p ↦ 1 + √(disc g p)) (by fun_prop) (by fun_prop)
  exact ne_of_gt (by positivity)

theorem collar_smooth (hg : Regular g) {x} (hx : 0 < disc g x) :
    ContDiffAt ℝ ∞ (collar g) x := by
  exact ((hg.smooth.comp contDiff_fst).contDiffAt).add
    ((offset_smooth hg hx).smul ((normal_smooth hg).comp contDiff_fst).contDiffAt)

theorem offset_identity (g : ℝ → ℝ × ℝ) {x} (hx : 0 < disc g x) :
    offset g x + curv g x.1 * (offset g x)^2 / 2 = x.2 := by
  have h : √(disc g x) ^ 2 = 1 + 2 * curv g x.1 * x.2 := Real.sq_sqrt hx.le
  unfold offset
  field_simp
  linear_combination -x.2 * h

theorem offset_dy (hg : Regular g) {x} (hx : 0 < disc g x) :
    (1 + curv g x.1 * offset g x) * fderiv ℝ (offset g) x (0,1) = 1 := by
  let c := curv g x.1
  let u (t : ℝ) := x + t • ((0,1) : ℝ × ℝ)
  have h₁ := Action.line_comp x (0,1) ((offset_smooth hg hx).differentiableAt (by simp))
  have h₂ := h₁.fun_add (((h₁.pow 2).const_mul c).div_const 2)
  have he : (fun t ↦ x.2 + t) =ᶠ[𝓝 (0:ℝ)]
      (fun t ↦ offset g (u t) + c * (offset g (u t)) ^ 2 / 2) := by
    have hc : Continuous (fun t ↦ disc g (u t)) :=
      (disc_smooth hg).continuous.comp (by unfold u; fun_prop)
    have hp : 0 < disc g (u 0) := by simpa only [u, zero_smul, add_zero] using hx
    filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds hp)] with t ht
    simpa [u, c] using (offset_identity g (x := u t) ht).symm
  have hd := (h₂.congr_of_eventuallyEq he).unique ((hasDerivAt_id' (0:ℝ)).const_add x.2)
  simp [c] at hd
  linarith

theorem collar_diff (hg : Regular g) {x} (hx : 0 < disc g x) (v : ℝ × ℝ) :
    fderiv ℝ (collar g) x v =
      v.1 • deriv g x.1 + (fderiv ℝ (offset g) x v • normal g x.1 +
        offset g x • v.1 • deriv (normal g) x.1) := by
  have hd (f : ℝ → ℝ × ℝ) (hf : Differentiable ℝ f) :
      HasDerivAt (fun t : ℝ ↦ f (x + t • v).1) (v.1 • deriv f x.1) 0 := by
    have h : HasDerivAt f (deriv f x.1) (x.1 + (0:ℝ) • v.1) := by
      simpa using (hf x.1).hasDerivAt
    exact h.scomp 0 (Action.line x.1 v.1)
  have h₁ := Action.line_comp x v ((offset_smooth hg hx).differentiableAt (by simp))
  have h₂ := (hd g (hg.smooth.differentiable (by simp))).fun_add
    (h₁.smul (hd _ ((normal_smooth hg).differentiable (by simp))))
  apply (Action.line_comp x v ((collar_smooth hg hx).differentiableAt (by simp))).unique
  simpa [collar, Pi.smul_apply, add_comm] using! h₂

theorem collar_area (hg : Regular g) {x} (hx : 0 < disc g x) :
    cross (fderiv ℝ (collar g) x (1,0)) (fderiv ℝ (collar g) x (0,1)) = 1 := by
  rw [collar_diff hg hx, collar_diff hg hx]
  have he := offset_dy hg hx
  have hn := normal_cross hg x.1
  simp only [cross, curv, one_smul, zero_smul, smul_zero, add_zero, zero_add,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hn he ⊢
  linear_combination he + fderiv ℝ (offset g) x (0,1) * hn

theorem linear_expand (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :
    A v = v.1 • A (1,0) + v.2 • A (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem area_invertible {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (h : cross (A (1,0)) (A (0,1)) = 1) : Function.Bijective A := by
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change A v = 0 at hv
    rw [linear_expand] at hv
    have h₁ := congrArg Prod.fst hv
    have h₂ := congrArg Prod.snd hv
    simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h₁ h₂ h
    refine Prod.ext ?_ ?_
    · change v.1 = 0
      linear_combination (A (0,1)).2 * h₁ - (A (0,1)).1 * h₂ - v.1 * h
    · change v.2 = 0
      linear_combination (A (1,0)).1 * h₂ - (A (1,0)).2 * h₁ - v.2 * h
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem local_inverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {F : Y → Y} {x : Y}
    (hf : ContDiffAt ℝ ∞ F x) (hi : Function.Bijective (fderiv ℝ F x)) :
    ∃ G : Y → Y, ContDiffAt ℝ ∞ G (F x) ∧ (∀ᶠ u in 𝓝 x, G (F u) = u) ∧
      (∀ᶠ v in 𝓝 (F x), F (G v) = v) := by
  let A := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hi)
  have h : HasStrictFDerivAt F A.toContinuousLinearMap x :=
    hf.hasStrictFDerivAt (by simp)
  refine ⟨h.localInverse F A x, ?_, h.eventually_left_inverse, h.eventually_right_inverse⟩
  exact hf.to_localInverse h.hasFDerivAt (by simp)

def goodPair (g : ℝ → ℝ × ℝ) (δ : ℝ) (x y : ℝ × ℝ) : Prop :=
  0 < disc g x ∧ (collar g x = collar g y → x.2 = y.2 ∧ Circle.exp x.1 = Circle.exp y.1) ∧
    (x.2 = y.2 → dist (xy.symm (collar g x) - xy.symm (collar g y))
      (xy.symm (g x.1) - xy.symm (g y.1)) ≤ δ * ‖xy.symm (collar g x) - xy.symm (collar g y)‖)

theorem near_diagonal (hg : Regular g) (t : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((t,0),(t,0)), goodPair g δ p.1 p.2 := by
  let x := (t,(0:ℝ))
  have hx : 0 < disc g x := by simp [x,disc]
  have hs := collar_smooth hg hx
  have hi := area_invertible (collar_area hg hx)
  obtain ⟨G,_,he,_⟩ := local_inverse hs hi
  let P := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
  let L := xy.symm.toContinuousLinearMap
  let A := L.comp (fderiv ℝ (collar g) x)
  have hA : HasStrictFDerivAt (L ∘ collar g) A x :=
    L.hasStrictFDerivAt.comp _ (hs.hasStrictFDerivAt (by simp))
  have hAP : HasStrictFDerivAt ((L ∘ collar g) ∘ P) (A.comp P) x :=
    HasStrictFDerivAt.comp (f := P) x (by exact hA) P.hasStrictFDerivAt
  have hi' : IsInducing A := by
    let e := (LinearEquiv.ofBijective (fderiv ℝ (collar g) x).toLinearMap hi).toContinuousLinearEquiv
    exact (e.trans xy.symm).toHomeomorph.isInducing
  have hsmall := ((hA.sub hAP).isLittleO.trans_isBigO (hA.isTheta_sub hi').2).bound hd
  have hdisc := (disc_smooth hg).continuous.tendsto x
  have hfst := continuous_fst.tendsto (x,x)
  have hsnd := continuous_snd.tendsto (x,x)
  filter_upwards [hfst.eventually (hdisc.eventually (lt_mem_nhds hx)), hsmall,
    hfst.eventually he, hsnd.eventually he] with p hp hh h₁ h₂
  refine ⟨hp, fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := h₁.symm.trans ((congrArg G h).trans h₂)
    exact ⟨congrArg Prod.snd heq, congrArg Circle.exp (congrArg Prod.fst heq)⟩
  · have heq : P (p.1 - p.2) = p.1 - p.2 := by ext <;> simp [P,h]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, heq,
      sub_self, sub_zero, Pi.sub_apply, Function.comp_apply] at hh
    rw [dist_eq_norm]
    rw [show P p.1 = (p.1.1,0) from rfl, show P p.2 = (p.2.1,0) from rfl,
      base_eq, base_eq] at hh
    rw [show L (collar g p.1) - L (g p.1.1) - (L (collar g p.2) - L (g p.2.1)) =
      L (collar g p.1) - L (collar g p.2) - (L (g p.1.1) - L (g p.2.1)) by abel] at hh
    exact hh

theorem periodic_same {Y : Type} {f : ℝ → Y} (h : Function.Periodic f (2 * π))
    {s t : ℝ} (he : Circle.exp s = Circle.exp t) : f s = f t := by
  obtain ⟨n,rfl⟩ := Circle.exp_eq_exp.mp he
  simpa [zsmul_eq_mul] using h.zsmul n t

theorem goodPair_congr (hg : Regular g) {δ : ℝ} {x y x' y' : ℝ × ℝ}
    (hx : Circle.exp x.1 = Circle.exp x'.1) (hy : Circle.exp y.1 = Circle.exp y'.1)
    (hs : x.2 = x'.2) (ht : y.2 = y'.2) (h : goodPair g δ x' y') : goodPair g δ x y := by
  have hc (a b : ℝ × ℝ) (he : Circle.exp a.1 = Circle.exp b.1) (hf : a.2 = b.2) :
      collar g a = collar g b := by
    have hh := periodic_same (collar_period hg b.2) he
    exact (show collar g a = collar g (a.1,b.2) by rw [← hf]).trans hh
  have hd : disc g x = disc g x' := by
    have hp : Function.Periodic (curv g) (2 * π) := by
      intro z
      simp only [curv, periodic_deriv (normal_period hg)
        ((normal_smooth hg).differentiable (by simp)) z, normal_period hg z]
    unfold disc
    rw [hs, periodic_same hp hx]
  unfold goodPair
  rw [hd, hc _ _ hx hs, hc _ _ hy ht, hs, ht, periodic_same hg.periodic hx,
    periodic_same hg.periodic hy, hx, hy]
  exact h

theorem good_near (hg : Regular g) (s t : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((s,0),(t,0)), goodPair g δ p.1 p.2 := by
  by_cases he : g s = g t
  · let f (p : (ℝ × ℝ) × ℝ × ℝ) := (p.1, (p.2.1 - t + s, p.2.2))
    have hf : Tendsto f (𝓝 ((s,0),(t,0))) (𝓝 ((s,0),(s,0))) := by
      have hc : Continuous f := by unfold f; fun_prop
      simpa [f] using hc.tendsto ((s,0),(t,0))
    filter_upwards [hf.eventually (near_diagonal hg s hd)] with p hp
    apply goodPair_congr (x := p.1) (y := p.2) (x' := (f p).1) (y' := (f p).2) hg rfl _ rfl rfl hp
    simp [f, Circle.exp_add, Circle.exp_sub, hg.inject s t he]
  · let F (p : (ℝ × ℝ) × ℝ × ℝ) := xy.symm (collar g p.1) - xy.symm (collar g p.2)
    let G (p : (ℝ × ℝ) × ℝ × ℝ) := xy.symm (g p.1.1) - xy.symm (g p.2.1)
    let x := ((s,(0:ℝ)),(t,(0:ℝ)))
    have h₁ : 0 < disc g x.1 := by simp [x,disc]
    have h₂ : 0 < disc g x.2 := by simp [x,disc]
    have hf : ContinuousAt F x :=
      (xy.symm.continuousAt.comp ((collar_smooth hg h₁).continuousAt.comp
        continuousAt_fst)).sub (xy.symm.continuousAt.comp
          ((collar_smooth hg h₂).continuousAt.comp continuousAt_snd))
    have hgc := hg.smooth.continuous
    have hc : Continuous G := by unfold G; fun_prop
    have hh : F x = G x := by simp [F,G,x,base_eq]
    have hn : F x ≠ 0 := by rw [hh]; exact sub_ne_zero.mpr (fun hh ↦ he (xy.symm.injective hh))
    have hlt : dist (F x) (G x) < δ * ‖F x‖ := by
      rw [← hh, dist_self]
      exact mul_pos hd (norm_pos_iff.mpr hn)
    have hl := (hf.dist hc.continuousAt).eventually_lt
      (continuousAt_const.mul hf.norm) hlt
    have hdc := ((disc_smooth hg).continuous.comp continuous_fst).tendsto x
    filter_upwards [hdc.eventually (lt_mem_nhds h₁), hl, hf.tendsto.eventually_ne hn]
      with p hp hle hne
    exact ⟨hp, fun h ↦ (hne (by simp [F,h])).elim, fun _ ↦ hle.le⟩

theorem width (hg : Regular g) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x y : ℝ × ℝ, |x.2| < b → |y.2| < b → goodPair g δ x y := by
  let K := Icc (0:ℝ) (2 * π)
  let W := {p : (ℝ × ℝ) × ℝ × ℝ | goodPair g δ (p.1.1, p.2.1) (p.1.2,p.2.2)}
  have hs : (K ×ˢ K) ×ˢ {(0 : ℝ × ℝ)} ⊆ interior W := by
    rintro ⟨p, q⟩ ⟨_,hq⟩
    have hq' : q = 0 := hq
    subst q
    let f (z : (ℝ × ℝ) × ℝ × ℝ) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
    have hf : Continuous f := by unfold f; fun_prop
    exact mem_interior_iff_mem_nhds.mpr
      ((hf.tendsto (p,0)).eventually (good_near hg p.1 p.2 hd))
  obtain ⟨U,V,_,hv,hu,h₀,ht⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) isCompact_singleton isOpen_interior hs
  obtain ⟨b,hb,hV⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h₀ (mem_singleton _)))
  refine ⟨b,hb,?_⟩
  intro x y hx hy
  obtain ⟨s,hs,he⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) x.1 0
  obtain ⟨t,ht',he'⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) y.1 0
  rw [zero_add] at hs ht'
  apply goodPair_congr (x' := (s,x.2)) (y' := (t,y.2)) hg he he' rfl rfl
  have hh : (x.2,y.2) ∈ V := hV (by simpa [Metric.mem_ball, Prod.norm_def, Real.norm_eq_abs] using And.intro hx hy)
  exact (show ((s,t),(x.2,y.2)) ∈ W from interior_subset (@ht ((s,t),(x.2,y.2))
    ⟨hu ⟨Ico_subset_Icc_self hs, Ico_subset_Icc_self ht'⟩, hh⟩))

def strip (b : ℝ) := {z : ℝ × ℝ | |z.2| < b}

theorem strip_open (b : ℝ) : IsOpen (strip b) := isOpen_lt (by fun_prop) continuous_const

theorem strip_connected (b : ℝ) : IsPreconnected (strip b) := by
  have h : strip b = (Set.univ : Set ℝ) ×ˢ Ioo (-b) b := by
    ext x
    simp [strip, abs_lt]
  rw [h]
  exact isPreconnected_univ.prod isPreconnected_Ioo

structure Tube (F : ℝ × ℝ → ℝ × ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  periodic : ∀ h, Function.Periodic (fun t ↦ F (t,h)) (2*π)
  smooth : ∀ x ∈ strip b, ContDiffAt ℝ ∞ F x
  area : ∀ x ∈ strip b, cross (fderiv ℝ F x (1,0)) (fderiv ℝ F x (0,1)) = 1
  inj : ∀ x ∈ strip b, ∀ y ∈ strip b, F x = F y →
    x.2 = y.2 ∧ Circle.exp x.1 = Circle.exp y.1

variable {F : ℝ × ℝ → ℝ × ℝ} {a b : ℝ}

def band (F : ℝ × ℝ → ℝ × ℝ) (a : ℝ) := F '' {x | |x.2| ≤ a}
def coord (F : ℝ × ℝ → ℝ × ℝ) (b : ℝ) := Function.invFunOn F (strip b)
def height (F : ℝ × ℝ → ℝ × ℝ) (b : ℝ) (p : ℝ × ℝ) := (coord F b p).2

theorem Tube.band_compact (h : Tube F b) (hab : a < b) : IsCompact (band F a) := by
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (-a) a
  have hcon : ContinuousOn F K := fun x hx ↦
    (h.smooth _ ((abs_le.mpr hx.2).trans_lt hab)).continuousAt.continuousWithinAt
  have he : band F a = F '' K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht,he⟩ := (h.periodic x.2).exists_mem_Ico (by positivity) x.1 0
      rw [zero_add] at ht
      exact ⟨(t,x.2), ⟨Ico_subset_Icc_self ht, abs_le.mp hx⟩, he.symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,abs_le.mpr hx.2,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcon

theorem Tube.choice (h : Tube F b) {x : ℝ × ℝ} (hx : x ∈ strip b) :
    coord F b (F x) ∈ strip b ∧ F (coord F b (F x)) = F x ∧
      height F b (F x) = x.2 ∧ Circle.exp (coord F b (F x)).1 = Circle.exp x.1 := by
  have he : ∃ y ∈ strip b, F y = F x := ⟨x,hx,rfl⟩
  have hm : coord F b (F x) ∈ strip b := Function.invFunOn_mem he
  have hv : F (coord F b (F x)) = F x := Function.invFunOn_eq he
  exact ⟨hm,hv,h.inj _ hm _ hx hv⟩

theorem Tube.inverse (h : Tube F b) {x} (hx : x ∈ strip b) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ G (F x) ∧ G (F x) = x ∧
      ∀ᶠ z in 𝓝 (F x), G z ∈ strip b ∧ F (G z) = z := by
  obtain ⟨G,hg,hl,hr⟩ := local_inverse (h.smooth _ hx) (area_invertible (h.area _ hx))
  have he := hl.self_of_nhds
  exact ⟨G,hg,he, (hg.continuousAt.tendsto.eventually
    ((strip_open b).eventually_mem (he.symm ▸ hx : G (F x) ∈ strip b))).and hr⟩

theorem Tube.height_smooth (h : Tube F b) {x} (hx : x ∈ strip b) :
    ContDiffAt ℝ ∞ (height F b) (F x) := by
  obtain ⟨G,hg,_,he⟩ := h.inverse hx
  apply hg.snd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact (congrArg (height F b) hz.2.symm).trans (h.choice hz.1).2.2.1

def ramp (a : ℝ) (t : ℝ) := smoothTransition ((t + a) / (2*a))

theorem ramp_smooth (a : ℝ) : ContDiff ℝ ∞ (ramp a) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact h.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ (t+a) / (2*a)))

theorem ramp_left (ha : 0 < a) {t : ℝ} (ht : t ≤ -a) : ramp a t = 0 :=
  smoothTransition.zero_of_nonpos ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem ramp_right (ha : 0 < a) {t : ℝ} (ht : a ≤ t) : ramp a t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))

def potential (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) := ramp a ∘ height F b

open scoped Classical

def field (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) (x : ℝ × ℝ) :=
  if x ∈ F '' strip b then fderiv ℝ (potential F a b) x else 0

theorem Tube.field_eq (h : Tube F b) {x} (hx : x ∈ strip b) :
    field F a b =ᶠ[𝓝 (F x)] fderiv ℝ (potential F a b) := by
  obtain ⟨G,_,_,he⟩ := h.inverse hx
  filter_upwards [he] with y hy
  exact if_pos (show y ∈ F '' strip b from ⟨G y,hy⟩)

theorem Tube.field_zero (h : Tube F b) (ha : 0 < a) {y} (hy : y ∉ band F a) :
    field F a b y = 0 := by
  by_cases he : y ∈ F '' strip b
  · rw [field, if_pos he]
    obtain ⟨x,hx,rfl⟩ := he
    have hh : a < |x.2| := lt_of_not_ge (fun hh ↦ hy ⟨x,hh,rfl⟩)
    have hg := (h.height_smooth hx).continuousAt.tendsto
    rw [(h.choice hx).2.2.1] at hg
    rcases lt_abs.mp hh with hh|hh
    · have heq : potential F a b =ᶠ[𝓝 (F x)] fun _ ↦ 1 :=
        (hg.eventually (lt_mem_nhds hh)).mono (fun _ hz ↦ ramp_right ha hz.le)
      rw [heq.fderiv_eq, fderiv_const_apply]
    · have heq : potential F a b =ᶠ[𝓝 (F x)] fun _ ↦ 0 :=
        (hg.eventually (gt_mem_nhds (show x.2 < -a by linarith))).mono
          (fun _ hz ↦ ramp_left ha hz.le)
      rw [heq.fderiv_eq, fderiv_const_apply]
  · exact if_neg he

theorem Tube.local_potential (h : Tube F b) (ha : 0 < a) (hab : a < b) (y : ℝ × ℝ) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ G y ∧ field F a b =ᶠ[𝓝 y] fderiv ℝ G := by
  by_cases hy : y ∈ band F a
  · obtain ⟨x,hx,rfl⟩ := hy
    have hx' : x ∈ strip b := lt_of_le_of_lt hx hab
    exact ⟨potential F a b, (ramp_smooth a).contDiffAt.comp _
      (h.height_smooth hx'), h.field_eq hx'⟩
  · refine ⟨fun _ ↦ 0, contDiffAt_const, ?_⟩
    filter_upwards [(h.band_compact hab).isClosed.isOpen_compl.mem_nhds hy] with p hp
    rw [h.field_zero ha hp, fderiv_const_apply]

theorem primitive {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Y → Y →L[ℝ] ℝ} (h : ∀ y, ∃ G : Y → ℝ, ContDiffAt ℝ ∞ G y ∧
      A =ᶠ[𝓝 y] fderiv ℝ G) :
    ∃ f : Y → ℝ, ContDiff ℝ ∞ f ∧ fderiv ℝ f = A := by
  have hh : ContDiff ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    obtain ⟨G,hg,he⟩ := h y
    exact (hg.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).congr_of_eventuallyEq he
  have hsym (y : Y) (_hy : y ∈ (univ : Set Y)) (v w : Y) :
      fderiv ℝ A y v w = fderiv ℝ A y w v := by
    obtain ⟨G,hg,he⟩ := h y
    rw [he.fderiv_eq]
    exact hg.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide) _ _
  obtain ⟨f,hf⟩ := (convex_univ (𝕜 := ℝ) (E := Y)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hh.differentiable (by simp)).differentiableOn hsym
  have he : fderiv ℝ f = A := funext fun y ↦ (hf y (mem_univ y)).fderiv
  refine ⟨f,contDiff_infty_iff_fderiv.mpr ⟨?_, he.symm ▸ hh⟩,he⟩
  exact fun y ↦ (hf y (mem_univ y)).differentiableAt

theorem Tube.energy (h : Tube F b) (ha : 0 < a) (hab : a < b) :
    ∃ E : ℝ × ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ x ∈ strip b, E (F x) = ramp a x.2) ∧
      ∀ y ∉ band F a, fderiv ℝ E y = 0 := by
  obtain ⟨f,hf,he⟩ := primitive (h.local_potential ha hab)
  let w := ((0:ℝ), (0:ℝ))
  let E y := f y - (f (F w) - ramp a w.2)
  have hs : ContDiff ℝ ∞ E := hf.sub contDiff_const
  have hd (y) : fderiv ℝ E y = field F a b y := by
    unfold E
    rw [fderiv_sub_const, he]
  refine ⟨E,hs,?_,fun y hy ↦ (hd y).trans (h.field_zero ha hy)⟩
  let G := E ∘ F
  let H := ramp a ∘ Prod.snd (α := ℝ)
  have hg (x) (hx : x ∈ strip b) := (h.smooth x hx).differentiableAt (by simp)
  have hG : DifferentiableOn ℝ G (strip b) :=
    fun x hx ↦ (((hs.differentiable (by simp)) _).comp x (hg x hx)).differentiableWithinAt
  have hH : Differentiable ℝ H := ((ramp_smooth a).comp contDiff_snd).differentiable (by simp)
  have hder (x) (hx : x ∈ strip b) : fderiv ℝ G x = fderiv ℝ H x := by
    have hc : H =ᶠ[𝓝 x] potential F a b ∘ F := by
      filter_upwards [(strip_open b).mem_nhds hx] with y hy
      exact congrArg (ramp a) (h.choice hy).2.2.1.symm
    have hh : DifferentiableAt ℝ (potential F a b) (F x) :=
      ((ramp_smooth a).contDiffAt.comp _ (h.height_smooth hx)).differentiableAt (by simp)
    rw [hc.fderiv_eq, fderiv_comp x hh (hg x hx)]
    unfold G
    rw [fderiv_comp x (hs.differentiable (by simp) _) (hg x hx), hd,
      (h.field_eq hx).self_of_nhds]
  have herm := (strip_open b).eqOn_of_fderiv_eq (strip_connected b) hG
    hH.differentiableOn hder (show w ∈ strip b by simpa [strip,w] using h.pos)
      (show G w = H w by simp [G,H,E])
  exact fun x hx ↦ herm hx

theorem ramp_deriv (ha : 0 < a) {t : ℝ} (ht : |t| < a) : 0 < deriv (ramp a) t := by
  let u := (t+a)/(2*a)
  have hu : 0 < u := div_pos (by linarith [abs_lt.mp ht]) (by positivity)
  have hv : 0 < 1-u := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [abs_lt.mp ht]))
  have hd (s : ℝ) : HasDerivAt expNegInvGlue (s⁻¹^2 * expNegInvGlue s) s := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s
  have h₁ := hd u
  have h₂ := (hd (1-u)).comp u ((hasDerivAt_id' u).const_sub 1)
  have h₃ := h₁.div (h₁.fun_add h₂) (smoothTransition.pos_denom u).ne'
  have hp : 0 < deriv smoothTransition u := by
    change 0 < deriv (expNegInvGlue / (fun x ↦ expNegInvGlue x + expNegInvGlue (1-x))) u
    simp only [Function.comp_def] at h₃
    rw [h₃.deriv]
    have hp₁ := expNegInvGlue.pos_of_pos hu
    have hp₂ := expNegInvGlue.pos_of_pos hv
    apply div_pos _ (by positivity)
    ring_nf
    positivity
  have g : HasDerivAt smoothTransition (deriv smoothTransition u) u :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
  have hh := g.comp t (((hasDerivAt_id' t).add_const a).div_const (2*a))
  change 0 < deriv (smoothTransition ∘ (fun x ↦ (x+a)/(2*a))) t
  rw [hh.deriv]
  positivity

theorem ramp_mono (ha : 0 < a) : StrictMonoOn (ramp a) (Ioo (-a) a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (ramp_smooth a).continuous.continuousOn
  intro t ht
  exact ramp_deriv ha (abs_lt.mpr (show t ∈ Ioo (-a) a from interior_subset ht))

theorem deriv_plateau {f : ℝ → ℝ} {x : ℝ} (hh : IsMaxOn f univ x ∨ IsMinOn f univ x) :
    deriv f x = 0 := by
  rcases hh with h|h
  · exact (h.isLocalMax univ_mem).deriv_eq_zero
  · exact (h.isLocalMin univ_mem).deriv_eq_zero

theorem ramp_flat (ha : 0 < a) {t : ℝ} (ht : a ≤ |t|) : deriv (ramp a) t = 0 := by
  apply deriv_plateau
  rcases le_abs.mp ht with h|h
  · left
    intro y _
    rw [ramp_right ha h]
    exact smoothTransition.le_one _
  · right
    intro y _
    rw [ramp_left ha (by linarith)]
    exact smoothTransition.nonneg _

structure Energy (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) (E : ℝ × ℝ → ℝ) : Prop where
  tube : Tube F b
  pos : 0 < a
  lt : a < b
  smooth : ContDiff ℝ ∞ E
  onBand : ∀ x ∈ strip b, E (F x) = ramp a x.2
  flat : ∀ y ∉ band F a, fderiv ℝ E y = 0

variable {E : ℝ × ℝ → ℝ}

theorem Energy.dichotomy (h : Energy F a b E) (z : ℝ × ℝ) :
    z ∈ F '' strip a ∨ E z = 0 ∨ E z = 1 := by
  let U := {y | y ∈ F '' strip a ∨ E y = 0 ∨ E y = 1}
  have hu (x) (hx : x ∈ strip b) : F x ∈ U := by
    by_cases hh : |x.2| < a
    · exact Or.inl ⟨x,hh,rfl⟩
    · right
      rw [h.onBand x hx]
      rcases le_abs.mp (le_of_not_gt hh) with hh|hh
      · exact Or.inr (ramp_right h.pos hh)
      · exact Or.inl (ramp_left h.pos (by linarith))
  have hin : band F a ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu x (lt_of_le_of_lt hx h.lt)
  have hcl : IsClosed U := by
    have heq : U = band F a ∪ E ⁻¹' ({0,1} : Set ℝ) := by
      ext x
      constructor
      · rintro (⟨p,hp,rfl⟩|hh)
        · exact Or.inl ⟨p, (show |p.2| < a from hp).le,rfl⟩
        · exact Or.inr hh
      · rintro (hx|hx)
        · exact hin hx
        · exact Or.inr hx
    rw [heq]
    exact (h.tube.band_compact h.lt).isClosed.union
      (((finite_singleton (1:ℝ)).insert 0).isClosed.preimage h.smooth.continuous)
  have hop : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hh : x ∈ band F a
    · obtain ⟨p,hp,rfl⟩ := hh
      obtain ⟨G,_,_,hv⟩ := h.tube.inverse (x := p) (lt_of_le_of_lt hp h.lt)
      filter_upwards [hv] with y hy
      rw [← hy.2]
      exact hu _ hy.1
    · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
        ((h.tube.band_compact h.lt).isClosed.isOpen_compl.mem_nhds hh)
      have hz : EqOn (fderiv ℝ E) 0 (Metric.ball x r) := fun y hy ↦ h.flat y (hs hy)
      have he : E x = 0 ∨ E x = 1 := Or.resolve_left hx (by
        rintro ⟨p,hp,rfl⟩; exact hh ⟨p,(show |p.2| < a from hp).le,rfl⟩)
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      right
      rw [Metric.isOpen_ball.is_const_of_fderiv_eq_zero
        (convex_ball x r).isPreconnected
        (h.smooth.differentiable (by simp)).differentiableOn hz hy (Metric.mem_ball_self hr)]
      exact he
  have hne : U.Nonempty := ⟨F (0,0), hu _ (by simpa [strip] using h.tube.pos)⟩
  exact (show z ∈ U by rw [(show IsClopen U from ⟨hcl,hop⟩).eq_univ hne]; trivial)

theorem Energy.bounds (h : Energy F a b E) (z) : E z ∈ Icc (0:ℝ) 1 := by
  rcases h.dichotomy z with ⟨p,hp,rfl⟩|h₁|h₁
  · rw [h.onBand _ (lt_trans hp h.lt)]
    exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  · simp [h₁]
  · simp [h₁]

theorem ramp_between (ha : 0 < a) {t : ℝ} (ht : |t| < a) :
    ramp a t ∈ Ioo (0:ℝ) 1 := by
  have hh := abs_lt.mp ht
  exact ⟨smoothTransition.pos_of_pos (div_pos (by linarith) (by positivity)),
    smoothTransition.lt_one_of_lt_one ((div_lt_one (by positivity)).mpr (by linarith))⟩

theorem Energy.level (h : Energy F a b E) {p : ℝ × ℝ} (hp : p ∈ strip a)
    {y} (he : E y = E (F p)) : ∃ s, y = F (s,p.2) := by
  rw [h.onBand p (lt_trans hp h.lt)] at he
  have hh := ramp_between h.pos hp
  rcases h.dichotomy y with ⟨q,hq,rfl⟩|h₀|h₁
  · rw [h.onBand q (lt_trans hq h.lt)] at he
    have h₂ := (ramp_mono h.pos).injOn (abs_lt.mp hq) (abs_lt.mp hp) he
    exact ⟨q.1, by rw [← h₂]⟩
  · exact (ne_of_lt hh.1 (h₀.symm.trans he)).elim
  · exact (ne_of_lt hh.2 (he.symm.trans h₁)).elim

theorem Energy.support (h : Energy F a b E)
    (hr : ∀ t : ℝ, (F (t,0)).1 < (F (0,-a)).1) :
    ∃ R : ℝ, 0 < R ∧ band F a ⊆ Metric.closedBall 0 R ∧ ∀ z, R < ‖z‖ → E z = 0 := by
  obtain ⟨r, hr'⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (h.tube.band_compact h.lt).isBounded
  let p := F (0,-a)
  let R := max r |p.1| + 1
  have hR : 0 < R := by unfold R; positivity
  have hb : band F a ⊆ Metric.closedBall 0 R :=
    hr'.trans (Metric.closedBall_subset_closedBall (by unfold R; linarith [le_max_left r |p.1|]))
  have hf (y) (hy : R < ‖y‖) : E y = 0 ∨ E y = 1 := by
    apply (h.dichotomy y).resolve_left
    rintro ⟨w,hw,rfl⟩
    have hh := hb (show F w ∈ band F a from
      ⟨w, (show |w.2| < a from hw).le, rfl⟩)
    exact (not_le.mpr hy) (by simpa using hh)
  refine ⟨R,hR,hb,?_⟩
  intro z hz
  let q := (‖z‖, (0:ℝ))
  have hq : E q = 0 := by
    rcases hf q (by rw [show ‖q‖ = ‖z‖ by unfold q; rw [Prod.norm_def, norm_zero, Real.norm_of_nonneg (norm_nonneg _), max_eq_left (norm_nonneg _)]]; exact hz) with he|he
    · exact he
    have hp : E p = 0 := (h.onBand _ (show ((0:ℝ),-a) ∈ strip b by
      simpa [strip, abs_of_pos h.pos] using h.lt)).trans (ramp_left h.pos le_rfl)
    let K := {w : ℝ × ℝ | p.1 ≤ w.1}
    have hh : IsPreconnected K := (convex_halfSpace_ge
      (LinearMap.fst ℝ ℝ ℝ).isLinear p.1).isPreconnected
    have hq' : q ∈ K := by
      change p.1 ≤ ‖z‖
      unfold R at hz
      linarith [le_abs_self p.1, le_max_right r |p.1|]
    have hm : ((0:ℝ), (0:ℝ)) ∈ strip a := by simpa [strip] using h.pos
    have hl := h.bounds (F (0,0))
    obtain ⟨w,hw,hw'⟩ := hh.intermediate_value (show p ∈ K from le_refl p.1) hq'
      h.smooth.continuous.continuousOn (show E (F (0,0)) ∈ Icc (E p) (E q) by rw [hp,he]; exact hl)
    obtain ⟨s, rfl⟩ := h.level hm hw'
    exact (not_lt_of_ge hw (hr s)).elim
  rcases hf z hz with he|he
  · exact he
  have hs : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_prod]
  have hq' : q ∈ Metric.sphere 0 ‖z‖ := by
    unfold q
    rw [Metric.mem_sphere, dist_zero_right, Prod.norm_def, norm_zero,
      Real.norm_of_nonneg (norm_nonneg z), max_eq_left (norm_nonneg _)]
  have hz' : z ∈ Metric.sphere 0 ‖z‖ := by simp
  obtain ⟨w,hw,hw'⟩ := (isPreconnected_sphere hs _ _).intermediate_value hq' hz'
    h.smooth.continuous.continuousOn (show (1/2:ℝ) ∈ Icc (E q) (E z) by rw [hq,he]; norm_num)
  rw [Metric.mem_sphere, dist_zero_right] at hw
  rcases hf w (by linarith) with h|h <;> linarith

def slide (a : ℝ) (p : ℝ × ℝ × ℝ) := (p.2.1 + p.1 * deriv (ramp a) p.2.2, p.2.2)

def flow (F : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  if p.2 ∈ F '' strip b then F (slide a (p.1,coord F b p.2)) else p.2

theorem slide_smooth (a : ℝ) : ContDiff ℝ ∞ (slide a) := by
  have hh := smooth_deriv (ramp_smooth a)
  unfold slide
  fun_prop

theorem Tube.flow_band (h : Tube F b) {x} (hx : x ∈ strip b) (t : ℝ) :
    flow F a b (t,F x) = F (slide a (t,x)) := by
  rw [flow, if_pos (show F x ∈ F '' strip b from ⟨x,hx,rfl⟩)]
  have hh : (coord F b (F x)).2 = x.2 := (h.choice hx).2.2.1
  simp only [slide,hh]
  apply periodic_same (h.periodic x.2)
  rw [Circle.exp_add,Circle.exp_add,(h.choice hx).2.2.2]

theorem Energy.flow_constant (h : Energy F a b E) {p : ℝ × ℝ × ℝ}
    (hp : p.2 ∉ F '' strip a) : flow F a b p = p.2 := by
  obtain ⟨t,y⟩ := p
  by_cases hx : y ∈ F '' strip b
  · obtain ⟨x,hx,rfl⟩ := hx
    have hh : a ≤ |x.2| := le_of_not_gt (fun he ↦ hp ⟨x,he,rfl⟩)
    rw [h.tube.flow_band hx]
    simp [slide, ramp_flat h.pos hh]
  · exact if_neg hx

theorem Energy.flow_off (h : Energy F a b E) {p : ℝ × ℝ × ℝ}
    (hp : p.2 ∉ band F a) : flow F a b =ᶠ[𝓝 p] Prod.snd := by
  have ho := (h.tube.band_compact h.lt).isClosed.isOpen_compl
  filter_upwards [(continuous_snd.tendsto p) (ho.mem_nhds hp)] with v hv
  apply h.flow_constant
  rintro ⟨x,hx,he⟩
  exact hv ⟨x,(show |x.2| < a from hx).le,he⟩

theorem Energy.flow_smooth (h : Energy F a b E) : ContDiff ℝ ∞ (flow F a b) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  by_cases hy : y ∈ band F a
  · obtain ⟨x,hx,rfl⟩ := hy
    have hx' : x ∈ strip b := lt_of_le_of_lt hx h.lt
    obtain ⟨G,hg,he,hl⟩ := h.tube.inverse hx'
    let L (p : ℝ × ℝ × ℝ) := (p.1,G p.2)
    have hL : ContDiffAt ℝ ∞ L (t,F x) := contDiffAt_fst.prodMk (hg.comp (t,F x) contDiffAt_snd)
    have hs : slide a (L (t,F x)) ∈ strip b := by
      unfold L
      simp only [he]
      exact hx'
    have hc := (h.tube.smooth _ hs).comp (t,F x) ((slide_smooth a).contDiffAt.comp (t,F x) hL)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto (t,F x)).eventually hl] with p hp
    exact (congrArg (fun z ↦ flow F a b (p.1,z)) hp.2.symm).trans (h.tube.flow_band hp.1 p.1)
  · exact contDiffAt_snd.congr_of_eventuallyEq (h.flow_off hy)

theorem Energy.flow_zero (h : Energy F a b E) (p : ℝ × ℝ) : flow F a b (0,p) = p := by
  by_cases hp : p ∈ F '' strip a
  · obtain ⟨x,hx,rfl⟩ := hp
    rw [h.tube.flow_band (x := x) (lt_trans hx h.lt)]
    simp [slide]
  exact h.flow_constant hp

theorem Energy.flow_energy (h : Energy F a b E) (p : ℝ × ℝ × ℝ) :
    E (flow F a b p) = E p.2 := by
  obtain ⟨t,y⟩ := p
  by_cases hy : y ∈ F '' strip a
  · obtain ⟨x,hx,rfl⟩ := hy
    have hx' : x ∈ strip b := lt_trans hx h.lt
    rw [h.tube.flow_band hx', h.onBand _ (show slide a (t,x) ∈ strip b from hx'),
      h.onBand x hx']
    rfl
  rw [h.flow_constant hy]

theorem Energy.flow_add (h : Energy F a b E) (t s : ℝ) (y : ℝ × ℝ) :
    flow F a b (t,flow F a b (s,y)) = flow F a b (t+s,y) := by
  by_cases hy : y ∈ F '' strip a
  · obtain ⟨x,hx,rfl⟩ := hy
    have hx' : x ∈ strip b := lt_trans hx h.lt
    rw [h.tube.flow_band hx', h.tube.flow_band (show slide a (s,x) ∈ strip b from hx'),
      h.tube.flow_band hx']
    unfold slide
    dsimp
    congr 2
    ring
  · have hh (u : ℝ) : flow F a b (u,y) = y := h.flow_constant hy
    rw [hh,hh,hh]

theorem chain {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ → Y} {v x : Y} {t : ℝ} {G : Y → Z}
    (hg : DifferentiableAt ℝ G x) (hf : HasDerivAt f v t) (hx : f t = x) :
    HasDerivAt (fun s ↦ G (f s)) (fderiv ℝ G x v) t := by
  subst x
  exact hg.hasFDerivAt.comp_hasDerivAt _ hf

theorem Tube.dflow (h : Energy F a b E) {x} (hx : x ∈ strip b) (t τ : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ (flow F a b) (t,F x) (τ,fderiv ℝ F x u) =
      fderiv ℝ F (slide a (t,x))
        (u.1 + (τ * deriv (ramp a) x.2 + t * (u.2 * deriv (deriv (ramp a)) x.2)), u.2) := by
  have hl := (Action.line t τ).prodMk
    (Action.line_comp x u ((h.tube.smooth x hx).differentiableAt (by simp)))
  have hd := chain (h.flow_smooth.differentiable (by simp) (t,F x)) hl (by simp)
  have hh : HasDerivAt (deriv (ramp a)) (deriv (deriv (ramp a)) x.2)
      (x.2 + (0:ℝ) • u.2) := by
    simpa using ((smooth_deriv (ramp_smooth a)).differentiable (by simp) x.2).hasDerivAt
  have hs := ((Action.line x.1 u.1).fun_add
    ((Action.line t τ).mul (hh.scomp 0 (Action.line x.2 u.2)))).prodMk (Action.line x.2 u.2)
  have hf := chain ((h.tube.smooth (slide a (t,x)) hx).differentiableAt (by simp)) hs
    (by simp [slide])
  have he : (fun s : ℝ ↦ F (slide a (t + s • τ,x + s • u))) =ᶠ[𝓝 0]
      (fun s ↦ flow F a b (t + s • τ,F (x + s • u))) := by
    have hc := (Action.line x u).continuousAt.tendsto
    simp only [zero_smul,add_zero] at hc
    filter_upwards [hc.eventually ((strip_open b).eventually_mem hx)] with s hs
    exact (h.tube.flow_band hs _).symm
  apply hd.unique
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  simpa [smul_eq_mul,slide] using! hf

theorem Tube.denergy (h : Energy F a b E) {x} (hx : x ∈ strip b) (u : ℝ × ℝ) :
    fderiv ℝ E (F x) (fderiv ℝ F x u) = u.2 * deriv (ramp a) x.2 := by
  have hl := Action.line_comp x u ((h.tube.smooth x hx).differentiableAt (by simp))
  have hd := chain (h.smooth.differentiable (by simp) (F x)) hl (by simp)
  have hh : HasDerivAt (ramp a) (deriv (ramp a) x.2) (x.2 + (0:ℝ) • u.2) := by
    simpa using ((ramp_smooth a).differentiable (by simp) x.2).hasDerivAt
  apply hd.unique
  apply HasDerivAt.congr_of_eventuallyEq (hh.scomp 0 (Action.line x.2 u.2))
  have hc := (Action.line x u).continuousAt.tendsto
  simp only [zero_smul,add_zero] at hc
  filter_upwards [hc.eventually ((strip_open b).eventually_mem hx)] with s hs
  exact h.onBand _ hs

theorem Tube.det (h : Tube F b) {x} (hx : x ∈ strip b) (u v : ℝ × ℝ) :
    cross (fderiv ℝ F x u) (fderiv ℝ F x v) = cross u v := by
  rw [linear_expand _ u, linear_expand _ v]
  have he := h.area x hx
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at he ⊢
  linear_combination (u.1*v.2-u.2*v.1)*he

theorem Energy.symplectic (h : Energy F a b E) (p v w : ℝ × ℝ × ℝ) :
    cross (fderiv ℝ (flow F a b) p v) (fderiv ℝ (flow F a b) p w) =
      cross v.2 w.2 + v.1 * fderiv ℝ E p.2 w.2 - w.1 * fderiv ℝ E p.2 v.2 := by
  by_cases hy : p.2 ∈ band F a
  · obtain ⟨t,y⟩ := p
    obtain ⟨x,hx,hxy⟩ := hy
    change F x = y at hxy
    subst y
    have hx' : x ∈ strip b := lt_of_le_of_lt hx h.lt
    obtain ⟨τ,u⟩ := v
    obtain ⟨σ,v⟩ := w
    obtain ⟨u,rfl⟩ := (area_invertible (h.tube.area x hx')).2 u
    obtain ⟨v,rfl⟩ := (area_invertible (h.tube.area x hx')).2 v
    dsimp only
    rw [Tube.dflow h hx',Tube.dflow h hx',h.tube.det (x := slide a (t,x)) hx',
      h.tube.det hx',Tube.denergy h hx',Tube.denergy h hx']
    unfold cross
    ring
  · rw [(h.flow_off hy).fderiv_eq,h.flat _ hy, fderiv_snd]
    simp

abbrev Plane := ℝ × ℝ
abbrev State := ℝ × ℝ × ℝ

def form (U : State → Plane) (E : Plane → ℝ) (p : State) : State →L[ℝ] ℝ :=
  E p.2 • ContinuousLinearMap.fst ℝ ℝ Plane +
  (p.2.2 - (U p).2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ U p) +
  ((U p).1 - p.2.1) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)

theorem form_app (U : State → Plane) (E : Plane → ℝ) (p v : State) :
    form U E p v = E p.2 * v.1 + (p.2.2 - (U p).2) * (fderiv ℝ U p v).1 +
      ((U p).1 - p.2.1) * v.2.2 := rfl

theorem form_smooth {U : State → Plane} (hu : ContDiff ℝ ∞ U) (he : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (form U E) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ U) := hu.fderiv_right (by simp)
  unfold form
  fun_prop

theorem project {f : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s ↦ (f s).1) v.1 t ∧ HasDerivAt (fun s ↦ (f s).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩

theorem form_diff {U : State → Plane} (hu : ContDiff ℝ ∞ U) (he : ContDiff ℝ ∞ E)
    (p v w : State) :
    fderiv ℝ (form U E) p v w = fderiv ℝ E p.2 v.2 * w.1 +
      ((v.2.2 - (fderiv ℝ U p v).2) * (fderiv ℝ U p w).1 +
      (p.2.2 - (U p).2) * (fderiv ℝ (fderiv ℝ U) p v w).1) +
      ((fderiv ℝ U p v).1 - v.2.1) * w.2.2 := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ U) := hu.fderiv_right (by simp)
  have hf := Action.line_comp p v ((form_smooth hu he).differentiable (by simp) p)
  have h₂ := Action.line_comp p v (hh.differentiable (by simp) p)
  have h₁ := Action.line_comp p v (hu.differentiable (by simp) p)
  have h₀ := Action.line_comp p.2 v.2 (he.differentiable (by simp) p.2)
  have hw := ((h₀.mul_const w.1).fun_add
    (((Action.line p.2.2 v.2.2).sub (project h₁).2).mul
      (project (h₂.clm_apply (hasDerivAt_const (0:ℝ) w))).1)).fun_add
    (((project h₁).1.sub (Action.line p.2.1 v.2.1)).mul_const w.2.2)
  have hf' : HasDerivAt (fun t : ℝ ↦ form U E (p + t • v) w)
      (fderiv ℝ (form U E) p v w) 0 := by simpa using hf.clm_apply (hasDerivAt_const (0:ℝ) w)
  apply hf'.unique
  simp only [form_app]
  simpa using! hw

theorem Energy.exact (h : Energy F a b E) :
    ∃ T : State → ℝ, ContDiff ℝ ∞ T ∧ fderiv ℝ T = form (flow F a b) E ∧
      ∀ y, T (0,y) = 0 := by
  let A := form (flow F a b) E
  have hs := form_smooth h.flow_smooth h.smooth
  have hsym (y : State) (_ : y ∈ univ) (v w : State) :
      fderiv ℝ A y v w = fderiv ℝ A y w v := by
    unfold A
    have he := h.symplectic y v w
    unfold cross at he
    rw [form_diff h.flow_smooth h.smooth,form_diff h.flow_smooth h.smooth,
      h.flow_smooth.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; decide) v w]
    linear_combination he
  obtain ⟨f,hf⟩ := (convex_univ (𝕜 := ℝ) (E := State)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hs.differentiable (by simp)).differentiableOn hsym
  have he : fderiv ℝ f = A := funext fun y ↦ (hf y (mem_univ y)).fderiv
  have hg : ContDiff ℝ ∞ f := contDiff_infty_iff_fderiv.mpr
    ⟨fun y ↦ (hf y (mem_univ y)).differentiableAt, by rw [he]; exact hs⟩
  let i := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
  have hd : Differentiable ℝ (f ∘ i) := (hg.comp i.contDiff).differentiable (by simp)
  have hz : EqOn (fderiv ℝ (f ∘ i)) 0 univ := by
    intro x _
    rw [fderiv_comp x (hg.differentiable (by simp) _) i.differentiableAt, he, i.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change form (flow F a b) E (0,x) (0,v) = 0
    simp [form_app,h.flow_zero]
  refine ⟨fun p ↦ f p - f (0,0), hg.sub contDiff_const, funext fun y ↦ ?_, fun y ↦ sub_eq_zero.mpr ?_⟩
  · rw [fderiv_sub_const, he]
  · exact isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ hd.differentiableOn hz
      (mem_univ y) (mem_univ 0)

theorem uniform_small {Y : Type} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    {P : ℝ × Y → Prop} (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 ((0:ℝ),y), P p) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < c → ∀ y ∈ K, P (t,y) := by
  have hs : {(0:ℝ)} ×ˢ K ⊆ interior {p | P p} := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have : t = 0 := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨U,V,hu,_,h₀,hv,ht⟩ := generalized_tube_lemma
    isCompact_singleton hk isOpen_interior hs
  obtain ⟨c,hc,hU⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton _)))
  exact ⟨c,hc,fun t ht' y hy ↦ @interior_subset _ _ {p | P p} (t,y)
    (ht ⟨hU (by simpa [Metric.mem_ball] using ht'),hv hy⟩)⟩

theorem Energy.dzero (h : Energy F a b E) (y v : Plane) :
    fderiv ℝ (flow F a b) (0,y) (0,v) = v := by
  have hd := chain (h.flow_smooth.differentiable (by simp) (0,y))
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (Action.line y v)) (by simp)
  simp only [h.flow_zero] at hd
  exact hd.unique (Action.line y v)

def mix (U : State → Plane) (p : State) : State := (p.1,(U p).1,p.2.2)

theorem mix_smooth {U : State → Plane} (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (mix U) := by unfold mix; fun_prop

theorem dmix {U : State → Plane} (hu : ContDiff ℝ ∞ U) (p v : State) :
    fderiv ℝ (mix U) p v = (v.1,(fderiv ℝ U p v).1,v.2.2) := by
  apply (Action.line_comp p v ((mix_smooth hu).differentiable (by simp) p)).unique
  exact (Action.line p.1 v.1).prodMk
    (((project (Action.line_comp p v (hu.differentiable (by simp) p))).1).prodMk
      (Action.line p.2.2 v.2.2))

def dx : State := (0,1,0)
def dy : State := (0,0,1)

theorem mix_bij {U : State → Plane} (hu : ContDiff ℝ ∞ U) {p : State}
    (hp : 0 < (fderiv ℝ U p dx).1) : Function.Bijective (fderiv ℝ (mix U) p) := by
  have hi : Function.Injective (fderiv ℝ (mix U) p).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨t,x,y⟩ hv
    change fderiv ℝ (mix U) p (t,x,y) = 0 at hv
    rw [dmix hu] at hv
    have ht : t = 0 := congrArg Prod.fst hv
    have hy : y = 0 := congrArg (fun w : State ↦ w.2.2) hv
    have hx : (fderiv ℝ U p (t,x,y)).1 = 0 := congrArg (fun w : State ↦ w.2.1) hv
    rw [ht,hy,show ((0,x,0) : State) = x • dx by ext <;> simp [dx],map_smul,
      Prod.smul_fst,smul_eq_mul] at hx
    rw [ht,hy,(mul_eq_zero.mp hx).resolve_right hp.ne']
    rfl
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem Energy.twist (h : Energy F a b E) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : State, |p.1| < c → 0 < (fderiv ℝ (flow F a b) p dx).1 := by
  have hc := h.flow_smooth.continuous_fderiv (by simp)
  have hc' : Continuous (fun p ↦ (fderiv ℝ (flow F a b) p dx).1) := by fun_prop
  obtain ⟨c,hc,hpos⟩ := uniform_small (P := fun p ↦ 0 < (fderiv ℝ (flow F a b) p dx).1)
    (h.tube.band_compact h.lt) (fun y _ ↦ (hc'.tendsto (0,y)).eventually
      (lt_mem_nhds (by simp [dx,h.dzero])))
  refine ⟨c,hc,fun p hp ↦ ?_⟩
  by_cases hy : p.2 ∈ band F a
  · exact hpos p.1 hp p.2 hy
  · rw [(h.flow_off hy).fderiv_eq,fderiv_snd]
    exact zero_lt_one

structure Charted (U : State → Plane) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  pos : 0 < c
  twist : ∀ p : State, |p.1| < c → 0 < (fderiv ℝ U p dx).1
  onto : ∀ p : State, |p.1| < c → p ∈ range (mix U)

variable {U : State → Plane} {c : ℝ}

theorem Energy.charted (h : Energy F a b E) : ∃ c, Charted (flow F a b) c := by
  obtain ⟨c,hc,ht⟩ := h.twist
  refine ⟨c,h.flow_smooth,hc,ht,?_⟩
  rintro ⟨t,x,y⟩ _
  let f := fun s : ℝ ↦ (flow F a b (t,s,y)).1
  have hc' := h.flow_smooth.continuous
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨R,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (h.tube.band_compact h.lt).isBounded
  have hi (s : ℝ) (hs : R < |s|) : f s = s := by
    have hh : (s,y) ∉ band F a := by
      intro hh
      have hh' := hr hh
      simp [Metric.mem_closedBall, Prod.norm_def] at hh'
      exact hs.not_ge hh'.1
    exact congrArg Prod.fst (h.flow_off (p := (t,s,y)) hh).self_of_nhds
  let L := max R |x| + 1
  have hL : R < L := by unfold L; linarith [le_max_left R |x|]
  have hx : |x| < L := by unfold L; linarith [le_max_right R |x|]
  have hLp := lt_of_le_of_lt (abs_nonneg _) hx
  obtain ⟨s,hf'⟩ := intermediate_value_univ (-L) L hf (show x ∈ Icc (f (-L)) (f L) by
    rw [hi _ (by rwa [abs_neg,abs_of_pos hLp]),hi _ (by rwa [abs_of_pos hLp])]
    exact abs_le.mp hx.le)
  exact ⟨(t,s,y),Prod.ext rfl (Prod.ext hf' rfl)⟩

theorem Charted.mono (h : Charted U c) {t : ℝ} (ht : |t| < c) (y : ℝ) :
    StrictMono (fun x : ℝ ↦ (U (t,x,y)).1) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd := chain (h.smooth.differentiable (by simp) (t,x,y))
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))) rfl
  rw [(project hd).1.deriv]
  exact h.twist _ ht

theorem Charted.left (h : Charted U c) (p : State) (hp : |p.1| < c) :
    Function.invFun (mix U) (mix U p) = p := by
  suffices ∀ q, mix U q = mix U p → q = p from
    this _ (Function.invFun_eq ⟨p,rfl⟩)
  rintro ⟨s,x,y⟩ he
  have hs : s = p.1 := congrArg Prod.fst he
  have hy : y = p.2.2 := congrArg (fun w : State ↦ w.2.2) he
  subst s y
  exact Prod.ext rfl (Prod.ext ((h.mono hp _).injective (congrArg (fun w : State ↦ w.2.1) he)) rfl)

theorem Charted.inverse (h : Charted U c) {q : State} (hq : |q.1| < c) :
    ContDiffAt ℝ ∞ (Function.invFun (mix U)) q := by
  obtain ⟨p,rfl⟩ := h.onto q hq
  obtain ⟨G,hg,_,hr⟩ := local_inverse (mix_smooth h.smooth).contDiffAt
    (mix_bij h.smooth (h.twist p hq))
  apply hg.congr_of_eventuallyEq
  have hc : Continuous (fun w : State ↦ |w.1|) := by fun_prop
  filter_upwards [hr,(hc.tendsto (mix U p)).eventually (gt_mem_nhds hq)] with w hw hlt
  have he := congrArg Prod.fst hw
  change (G w).1 = w.1 at he
  exact (congrArg (Function.invFun (mix U)) hw.symm).trans
    (h.left _ (by rw [he]; exact hlt))

structure Generator (U : State → Plane) (E : Plane → ℝ) (c : ℝ) (S : State → ℝ) : Prop where
  chart : Charted U c
  smooth : ∀ q : State, |q.1| < c → ContDiffAt ℝ ∞ S q
  zero : ∀ y : Plane, S (0,y) = 0
  deriv : ∀ p : State, |p.1| < c → ∀ v : State, fderiv ℝ S (mix U p) v =
    E p.2 * v.1 + (p.2.2 - (U p).2) * v.2.1 + ((U p).1 - p.2.1) * v.2.2

theorem Energy.generator (h : Energy F a b E) : ∃ c S, Generator (flow F a b) E c S := by
  obtain ⟨c,hc⟩ := h.charted
  obtain ⟨T,ht,hd,hz⟩ := h.exact
  let U := flow F a b
  let S := T ∘ Function.invFun (mix U)
  have hs (q : State) (hq : |q.1| < c) : ContDiffAt ℝ ∞ S q :=
    ht.contDiffAt.comp q (hc.inverse hq)
  have hl (p : State) (hp : |p.1| < c) : S (mix U p) = T p :=
    congrArg T (hc.left _ hp)
  refine ⟨c,S,hc,hs,?_,?_⟩
  · intro y
    have he : mix U (0,y) = (0,y) := by simp [mix,U,h.flow_zero]
    rw [← he,hl _ (by simpa using hc.pos), hz]
  · intro p hp v
    have he : S ∘ mix U =ᶠ[𝓝 p] T := by
      have hh : Continuous (fun p : State ↦ |p.1|) := by fun_prop
      filter_upwards [(hh.tendsto p).eventually (gt_mem_nhds hp)] with q hq
      exact hl q hq
    have he' := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p ((hs (mix U p) hp).differentiableAt (by simp))
        ((mix_smooth hc.smooth).differentiable (by simp) _),hd] at he'
    obtain ⟨w,rfl⟩ := (mix_bij hc.smooth (hc.twist p hp)).2 v
    rw [← ContinuousLinearMap.comp_apply, he',form_app,dmix hc.smooth]

def clock (H t : ℝ) := H * t * smoothTransition (t+2) * smoothTransition (3-t)

theorem clock_smooth (H : ℝ) : ContDiff ℝ ∞ (clock H) := by
  have h : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold clock
  fun_prop

theorem clock_small {H : ℝ} (hh : 0 < H) (hc : 3*H < c) (t : ℝ) : |clock H t| < c := by
  unfold clock
  by_cases h₁ : t+2 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h₁,mul_zero,zero_mul,abs_zero]; linarith
  by_cases h₂ : 3-t ≤ 0
  · rw [smoothTransition.zero_of_nonpos h₂,mul_zero,abs_zero]; linarith
  rw [abs_mul,abs_mul,abs_mul, abs_of_pos hh, abs_of_nonneg (smoothTransition.nonneg _),
    abs_of_nonneg (smoothTransition.nonneg _)]
  calc
    _ ≤ H * 3 * 1 * 1 := by
      gcongr
      · exact smoothTransition.nonneg _
      · exact smoothTransition.nonneg _
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      · exact smoothTransition.le_one _
      · exact smoothTransition.le_one _
    _ < _ := by linarith

theorem clock_eq (H : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    clock H =ᶠ[𝓝 t] fun s ↦ H*s := by
  filter_upwards [Ioo_mem_nhds (show -1 < t by linarith [ht.1])
    (show t < 2 by linarith [ht.2])] with u hu
  rw [clock,smoothTransition.one_of_one_le (show 1 ≤ u+2 by linarith [hu.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 3-u by linarith [hu.2]),mul_one,mul_one]

def shortMix (U : State → Plane) (H t : ℝ) (y : Plane) : State :=
  (t,(U (H*t,y)).1,y.2)

structure Short (U : State → Plane) (E : Plane → ℝ) (H : ℝ) (S : State → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ S
  pos : 0 < H
  zero : ∀ y : Plane, S (0,y) = 0
  twist : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Plane, 0 < (fderiv ℝ U (H*t,y) dx).1
  onto : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : Plane, ∃ y, shortMix U H t y = (t,x)
  deriv : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Plane, ∀ v : State,
    fderiv ℝ S (shortMix U H t y) v =
      E y * (H*v.1) + (y.2 - (U (H*t,y)).2) * v.2.1 + ((U (H*t,y)).1 - y.1) * v.2.2

variable {H B : ℝ} {S : State → ℝ}

theorem Generator.short (h : Generator U E c S) (hh : 0 < H) (hc : 3*H < c) :
    ∃ T, Short U E H T := by
  let f (p : State) : State := (clock H p.1,p.2)
  let T := S ∘ f
  have hf : ContDiff ℝ ∞ f := ((clock_smooth H).comp contDiff_fst).prodMk contDiff_snd
  have ht : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.mpr fun p ↦
    (h.smooth (f p) (clock_small hh hc p.1)).comp p hf.contDiffAt
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |H*t| < c := by
    simpa only [(clock_eq H ht).self_of_nhds] using clock_small hh hc t
  refine ⟨T,ht,hh,?_,fun t ht y ↦ h.chart.twist _ (hb t ht),?_,?_⟩
  · intro y
    change S (clock H 0,y) = 0
    simp [clock,h.zero]
  · intro t ht x
    obtain ⟨⟨s,y⟩,he⟩ := h.chart.onto (H*t,x) (hb t ht)
    have he' : s = H*t := congrArg (fun z : State ↦ z.1) he
    subst s
    have he'' := congrArg Prod.snd he
    exact ⟨y,Prod.ext rfl he''⟩
  · intro t ht' y v
    let p := shortMix U H t y
    have he : f p = mix U (H*t,y) :=
      Prod.ext (clock_eq H ht').self_of_nhds rfl
    have hd : fderiv ℝ f p v = (H*v.1,v.2) := by
      apply (Action.line_comp p v (hf.differentiable (by simp) p)).unique
      apply HasDerivAt.congr_of_eventuallyEq
        (((Action.line t v.1).const_mul H).prodMk (Action.line p.2 v.2))
      have hc' := (Action.line t v.1).continuousAt.tendsto
      simp only [zero_smul,add_zero] at hc'
      filter_upwards [hc'.eventually (clock_eq H ht')] with s hs
      exact Prod.ext hs rfl
    change fderiv ℝ (S ∘ f) p v = _
    rw [fderiv_comp p ((h.smooth _ (clock_small hh hc p.1)).differentiableAt (by simp))
        (hf.differentiable (by simp) _), ContinuousLinearMap.comp_apply, he,hd,
        h.deriv _ (hb _ ht')]

theorem Energy.frozen (h : Energy F a b E) {y} (hy : E y = 0 ∨ E y = 1) (t : ℝ) :
    flow F a b (t,y) = y := by
  apply h.flow_constant
  rintro ⟨x,hx,hxy⟩
  change F x = y at hxy
  rw [← hxy,h.onBand x (lt_trans hx h.lt)] at hy
  rcases hy with hh|hh <;> linarith [(ramp_between h.pos hx).1,(ramp_between h.pos hx).2]

structure Enclosed (E : Plane → ℝ) (B : ℝ) : Prop where
  rad : 1 ≤ B
  outer : ∀ y, B < ‖y‖ → E y = 0
  inner : ∀ y, ‖y‖ ≤ B⁻¹ → E y = 1

theorem Energy.enclosed (h : Energy F a b E)
    (hr : ∀ t : ℝ, (F (t,0)).1 < (F (0,-a)).1)
    {x : Plane} (hx : x ∈ strip b) (ha : a < x.2) (hz : F x = 0) :
    ∃ B, Enclosed E B := by
  obtain ⟨R,_,_,hR⟩ := h.support hr
  obtain ⟨G,hg,he,hl⟩ := h.tube.inverse hx
  have ht := hg.continuousAt.snd.tendsto
  rw [he] at ht
  have hi : ∀ᶠ y in 𝓝 (0:Plane), E y = 1 := by
    rw [← hz]
    filter_upwards [hl, ht.eventually (lt_mem_nhds ha)] with y hy hh
    exact (congrArg E hy.2.symm).trans
      ((h.onBand _ hy.1).trans (ramp_right h.pos hh.le))
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp hi
  let B := max 1 (max R r⁻¹) + 1
  have hB : 1 ≤ B := by unfold B; linarith [le_max_left (1:ℝ) (max R r⁻¹)]
  have h₁ : R ≤ B := by unfold B; linarith [le_max_right (1:ℝ) (max R r⁻¹),le_max_left R r⁻¹]
  have h₂ : r⁻¹ < B := by unfold B; linarith [le_max_right (1:ℝ) (max R r⁻¹),le_max_right R r⁻¹]
  refine ⟨B,hB,fun _ h ↦ hR _ (h₁.trans_lt h),fun y hy ↦ hs ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hy.trans_lt (by simpa using one_div_lt_one_div_of_lt (inv_pos.mpr hp) h₂)

open OMA.Action

theorem Short.mean (hs : Short U E H S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Plane) :
    ∃ s ∈ Icc (0:ℝ) 1, S (t,y) = t * fderiv ℝ S (s,y) et := by
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    exact ⟨0,ht,by simp [hs.zero]⟩
  have hc := hs.smooth.continuous
  obtain ⟨s,hh,he⟩ := exists_hasDerivAt_eq_slope (fun u ↦ S (u,y))
    (fun u ↦ fderiv ℝ S (u,y) et) hp (by fun_prop)
    (fun u _ ↦ chain (hs.smooth.differentiable (by simp) (u,y))
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u y)) rfl)
  refine ⟨s,⟨hh.1.le,hh.2.le.trans ht.2⟩,?_⟩
  rw [he,hs.zero,sub_zero,sub_zero,mul_div_cancel₀ _ hp.ne']

theorem Short.const (hs : Short U E H S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {y : Plane}
    (hy : ∀ s, U (s,y) = y) : S (t,y) = t * H * E y ∧
      fderiv ℝ S (t,y) ex = 0 ∧ fderiv ℝ S (t,y) ey = 0 := by
  have hd (s) (hh : s ∈ Icc (0:ℝ) 1) (v) := hs.deriv s hh y v
  simp only [shortMix,hy,sub_self,zero_mul,add_zero] at hd
  obtain ⟨s,hh,he⟩ := hs.mean ht y
  rw [he,hd s hh,hd t ht,hd t ht]
  simp [ex,ey,et]
  ring

theorem Short.bounds (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hb : Enclosed E B) : StepBounds S H B := by
  refine ⟨hs.smooth.of_le (by decide), hs.pos,hb.rad,?_,?_,?_⟩
  · rintro ⟨t,x⟩ ht
    obtain ⟨s,hh,he⟩ := hs.mean ht x
    obtain ⟨y,hy⟩ := hs.onto s hh x
    change 0 ≤ S (t,x) ∧ S (t,x) ≤ t*H
    rw [he,← hy,hs.deriv s hh]
    simp only [et,mul_zero,mul_one,add_zero]
    have hd := h.bounds y
    have ht' : 0 ≤ t := ht.1
    have hp := hs.pos
    exact ⟨mul_nonneg ht' (mul_nonneg hd.1 hp.le),mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hp.le hd.2) ht'⟩
  · rintro ⟨t,y⟩ ht hy
    have hz := hb.outer y hy
    simpa [hz] using hs.const ht (h.frozen (.inl hz))
  · rintro ⟨t,y⟩ ht hy
    have hz := hb.inner y hy
    simpa [hz] using (hs.const ht (h.frozen (.inr hz))).1

def velocity (U : State → Plane) (y : Plane) := fderiv ℝ U (0,y) et

theorem Energy.hamilton (h : Energy F a b E) (y v : Plane) :
    fderiv ℝ E y v = cross (velocity (flow F a b) y) v := by
  simpa [velocity,et,h.dzero,cross] using (h.symplectic (0,y) et (0,v)).symm

theorem Energy.speed (h : Energy F a b E) (y : Plane) (s : ℝ) :
    HasDerivAt (fun t ↦ flow F a b (t,y))
      (fderiv ℝ (flow F a b) (s,y) (0,velocity (flow F a b) y)) s := by
  let U := flow F a b
  have hd := chain (h.flow_smooth.differentiable (by simp) (0,y))
    (((hasDerivAt_id' s).sub_const s).prodMk (hasDerivAt_const s y)) (by simp)
  have he := chain (h.flow_smooth.differentiable (by simp) (s,y))
    ((hasDerivAt_const s s).prodMk hd) (by simp [h.flow_zero])
  simpa [h.flow_add,velocity,et] using! he

def sample (U : State → Plane) (y v : Plane) (s u : ℝ) : Plane :=
  ((fderiv ℝ U (s,y) (0,v)).1,(fderiv ℝ U (u,y) (0,v)).2)

theorem Energy.motion (h : Energy F a b E) (y : Plane) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, ∃ u ∈ Ioo 0 t, flow F a b (t,y) - y =
      t • sample (flow F a b) y (velocity (flow F a b) y) s u := by
  let U := flow F a b
  have hc := h.flow_smooth.continuous
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (flow F a b (s,y)).1)
    (fun s ↦ (fderiv ℝ U (s,y) (0,velocity U y)).1) ht (by fun_prop)
    (fun s _ ↦ (project (h.speed y s)).1)
  obtain ⟨u,hu,hf⟩ := exists_hasDerivAt_eq_slope (fun s ↦ (flow F a b (s,y)).2)
    (fun s ↦ (fderiv ℝ U (s,y) (0,velocity U y)).2) ht (by fun_prop)
    (fun s _ ↦ (project (h.speed y s)).2)
  rw [h.flow_zero,sub_zero] at he hf
  refine ⟨s,hs,u,hu,Prod.ext ?_ ?_⟩
  · change (flow F a b (t,y)).1-y.1 = t * (fderiv ℝ U (s,y) (0,velocity U y)).1
    rw [he,mul_div_cancel₀ _ ht.ne']
  · change (flow F a b (t,y)).2-y.2 = t * (fderiv ℝ U (u,y) (0,velocity U y)).2
    rw [hf,mul_div_cancel₀ _ ht.ne']

theorem taylor (h : ContDiff ℝ ∞ E) (y p : Plane) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, E (y+p) - E y = fderiv ℝ E y p +
      s * fderiv ℝ (fderiv ℝ E) (y + u • p) p p := by
  let f (s : ℝ) := y + s • p
  have hf (s : ℝ) : HasDerivAt f p s := by
    simpa [f] using (((hasDerivAt_id' s).smul_const p).const_add y)
  have hd : ContDiff ℝ ∞ (fderiv ℝ E) := h.fderiv_right (by simp)
  have hc := h.continuous
  have hc' := hd.continuous
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun s ↦ E (f s))
    (fun s ↦ fderiv ℝ E (f s) p) zero_lt_one (by unfold f; fun_prop)
    (fun s _ ↦ chain (h.differentiable (by simp) _) (hf s) rfl)
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope (fun s ↦ fderiv ℝ E (f s) p)
    (fun s ↦ fderiv ℝ (fderiv ℝ E) (f s) p p) hs.1 (by unfold f; fun_prop)
    (fun s _ ↦ by simpa using (chain (hd.differentiable (by simp) _) (hf s) rfl).clm_apply (hasDerivAt_const s p))
  simp [f] at he he'
  refine ⟨s,Ioo_subset_Icc_self hs,u,⟨hu.1.le,hu.2.le.trans hs.2.le⟩,?_⟩
  rw [he',mul_div_cancel₀ _ hs.1.ne',he]
  ring

abbrev Params := Plane × Plane × ℝ × ℝ × ℝ × ℝ

def jumpVec (U : State → Plane) (r : ℝ) (t : ℝ) (q : Params) :=
  r • J (sample U q.1 q.2.1 (t*q.2.2.1) (t*q.2.2.2.1))

def margin (U : State → Plane) (E : Plane → ℝ) (r : ℝ) (w : ℝ × Params) :=
  let p := jumpVec U r w.1 w.2
  let y := w.2.1
  let s := w.2.2.2.2.2.1
  let u := w.2.2.2.2.2.2
  cross w.2.2.1 p + w.1 * s * fderiv ℝ (fderiv ℝ E)
    (y + u • ((w.1 * ‖velocity U y‖) • p)) p p

theorem margin_cont (hu : ContDiff ℝ ∞ U) (he : ContDiff ℝ ∞ E) (r : ℝ) :
    Continuous (margin U E r) := by
  have h₁ := hu.continuous_fderiv (by simp)
  have h₂ := (show ContDiff ℝ ∞ (fderiv ℝ E) from he.fderiv_right (by simp)).continuous_fderiv
    (by simp)
  have hv : Continuous (velocity U) := by unfold velocity; fun_prop
  have hj : Continuous (fun w : ℝ × Params ↦ jumpVec U r w.1 w.2) := by
    unfold jumpVec J sample
    fun_prop
  unfold margin cross
  fun_prop

theorem Energy.margin_pos (h : Energy F a b E) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d → ∀ y ∈ band F a, ∀ v : Plane, ‖v‖ = 1 →
      ∀ i ∈ Icc (0:ℝ) 1, ∀ j ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
        0 < margin (flow F a b) E r (t,y,v,i,j,s,u) := by
  let I := Icc (0:ℝ) 1
  let K := band F a ×ˢ Metric.sphere (0:Plane) 1 ×ˢ I ×ˢ I ×ˢ I ×ˢ I
  have hk : IsCompact K := (h.tube.band_compact h.lt).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hm (q : Params) (hq : q ∈ K) : 0 < margin (flow F a b) E r (0,q) := by
    have hv : q.2.1 ≠ 0 := by
      have hh : dist q.2.1 0 = 1 := hq.2.1
      exact fun he ↦ by simp [he] at hh
    have hs := mul_pos hr (pos_sq hv)
    simp [margin,jumpVec,J,sample,h.dzero,cross]
    unfold normSq at hs
    linarith
  obtain ⟨d,hd,hh⟩ := uniform_small (P := fun w ↦ 0 < margin (flow F a b) E r w)
    hk (fun y hy ↦ ((margin_cont h.flow_smooth h.smooth r).tendsto (0,y)).eventually
      (lt_mem_nhds (hm y hy)))
  exact ⟨d,hd, fun t ht y hy v hv i hi j hj s hs u hu ↦ hh t ht _
    ⟨hy,by simpa [Metric.mem_sphere] using hv,hi,hj,hs,hu⟩⟩

theorem unit_dir (v : Plane) : ∃ w : Plane, ‖w‖ = 1 ∧ v = ‖v‖ • w := by
  by_cases hv : v = 0
  · exact ⟨(1,0),by simp [Prod.norm_def],by simp [hv]⟩
  exact ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv],(smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm⟩

theorem jump_scale (U : State → Plane) (y v : Plane) (t r w i j : ℝ) :
    r • J (t • sample U y (w • v) (t*i) (t*j)) =
      (t*w) • (r • J (sample U y v (t*i) (t*j))) := by
  have he : ((0,w • v) : State) = w • (0,v) := by simp
  unfold J sample
  rw [he,map_smul,map_smul]
  ext <;> simp <;> ring

theorem Energy.uphill (h : Energy F a b E) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 ≤ t → t < d → ∀ y : Plane,
      E y ≤ E (y + r • J (flow F a b (t,y) - y)) := by
  obtain ⟨d,hd,hm⟩ := h.margin_pos hr
  refine ⟨d,hd,fun t ht ht' y ↦ ?_⟩
  rcases ht.eq_or_lt with he|hp
  · subst t
    simp [h.flow_zero,show J 0 = 0 by ext <;> simp [J]]
  by_cases hy : y ∈ band F a
  · let U := flow F a b
    obtain ⟨i,hi,j,hj,he⟩ := h.motion y hp
    obtain ⟨v,hv,hv'⟩ := unit_dir (velocity U y)
    let w := ‖velocity U y‖
    let p := r • J (sample U y v i j)
    have he' : r • J (U (t,y) - y) = (t*w) • p := by
      have hq := jump_scale U y v t r w (i/t) (j/t)
      rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hq
      rw [he,hv']
      exact hq
    rw [he',← sub_nonneg]
    obtain ⟨s,hs,u,hu,hT⟩ := taylor h.smooth y ((t*w) • p)
    have hh (i : ℝ) (hi : i ∈ Ioo 0 t) : i/t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hi.1.le ht,(div_le_one hp).mpr hi.2.le⟩
    have hpos := hm t (by rwa [abs_of_pos hp]) y hy v hv _ (hh _ hi) _ (hh _ hj) _ hs _ hu
    simp only [margin,jumpVec,mul_div_cancel₀ _ hp.ne'] at hpos
    change 0 < cross v p + t*s*fderiv ℝ (fderiv ℝ E) (y + u • ((t*w) • p)) p p at hpos
    rw [hT,h.hamilton,hv']
    have hnn := mul_nonneg (mul_nonneg ht (sq_nonneg w)) hpos.le
    change 0 ≤ cross (w • v) ((t*w) • p) + _
    simp only [cross, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_smul,
      smul_apply] at hnn ⊢
    linarith only [hnn]
  · rw [(h.flow_off (p := (t,y)) hy).self_of_nhds]
    simp [show J 0 = 0 by ext <;> simp [J]]

variable {N n : ℕ} [NeZero N] {z : State × (Fin N → Plane)} {e : Fin N → ℝ} {r : ℝ}

theorem Short.step (hs : Short U E H S) (hf : flag e) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    {k : ℝ} (hc : spatialCritical e S k z) (i : Fin N) :
    let y := z.2 i + e i • z.1.2
    let t := (input e z i).1
    U (H*t,y) = z.2 (i+1) + e i • z.1.2 ∧
    input e z i = shortMix U H t y ∧ fderiv ℝ S (input e z i) et = H * E y := by
  have ht' := good_time hf ht i
  obtain ⟨y,hy⟩ := hs.onto _ ht' (input e z i).2
  change shortMix U H (input e z i).1 y = input e z i at hy
  have hx := congrArg (fun p : State ↦ p.2.1) hy
  have hz := congrArg (fun p : State ↦ p.2.2) hy
  have hd (v) := hs.deriv _ ht' y v
  rw [hy] at hd
  obtain ⟨h₁,h₂⟩ := matching (ε := 0) (k := k) (e := e) (z := z) (fun v ↦ hc (0,v) rfl) i
  rw [hd] at h₁ h₂
  simp only [shortMix, ex,ey,mul_zero,mul_one,zero_add,add_zero] at hx hz h₁ h₂
  let t := (input e z i).1
  change (U (H*t,y)).1 = (z.2 (i+1)).1 + e i * z.1.2.1 at hx
  change y.2 = (z.2 i).2 + e i * z.1.2.2 at hz
  have he : z.2 i + e i • z.1.2 = y := by
    refine Prod.ext ?_ hz.symm
    change (z.2 i).1 + e i * z.1.2.1 = y.1
    change (U (H*t,y)).1 - y.1 = _ at h₂
    linarith
  dsimp only
  rw [he]
  refine ⟨Prod.ext hx ?_,hy.symm,?_⟩
  · change (U (H*t,y)).2 = (z.2 (i+1)).2 + e i * z.1.2.2
    change y.2 - (U (H*t,y)).2 = _ at h₁
    linarith
  · rw [hd]; simp [et,mul_comm]

open scoped Fin.NatCast

def half (N n : ℕ) [NeZero N] := shifted (n : Fin N)

theorem half_left (hn : N = n+n) {i : ℕ} (hi : i < n) : half N n i = 0 := by
  apply if_pos
  rw [Fin.lt_def, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (show i < N by omega),
    Nat.mod_eq_of_lt (show n < N by omega)]
  exact hi

theorem half_right (hn : N = n+n) {i : ℕ} (hi : i < n) : half N n (↑(n+i)) = 1 := by
  apply if_neg
  rw [Fin.lt_def, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (show n+i < N by omega),
    Nat.mod_eq_of_lt (show n < N by omega)]
  omega

theorem half_sum {M : Type} [AddCommMonoid M] (hn : N = n+n) (f : Fin N → M) :
    ∑ i, f i = (∑ i ∈ Finset.range n, f i) + ∑ i ∈ Finset.range n, f (↑(n+i)) := by
  have he := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f i) N
  simp only [Fin.cast_val_eq_self] at he
  rw [he]
  exact (congrArg (fun j ↦ ∑ i ∈ Finset.range j, f (i : ℕ)) hn).trans
    (Finset.sum_range_add (fun i : ℕ ↦ f i) _ _)

theorem half_flag (hn : N = n+n) : flag (half N n) := by
  refine ⟨fun i ↦ by unfold half shifted; split <;> simp,?_⟩
  rw [half_sum hn,Finset.sum_congr rfl (fun i hi ↦ half_left hn (Finset.mem_range.mp hi)),
    Finset.sum_congr (s₁ := Finset.range n) rfl
      (fun i hi ↦ half_right hn (Finset.mem_range.mp hi))]
  simp [hn]

theorem Short.arc (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hf : flag e) (ht : z.1.1 ∈ Icc (0:ℝ) 1) {k : ℝ} (hc : spatialCritical e S k z)
    (l : ℕ) (u : ℝ) (he : ∀ i : ℕ, i < n → e (↑(l+i)) = u)
    (j : ℕ) (hj : j ≤ n) :
    z.2 (↑(l+j)) + u • z.1.2 =
      flow F a b (j * H * (u+(1-2*u)*z.1.1), z.2 (l : Fin N) + u • z.1.2) := by
  induction j with
  | zero => simp [h.flow_zero]
  | succ j ih =>
    have ha := (hs.step hf ht hc (↑(l+j))).1
    simp only [input,he j (by omega)] at ha
    rw [← Nat.add_assoc, Nat.cast_add (l+j) 1,Nat.cast_one,← ha,ih (by omega),h.flow_add]
    congr 2
    push_cast
    ring

structure Arcs (U : State → Plane) (H : ℝ) (n : ℕ) (z : State × (Fin N → Plane)) : Prop where
  left : ∀ j : ℕ, j ≤ n → z.2 (↑j) = U (j*H*z.1.1,z.2 0)
  right : ∀ j : ℕ, j ≤ n → z.2 (↑(n+j)) + z.1.2 =
    U (j*H*(1-z.1.1),z.2 (↑n) + z.1.2)

theorem Short.arcs (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (ht : z.1.1 ∈ Icc (0:ℝ) 1) {k : ℝ}
    (hc : spatialCritical (half N n) S k z) : Arcs (flow F a b) H n z := by
  constructor
  · intro j hj
    simpa using hs.arc h (half_flag hn) ht hc 0 0
      (fun i hi ↦ by simpa using half_left hn hi) j hj
  · intro j hj
    simpa [show (1:ℝ)-2 = -1 by ring, sub_eq_add_neg] using
      hs.arc h (half_flag hn) ht hc n 1 (fun _ hi ↦ half_right hn hi) j hj

theorem Arcs.back (ha : Arcs U H n z) (hn : N = n+n) :
    z.2 0 + z.1.2 = U (n*H*(1-z.1.1),z.2 (↑n) + z.1.2) := by
  have hh := ha.right n le_rfl
  rwa [← hn,Fin.natCast_self] at hh

theorem Short.time (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (ht : z.1.1 ∈ Icc (0:ℝ) 1) {k : ℝ}
    (hc : spatialCritical (half N n) S k z) :
    first (half N n) S k 0 z (et,0) = (n:ℝ)*H * (E (z.2 0) - E (z.2 n + z.1.2)) := by
  have ha := hs.arcs h hn ht hc
  have hd (i) := (hs.step (half_flag hn) ht hc i).2.2
  have hl (i : ℕ) (hi : i < n) : (1 - 2 * half N n i) * fderiv ℝ S (input (half N n) z i) et =
      H * E (z.2 0) := by
    rw [hd,half_left hn hi,zero_smul,add_zero,ha.left _ hi.le,h.flow_energy]; simp
  have hr (i : ℕ) (hi : i < n) : (1 - 2 * half N n (↑(n+i))) *
      fderiv ℝ S (input (half N n) z (↑(n+i))) et = -(H * E (z.2 n + z.1.2)) := by
    rw [hd,half_right hn hi,one_smul,ha.right _ hi.le,h.flow_energy]
    dsimp
    ring
  unfold et
  rw [control_first]
  simp only [mul_one,mul_zero,zero_mul,add_zero,sub_zero]
  rw [half_sum hn,Finset.sum_congr rfl (fun i hi ↦ hl i (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i hi ↦ hr i (Finset.mem_range.mp hi))]
  simp
  ring

theorem jump_eq (hr : 0 < r) (hc : spatialCritical (half N n) S r⁻¹ z) :
    z.1.2 = r • J (z.2 n - z.2 0) := by
  obtain ⟨hx,hy⟩ := translation (z := z) (S := S) (k := r⁻¹) (ε := 0) (n : Fin N)
    (fun v ↦ hc (0,v) rfl) (hc (ex,0) rfl) (hc (ey,0) rfl)
  have h₁ := congrArg (fun t : ℝ ↦ r*t) hx
  have h₂ := congrArg (fun t : ℝ ↦ r*t) hy
  simp only [mul_inv_cancel_left₀ hr.ne'] at h₁ h₂
  exact Prod.ext (by simp [J,h₁]) h₂

theorem positive_half (hn : N = n+n) : 0 < (n : ℝ) := by
  have h := NeZero.ne N
  exact_mod_cast (show 0 < n by omega)

theorem Short.edge (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ Action.edge (half N n) S r⁻¹ d := by
  obtain ⟨D,hD,hu⟩ := h.uphill hr
  have hp := mul_pos (positive_half hn) hs.pos
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos hD hp))
  have hdD := (lt_div_iff₀' hp).mp (lt_min_iff.mp hd').2
  refine ⟨d,hd,(lt_min_iff.mp hd').1,fun z ht hc ↦ ?_⟩
  have ha := hs.arcs h hn ht hc
  have hj := jump_eq hr hc
  rw [hs.time h hn ht hc]
  constructor
  · intro htt
    apply mul_nonpos_of_nonneg_of_nonpos hp.le
    apply sub_nonpos.mpr
    have hx := hu _ (mul_nonneg hp.le ht.1)
      ((mul_le_mul_of_nonneg_left htt hp.le).trans_lt hdD) (z.2 0)
    rw [← ha.left n le_rfl,← hj, ha.back hn,h.flow_energy] at hx
    exact hx
  · intro htt
    apply mul_nonneg hp.le
    apply sub_nonneg.mpr
    have hx := hu _ (mul_nonneg hp.le (sub_nonneg.mpr ht.2))
      ((mul_le_mul_of_nonneg_left (show 1-z.1.1 ≤ d by linarith) hp.le).trans_lt hdD)
      (z.2 n + z.1.2)
    rw [← ha.back hn,add_sub_add_right_eq_sub,
      show J (z.2 0-z.2 n) = - J (z.2 n-z.2 0) by ext <;> simp [J],
      smul_neg,← hj,add_neg_cancel_right] at hx
    exact hx.trans_eq ((congrArg E (ha.left n le_rfl)).trans (h.flow_energy _))

theorem Arcs.constant (ha : Arcs U H n z) (hn : N = n+n) (hp : z.1.2 = 0)
    (hy : ∀ s, U (s,z.2 0) = z.2 0) : ∀ i, z.2 i = z.2 0 := by
  intro i
  have hleft (j : ℕ) (hj : j ≤ n) := (ha.left j hj).trans (hy _)
  rw [← Fin.cast_val_eq_self i]
  by_cases hi : i.val ≤ n
  · exact hleft _ hi
  · have hh := ha.right (i.val-n) (by have := i.isLt; omega)
    rw [Nat.add_sub_of_le (by omega),hp,add_zero,hleft n le_rfl,add_zero,hy] at hh
    exact hh

theorem Short.transition (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (hr : 0 < r) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    (hc : spatialCritical (half N n) S r⁻¹ z)
    (hv : value (half N n) S r⁻¹ 0 z ∈ Ioo (0:ℝ) (N / (2:ℝ) * H)) :
    z.2 0 ∈ F '' strip a := by
  refine (h.dichotomy _).resolve_right ?_
  intro hy
  have hf := h.frozen hy
  have ha := hs.arcs h hn ht hc
  have hb := (ha.left n le_rfl).trans (hf _)
  have hp := jump_eq hr hc
  rw [hb,sub_self,show J 0 = 0 by ext <;> simp [J],smul_zero] at hp
  have hz := ha.constant hn hp hf
  have he (i : Fin N) :
      (z.2 i).2 * ((z.2 i).1 - (z.2 (i+1)).1) + S (input (half N n) z i) =
      (input (half N n) z i).1 * (H * E (z.2 0)) := by
    have hd : (input (half N n) z i).2 = z.2 0 := by
      simp [input,hp,hz i,hz (i+1)]
    have ht' := good_time (half_flag hn) ht i
    rw [hz i,hz (i+1),sub_self,mul_zero,zero_add,
      show input (half N n) z i = ((input (half N n) z i).1,z.2 0) from Prod.ext rfl hd,
      (hs.const ht' hf).1]
    ring
  have he' : value (half N n) S r⁻¹ 0 z = (N / (2:ℝ) * H) * E (z.2 0) := by
    unfold value
    simp only [he,← Finset.sum_mul,mass (half_flag hn),hp,Prod.fst_zero,Prod.snd_zero]
    ring
  rw [he'] at hv
  rcases hy with hy|hy <;> rw [hy] at hv <;> linarith [hv.1,hv.2]

structure Hit (F : Plane → Plane) (a r : ℝ) (x y p : Plane) : Prop where
  base : x ∈ F '' strip a
  levels : ∃ q ∈ strip a, x = F q ∧ (∃ s, y = F (s,q.2)) ∧
    (∃ s, y+p = F (s,q.2)) ∧ (∃ s, x+p = F (s,q.2))
  nonzero : p ≠ 0
  orth : ⟪point y - point x, point p⟫ = 0
  ratio : ‖point p‖ = r * ‖point y - point x‖

theorem Short.hit (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (hr : 0 < r) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    (hc : ∀ v, first (half N n) S r⁻¹ 0 z v = 0)
    (hy : z.2 0 ∈ F '' strip a) (hp : z.1.2 ≠ 0) :
    Hit F a r (z.2 0) (z.2 n) z.1.2 := by
  have hsp : spatialCritical (half N n) S r⁻¹ z := fun v _ ↦ hc v
  have ha := hs.arcs h hn ht hsp
  have ht' := hc (et,0)
  rw [hs.time h hn ht hsp] at ht'
  have he := (sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left
    (mul_pos (positive_half hn) hs.pos).ne')).symm
  obtain ⟨h₁,h₂⟩ := point_jump (z := z) (S := S) (ε := 0) (n : Fin N) hr
    (fun v ↦ hc (0,v)) (hc (ex,0)) (hc (ey,0))
  refine ⟨hy,?_,hp,h₁,h₂⟩
  obtain ⟨q,hq,heq⟩ := hy
  refine ⟨q,hq,heq.symm,h.level hq ?_,h.level hq ?_,h.level hq ?_⟩
  · rw [heq,ha.left n le_rfl,h.flow_energy]
  · rw [heq,he]
  · rw [heq,ha.back hn,h.flow_energy]
    exact he

def avg (g : ℝ → Plane) (s t : ℝ) : Plane := ∫ u : ℝ in (0:ℝ)..1, deriv g (s + u*t)

theorem avg_cont (hg : Regular g) : Continuous (fun p : Plane ↦ avg g p.1 p.2) := by
  have hc := (smooth_deriv hg.smooth).continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : Plane ↦ fun u : ℝ ↦ deriv g (p.1 + u*p.2))
  unfold Function.uncurry
  fun_prop

theorem avg_eq (hg : Regular g) (s t : ℝ) : t • avg g s t = g (s+t) - g s := by
  have hc := (smooth_deriv hg.smooth).continuous
  have hd (u : ℝ) : HasDerivAt (fun v ↦ g (s+v*t)) (t • deriv g (s+u*t)) u := by
    simpa using! (hg.smooth.differentiable (by simp) (s+u*t)).hasDerivAt.scomp u
      (((hasDerivAt_id' u).mul_const t).const_add s)
  unfold avg
  rw [← intervalIntegral.integral_smul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hd u) ((by fun_prop : Continuous (fun u ↦ t • deriv g (s+u*t))).intervalIntegrable _ _)]
  simp

def sweep (g : ℝ → Plane) (p : Plane) :=
  if p.2 ≤ π then avg g p.1 p.2 else -avg g p.1 (p.2 - 2*π)

theorem sweep_cont (hg : Regular g) : Continuous (sweep g) := by
  apply Continuous.if_le (avg_cont hg)
    ((avg_cont hg).comp (by fun_prop : Continuous (fun p : Plane ↦ (p.1,p.2 - 2*π)))).neg
    continuous_snd continuous_const
  rintro ⟨s,t⟩ (he : t = π)
  subst t
  change avg g s π = -avg g s (π-2*π)
  apply (smul_right_injective Plane pi_ne_zero)
  have he' := avg_eq hg s (π-2*π)
  rw [show s + (π-2*π) = s + π - 2*π by ring,hg.periodic.sub_eq] at he'
  simp only [avg_eq hg,smul_neg]
  rw [← he',show π-2*π = -π by ring,neg_smul]

theorem sweep_start (g : ℝ → Plane) (s : ℝ) : sweep g (s,0) = deriv g s := by
  simp [sweep,avg,pi_pos.le]

theorem sweep_end (g : ℝ → Plane) (s : ℝ) : sweep g (s,2*π) = -deriv g s := by
  simp [sweep,avg,show ¬2*π ≤ π by linarith [pi_pos]]

theorem sweep_mid (hg : Regular g) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (2*π)) :
    ∃ l : ℝ, 0 < l ∧ l • sweep g (s,t) = g (s+t)-g s := by
  unfold sweep
  split
  · exact ⟨t,ht.1,avg_eq hg _ _⟩
  · refine ⟨-(t-2*π), by linarith [ht.2], ?_⟩
    rw [neg_smul,smul_neg,neg_neg,avg_eq hg,← add_sub_assoc,hg.periodic.sub_eq]

theorem sweep_ne (hg : Regular g) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (2*π)) :
    sweep g (s,t) ≠ 0 := by
  rcases ht.1.eq_or_lt with he|h₁
  · subst t; rw [sweep_start]; exact hg.velocity s
  rcases ht.2.eq_or_lt with he|h₂
  · subst t; rw [sweep_end]; exact neg_ne_zero.mpr (hg.velocity _)
  obtain ⟨l,_,hl⟩ := sweep_mid hg s (t := t) ⟨h₁,h₂⟩
  intro hz
  rw [hz,smul_zero] at hl
  have he := hg.inject _ _ (sub_eq_zero.mp hl.symm)
  rw [Circle.exp_add, mul_eq_left] at he
  have ht' := Circle.exp_injOn_Ico (a := 0) (b := 2*π) (by simp)
    ⟨h₁.le,h₂⟩ (show (0:ℝ) ∈ Ico 0 (2*π) from ⟨le_rfl,by positivity⟩)
    (he.trans Circle.exp_zero.symm)
  exact h₁.ne' ht'

def complexDir (v : Plane) : ℂ := (v.2 : ℂ) - (v.1 : ℂ)*Complex.I

theorem complexDir_ne {v : Plane} (hv : v ≠ 0) : complexDir v ≠ 0 := by
  intro he
  apply hv
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp [complexDir] at h₁ h₂
  exact Prod.ext h₂ h₁

def normDir (v : Plane) (h : v ≠ 0) : Circle :=
    ⟨‖complexDir v‖⁻¹ • complexDir v, by
      change ‖complexDir v‖⁻¹ • complexDir v ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_smul]
      simp [complexDir_ne h]⟩

def dir (v : Plane) : Circle := if h : v = 0 then 1 else normDir v h

theorem dir_val {v : Plane} (hv : v ≠ 0) :
    (dir v : ℂ) = ‖complexDir v‖⁻¹ • complexDir v := by
  rw [dir,dif_neg hv]
  rfl

theorem dir_cont {Y : Type} [TopologicalSpace Y] {V : Y → Plane} (hc : Continuous V)
    (hv : ∀ p, V p ≠ 0) : Continuous (fun p ↦ dir (V p)) := by
  have hd : Continuous (fun p ↦ complexDir (V p)) := by unfold complexDir; fun_prop
  apply continuous_induced_rng.mpr
  change Continuous (fun p ↦ (dir (V p) : ℂ))
  simp only [dir_val (hv _)]
  exact (hd.norm.inv₀ (fun p ↦ norm_ne_zero_iff.mpr (complexDir_ne (hv p)))).smul hd

theorem dir_up {v : Plane} (hx : v.1 = 0) (hy : 0 < v.2) : dir v = Circle.exp 0 := by
  have hv : v ≠ 0 := fun he ↦ hy.ne' (congrArg Prod.snd he)
  apply Subtype.ext
  rw [dir_val hv,Circle.exp_zero]
  simp [complexDir,hx,Complex.real_smul,abs_of_pos hy,hy.ne']

theorem dir_down {v : Plane} (hx : v.1 = 0) (hy : v.2 < 0) : dir v = Circle.exp π := by
  have hv : v ≠ 0 := fun he ↦ hy.ne (congrArg Prod.snd he)
  apply Subtype.ext
  rw [dir_val hv,Circle.coe_exp,Complex.exp_pi_mul_I]
  simp [complexDir,hx,Complex.real_smul,abs_of_neg hy,hy.ne]

theorem dir_coords {v : Plane} {θ : ℝ} (hv : v ≠ 0) (he : dir v = Circle.exp θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ v.1 = -ρ * sin θ ∧ v.2 = ρ * cos θ := by
  have h := congrArg (fun z : Circle ↦ (z : ℂ)) he
  simp only [dir_val hv,Circle.coe_exp] at h
  have hp := norm_pos_iff.mpr (complexDir_ne hv)
  have hh : complexDir v = ‖complexDir v‖ • Complex.exp ((θ:ℂ)*Complex.I) := by
    rw [← h,smul_inv_smul₀ hp.ne']
  have hx := congrArg Complex.im hh
  have hy := congrArg Complex.re hh
  simp only [Complex.smul_im,Complex.smul_re,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,smul_eq_mul] at hx hy
  refine ⟨_,hp,?_,?_⟩
  · rw [show (complexDir v).im = -v.1 by simp [complexDir]] at hx
    linarith
  · rwa [show (complexDir v).re = v.2 by simp [complexDir]] at hy

theorem angle_lift {V : Plane → Plane} (hc : Continuous V) (hv : ∀ p, V p ≠ 0)
    (hz : dir (V 0) = Circle.exp 0) :
    ∃ θ : Plane → ℝ, Continuous θ ∧ θ 0 = 0 ∧ ∀ p, dir (V p) = Circle.exp (θ p) := by
  obtain ⟨f,⟨h₀,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_,dir_cont hc hv⟩ (0:Plane) 0 hz.symm
  exact ⟨f,f.continuous,h₀,fun p ↦ (congrFun he p).symm⟩

theorem half_turn {f : ℝ → ℝ} (hc : Continuous f) (h₀ : f 0 = 0)
    (hs : ∀ t ∈ Icc (0:ℝ) (2*π), 0 ≤ sin (f t))
    (he : Circle.exp (f (2*π)) = Circle.exp π) : f (2*π) = π := by
  have hp := pi_pos
  have hl : -π/2 < f (2*π) := by
    by_contra! hh
    obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value
      (show 2*π ∈ Icc (0:ℝ) (2*π) from ⟨by positivity,le_rfl⟩)
      (show (0:ℝ) ∈ Icc 0 (2*π) from ⟨le_rfl,by positivity⟩) hc.continuousOn
      (show -π/2 ∈ Icc (f (2*π)) (f 0) from ⟨hh, by linarith⟩)
    have h := hs t ht
    rw [ht',neg_div,sin_neg,sin_pi_div_two] at h
    norm_num at h
  have hu : f (2*π) < π/2+π := by
    by_contra! hh
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 2*π)
      hc.continuousOn (show π/2+π ∈ Icc (f 0) (f (2*π)) from ⟨by linarith,hh⟩)
    have h := hs t ht
    rw [ht',sin_add_pi,sin_pi_div_two] at h
    norm_num at h
  exact Circle.exp_injOn_Ico (a := -π/2) (b := π/2+π) (by linarith)
    ⟨hl.le,hu⟩ ⟨by linarith,by linarith⟩ he

theorem sweep_angle (hg : Regular g) (hx : (deriv g 0).1 = 0) (hy : 0 < (deriv g 0).2) :
    ∃ θ : Plane → ℝ, Continuous θ ∧ θ 0 = 0 ∧
      ∀ s t : ℝ, t ∈ Icc (0:ℝ) (2*π) → dir (sweep g (s,t)) = Circle.exp (θ (s,t)) := by
  let L (p : Plane) := (p.1,max 0 (min p.2 (2*π)))
  have hL : Continuous L := by unfold L; fun_prop
  have hv (p : Plane) : sweep g (L p) ≠ 0 :=
    sweep_ne hg _ ⟨le_max_left _ _,max_le (by positivity) (min_le_right _ _)⟩
  have h₀ : L 0 = (0,0) := by simp [L,pi_pos.le]
  have hz : dir (sweep g (L 0)) = Circle.exp 0 := by
    rw [h₀,sweep_start]; exact dir_up hx hy
  obtain ⟨θ,hc,hz,he⟩ := angle_lift ((sweep_cont hg).comp hL) hv hz
  refine ⟨θ,hc,hz,fun s t ht ↦ ?_⟩
  simpa [L,min_eq_left ht.2,max_eq_right ht.1] using he (s,t)

theorem turning (hg : Regular g) (hm : ∀ s, (g s).1 ≤ (g 0).1)
    (hx : (deriv g 0).1 = 0) (hy : 0 < (deriv g 0).2) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ (2*π) = 2*π ∧
      ∀ t, dir (deriv g t) = Circle.exp (θ t) := by
  have hp := pi_pos
  have h₀ : (0:ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
  have h₂ : 2*π ∈ Icc (0:ℝ) (2*π) := ⟨by positivity,le_rfl⟩
  obtain ⟨θ,hc,hz,he⟩ := sweep_angle hg hx hy
  have hv : deriv g (2*π) = deriv g 0 := by
    simpa using periodic_deriv hg.periodic (hg.smooth.differentiable (by simp)) 0
  have hπ : θ (0,2*π) = π := by
    apply half_turn (f := fun t ↦ θ (0,t)) (by fun_prop) hz
    · intro t ht
      obtain ⟨ρ,hρ,hx',_⟩ := dir_coords (sweep_ne hg 0 ht) (he 0 t ht)
      have hh : (sweep g (0,t)).1 ≤ 0 := by
        rcases ht.1.eq_or_lt with he|h₁
        · subst t; simp [sweep_start,hx]
        rcases ht.2.eq_or_lt with he|h₂
        · subst t; simp [sweep_end,hx]
        obtain ⟨l,hl,h⟩ := sweep_mid hg 0 (t := t) ⟨h₁,h₂⟩
        have ha := congrArg Prod.fst h
        simp only [Prod.smul_fst,smul_eq_mul,Prod.fst_sub,zero_add] at ha
        exact nonpos_of_mul_nonpos_right (ha.le.trans (sub_nonpos.mpr (hm _))) hl
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ρ * sin (θ (0,t))) hρ
    · rw [← he _ _ h₂,sweep_end]
      exact dir_down (by simp [hx]) (by simpa)
  have hπ' : θ (2*π,2*π-2*π) - π = π := by
    apply half_turn (f := fun t ↦ θ (t,2*π-t) - π) (by fun_prop) (by simp [hπ])
    · intro t ht
      have hu : 2*π-t ∈ Icc (0:ℝ) (2*π) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
      obtain ⟨ρ,hρ,hx',_⟩ := dir_coords (sweep_ne hg t hu) (he t _ hu)
      have hh : 0 ≤ (sweep g (t,2*π-t)).1 := by
        rcases ht.1.eq_or_lt with he|h₁
        · subst t; simp [sweep_end,hx]
        rcases ht.2.eq_or_lt with he|h₂
        · subst t; simp [sweep_start,hv,hx]
        obtain ⟨l,hl,h⟩ := sweep_mid hg t (t := 2*π-t) ⟨by linarith,by linarith⟩
        have ha := congrArg Prod.fst h
        rw [show t+(2*π-t) = 0+2*π by ring,hg.periodic] at ha
        simp only [Prod.smul_fst,smul_eq_mul,Prod.fst_sub] at ha
        exact nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (hm t)).trans ha.ge) hl
      rw [sin_sub_pi]
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ρ * -sin (θ (t,2*π-t))) hρ
    · rw [sub_self,← mul_left_inj (Circle.exp π),← Circle.exp_add,← Circle.exp_add,
        sub_add_cancel,← he _ _ h₀,sweep_start,hv,dir_up hx hy,
        show π+π = 0+2*π by ring,Circle.periodic_exp]
  rw [sub_self] at hπ'
  refine ⟨fun t ↦ θ (t,0),by fun_prop,hz,by linarith,fun t ↦ ?_⟩
  rw [← he t _ h₀,sweep_start]

def tangent (F : Plane → Plane) (x : Plane) := fderiv ℝ F x (1,0)

theorem Tube.tangent_ne (h : Tube F b) (x : Plane) (hx : x ∈ strip b) :
    tangent F x ≠ 0 := by
  intro he
  have ha := h.area x hx
  change cross (tangent F x) _ = 1 at ha
  simp [he,cross] at ha

theorem Tube.tangent_period (h : Tube F b) {u : ℝ} (hu : |u| < b) :
    Function.Periodic (fun t ↦ tangent F (t,u)) (2*π) := by
  let f := fun t ↦ F (t,u)
  have he (s) : HasDerivAt f (tangent F (s,u)) s :=
    chain ((h.smooth (s,u) hu).differentiableAt (by simp))
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s u)) rfl
  have hh : (fun t ↦ tangent F (t,u)) = deriv f := funext fun t ↦ (he t).deriv.symm
  rw [hh]
  exact periodic_deriv (h.periodic u) (fun t ↦ (he t).differentiableAt)

structure Turns (F : Plane → Plane) (a : ℝ) (θ : Plane → ℝ) : Prop where
  cont : Continuous θ
  angle : ∀ x ∈ strip a, dir (tangent F x) = Circle.exp (θ x)
  period : ∀ u, Function.Periodic (fun t ↦ θ (t,u)-t) (2*π)

theorem Tube.turns (h : Tube F b) (ha : 0 < a) (hab : a < b)
    (hg : Regular g) (hm : ∀ s, (g s).1 ≤ (g 0).1)
    (hx : (deriv g 0).1 = 0) (hy : 0 < (deriv g 0).2)
    (ht : ∀ t, tangent F (t,0) = deriv g t) : ∃ θ, Turns F a θ := by
  let k (u : ℝ) := max (-a) (min u a)
  let L (x : Plane) := (x.1,k x.2)
  have hL : Continuous L := by unfold L k; fun_prop
  have hk (u) : |k u| < b := lt_of_le_of_lt
    (abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩) hab
  have he (p : Plane) (hp : p ∈ strip a) : L p = p := by
    have hh := abs_lt.mp (show |p.2| < a from hp)
    simp [L,k,min_eq_left hh.2.le,max_eq_right hh.1.le]
  let V := tangent F ∘ L
  have hc : Continuous V := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hd := (h.smooth (L x) (hk x.2)).continuousAt_fderiv (by simp)
    exact (hd.clm_apply continuousAt_const).comp hL.continuousAt
  have hv (p) : V p ≠ 0 := h.tangent_ne (L p) (hk p.2)
  have hV (s : ℝ) : V (s,0) = deriv g s := by
    rw [show V (s,0) = tangent F (L (s,0)) from rfl,he (s,0) (by simpa [strip]),ht]
  obtain ⟨θ,hcθ,hz,hdir⟩ := angle_lift hc hv
    ((congrArg dir (hV 0)).trans (dir_up hx hy))
  obtain ⟨f,hf,hf₀,hf₂,hfg⟩ := turning hg hm hx hy
  have h₀ : (fun s ↦ θ (s,0)) = f := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) hf _ 0 (hz.trans hf₀.symm)
    funext s
    simp only [Function.comp_apply,← hdir,hV,hfg]
  have h₂ : θ (2*π,0) = 2*π := (congrFun h₀ (2*π)).trans hf₂
  have hp : (fun p : Plane ↦ θ (p.1+2*π,p.2)) = fun p ↦ θ p + 2*π := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · simp [hz,h₂]
    funext p
    have hv' : V (p.1+2*π,p.2) = V p := h.tangent_period (hk p.2) p.1
    simp only [Function.comp_apply,Circle.periodic_exp _,← hdir,hv']
  refine ⟨θ,hcθ,fun p h ↦ ?_,fun u t ↦ ?_⟩
  · simpa [V,he p h] using hdir p
  · have he' : θ (t+2*π,u) = θ (t,u)+2*π := congrFun hp (t,u)
    dsimp only
    rw [he']; ring

variable {θ : Plane → ℝ}

theorem Turns.diff (h : Turns F a θ) (u : ℝ) {s t : ℝ}
    (he : Circle.exp s = Circle.exp t) :
    θ (s,u) - θ (t,u) = s-t := by
  have hh : θ (s,u)-s = θ (t,u)-t := periodic_same (h.period u) he
  linarith

theorem Turns.fine (h : Turns F a θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < c → ∀ x ∈ strip a,
      |θ (slide a (t,x)) - θ x| < π/4 := by
  let f (p : ℝ × Plane) := |θ (slide a p) - θ p.2|
  have hc := h.cont
  have hd := (slide_smooth a).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hp (x : Plane) : f (0,x) < π/4 := by simp [f,slide]; positivity
  let K := Icc (0:ℝ) (2*π) ×ˢ Icc (-a) a
  obtain ⟨c,hc',hl⟩ := uniform_small (P := fun p ↦ f p < π/4)
    (show IsCompact K from isCompact_Icc.prod isCompact_Icc)
    (fun x _ ↦ (hf.tendsto (0,x)).eventually (gt_mem_nhds (hp x)))
  refine ⟨c,hc',fun t ht x hx ↦ ?_⟩
  obtain ⟨s,hs,he⟩ := Circle.periodic_exp.exists_mem_Ico (by positivity) x.1 0
  rw [zero_add] at hs
  have h₀ := hl t ht (s,x.2) ⟨Ico_subset_Icc_self hs,
    abs_le.mp (show |x.2| < a from hx).le⟩
  have h₁ := h.diff x.2 he
  have h₂ := h.diff x.2 (s := s+t*deriv (ramp a) x.2)
    (t := x.1+t*deriv (ramp a) x.2) (by rw [Circle.exp_add,Circle.exp_add,he])
  have he' : θ (slide a (t,x)) - θ x = θ (slide a (t,s,x.2)) - θ (s,x.2) := by
    unfold slide
    dsimp only
    linarith
  rw [he']
  exact h₀

def sector (x : ℝ) := ⌊x / π⌋

theorem sector_bounds (x : ℝ) :
    (sector x : ℝ) * π ≤ x ∧ x < ((sector x : ℝ) + 1) * π :=
  ⟨(le_div_iff₀ pi_pos).mp (Int.floor_le _),
    (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one _)⟩

theorem sector_eq {x : ℝ} {k : ℤ} (hl : (k:ℝ) * π ≤ x) (hu : x < (k+1:ℝ) * π) :
    sector x = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ pi_pos).mpr hl,(div_lt_iff₀ pi_pos).mpr hu⟩

theorem ratios {v w : Plane} {x y : ℝ} (hv : v.1 ≠ 0) (hw : w.1 ≠ 0)
    (hx : dir v = Circle.exp x) (hy : dir w = Circle.exp y) (n : ℤ) :
    let α := x - n * π
    let β := y - n * π
    sin α ≠ 0 ∧ sin β ≠ 0 ∧ v.2 / v.1 = -cos α / sin α ∧
      ∃ q : ℝ, 0 < q ∧ w.1 / v.1 = q * (sin β / sin α) := by
  obtain ⟨r,hr,h₁,h₂⟩ := dir_coords (show v ≠ 0 from fun h ↦ hv (congrArg Prod.fst h)) hx
  obtain ⟨s,hs,h₃,_⟩ := dir_coords (show w ≠ 0 from fun h ↦ hw (congrArg Prod.fst h)) hy
  have h₄ := right_ne_zero_of_mul (h₁ ▸ hv : -r * sin x ≠ 0)
  have h₅ := right_ne_zero_of_mul (h₃ ▸ hw : -s * sin y ≠ 0)
  have h₆ : (-1:ℝ)^n ≠ 0 := zpow_ne_zero _ (by norm_num)
  dsimp only
  rw [sin_sub_int_mul_pi,sin_sub_int_mul_pi,cos_sub_int_mul_pi,h₁,h₂,h₃]
  refine ⟨mul_ne_zero h₆ h₄, mul_ne_zero h₆ h₅, ?_, s/r,div_pos hs hr,?_⟩ <;>
    field_simp

theorem count_step {v w : Plane} {x y k b : ℝ} (hv : v.1 ≠ 0) (hw : w.1 ≠ 0)
    (hx : dir v = Circle.exp x) (hy : dir w = Circle.exp y) (hd : |y-x| < π/2)
    (hk : 0 < k) (he : k * (w.1/v.1) - b * (v.2/v.1) = 1) :
    (SecondVariation.codim (w.1/v.1) b : ℤ) = 1 + sector x - sector y := by
  let n := sector x
  let α := x - n * π
  let β := y - n * π
  obtain ⟨h₁,h₂,hR,q,hq,hl⟩ := ratios hv hw hx hy n
  have hp := pi_pos
  have hs := sector_bounds x
  have ha : α ∈ Ioo (0:ℝ) π := by
    have hne : α ≠ 0 := fun h ↦ h₁ (by change sin α = 0; simp [h])
    unfold α n at *
    exact ⟨lt_of_le_of_ne (by linarith) hne.symm,by linarith⟩
  have hb : α - π/2 < β ∧ β < α + π/2 := by
    unfold α β
    constructor <;> linarith [abs_lt.mp hd]
  have hsa := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hb' (hn : sin β < 0) : b * (-cos α / sin α) < 0 := by
    have hneg : w.1 / v.1 < 0 := hl.trans_lt
      (mul_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos hn hsa))
    rw [← hR]
    linarith [mul_neg_of_pos_of_neg hk hneg]
  have hβ₀ : β ≠ 0 := fun h ↦ h₂ (by change sin β = 0; simp [h])
  have hβπ : β ≠ π := fun h ↦ h₂ (by change sin β = 0; simp [h])
  unfold SecondVariation.codim
  rcases lt_or_gt_of_ne hβ₀ with hβ|hβ
  · have hn := sin_neg_of_neg_of_neg_pi_lt hβ (by linarith [ha.1])
    have hc := cos_pos_of_mem_Ioo (show α ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [ha.1],by linarith⟩)
    have hbn : ¬ b < 0 := fun h ↦ (hb' hn).not_ge
      (mul_pos_of_neg_of_neg h (div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hsa)).le
    have hy' : sector y = n-1 := by
      apply sector_eq <;> push_cast <;> unfold β at * <;> linarith [ha.1]
    rw [if_neg (hl.trans_lt (mul_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos hn hsa))).not_gt,
      if_neg hbn,hy']
    unfold n
    omega
  rcases lt_or_gt_of_ne hβπ with hπ|hπ
  · have hn := sin_pos_of_pos_of_lt_pi hβ hπ
    have hy' : sector y = n := by
      apply sector_eq <;> unfold β at * <;> linarith
    rw [if_pos (hl.symm ▸ mul_pos hq (div_pos hn hsa) : 0 < w.1/v.1),hy']
    unfold n
    omega
  · have hn : sin β < 0 := by
      have hh := sin_pos_of_pos_of_lt_pi (show 0 < β-π by linarith)
        (by linarith [ha.2])
      rw [sin_sub_pi] at hh
      linarith
    have hc : cos α < 0 := by
      have hh := cos_pos_of_mem_Ioo (show α-π ∈ Ioo (-(π/2)) (π/2) from
        ⟨by linarith,by linarith [ha.2]⟩)
      rw [cos_sub_pi] at hh
      linarith
    have hbn : b < 0 := by
      by_contra! h
      exact (hb' hn).not_ge (mul_nonneg h (div_pos (neg_pos.mpr hc) hsa).le)
    have hy' : sector y = n+1 := by
      apply sector_eq <;> push_cast <;> unfold β at * <;> linarith [ha.2]
    rw [if_neg (hl.trans_lt (mul_neg_of_pos_of_neg hq (div_neg_of_neg_of_pos hn hsa))).not_gt,
      if_pos hbn,hy']
    unfold n
    omega

theorem Short.linear (hs : Short U E H S) (hu : ContDiff ℝ ∞ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y v : Plane) :
    let M := fderiv ℝ (fderiv ℝ S) (shortMix U H t y)
    let w := fderiv ℝ U (H*t,y) (0,v)
    (1 - M ex ey)*w.1 - M ey ey*v.2 = v.1 ∧
    M ex ex*w.1 + w.2 = (1 - M ex ey)*v.2 := by
  let p := shortMix U H t y
  let w := fderiv ℝ U (H*t,y) (0,v)
  let M := fderiv ℝ (fderiv ℝ S) p
  have hl := Action.line y v
  have hd := chain (hu.differentiable (by simp) (H*t,y))
    ((hasDerivAt_const (0:ℝ) (H*t)).prodMk hl) (by simp)
  have hm : HasDerivAt (fun s : ℝ ↦ shortMix U H t (y+s • v)) (0,w.1,v.2) 0 :=
    (hasDerivAt_const (0:ℝ) t).prodMk (((project hd).1).prodMk (project hl).2)
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ S) := hs.smooth.fderiv_right (by simp)
  have hf := chain (h₁.differentiable (by simp) p) hm (by simp [p])
  have hF (u) : HasDerivAt (fun s : ℝ ↦ fderiv ℝ S (shortMix U H t (y+s • v)) u)
      (M (0,w.1,v.2) u) 0 := by
    simpa [M] using hf.clm_apply (hasDerivAt_const (0:ℝ) u)
  have hx := hF ex
  have hy := hF ey
  simp only [hs.deriv t ht,ex,ey,mul_zero,mul_one,add_zero,zero_add] at hx hy
  have ha : M (0,w.1,v.2) ex = v.2-w.2 := hx.unique ((project hl).2.sub (project hd).2)
  have hb : M (0,w.1,v.2) ey = w.1-v.1 := hy.unique ((project hd).1.sub (project hl).1)
  have he : M ey ex = M ex ey := hs.smooth.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; decide) ey ex
  rw [show ((0,w.1,v.2) : State) = w.1 • ex + v.2 • ey by ext <;> simp [ex,ey]] at ha hb
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,he] at ha hb
  change (1 - M ex ey)*w.1 - M ey ey*v.2 = v.1 ∧
    M ex ex*w.1 + w.2 = (1 - M ex ey)*v.2
  constructor <;> linarith

theorem Short.positive (hs : Short U E H S) (hu : ContDiff ℝ ∞ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Plane) :
    0 < 1 - fderiv ℝ (fderiv ℝ S) (shortMix U H t y) ex ey := by
  have he := (hs.linear hu ht y (1,0)).1
  simp only [mul_zero,sub_zero] at he
  exact pos_of_mul_pos_left (he.symm ▸ zero_lt_one) (hs.twist t ht y).le

theorem Short.transport (hs : Short U E H S) (hu : ContDiff ℝ ∞ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y v w : Plane) (hv : v.1 ≠ 0) (hw : w.1 ≠ 0)
    (he : fderiv ℝ U (H*t,y) (0,v) = w) :
    let M := fderiv ℝ (fderiv ℝ S) (shortMix U H t y)
    0 < 1 - M ex ey ∧
    (1 - M ex ey)*(w.1/v.1) - M ey ey*(v.2/v.1) = 1 ∧
    (M ex ex + w.2/w.1)*(w.1/v.1) = (1 - M ex ey)*(v.2/v.1) := by
  refine ⟨hs.positive hu ht y,?_⟩
  have h := hs.linear hu ht y v
  dsimp only at h ⊢
  rw [he] at h
  constructor <;> field_simp <;> linarith

theorem sector_sum {N : ℕ} (f : Fin N → ℕ) (φ : ℕ → ℝ)
    (he : ∀ i : Fin N, (f i : ℤ) = 1 + sector (φ i.val) - sector (φ (i.val+1)))
    (h : 3*π ≤ φ N - φ 0) : ∑ i, f i + 3 ≤ N := by
  have hh : sector (φ 0) + 3 ≤ sector (φ N) := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ pi_pos]
    push_cast
    linarith [(sector_bounds (φ 0)).1]
  have htel : ∑ i : Fin N, (sector (φ (i.val+1)) - sector (φ i.val)) =
      sector (φ N) - sector (φ 0) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ sector (φ (i+1)) - sector (φ i)) N).trans
      (Finset.sum_range_sub (fun i ↦ sector (φ i)) N)
  have hsum : ((∑ i, f i : ℕ) : ℤ) =
      ∑ i : Fin N, (1 - (sector (φ (i.val+1)) - sector (φ i.val))) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [he]; ring)
  rw [Finset.sum_sub_distrib,htel] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one] at hsum
  omega

theorem val_next (i : Fin N) (hi : i+1 ≠ 0) : (i+1).val = i.val+1 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Fin.val_add_one]
    split
    · rename_i he
      exact (hi (Fin.ext (by rw [Fin.val_add_one,if_pos he]; rfl))).elim
    · rfl

theorem Short.cross_count (hs : Short U E H S) (hu : ContDiff ℝ ∞ U)
    (hf : flag e) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    (y w : ℕ → Plane) (φ : ℕ → ℝ)
    (hin : ∀ i : Fin N, input e z i = shortMix U H (input e z i).1 (y i.val))
    (htr : ∀ i : Fin N, fderiv ℝ U (H*(input e z i).1,y i.val) (0,w i.val) = w (i.val+1))
    (hv : ∀ j ≤ N, (w j).1 ≠ 0 ∧ dir (w j) = Circle.exp (φ j))
    (hd : ∀ i < N, |φ (i+1) - φ i| < π/2)
    (hb : 3*π ≤ φ N - φ 0) : crossings e S z := by
  let M (i : Fin N) := fderiv ℝ (fderiv ℝ S) (input e z i)
  let q (i : ℕ) := (w i).2/(w i).1
  let l (i : Fin N) := (w (i.val+1)).1/(w i.val).1
  have hh (i : Fin N) : 0 < 1 - M i ex ey ∧
      (1 - M i ex ey)*l i - M i ey ey*q i.val = 1 ∧
      (M i ex ex + q (i.val+1))*l i = (1 - M i ex ey)*q i.val := by
    have he := hs.transport hu (good_time hf ht i) (y i.val) (w i.val) (w (i.val+1))
      (hv _ i.isLt.le).1 (hv _ i.isLt).1 (htr i)
    rw [← hin i] at he
    exact he
  refine ⟨fun i ↦ q i.val,fun i ↦ q (i.val+1),l,
    fun i ↦ div_ne_zero (hv _ i.isLt).1 (hv _ i.isLt.le).1,fun i ↦ (hh i).1,
    fun i ↦ (hh i).2.1,fun i ↦ (hh i).2.2,?_,?_⟩
  · intro i hi
    exact congrArg q (val_next i hi).symm
  · apply sector_sum _ φ _ hb
    intro i
    exact count_step (hv _ i.isLt.le).1 (hv _ i.isLt).1 (hv _ i.isLt.le).2
      (hv _ i.isLt).2 (hd _ i.isLt) (hh i).1 (hh i).2.1

def pert (A : Plane →L[ℝ] Plane) (c d : ℝ) := A (1+c*d,d)

theorem pert_ne {A : Plane →L[ℝ] Plane} (h : cross (A (1,0)) (A (0,1)) = 1)
    (c d : ℝ) : pert A c d ≠ 0 := by
  intro hz
  have he : ((1+c*d,d) : Plane) = 0 := (area_invertible h).1 (hz.trans (map_zero A).symm)
  have hd : d = 0 := congrArg Prod.snd he
  simp [hd] at he

theorem pert_fst {A : Plane →L[ℝ] Plane} (h : cross (A (1,0)) (A (0,1)) = 1)
    (c : ℝ) : ∀ᶠ d in 𝓝[>] (0:ℝ), (pert A c d).1 ≠ 0 := by
  by_cases hv : (A (1,0)).1 = 0
  · have hw : (A (0,1)).1 ≠ 0 := by intro hh; simp [cross,hv,hh] at h
    filter_upwards [self_mem_nhdsWithin] with d hd
    unfold pert
    rw [linear_expand]
    simpa [hv] using And.intro (show (0:ℝ) < d from hd).ne' hw
  · have hc : Continuous (fun d ↦ (pert A c d).1) := by unfold pert; fun_prop
    exact ((hc.continuousAt (x := 0)).eventually_ne (by simpa [pert] using hv)).filter_mono
      nhdsWithin_le_nhds

theorem pert_angle {A : Plane →L[ℝ] Plane} (h : cross (A (1,0)) (A (0,1)) = 1)
    (c : ℝ) {x : ℝ} (hx : dir (A (1,0)) = Circle.exp x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ y : ℝ, |y-x| < π/8 ∧
      (pert A c d).1 ≠ 0 ∧ dir (pert A c d) = Circle.exp y := by
  have hc : Continuous (pert A c) := by unfold pert; fun_prop
  have hd := dir_cont hc (pert_ne h c)
  have ho := Circle.isCoveringMap_exp.isOpenMap _ (Metric.isOpen_ball (x := x) (ε := π/8))
  have hm : dir (pert A c 0) ∈ Circle.exp '' Metric.ball x (π/8) :=
    ⟨x,Metric.mem_ball_self (by positivity),by simpa [pert] using hx.symm⟩
  filter_upwards [pert_fst h c,
    ((hd.tendsto 0).eventually (ho.eventually_mem hm)).filter_mono nhdsWithin_le_nhds] with d hd he
  obtain ⟨y,hy,he⟩ := he
  exact ⟨y,by simpa [Metric.mem_ball,Real.dist_eq] using hy,hd,he.symm⟩

theorem Short.cross_pert (hs : Short U E H S) (hu : ContDiff ℝ ∞ U)
    (hf : flag e) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    (y : ℕ → Plane) (A : ℕ → Plane →L[ℝ] Plane) (c β : ℕ → ℝ)
    (hin : ∀ i : Fin N, input e z i = shortMix U H (input e z i).1 (y i.val))
    (htr : ∀ d : ℝ, ∀ i : Fin N, fderiv ℝ U (H*(input e z i).1,y i.val)
      (0,pert (A i.val) (c i.val) d) = pert (A (i.val+1)) (c (i.val+1)) d)
    (ha : ∀ i, cross (A i (1,0)) (A i (0,1)) = 1)
    (hv : ∀ i, dir (A i (1,0)) = Circle.exp (β i))
    (hd : ∀ i < N, |β (i+1) - β i| < π/4)
    (hb : 4*π ≤ β N - β 0) : crossings e S z := by
  have hgood : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ j ∈ Iic N, ∃ u : ℝ, |u-β j| < π/8 ∧
      (pert (A j) (c j) d).1 ≠ 0 ∧ dir (pert (A j) (c j) d) = Circle.exp u :=
    (eventually_all_finite (finite_Iic N)).mpr (fun j _ ↦ pert_angle (ha j) _ (hv j))
  obtain ⟨d,hg⟩ := hgood.exists
  let w (j) := pert (A j) (c j) d
  choose! φ hφ using hg
  refine hs.cross_count hu hf ht y w φ hin (htr d) (fun j hj ↦ (hφ j hj).2) ?_ ?_
  · intro i hi
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (hd i hi),abs_lt.mp (hφ i hi.le).1,abs_lt.mp (hφ (i+1) hi).1])
  · linarith [pi_pos,abs_lt.mp (hφ N (mem_Iic.mpr le_rfl)).1,abs_lt.mp (hφ 0 (Nat.zero_le _)).1]

def elapsed (e : Fin N → ℝ) (z : State × (Fin N → Plane)) (H : ℝ) (j : ℕ) :=
  (∑ i ∈ Finset.range j, (input e z i).1) * H

theorem elapsed_succ (j : ℕ) : elapsed e z H (j+1) = H*(input e z j).1 + elapsed e z H j := by
  unfold elapsed
  rw [Finset.sum_range_succ]
  ring

theorem elapsed_mid (hn : N = n+n) : elapsed (half N n) z H n = (n:ℝ)*H*z.1.1 := by
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      (input (half N n) z j).1 = z.1.1 := by simp [input,half_left hn (Finset.mem_range.mp hj)]
  rw [elapsed, Finset.sum_congr rfl he]
  simp
  ring

theorem elapsed_end (hn : N = n+n) : elapsed (half N n) z H N = (n:ℝ)*H := by
  have he := Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (input (half N n) z i).1) N
  simp only [Fin.cast_val_eq_self] at he
  rw [elapsed,← he,mass (half_flag hn)]
  push_cast [hn]
  ring

theorem slide_add (a t s : ℝ) (q : Plane) :
    slide a (t,slide a (s,q)) = slide a (t+s,q) := by
  simp only [slide]
  congr 1
  ring

theorem Short.orbit (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hf : flag e) (ht : z.1.1 ∈ Icc (0:ℝ) 1)
    {k : ℝ} (hc : spatialCritical e S k z) (hp : z.1.2 = 0)
    {q : Plane} (hq : q ∈ strip a) (hy : z.2 0 = F q) (j : ℕ) :
    z.2 j = F (slide a (elapsed e z H j,q)) := by
  induction j with
  | zero => simp [elapsed,slide,hy]
  | succ j ih =>
    have he := (hs.step hf ht hc (j : Fin N)).1
    rw [hp,smul_zero,add_zero,add_zero,ih, h.tube.flow_band
      (x := slide a (elapsed e z H j,q)) (lt_trans hq h.lt),slide_add] at he
    rw [elapsed_succ,Nat.cast_succ,he]

theorem advance (h : Tube F b) {x y : Plane} (hx : x ∈ strip b) (hy : y ∈ strip b)
    (he : F x = F y) (hl : x.1 < y.1) : 2*π ≤ y.1-x.1 := by
  by_contra! hh
  have hi := Circle.exp_injOn_Ico (a := x.1) (b := x.1+2*π) (by linarith)
    (show x.1 ∈ Ico x.1 (x.1 + 2*π) from ⟨le_rfl, by linarith [pi_pos]⟩)
    (show y.1 ∈ Ico x.1 (x.1 + 2*π) from ⟨hl.le,by linarith⟩)
    (h.inj _ hx _ hy he).2
  exact hl.ne hi

theorem Short.twice (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (ht : z.1.1 ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hc : spatialCritical (half N n) S r⁻¹ z) (hp : z.1.2 = 0)
    {q : Plane} (hq : q ∈ strip a) (hy : z.2 0 = F q) (hθ : Turns F a θ) :
    let X := fun j ↦ slide a (elapsed (half N n) z H j,q)
    4*π ≤ θ (X N) - θ (X 0) := by
  let X := fun j ↦ slide a (elapsed (half N n) z H j,q)
  have hX (j) : X j ∈ strip b := lt_trans hq h.lt
  have he (j : ℕ) : z.2 j = F (X j) :=
    hs.orbit h (half_flag hn) (Ioo_subset_Icc_self ht) hc hp hq hy j
  have hj := jump_eq hr hc
  have hmid : z.2 (↑n) = z.2 0 := by
    have hz : J (z.2 n - z.2 0) = 0 :=
      (smul_eq_zero.mp (hj.symm.trans hp)).resolve_left hr.ne'
    have h₁ := congrArg Prod.fst hz
    have h₂ := congrArg Prod.snd hz
    simp [J,sub_eq_zero] at h₁ h₂
    exact Prod.ext h₂ h₁.symm
  have h₁ : F (X 0) = F (X n) := by rw [← he,← he,Nat.cast_zero,hmid]
  have h₂ : F (X n) = F (X N) := by rw [← he,← he,Fin.natCast_self,hmid]
  have h₃ : (X 0).1 < (X n).1 := by
    simp only [X,slide,elapsed_mid hn]
    have hz : elapsed (half N n) z H 0 = 0 := by simp [elapsed]
    rw [hz,zero_mul,add_zero]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (mul_pos (positive_half hn) hs.pos) ht.1)
      (ramp_deriv h.pos hq))
  have h₄ : (X n).1 < (X N).1 := by
    simp only [X,slide,elapsed_mid hn,elapsed_end hn]
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (mul_lt_of_lt_one_right (mul_pos (positive_half hn) hs.pos) ht.2)
      (ramp_deriv h.pos hq)) _
  have ha := advance h.tube (hX _) (hX _) h₁ h₃
  have hb := advance h.tube (hX _) (hX _) h₂ h₄
  have hh : θ (X N) - θ (X 0) = (X N).1 - (X 0).1 :=
    hθ.diff q.2 (h.tube.inj _ (hX N) _ (hX 0) (h₁.trans h₂).symm).2
  change 4*π ≤ θ (X N) - θ (X 0)
  linarith

theorem Short.collision (hs : Short (flow F a b) E H S) (h : Energy F a b E)
    (hn : N = n+n) (ht : z.1.1 ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hc : spatialCritical (half N n) S r⁻¹ z) (hp : z.1.2 = 0)
    (hy : z.2 0 ∈ F '' strip a) (hθ : Turns F a θ)
    (hf : ∀ t : ℝ, |t| ≤ H → ∀ x ∈ strip a, |θ (slide a (t,x)) - θ x| < π/4) :
    crossings (half N n) S z := by
  obtain ⟨q,hq,hy⟩ := hy
  let e := half N n
  let T := elapsed e z H
  let X (j : ℕ) := slide a (T j,q)
  let y (j : ℕ) := F (X j)
  let A (j : ℕ) := fderiv ℝ F (X j)
  let c (j : ℕ) := T j * _root_.deriv (_root_.deriv (ramp a)) q.2
  let β (j : ℕ) := θ (X j)
  let t (j : ℕ) := H * (input e z j).1
  have hx (j) : X j ∈ strip b := lt_trans hq h.lt
  have hX (j : ℕ) : slide a (t j,X j) = X (j+1) := by
    unfold X T t
    rw [slide_add,elapsed_succ]
  have he (j : ℕ) : z.2 j = y j :=
    hs.orbit h (half_flag hn) (Ioo_subset_Icc_self ht) hc hp hq hy.symm j
  have ht' := Ioo_subset_Icc_self ht
  refine hs.cross_pert h.flow_smooth (half_flag hn) ht' y A c β ?_ ?_
    (fun j ↦ h.tube.area _ (hx j)) (fun j ↦ hθ.angle (X j) hq) ?_
    (hs.twice h hn ht hr hc hp hq hy.symm hθ)
  · intro i
    have h₁ := (hs.step (half_flag hn) ht' hc i).2.1
    have h₂ := he i.val
    rw [Fin.cast_val_eq_self] at h₂
    rw [hp,smul_zero,add_zero,h₂] at h₁
    exact h₁
  · intro d i
    have he' : H * (input (half N n) z i).1 = t i.val := by
      unfold t e; rw [Fin.cast_val_eq_self]
    rw [he']
    unfold y pert A
    rw [Tube.dflow h (hx i.val),hX]
    have hT : T (i.val+1) = t i.val + T i.val := elapsed_succ _
    have hq' : (X i.val).2 = q.2 := rfl
    simp only [c,hT,hq',zero_mul,zero_add]
    congr 2
    ring
  · intro i _
    have htime := good_time (half_flag hn) ht' (i : Fin N)
    have hsmall : |t i| ≤ H := by
      unfold t
      rw [abs_of_nonneg (mul_nonneg hs.pos.le htime.1)]
      exact mul_le_of_le_one_right hs.pos.le htime.2
    unfold β
    rw [← hX]
    exact hf _ hsmall (X i) hq

theorem Energy.hit (h : Energy F a b E) (hb : Enclosed E B)
    (hθ : Turns F a θ) (hr : 0 < r) : ∃ x y p, Hit F a r x y p := by
  obtain ⟨c,T,hT⟩ := h.generator
  obtain ⟨C,hC,hf⟩ := hθ.fine
  obtain ⟨H,hH,hh⟩ := exists_between (lt_min (div_pos hT.chart.pos (by norm_num : (0:ℝ)<3)) hC)
  obtain ⟨S,hs⟩ := hT.short hH (by linarith [(lt_min_iff.mp hh).1])
  let D := 2*B+3
  obtain ⟨n,hn⟩ := exists_nat_gt (r⁻¹*D^2/H)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  let N := n+n
  have : NeZero N := ⟨by unfold N; omega⟩
  have hnN : N = n+n := rfl
  obtain ⟨d,hd,hd',he⟩ := hs.edge h hnN hr
  have hbig : r⁻¹*D^2/2 < N/(4:ℝ)*H := by
    have hx := (div_lt_iff₀ hH).mp hn
    unfold N
    push_cast
    linarith
  obtain ⟨z,ht,hv,hc,hcr⟩ := Action.existence (hs.bounds h hb) (half_flag hnN) (inv_pos.mpr hr)
    (by unfold D; linarith : 2*B+2 < D) hbig hd hd' he
  have hsp : spatialCritical (half N n) S r⁻¹ z := fun v _ ↦ hc v
  have hy := hs.transition h hnN hr (Ioo_subset_Icc_self ht) hsp hv
  refine ⟨_,_,_,hs.hit h hnN hr (Ioo_subset_Icc_self ht) hc hy ?_⟩
  intro hp
  exact hcr (hs.collision h hnN ht hr hsp hp hy hθ
    (fun t ht ↦ hf t (ht.trans_lt (lt_min_iff.mp hh).2)))

def shiftedCollar (g : ℝ → Plane) (p x : Plane) := collar g x - p

theorem tube_of_good (hg : Regular g) {δ : ℝ} (hb : 0 < b)
    (hw : ∀ x y : Plane, |x.2| < b → |y.2| < b → goodPair g δ x y)
    (p : Plane) : Tube (shiftedCollar g p) b := by
  refine ⟨hb,fun s t ↦ congrArg (· - p) (collar_period hg s t), ?_,?_,?_⟩
  · intro x hx
    exact (collar_smooth hg (hw x x hx hx).1).sub contDiffAt_const
  · intro x hx
    unfold shiftedCollar
    rw [fderiv_sub_const]
    exact collar_area hg (hw x x hx hx).1
  · intro x hx y hy he
    exact (hw _ _ hx hy).2.1 (sub_left_inj.mp he)

theorem shifted_tangent (hg : Regular g) (p : Plane) (s : ℝ) :
    tangent (shiftedCollar g p) (s,0) = deriv g s := by
  have hd := chain ((collar_smooth hg (x := (s,0)) (by simp [disc])).differentiableAt (by simp))
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (0:ℝ))) rfl
  simp only [base_eq] at hd
  unfold tangent shiftedCollar
  rw [fderiv_sub_const]
  exact hd.deriv.symm

theorem farther (hg : Regular g) (hm : ∀ s, (g s).1 ≤ (g 0).1)
    (hy : 0 < (deriv g 0).2) (ha : 0 < a) (p : Plane) (s : ℝ) :
    (shiftedCollar g p (s,0)).1 < (shiftedCollar g p (0,-a)).1 := by
  rw [shiftedCollar,shiftedCollar,base_eq,Prod.fst_sub,Prod.fst_sub]
  have h₁ : offset g (0,-a) < 0 := by
    unfold offset
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_lt_zero.mpr ha))
      (by positivity)
  have h₂ : (normal g 0).1 < 0 := by
    rw [normal,Prod.smul_fst,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (pos_sq (hg.velocity 0))) (neg_lt_zero.mpr hy)
  rw [collar,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  exact sub_lt_sub_right ((hm s).trans_lt (lt_add_of_pos_right _
    (mul_pos_of_neg_of_neg h₁ h₂))) _

theorem collar_hit (hg : Regular g) (hm : ∀ s, (g s).1 ≤ (g 0).1)
    (hx : (deriv g 0).1 = 0) (hy : 0 < (deriv g 0).2)
    {δ : ℝ} (hb : 0 < b) (hw : ∀ x y : Plane, |x.2| < b → |y.2| < b → goodPair g δ x y)
    (hr : 0 < r) :
    ∃ a : ℝ, a < b ∧ ∃ c x y p, Hit (shiftedCollar g c) a r x y p := by
  let a := b/2
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by unfold a; linarith
  let q : Plane := (0,(a+b)/2)
  have hq : q ∈ strip b := by
    change |(a+b)/2| < b
    rw [abs_of_pos (by positivity)]; linarith
  let c := collar g q
  let F := shiftedCollar g c
  have ht : Tube F b := tube_of_good hg hb hw c
  obtain ⟨E,hs,he,hf⟩ := ht.energy ha hab
  have h : Energy F a b E := ⟨ht,ha,hab,hs,he,hf⟩
  obtain ⟨B,hB⟩ := h.enclosed (farther hg hm hy ha c) hq
    (by dsimp [q]; linarith) (sub_self _)
  obtain ⟨θ,hθ⟩ := ht.turns ha hab hg hm hx hy (shifted_tangent hg c)
  exact ⟨a,hab,c,h.hit hB hθ hr⟩

theorem Hit.approx {γ : Circle → ℝ²} (hg : Regular g)
    (hrange : range g = range (xy ∘ γ ∘ Circle.exp))
    {δ : ℝ} (hw : ∀ x y : Plane, |x.2| < b → |y.2| < b → goodPair g δ x y)
    (hab : a < b) {c x y p : Plane} (h : Hit (shiftedCollar g c) a r x y p) :
    ∃ (Γ : Circle → ℝ²) (a b c d : Circle) (p : ℝ²),
      (∀ u v, dist (Γ u - Γ v) (γ u - γ v) ≤ δ * ‖Γ u - Γ v‖) ∧
      Γ c = Γ b + p ∧ Γ d = Γ a + p ∧ p ≠ 0 ∧
      ⟪Γ b - Γ a, p⟫ = 0 ∧ ‖p‖ = r * ‖Γ b - Γ a‖ := by
  have hs (z : Circle) : ∃ t, g t = xy (γ z) := by
    change xy (γ z) ∈ range g
    rw [hrange]
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    exact ⟨t,rfl⟩
  choose f hf using hs
  obtain ⟨q,hq,hx,⟨t,hy⟩,⟨s,hs⟩,⟨u,hu⟩⟩ := h.levels
  have hh : |q.2| < b := lt_trans hq hab
  let Γ (z : Circle) := xy.symm (shiftedCollar g c (f z,q.2))
  have hΓ (t : ℝ) : ∃ z, Γ z = point (shiftedCollar g c (t,q.2)) := by
    have he : g t ∈ range (xy ∘ γ ∘ Circle.exp) := hrange ▸ mem_range_self t
    obtain ⟨w,hw⟩ := he
    have he' : Circle.exp (f (Circle.exp w)) = Circle.exp t :=
      hg.inject _ _ ((hf _).trans hw)
    refine ⟨Circle.exp w,?_⟩
    change point (collar g _ - c) = point (collar g _ - c)
    rw [show collar g (f (Circle.exp w),q.2) = collar g (t,q.2) from
      periodic_same (collar_period hg q.2) he']
  obtain ⟨A,hA⟩ := hΓ q.1
  obtain ⟨B,hB⟩ := hΓ t
  obtain ⟨C,hC⟩ := hΓ s
  obtain ⟨D,hD⟩ := hΓ u
  change Γ A = point (shiftedCollar g c q) at hA
  rw [← hx] at hA
  rw [← hy] at hB
  rw [← hs,point_add] at hC
  rw [← hu,point_add] at hD
  refine ⟨Γ,A,B,C,D,point p,?_,by rw [hC,hB],by rw [hD,hA],?_,
    by rw [hB,hA]; exact h.orth,by rw [hB,hA]; exact h.ratio⟩
  · intro i j
    have h₁ := (hw (f i,q.2) (f j,q.2) hh hh).2.2 rfl
    simp only [hf,ContinuousLinearEquiv.symm_apply_apply] at h₁
    simpa only [Γ,shiftedCollar,map_sub,sub_sub_sub_cancel_right] using h₁
  · exact fun he ↦ h.nonzero (xy.symm.injective (he.trans (map_zero xy.symm).symm))

end Curve

end OMA

end

theorem OMA.solution : type_of% @InscribedSquare.exists_inscribed_rectangle_of_smooth := by
  intro γ hγ r hr
  apply OMA.of_nearby_jumps hγ hr
  intro δ hδ
  obtain ⟨g,hg,hg',hm,hx,hy⟩ := OMA.Curve.orient (OMA.Curve.regular hγ)
  obtain ⟨b,hb,hw⟩ := OMA.Curve.width hg hδ
  obtain ⟨a,hab,c,x,y,p,h⟩ := OMA.Curve.collar_hit hg hm hx hy hb hw hr
  exact h.approx hg hg' hw hab

