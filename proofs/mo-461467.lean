import OMAStatements.S_mo_461467
import Mathlib

-- Problem: Convergence of diffeomorphisms
-- Upstream: formal-conjectures statements/mo-461467.lean:0 (declaration OMA.S_mo_461467.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

section ModA1

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467

section JC
variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convergence of jets up to order `k` at `z`. -/
def JC (l : Filter ι) : ∀ (_ : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (_ : ι → E → F) (_ : E → F) (_ : E), Prop
  | 0, _, _, _, f, f0, z => Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z))
  | k+1, _, _, _, f, f0, z =>
      Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)) ∧
      (∀ᶠ p : ι × E in l ×ˢ 𝓝 z, DifferentiableAt ℝ (f p.1) p.2) ∧
      (∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f0 y) ∧
      JC l k (fun i => fderiv ℝ (f i)) (fderiv ℝ f0) z

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {l : Filter ι}

lemma ev_ev {P : ι × E → Prop} {z : E} (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p) :
    ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, ∀ᶠ y in 𝓝 p.2, P (p.1, y) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  exact eventually_prod_iff.2 ⟨pa, ha, _, eventually_eventually_nhds.2 hb,
    fun hx _ hy => hy.mono fun _ h' => hab hx h'⟩

lemma JC.tendsto {k : ℕ} {f : ι → E → F} {f0 : E → F} {z : E} (h : JC l k f f0 z) :
    Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma JC.of_succ : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f0 : E → F} {z : E}, JC l (k+1) f f0 z → JC l k f f0 z
  | 0, _, _, _, _, _, _, h => h.1
  | _+1, _, _, _, _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_succ⟩

lemma JC.mono {k m : ℕ} (hkm : k ≤ m) {f : ι → E → F} {f0 : E → F} {z : E}
    (h : JC l m f f0 z) : JC l k f f0 z := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih h.of_succ

lemma JC.mono_left {l' : Filter ι} (hl : l' ≤ l) : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ι → E → F} {f0 : E → F} {z : E}, JC l k f f0 z → JC l' k f f0 z
  | 0, _, _, _, _, _, _, h => Tendsto.mono_left h (prod_mono_left _ hl)
  | _+1, _, _, _, _, _, _, h => ⟨h.1.mono_left (prod_mono_left _ hl),
      h.2.1.filter_mono (prod_mono_left _ hl), h.2.2.1, h.2.2.2.mono_left hl⟩

lemma JC.congr : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ι → E → F} {f0 f0' : E → F} {z : E},
    (∀ᶠ p : ι × E in l ×ˢ 𝓝 z, f p.1 p.2 = f' p.1 p.2) → (f0 =ᶠ[𝓝 z] f0') →
    JC l k f f0 z → JC l k f' f0' z
  | 0, _, _, _, f, f', f0, f0', z, h1, h2, h => by
      have h3 : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)) := h
      rw [h2.eq_of_nhds] at h3
      exact h3.congr' h1
  | k+1, _, _, _, f, f', f0, f0', z, h1, h2, h => by
      have e1 : ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, f p.1 =ᶠ[𝓝 p.2] f' p.1 := ev_ev h1
      have e2 : ∀ᶠ y in 𝓝 z, f0 =ᶠ[𝓝 y] f0' := h2.eventuallyEq_nhds
      refine ⟨JC.congr (k := 0) h1 h2 h.1, ?_, ?_, ?_⟩
      · filter_upwards [e1, h.2.1] with p hp hd using (hp.differentiableAt_iff).1 hd
      · filter_upwards [e2, h.2.2.1] with p hp hd using (hp.differentiableAt_iff).1 hd
      · refine JC.congr ?_ ?_ h.2.2.2
        · filter_upwards [e1] with p hp using hp.fderiv_eq
        · filter_upwards [e2] with p hp using hp.fderiv_eq

lemma JC.const_fun : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : E}, ContDiffAt ℝ k f z → JC l k (fun _ => f) f z
  | 0, _, _, _, f, z, h => (h.continuousAt.tendsto.comp tendsto_snd :)
  | k+1, _, _, _, f, z, h => by
      have h1 : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by
        filter_upwards [h.eventually (by simp)] with y hy
        exact hy.differentiableAt (by simp)
      refine ⟨h.continuousAt.tendsto.comp tendsto_snd, tendsto_snd.eventually h1, h1, ?_⟩
      exact JC.const_fun (h.fderiv_right (m := k) (by simp))

lemma JC.clm (L : F →L[ℝ] G) : ∀ {k : ℕ} {f : ι → E → F} {f0 : E → F} {z : E},
    JC l k f f0 z → JC l k (fun i x => L (f i x)) (fun x => L (f0 x)) z := by
  intro k
  induction k generalizing F G with
  | zero => intro f f0 z h; exact (L.continuous.tendsto _).comp h
  | succ k ih =>
    intro f f0 z h
    refine ⟨(L.continuous.tendsto _).comp h.1, ?_, ?_, ?_⟩
    · filter_upwards [h.2.1] with p hp using L.differentiableAt.comp _ hp
    · filter_upwards [h.2.2.1] with p hp using L.differentiableAt.comp _ hp
    · refine JC.congr ?_ ?_ (ih (ContinuousLinearMap.compL ℝ E F G L) h.2.2.2)
      · filter_upwards [h.2.1] with p hp
        exact ((L.hasFDerivAt.comp p.2 hp.hasFDerivAt).fderiv).symm
      · filter_upwards [h.2.2.1] with p hp
        exact ((L.hasFDerivAt.comp p hp.hasFDerivAt).fderiv).symm

lemma JC.add : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ι → E → F} {f0 g0 : E → F} {z : E}, JC l k f f0 z → JC l k g g0 z →
    JC l k (fun i x => f i x + g i x) (fun x => f0 x + g0 x) z
  | 0, _, _, _, _, _, _, _, _, h1, h2 => Tendsto.add h1 h2
  | k+1, _, _, _, _, _, _, _, _, h1, h2 => by
      refine ⟨h1.1.add h2.1, ?_, ?_, ?_⟩
      · filter_upwards [h1.2.1, h2.2.1] with p a b using a.add b
      · filter_upwards [h1.2.2.1, h2.2.2.1] with p a b using a.add b
      · refine JC.congr ?_ ?_ (JC.add h1.2.2.2 h2.2.2.2)
        · filter_upwards [h1.2.1, h2.2.1] with p a b using (fderiv_fun_add a b).symm
        · filter_upwards [h1.2.2.1, h2.2.2.1] with p a b using (fderiv_fun_add a b).symm

lemma JC.bilin (B : F →L[ℝ] G →L[ℝ] H) : ∀ {k : ℕ} {f : ι → E → F} {f0 : E → F}
    {g : ι → E → G} {g0 : E → G} {z : E}, JC l k f f0 z → JC l k g g0 z →
    JC l k (fun i x => B (f i x) (g i x)) (fun x => B (f0 x) (g0 x)) z := by
  intro k
  have key : ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
      (B : F →L[ℝ] G →L[ℝ] H) {f : ι → E → F} {f0 : E → F}
      {g : ι → E → G} {g0 : E → G} {z : E},
      Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)) →
      Tendsto (fun p : ι × E => g p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (g0 z)) →
      Tendsto (fun p : ι × E => B (f p.1 p.2) (g p.1 p.2)) (l ×ˢ 𝓝 z) (𝓝 (B (f0 z) (g0 z))) := by
    intro F G H _ _ _ _ _ _ B f f0 g g0 z h1 h2
    exact ((B.continuous₂.tendsto (f0 z, g0 z)).comp (h1.prodMk_nhds h2) :)
  induction k generalizing F G H with
  | zero => intro f f0 g g0 z h1 h2; exact key B h1 h2
  | succ k ih =>
    intro f f0 g g0 z h1 h2
    have hd : ∀ {f : E → F} {g : E → G} {x : E}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
        HasFDerivAt (fun x => B (f x) (g x)) (B.precompR E (f x) (fderiv ℝ g x) +
          B.precompL E (fderiv ℝ f x) (g x)) x := by
      intro f g x a b
      exact B.hasFDerivAt_of_bilinear a.hasFDerivAt b.hasFDerivAt
    refine ⟨key B h1.1 h2.1, ?_, ?_, ?_⟩
    · filter_upwards [h1.2.1, h2.2.1] with p a b using (hd a b).differentiableAt
    · filter_upwards [h1.2.2.1, h2.2.2.1] with p a b using (hd a b).differentiableAt
    · refine JC.congr ?_ ?_ ((ih (B.precompR E) h1.of_succ h2.2.2.2).add
        (ih (B.precompL E) h1.2.2.2 h2.of_succ))
      · filter_upwards [h1.2.1, h2.2.1] with p a b using (hd a b).fderiv.symm
      · filter_upwards [h1.2.2.1, h2.2.2.1] with p a b using (hd a b).fderiv.symm

lemma tendsto_joint {f : ι → E → F} {f0 : E → F} {z : E}
    (h : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z))) :
    Tendsto (fun p : ι × E => (p.1, f p.1 p.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (f0 z)) :=
  tendsto_fst.prodMk h

lemma JC.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] : ∀ {k : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → E' → F} {g0 : E' → F} {f : ι → E → E'} {f0 : E → E'} {z : E},
    JC l k g g0 (f0 z) → JC l k f f0 z → JC l k (fun i x => g i (f i x)) (fun x => g0 (f0 x)) z
  | 0, _, _, _, g, g0, f, f0, z, h1, h2 => (h1.tendsto.comp (tendsto_joint h2) :)
  | k+1, _, _, _, g, g0, f, f0, z, h1, h2 => by
      have c0 : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g0 (f0 y) :=
        (h2.2.2.1.self_of_nhds.continuousAt.tendsto).eventually h1.2.2.1
      have ci := (tendsto_joint h2.1).eventually h1.2.1
      refine ⟨h1.1.comp (tendsto_joint h2.1), ?_, ?_, ?_⟩
      · filter_upwards [ci, h2.2.1] with p a b using DifferentiableAt.comp p.2 a b
      · filter_upwards [c0, h2.2.2.1] with p a b using DifferentiableAt.comp p a b
      · refine JC.congr ?_ ?_ (JC.bilin (ContinuousLinearMap.compL ℝ E E' _)
          (JC.comp h1.2.2.2 h2.of_succ) h2.2.2.2)
        · filter_upwards [ci, h2.2.1] with p a b using (fderiv_comp p.2 a b).symm
        · filter_upwards [c0, h2.2.2.1] with p a b using (fderiv_comp p a b).symm

lemma JC.comp_left {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : ℕ}
    {g : E' → F} {f : ι → E → E'} {f0 : E → E'} {z : E}
    (hg : ContDiffAt ℝ k g (f0 z)) (h2 : JC l k f f0 z) :
    JC l k (fun i x => g (f i x)) (fun x => g (f0 x)) z :=
  JC.comp (JC.const_fun hg) h2

lemma JC.prodMk {k : ℕ} {f : ι → E → F} {f0 : E → F} {g : ι → E → G} {g0 : E → G} {z : E}
    (h1 : JC l k f f0 z) (h2 : JC l k g g0 z) :
    JC l k (fun i x => (f i x, g i x)) (fun x => (f0 x, g0 x)) z := by
  have := (h1.clm (ContinuousLinearMap.inl ℝ F G)).add (h2.clm (ContinuousLinearMap.inr ℝ F G))
  simpa using this

lemma JC.neg {k : ℕ} {f : ι → E → F} {f0 : E → F} {z : E} (h : JC l k f f0 z) :
    JC l k (fun i x => - f i x) (fun x => - f0 x) z := by
  simpa using h.clm (-(ContinuousLinearMap.id ℝ F))

lemma JC.sub {k : ℕ} {f g : ι → E → F} {f0 g0 : E → F} {z : E}
    (h1 : JC l k f f0 z) (h2 : JC l k g g0 z) :
    JC l k (fun i x => f i x - g i x) (fun x => f0 x - g0 x) z := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

lemma JC.const {k : ℕ} (c : F) (z : E) : JC l k (fun _ _ => c) (fun _ => c) z :=
  JC.const_fun contDiffAt_const

lemma JC.sum {α : Type*} (s : Finset α) {k : ℕ} {f : α → ι → E → F} {f0 : α → E → F} {z : E}
    (h : ∀ a ∈ s, JC l k (f a) (f0 a) z) :
    JC l k (fun i x => ∑ a ∈ s, f a i x) (fun x => ∑ a ∈ s, f0 a x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JC.const (l := l) (0 : F) z
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

lemma JC.mul {k : ℕ} {f g : ι → E → ℝ} {f0 g0 : E → ℝ} {z : E}
    (h1 : JC l k f f0 z) (h2 : JC l k g g0 z) :
    JC l k (fun i x => f i x * g i x) (fun x => f0 x * g0 x) z := by
  simpa using JC.bilin (ContinuousLinearMap.mul ℝ ℝ) h1 h2

lemma JC.smul {k : ℕ} {f : ι → E → ℝ} {f0 : E → ℝ} {g : ι → E → F} {g0 : E → F} {z : E}
    (h1 : JC l k f f0 z) (h2 : JC l k g g0 z) :
    JC l k (fun i x => f i x • g i x) (fun x => f0 x • g0 x) z := by
  simpa using JC.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h1 h2

lemma JC.clm_apply {k : ℕ} {f : ι → E → F →L[ℝ] G} {f0 : E → F →L[ℝ] G} {g : ι → E → F} {g0 : E → F}
    {z : E} (h1 : JC l k f f0 z) (h2 : JC l k g g0 z) :
    JC l k (fun i x => f i x (g i x)) (fun x => f0 x (g0 x)) z := by
  simpa using JC.bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) h1 h2

lemma JC.inv {k : ℕ} {f : ι → E → ℝ} {f0 : E → ℝ} {z : E}
    (h1 : JC l k f f0 z) (h0 : f0 z ≠ 0) :
    JC l k (fun i x => (f i x)⁻¹) (fun x => (f0 x)⁻¹) z :=
  JC.comp_left (g := fun t : ℝ => t⁻¹) (contDiffAt_inv ℝ h0) h1

/-- The derivative of the limit is the limit of derivatives. -/
lemma hasFDerivAt_lim [l.NeBot] {f : ι → E → F} {f0 : E → F} {D : E → E →L[ℝ] F} {W : Set E}
    (hW : IsOpen W)
    (h0 : ∀ z ∈ W, Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)))
    (hd : ∀ z ∈ W, ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, DifferentiableAt ℝ (f p.1) p.2)
    (h1 : ∀ z ∈ W, Tendsto (fun p : ι × E => fderiv ℝ (f p.1) p.2) (l ×ˢ 𝓝 z) (𝓝 (D z)))
    {z : E} (hz : z ∈ W) : HasFDerivAt f0 (D z) z := by
  have hpt : ∀ y ∈ W, Tendsto (fun i => fderiv ℝ (f i) y) l (𝓝 (D y)) := fun y hy =>
    (h1 y hy).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hDc : Tendsto D (𝓝 z) (𝓝 (D z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2 := (Metric.tendsto_nhds.1 (h1 z hz)) (ε/2) (half_pos hε)
    obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h2
    filter_upwards [hb, hW.mem_nhds hz] with y hy hyW
    have : dist (D y) (D z) ≤ ε/2 :=
      le_of_tendsto ((hpt y hyW).dist tendsto_const_nhds) (ha.mono fun i hi => (hab hi hy).le)
    linarith
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := l) (f := f) (f' := fun i => fderiv ℝ (f i))
    (g' := D) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have h2 := (Metric.tendsto_nhds.1 (h1 z hz)) (ε/2) (half_pos hε)
    have h3 := (Metric.tendsto_nhds.1 hDc) (ε/2) (half_pos hε)
    filter_upwards [h2, tendsto_snd.eventually h3] with p a b
    calc _ ≤ dist (D p.2) (D z) + dist (D z) (fderiv ℝ (f p.1) p.2) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (D z)]; linarith
  · filter_upwards [hd z hz] with p hp using hp.hasFDerivAt
  · filter_upwards [hW.mem_nhds hz] with y hy
    exact (h0 y hy).comp (tendsto_id.prodMk tendsto_const_nhds)

end JC
end OMA.P461467

end ModA1

section ModA2

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467

section JC2
variable {ι : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {l : Filter ι}

lemma JC.iter : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f0 : E → F} {z : E}, JC l k f f0 z → ∀ j ≤ k,
    Tendsto (fun p : ι × E => iteratedFDeriv ℝ j (f p.1) p.2) (l ×ˢ 𝓝 z)
      (𝓝 (iteratedFDeriv ℝ j f0 z))
  | k, F, _, _, f, f0, z, h, 0, _ => by
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp]
      exact ((LinearIsometryEquiv.continuous _).tendsto _).comp h.tendsto
  | k+1, F, _, _, f, f0, z, h, j+1, hj => by
      have := JC.iter h.2.2.2 j (by omega)
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp]
      exact ((LinearIsometryEquiv.continuous _).tendsto _).comp this

lemma JC.of_iter : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f0 : E → F} {z : E},
    (∀ᶠ p : ι × E in l ×ˢ 𝓝 z, ContDiffAt ℝ k (f p.1) p.2) → ContDiffAt ℝ k f0 z →
    (∀ j ≤ k, Tendsto (fun p : ι × E => iteratedFDeriv ℝ j (f p.1) p.2) (l ×ˢ 𝓝 z)
      (𝓝 (iteratedFDeriv ℝ j f0 z))) → JC l k f f0 z
  | 0, F, _, _, f, f0, z, _, _, h => by
      have := h 0 le_rfl
      have h2 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp this
      simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def, JC] using h2
  | k+1, F, _, _, f, f0, z, h1, h2, h => by
      refine ⟨?_, ?_, ?_, JC.of_iter ?_ (h2.fderiv_right (m := k) (by simp)) ?_⟩
      · have := h 0 (by omega)
        have h2 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp this
        simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def, JC] using h2
      · filter_upwards [h1] with p hp using hp.differentiableAt (by simp)
      · filter_upwards [h2.eventually (by simp)] with p hp using hp.differentiableAt (by simp)
      · filter_upwards [h1] with p hp using hp.fderiv_right (m := k) (by simp)
      · intro j hj
        have := h (j+1) (by omega)
        simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp] at this
        have h3 := ((continuousMultilinearCurryRightEquiv' ℝ j E F).continuous.tendsto _).comp this
        simpa [Function.comp_def] using h3

lemma tendsto_joint_of_ultra {α : Type*} {β : Type*} {φ : ι × α → β} {m : Filter α} {n : Filter β}
    (h : ∀ V : Ultrafilter ι, (V : Filter ι) ≤ l → Tendsto φ ((V : Filter ι) ×ˢ m) n) :
    Tendsto φ (l ×ˢ m) n := by
  rw [tendsto_iff_ultrafilter]
  intro g hg
  have h1 : ((g.map Prod.fst : Ultrafilter ι) : Filter ι) ≤ l := by
    rw [Ultrafilter.coe_map]
    exact (map_mono hg).trans tendsto_fst
  have h2 : (g : Filter (ι × α)) ≤ ((g.map Prod.fst : Ultrafilter ι) : Filter ι) ×ˢ m := by
    rw [Ultrafilter.coe_map]
    exact (le_prod.2 ⟨tendsto_map, tendsto_snd.mono_left hg⟩)
  exact (h _ h1).mono_left h2

lemma JC.of_apply {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E') {k : ℕ} {f : ι → E → E' →L[ℝ] F} {f0 : E → E' →L[ℝ] F}
    {z : E} (h : ∀ m, JC l k (fun i x => f i x (b m)) (fun x => f0 x (b m)) z) :
    JC l k f f0 z := by
  have key : ∀ A : E' →L[ℝ] F, A = ∑ m, ContinuousLinearMap.smulRightL ℝ E' F
      (LinearMap.toContinuousLinearMap (b.coord m)) (A (b m)) := by
    intro A
    ext v
    have h3 := congrArg A (b.sum_repr v).symm
    rw [h3, map_sum]
    simp
  have h2 := JC.sum Finset.univ (fun m _ => (h m).clm (ContinuousLinearMap.smulRightL ℝ E' F
      (LinearMap.toContinuousLinearMap (b.coord m))))
  refine JC.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_) h2
  · exact (key (f p.1 p.2)).symm
  · exact (key (f0 p)).symm

/-- Joint eventually gives a uniform ball. -/
lemma ev_ball {P : ι × E → Prop} {z : E} (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p) :
    ∃ r > 0, ∀ᶠ i in l, ∀ x ∈ Metric.ball z r, P (i, x) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, hr2⟩ := Metric.eventually_nhds_iff_ball.1 hb
  exact ⟨r, hr, ha.mono fun i hi x hx => hab hi (hr2 x hx)⟩

lemma ev_of_ball {P : ι × E → Prop} {z : E} {r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ i in l, ∀ x ∈ Metric.ball z r, P (i, x)) : ∀ᶠ p in l ×ˢ 𝓝 z, P p :=
  eventually_prod_iff.2 ⟨_, h, _, Metric.ball_mem_nhds z hr, fun hx _ hy => hx _ hy⟩

/-- Bounded value and derivative: joint limits along an ultrafilter exist. -/
lemma exists_lim [FiniteDimensional ℝ F] (V : Ultrafilter ι) {f : ι → E → F} {W : Set E}
    (h : ∀ z ∈ W, ∃ C : ℝ, ∀ᶠ p : ι × E in (V : Filter ι) ×ˢ 𝓝 z,
      DifferentiableAt ℝ (f p.1) p.2 ∧ ‖f p.1 p.2‖ ≤ C ∧ ‖fderiv ℝ (f p.1) p.2‖ ≤ C) :
    ∃ f0 : E → F, ∀ z ∈ W, JC (V : Filter ι) 0 f f0 z := by
  have := FiniteDimensional.proper_real F
  have h1 : ∀ z ∈ W, ∃ a, Tendsto (fun i => f i z) V (𝓝 a) := by
    intro z hz
    obtain ⟨C, hC⟩ := h z hz
    obtain ⟨r, hr, hb⟩ := ev_ball hC
    have h2 : ∀ᶠ i in (V : Filter ι), f i z ∈ Metric.closedBall (0:F) C := by
      filter_upwards [hb] with i hi
      simpa using (hi z (Metric.mem_ball_self hr)).2.1
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0:F) C).ultrafilter_le_nhds (V.map fun i => f i z)
      (le_principal_iff.2 (mem_map.2 h2))
    exact ⟨a, by simpa [Tendsto] using ha⟩
  classical
  refine ⟨fun z => if hz : z ∈ W then (h1 z hz).choose else 0, fun z hz => ?_⟩
  have h2 := (h1 z hz).choose_spec
  set a := (h1 z hz).choose with ha
  obtain ⟨C, hC⟩ := h z hz
  obtain ⟨r, hr, hb⟩ := ev_ball hC
  show Tendsto _ _ _
  simp only [hz, dif_pos]
  rw [← ha]
  have h3 : ∀ᶠ p : ι × E in (V : Filter ι) ×ˢ 𝓝 z, dist (f p.1 p.2) a ≤
      C * dist p.2 z + dist (f p.1 z) a := by
    refine ev_of_ball hr ?_
    filter_upwards [hb] with i hi x hx
    refine (dist_triangle _ (f i z) _).trans ?_
    gcongr
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hi y hy).1)
      (fun y hy => (hi y hy).2.2) (Metric.mem_ball_self hr) hx
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h3 ?_
  have h4 : Tendsto (fun p : ι × E => dist p.2 z) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 0) := by
    have : Tendsto (fun y : E => dist y z) (𝓝 z) (𝓝 (dist z z)) :=
      (continuous_id.dist continuous_const).tendsto z
    rw [dist_self] at this
    exact this.comp tendsto_snd
  have h5 : Tendsto (fun p : ι × E => dist (f p.1 z) a) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 h2).comp tendsto_fst
  simpa using (h4.const_mul C).add h5

lemma JC.unique [l.NeBot] {k m : ℕ} {f : ι → E → F} {f0 f1 : E → F} {z : E}
    (h : JC l k f f0 z) (h' : JC l m f f1 z) : f0 z = f1 z :=
  tendsto_nhds_unique h.tendsto h'.tendsto

lemma JC.pt {k : ℕ} {f : ι → E → F} {f0 : E → F} {z : E} (h : JC l k f f0 z) :
    Tendsto (fun i => f i z) l (𝓝 (f0 z)) :=
  h.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)

/-- If the maps converge and the derivatives converge to something with `k` jets on an open set,
then the maps converge with `k+1` jets. -/
lemma JC.succ_of [l.NeBot] {k : ℕ} {f : ι → E → F} {f0 : E → F} {D : E → E →L[ℝ] F} {W : Set E}
    (hW : IsOpen W) (h0 : ∀ z ∈ W, JC l 0 f f0 z)
    (hd : ∀ z ∈ W, ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, DifferentiableAt ℝ (f p.1) p.2)
    (h1 : ∀ z ∈ W, JC l k (fun i => fderiv ℝ (f i)) D z) :
    ∀ z ∈ W, JC l (k+1) f f0 z ∧ HasFDerivAt f0 (D z) z := by
  have key : ∀ z ∈ W, HasFDerivAt f0 (D z) z := fun z hz =>
    hasFDerivAt_lim hW h0 hd (fun z hz => (h1 z hz).tendsto) hz
  intro z hz
  refine ⟨⟨h0 z hz, hd z hz, ?_, ?_⟩, key z hz⟩
  · filter_upwards [hW.mem_nhds hz] with y hy using (key y hy).differentiableAt
  · refine JC.congr (Eventually.of_forall fun _ => rfl) ?_ (h1 z hz)
    filter_upwards [hW.mem_nhds hz] with y hy using (key y hy).fderiv.symm

/-- All derivatives locally bounded: all jets converge along an ultrafilter. -/
lemma exists_lim_smooth (V : Ultrafilter ι) {W : Set E} (hW : IsOpen W) [FiniteDimensional ℝ E] :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : ι → E → F},
    (∀ z ∈ W, ∀ j ≤ k + 1, ∃ C : ℝ, ∀ᶠ p : ι × E in (V : Filter ι) ×ˢ 𝓝 z,
      ContDiffAt ℝ (k+1 : ℕ) (f p.1) p.2 ∧ ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C) →
    ∃ f0 : E → F, ∀ z ∈ W, JC (V : Filter ι) k f f0 z := by
  have base : ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ι → E → F},
    (∀ z ∈ W, ∀ j ≤ k + 1, ∃ C : ℝ, ∀ᶠ p : ι × E in (V : Filter ι) ×ˢ 𝓝 z,
      ContDiffAt ℝ (k+1 : ℕ) (f p.1) p.2 ∧ ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C) →
    ∃ f0 : E → F, ∀ z ∈ W, JC (V : Filter ι) 0 f f0 z := by
    intro k F _ _ _ f h
    refine exists_lim V fun z hz => ?_
    obtain ⟨C0, h0⟩ := h z hz 0 (by omega)
    obtain ⟨C1, h1⟩ := h z hz 1 (by omega)
    refine ⟨max C0 C1, ?_⟩
    filter_upwards [h0, h1] with p a b
    refine ⟨a.1.differentiableAt (by simp), ?_, ?_⟩
    · have := a.2
      rw [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    · have := b.2
      rw [norm_iteratedFDeriv_one] at this
      exact this.trans (le_max_right _ _)
  intro k
  induction k with
  | zero => intro F _ _ _ f h; exact base 0 h
  | succ k ih =>
    intro F _ _ _ f h
    obtain ⟨f0, h0⟩ := base (k+1) h
    obtain ⟨D, hD⟩ := ih (f := fun i => fderiv ℝ (f i)) (by
      intro z hz j hj
      obtain ⟨C, hC⟩ := h z hz (j+1) (by omega)
      refine ⟨C, ?_⟩
      filter_upwards [hC] with p a
      refine ⟨a.1.fderiv_right (m := (k+1 : ℕ)) (by norm_cast), ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact a.2)
    refine ⟨f0, fun z hz => (JC.succ_of hW h0 ?_ hD z hz).1⟩
    intro z hz
    obtain ⟨C, hC⟩ := h z hz 0 (by omega)
    filter_upwards [hC] with p a using a.1.differentiableAt (by simp)

end JC2
end OMA.P461467

end ModA2

section ModB1

open Filter Topology Set Manifold ContDiff MeasureTheory Convolution FourierTransform ComplexConjugate

namespace OMA.P461467
noncomputable section

/-- weight -/
def wt (δ : ℝ) (k : ℕ) (ξ : ℂ) : ℝ := (1 + δ * ‖ξ‖) ^ k

lemma wt_cont (δ : ℝ) (k : ℕ) : Continuous (wt δ k) := by unfold wt; fun_prop
lemma wt_one_le {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (ξ : ℂ) : 1 ≤ wt δ k ξ :=
  one_le_pow₀ (by have := norm_nonneg ξ; nlinarith [mul_nonneg hδ this])
lemma wt_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (ξ : ℂ) : 0 ≤ wt δ k ξ :=
  zero_le_one.trans (wt_one_le hδ k ξ)
lemma wt_sub {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) (ξ η : ℂ) : wt δ k ξ ≤ wt δ k η * wt δ k (ξ - η) := by
  unfold wt
  rw [← mul_pow]
  have h1 := norm_nonneg ξ
  have h2 := norm_nonneg η
  have h3 := norm_nonneg (ξ - η)
  have h4 : ‖ξ‖ ≤ ‖η‖ + ‖ξ - η‖ := by
    calc ‖ξ‖ = ‖η + (ξ - η)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  refine pow_le_pow_left₀ (by positivity) ?_ k
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ h3,
    mul_nonneg (mul_nonneg hδ h2) (mul_nonneg hδ h3), mul_le_mul_of_nonneg_left h4 hδ]

lemma conv_wt {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {a b : ℂ → ℂ} (ha : AEStronglyMeasurable a)
    (hb : AEStronglyMeasurable b)
    (ha' : Integrable (fun ξ => wt δ k ξ * ‖a ξ‖)) (hb' : Integrable (fun ξ => wt δ k ξ * ‖b ξ‖)) :
    Integrable (fun ξ => wt δ k ξ * ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ξ‖) ∧
    ∫ ξ, wt δ k ξ * ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ξ‖ ≤
      (∫ ξ, wt δ k ξ * ‖a ξ‖) * ∫ ξ, wt δ k ξ * ‖b ξ‖ := by
  set A := fun ξ => wt δ k ξ * ‖a ξ‖
  set B := fun ξ => wt δ k ξ * ‖b ξ‖
  have hai : Integrable a := by
    refine ha'.mono ha (Eventually.of_forall fun ξ => ?_)
    have := wt_one_le hδ k ξ
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _))]
    nlinarith [norm_nonneg (a ξ)]
  have hbi : Integrable b := by
    refine hb'.mono hb (Eventually.of_forall fun ξ => ?_)
    have := wt_one_le hδ k ξ
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _))]
    nlinarith [norm_nonneg (b ξ)]
  have hc := ha'.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hb'
  have hex := ha'.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hb'
  have hm := (hai.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hbi).1
  have hle : ∀ᵐ ξ : ℂ, wt δ k ξ * ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ξ‖ ≤
      (A ⋆[ContinuousLinearMap.mul ℝ ℝ] B) ξ := by
    filter_upwards [hex] with ξ hξ
    rw [convolution_def, convolution_def]
    have h1 : ‖∫ t, (ContinuousLinearMap.mul ℂ ℂ) (a t) (b (ξ - t))‖ ≤
        ∫ t, ‖a t‖ * ‖b (ξ - t)‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp
    calc _ ≤ wt δ k ξ * ∫ t, ‖a t‖ * ‖b (ξ - t)‖ := by gcongr; exact wt_nonneg hδ k ξ
      _ = ∫ t, wt δ k ξ * (‖a t‖ * ‖b (ξ - t)‖) := (integral_const_mul _ _).symm
      _ ≤ _ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) hξ
          (Eventually.of_forall fun t => ?_)
        · exact mul_nonneg (wt_nonneg hδ k ξ) (by positivity)
        · simp only [ContinuousLinearMap.mul_apply', A, B]
          have := wt_sub hδ k ξ t
          calc _ ≤ (wt δ k t * wt δ k (ξ - t)) * (‖a t‖ * ‖b (ξ - t)‖) := by gcongr
            _ = _ := by ring
  have hnn : ∀ᵐ ξ : ℂ, 0 ≤ wt δ k ξ * ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ξ‖ :=
    Eventually.of_forall fun ξ => mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _)
  have hint : Integrable (fun ξ => wt δ k ξ * ‖(a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ξ‖) := by
    refine hc.mono' ((wt_cont δ k).aestronglyMeasurable.mul hm.norm) ?_
    filter_upwards [hle, hnn] with ξ h1 h2
    rwa [Real.norm_of_nonneg h2]
  refine ⟨hint, (integral_mono_ae hint hc hle).trans (le_of_eq ?_)⟩
  rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) ha' hb']
  simp

/-- phase multiplier -/
def sg (ξ : ℂ) : ℂ := conj ξ / ξ
lemma sg_meas : Measurable sg := by unfold sg; fun_prop
lemma sg_norm (ξ : ℂ) : ‖sg ξ‖ ≤ 1 := by
  unfold sg; rw [norm_div, Complex.norm_conj]; exact div_self_le_one _

/-- Neumann iterates on the frequency side. -/
def it (a : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => a
  | j+1 => a ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun ξ => sg ξ * it a j ξ)

lemma sg_mul_wt {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {b : ℂ → ℂ}
    (hb : AEStronglyMeasurable b) (hb' : Integrable (fun ξ => wt δ k ξ * ‖b ξ‖)) :
    AEStronglyMeasurable (fun ξ => sg ξ * b ξ) ∧
    Integrable (fun ξ => wt δ k ξ * ‖sg ξ * b ξ‖) ∧
    ∫ ξ, wt δ k ξ * ‖sg ξ * b ξ‖ ≤ ∫ ξ, wt δ k ξ * ‖b ξ‖ := by
  have h1 : AEStronglyMeasurable (fun ξ => sg ξ * b ξ) := sg_meas.aestronglyMeasurable.mul hb
  have h2 : ∀ ξ, wt δ k ξ * ‖sg ξ * b ξ‖ ≤ wt δ k ξ * ‖b ξ‖ := by
    intro ξ
    have := wt_nonneg hδ k ξ
    gcongr
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (sg_norm ξ)
  have h3 : Integrable (fun ξ => wt δ k ξ * ‖sg ξ * b ξ‖) := by
    refine hb'.mono' ((wt_cont δ k).aestronglyMeasurable.mul h1.norm) (Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _))]
    exact h2 ξ
  exact ⟨h1, h3, integral_mono h3 hb' h2⟩

lemma it_wt {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {a : ℂ → ℂ} (ha : AEStronglyMeasurable a)
    (ha' : Integrable (fun ξ => wt δ k ξ * ‖a ξ‖)) (j : ℕ) :
    AEStronglyMeasurable (it a j) ∧ Integrable (fun ξ => wt δ k ξ * ‖it a j ξ‖) ∧
    ∫ ξ, wt δ k ξ * ‖it a j ξ‖ ≤ (∫ ξ, wt δ k ξ * ‖a ξ‖) ^ (j+1) := by
  have h0 : 0 ≤ ∫ ξ, wt δ k ξ * ‖a ξ‖ :=
    integral_nonneg fun ξ => mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _)
  induction j with
  | zero => exact ⟨ha, ha', by simp [it]⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := sg_mul_wt hδ k h1 h2
    obtain ⟨c1, c2⟩ := conv_wt hδ k ha g1 ha' g2
    have hi : ∀ {b : ℂ → ℂ}, AEStronglyMeasurable b → Integrable (fun ξ => wt δ k ξ * ‖b ξ‖) →
        Integrable b := by
      intro b hb hb'
      refine hb'.mono hb (Eventually.of_forall fun ξ => ?_)
      have := wt_one_le hδ k ξ
      rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _))]
      nlinarith [norm_nonneg (b ξ)]
    refine ⟨((hi ha ha').integrable_convolution _ (hi g1 g2)).1, c1, c2.trans ?_⟩
    rw [pow_succ' _ (j+1)]
    exact mul_le_mul_of_nonneg_left (g3.trans h3) h0

lemma integrable_of_wt {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) {b : ℂ → ℂ} (hb : AEStronglyMeasurable b)
    (hb' : Integrable (fun ξ => wt δ k ξ * ‖b ξ‖)) : Integrable b := by
  refine hb'.mono hb (Eventually.of_forall fun ξ => ?_)
  have := wt_one_le hδ k ξ
  rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg hδ k ξ) (norm_nonneg _))]
  nlinarith [norm_nonneg (b ξ)]

/-- physical side of the iteration -/
lemma fourier_it {a : ℂ → ℂ} (ha : Integrable a) (j : ℕ) :
    𝓕 (it a (j+1)) = fun x => 𝓕 a x * 𝓕 (fun ξ => sg ξ * it a j ξ) x := by
  have h0 : Integrable (fun ξ => wt 0 0 ξ * ‖a ξ‖) := by simpa [wt] using ha.norm
  obtain ⟨h1, h2, -⟩ := it_wt le_rfl 0 ha.1 h0 j
  obtain ⟨g1, g2, -⟩ := sg_mul_wt le_rfl 0 h1 h2
  ext x
  exact Real.fourier_mul_convolution_eq (R := ℂ) ha (integrable_of_wt le_rfl 0 g1 g2) x

lemma pow_le_wt {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (ξ : ℂ) : ‖ξ‖ ^ k ≤ (δ⁻¹) ^ k * wt δ k ξ := by
  unfold wt
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
  have : δ⁻¹ * (1 + δ * ‖ξ‖) = δ⁻¹ + ‖ξ‖ := by field_simp
  rw [this]
  have := inv_pos.2 hδ
  linarith

/-- derivative bounds of a Fourier transform -/
lemma fourier_deriv_bound {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {b : ℂ → ℂ} (hb : AEStronglyMeasurable b)
    (hb' : Integrable (fun ξ => wt δ k ξ * ‖b ξ‖)) :
    ContDiff ℝ k (𝓕 b) ∧
    ∀ x, ‖iteratedFDeriv ℝ k (𝓕 b) x‖ ≤ (2 * Real.pi) ^ k * (δ⁻¹) ^ k * ∫ ξ, wt δ k ξ * ‖b ξ‖ := by
  have hp : ∀ n ≤ k, Integrable (fun v : ℂ => ‖v‖ ^ n * ‖b v‖) := by
    intro n hn
    refine (hb'.const_mul ((δ⁻¹) ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hb.norm) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    refine (pow_le_wt hδ n ξ).trans ?_
    gcongr
    unfold wt
    exact pow_le_pow_right₀ (by have := mul_nonneg hδ.le (norm_nonneg ξ); linarith) hn
  have hp' : ∀ n : ℕ, (n : ℕ∞) ≤ (k : ℕ∞) → Integrable (fun v : ℂ => ‖v‖ ^ n * ‖b v‖) :=
    fun n hn => hp n (by exact_mod_cast hn)
  refine ⟨by exact_mod_cast Real.contDiff_fourier hp', fun x => ?_⟩
  rw [Real.iteratedFDeriv_fourier hp' hb le_rfl]
  have h0 : ‖𝓕 (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) b v k) x‖ ≤
      ∫ v, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) b v k‖ := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℂ)
      (fun v ↦ VectorFourier.fourierPowSMulRight (innerSL ℝ) b v k) x
  refine h0.trans ?_
  have h4 : ∀ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) b ξ k‖ ≤
      ((2 * Real.pi) ^ k * (δ⁻¹) ^ k) * (wt δ k ξ * ‖b ξ‖) := ?_
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun ξ => norm_nonneg _)
      (hb'.const_mul _) (Eventually.of_forall h4)
  intro ξ
  refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) b ξ k).trans ?_
  have h1 : ‖(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖ ≤ 1 := by
    have := @norm_innerSL_le ℝ ℂ _ _ _
    exact this
  have h2 := pow_le_wt hδ k ξ
  calc _ ≤ (2 * Real.pi * 1) ^ k * ((δ⁻¹) ^ k * wt δ k ξ) * ‖b ξ‖ := by gcongr
    _ = _ := by ring

end
end OMA.P461467

end ModB1

section ModB2

open Filter Topology Set Manifold ContDiff MeasureTheory Convolution FourierTransform ComplexConjugate

namespace OMA.P461467
noncomputable section

lemma bern {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + δ * x) ^ k ≤ 1 + δ * k * (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 1 ≤ (1 + x) ^ k := one_le_pow₀ (by linarith)
    have h3 : δ * x ≤ x := by nlinarith
    calc (1 + δ * x) ^ (k+1) = (1 + δ * x) ^ k * (1 + δ * x) := pow_succ _ _
      _ ≤ (1 + δ * k * (1 + x) ^ k) * (1 + δ * x) := by gcongr
      _ = 1 + δ * x * 1 + δ * k * (1 + x) ^ k * (1 + δ * x) := by ring
      _ ≤ 1 + δ * (1 + x) * (1 + x) ^ k + δ * k * (1 + x) ^ k * (1 + x) := by
        gcongr
        linarith
      _ = _ := by push_cast; ring

def Vb : ℝ := (volume (Metric.closedBall (0:ℂ) 1)).toReal

lemma Vb_nonneg : 0 ≤ Vb := ENNReal.toReal_nonneg

def Sc (c : ℕ → ℝ) (n : ℕ) : ℝ := 2 ^ n * ∑ p ∈ Finset.range (n+1), c p * Vb

lemma fourier_decay {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) (hs : tsupport m ⊆ Metric.closedBall 0 1)
    {c : ℕ → ℝ} (n : ℕ) (hc : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ c j) (ξ : ℂ) :
    ‖ξ‖ ^ n * ‖𝓕 m ξ‖ ≤ Sc c n := by
  have hcs : HasCompactSupport m := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (subset_tsupport m |>.trans hs)
  have hz : ∀ j, ∀ x ∉ Metric.closedBall (0:ℂ) 1, ‖iteratedFDeriv ℝ j m x‖ = 0 := by
    intro j x hx
    by_contra h
    exact hx (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j (by
      rw [Function.mem_support]; intro h'; exact h (by rw [h', norm_zero]))))
  have hcont : ∀ j, Continuous (fun x => ‖iteratedFDeriv ℝ j m x‖) := fun j =>
    (hm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hin : ∀ (k j : ℕ), Integrable (fun v : ℂ => ‖v‖ ^ k * ‖iteratedFDeriv ℝ j m v‖) := by
    intro k j
    refine Continuous.integrable_of_hasCompactSupport (by have := hcont j; fun_prop) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) 1) ?_
    intro x hx
    by_contra h
    exact hx (by simp [hz j x h])
  have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f := m)
    (by exact_mod_cast hm) (fun k n _ _ => hin k n) (k := 0) (n := n) (by simp) (by simp) ξ
  rw [norm_iteratedFDeriv_zero] at h1
  refine h1.trans ?_
  unfold Sc
  simp only [pow_zero, CharP.cast_eq_zero, mul_zero, zero_add, one_mul]
  gcongr
  rw [Finset.sum_product]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0:ℂ) 1)
    (fun x hx => hz j x hx)]
  have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => ‖iteratedFDeriv ℝ j m x‖) (C := c j) (s := Metric.closedBall (0:ℂ) 1)
    (isCompact_closedBall (0:ℂ) 1).measure_lt_top (fun x _ => by simpa using hc j hj' x)
  exact (le_abs_self _).trans h2

def Jc : ℝ := ∫ ξ : ℂ, (1 + ‖ξ‖) ^ (-(3:ℝ))

lemma Jc_int : Integrable (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-(3:ℝ))) :=
  integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)

lemma Jc_nonneg : 0 ≤ Jc := integral_nonneg fun ξ => by positivity

def Kc (c : ℕ → ℝ) (n : ℕ) : ℝ := 2 ^ n * (Sc c 0 + Sc c n)

lemma decay2 {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) (hs : tsupport m ⊆ Metric.closedBall 0 1)
    {c : ℕ → ℝ} (k : ℕ) (hc : ∀ j ≤ k + 3, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ c j) (ξ : ℂ) :
    wt 1 k ξ * ‖𝓕⁻ m ξ‖ ≤ Kc c (k+3) * (1 + ‖ξ‖) ^ (-(3:ℝ)) := by
  have h0 := fourier_decay hm hs 0 (fun j hj => hc j (by omega)) (-ξ)
  have h1 := fourier_decay hm hs (k+3) hc (-ξ)
  rw [Real.fourierInv_eq_fourier_neg]
  rw [norm_neg] at h0 h1
  rw [pow_zero, one_mul] at h0
  set t := ‖𝓕 m (-ξ)‖
  have hp : 0 < 1 + ‖ξ‖ := by positivity
  have h2 : (1 + ‖ξ‖) ^ (k+3) * t ≤ Kc c (k+3) := by
    have h3 : (1 + ‖ξ‖) ^ (k+3) ≤ 2 ^ (k+3) * (1 + ‖ξ‖ ^ (k+3)) := by
      have := add_pow_le zero_le_one (norm_nonneg ξ) (k+3)
      rw [one_pow] at this
      refine this.trans ?_
      gcongr
      · norm_num
      · omega
    calc _ ≤ 2 ^ (k+3) * (1 + ‖ξ‖ ^ (k+3)) * t := by gcongr
      _ = 2 ^ (k+3) * (t + ‖ξ‖ ^ (k+3) * t) := by ring
      _ ≤ _ := by unfold Kc; gcongr
  have h4 : (1 + ‖ξ‖) ^ (-(3:ℝ)) = ((1 + ‖ξ‖) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hp.le]; congr 1; exact_mod_cast Real.rpow_natCast (1 + ‖ξ‖) 3
  rw [h4, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  unfold wt
  rw [one_mul]
  calc _ = (1 + ‖ξ‖) ^ (k+3) * t := by ring
    _ ≤ _ := h2

lemma fourierInv_cont {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hs : tsupport m ⊆ Metric.closedBall 0 1) : Continuous (𝓕⁻ m) ∧ Integrable m := by
  have hcs : HasCompactSupport m := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (subset_tsupport m |>.trans hs)
  have hi : Integrable m := hm.continuous.integrable_of_hasCompactSupport hcs
  refine ⟨?_, hi⟩
  have : 𝓕⁻ m = fun ξ => 𝓕 m (-ξ) := by ext ξ; rw [Real.fourierInv_eq_fourier_neg]
  rw [this]
  have h2 : Continuous (𝓕 m) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := innerₗ ℂ) (by exact continuous_inner) hi
  exact h2.comp continuous_neg

lemma wt_int {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) (hs : tsupport m ⊆ Metric.closedBall 0 1)
    {c : ℕ → ℝ} (k : ℕ) (hc : ∀ j ≤ k + 3, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ c j) :
    Integrable (fun ξ => wt 1 k ξ * ‖𝓕⁻ m ξ‖) ∧
    ∫ ξ, wt 1 k ξ * ‖𝓕⁻ m ξ‖ ≤ Kc c (k+3) * Jc := by
  have hcont := (fourierInv_cont hm hs).1
  have h1 : Integrable (fun ξ => wt 1 k ξ * ‖𝓕⁻ m ξ‖) := by
    refine (Jc_int.const_mul (Kc c (k+3))).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((wt_cont 1 k).mul hcont.norm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg zero_le_one k ξ) (norm_nonneg _))]
      exact decay2 hm hs k hc ξ
  refine ⟨h1, ?_⟩
  unfold Jc
  rw [← integral_const_mul]
  exact integral_mono h1 (Jc_int.const_mul _) (decay2 hm hs k hc)

/-- small weights keep the norm small -/
lemma wt_small {a : ℂ → ℂ} (ha : Continuous a) (k : ℕ) {K δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hi : Integrable (fun ξ => wt 1 k ξ * ‖a ξ‖)) (hK : ∫ ξ, wt 1 k ξ * ‖a ξ‖ ≤ K)
    (hq : ∫ ξ, ‖a ξ‖ ≤ 1/4) (hd : δ * k * K ≤ 1/4) :
    Integrable (fun ξ => wt δ k ξ * ‖a ξ‖) ∧ ∫ ξ, wt δ k ξ * ‖a ξ‖ ≤ 1/2 := by
  have hai := integrable_of_wt zero_le_one k ha.aestronglyMeasurable hi
  have hle : ∀ ξ, wt δ k ξ * ‖a ξ‖ ≤ ‖a ξ‖ + δ * k * (wt 1 k ξ * ‖a ξ‖) := by
    intro ξ
    have := bern h0 h1 k (norm_nonneg ξ)
    unfold wt
    rw [one_mul]
    calc _ ≤ (1 + δ * k * (1 + ‖ξ‖) ^ k) * ‖a ξ‖ := by gcongr
      _ = _ := by ring
  have h2 : Integrable (fun ξ => ‖a ξ‖ + δ * k * (wt 1 k ξ * ‖a ξ‖)) :=
    hai.norm.add (hi.const_mul _)
  have h3 : Integrable (fun ξ => wt δ k ξ * ‖a ξ‖) := by
    refine h2.mono' ((wt_cont δ k).mul ha.norm).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (wt_nonneg h0 k ξ) (norm_nonneg _))]
    exact hle ξ
  refine ⟨h3, (integral_mono h3 h2 hle).trans ?_⟩
  rw [integral_add hai.norm (hi.const_mul _), integral_const_mul]
  have : δ * k * ∫ ξ, wt 1 k ξ * ‖a ξ‖ ≤ δ * k * K := by gcongr
  linarith

/-- The potential whose Wirtinger derivatives are the two Fourier transforms. -/
lemma pot {b : ℂ → ℂ} (hb : Integrable b) : ∃ f : ℂ → ℂ, f 0 = 0 ∧ ∀ x,
    HasFDerivAt f ((𝓕 (fun ξ => sg ξ * b ξ) x) • ContinuousLinearMap.id ℝ ℂ +
      (𝓕 b x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x := by
  set κ : ℂ → ℂ := fun ξ => Complex.I / (Real.pi * ξ) with hκ
  set L : ℂ → ℂ →L[ℝ] ℂ := fun ξ => Complex.ofRealCLM.comp (innerSL ℝ ξ) with hL
  have hLc : Continuous L := by
    rw [hL]
    exact (ContinuousLinearMap.compL ℝ ℂ ℝ ℂ Complex.ofRealCLM).continuous.comp
      (innerSL ℝ).continuous
  have hLn : ∀ ξ, ‖L ξ‖ ≤ ‖ξ‖ := by
    intro ξ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simp only [hL, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
    exact norm_inner_le_norm ξ v
  set ex : ℂ → ℂ → ℂ := fun x ξ => Complex.exp (((-(2 * Real.pi * inner ℝ ξ x) : ℝ) : ℂ) * Complex.I)
    with hex
  have hexn : ∀ x ξ, ‖ex x ξ‖ = 1 := fun x ξ => Complex.norm_exp_ofReal_mul_I _
  have hfou : ∀ (c : ℂ → ℂ) x, 𝓕 c x = ∫ ξ, ex x ξ * c ξ := by
    intro c x
    rw [Real.fourier_eq' c x]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hex, smul_eq_mul]
    congr 2
    push_cast; ring
  have hexc : ∀ x, Continuous (ex x) := by intro x; rw [hex]; fun_prop
  have hexd : ∀ ξ x, HasFDerivAt (fun x => ex x ξ)
      ((ex x ξ * (-(2 * Real.pi) * Complex.I)) • L ξ) x := by
    intro ξ x
    have h1 : HasFDerivAt (fun x => ((-(2 * Real.pi * inner ℝ ξ x) : ℝ) : ℂ) * Complex.I)
        ((-(2 * Real.pi) * Complex.I) • L ξ) x := by
      have h2 := (L ξ).hasFDerivAt (x := x)
      have h3 := h2.const_mul (-(2 * Real.pi : ℂ) * Complex.I)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [hL, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
      push_cast; ring
    have h4 := h1.cexp
    rw [smul_smul] at h4
    exact h4
  set F : ℂ → ℂ → ℂ := fun x ξ => b ξ * κ ξ * (ex x ξ - 1) with hF
  set F' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun x ξ =>
    (b ξ * κ ξ * (ex x ξ * (-(2 * Real.pi) * Complex.I))) • L ξ with hF'
  have hκm : Measurable κ := by rw [hκ]; fun_prop
  have hFm : ∀ x, AEStronglyMeasurable (F x) := fun x =>
    (hb.1.mul hκm.aestronglyMeasurable).mul
      ((hexc x).sub continuous_const).aestronglyMeasurable
  have hF'm : ∀ x, AEStronglyMeasurable (F' x) := fun x =>
    ((hb.1.mul hκm.aestronglyMeasurable).mul
      ((hexc x).mul continuous_const).aestronglyMeasurable).smul hLc.aestronglyMeasurable
  have hpi := Real.pi_pos
  have hκn : ∀ ξ, ‖κ ξ‖ * ‖ξ‖ ≤ Real.pi⁻¹ := by
    intro ξ
    rw [hκ]
    simp only [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    by_cases h : ‖ξ‖ = 0
    · rw [h]; simp [hpi.le]
    · apply le_of_eq; field_simp
  have hFi : ∀ x, Integrable (F x) := by
    intro x
    refine (hb.norm.const_mul (2 * ‖x‖)).mono' (hFm x) (Eventually.of_forall fun ξ => ?_)
    have h1 : ‖ex x ξ - 1‖ ≤ 2 * Real.pi * (‖ξ‖ * ‖x‖) := by
      rw [hex]
      simp only
      rw [mul_comm]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact abs_real_inner_le_norm ξ x
    calc ‖F x ξ‖ = ‖b ξ‖ * ‖κ ξ‖ * ‖ex x ξ - 1‖ := by simp [hF]
      _ ≤ ‖b ξ‖ * ‖κ ξ‖ * (2 * Real.pi * (‖ξ‖ * ‖x‖)) := by gcongr
      _ = (2 * ‖x‖ * ‖b ξ‖ * Real.pi) * (‖κ ξ‖ * ‖ξ‖) := by ring
      _ ≤ (2 * ‖x‖ * ‖b ξ‖ * Real.pi) * Real.pi⁻¹ := by gcongr; exact hκn ξ
      _ = _ := by field_simp
  have hbd : ∀ x ξ, ‖F' x ξ‖ ≤ 2 * ‖b ξ‖ := by
    intro x ξ
    calc ‖F' x ξ‖ = ‖b ξ‖ * ‖κ ξ‖ * (2 * Real.pi) * ‖L ξ‖ := by
          simp [hF', norm_smul, hexn, abs_of_pos hpi]
      _ ≤ ‖b ξ‖ * ‖κ ξ‖ * (2 * Real.pi) * ‖ξ‖ := by gcongr; exact hLn ξ
      _ = (2 * ‖b ξ‖ * Real.pi) * (‖κ ξ‖ * ‖ξ‖) := by ring
      _ ≤ (2 * ‖b ξ‖ * Real.pi) * Real.pi⁻¹ := by gcongr; exact hκn ξ
      _ = _ := by field_simp
  refine ⟨fun x => ∫ ξ, F x ξ, ?_, fun x => ?_⟩
  · simp [hF, hex]
  · have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
      (x₀ := x) (s := univ) (bound := fun ξ => 2 * ‖b ξ‖) (μ := volume) univ_mem
      (Eventually.of_forall hFm) (hFi x) (hF'm x)
      (Eventually.of_forall fun ξ y _ => hbd y ξ) (hb.norm.const_mul 2)
      (Eventually.of_forall fun ξ y _ => by
        have h1 := ((hexd ξ y).sub_const 1).const_mul (b ξ * κ ξ)
        rw [smul_smul] at h1
        exact h1)
    have hF'i : Integrable (F' x) :=
      (hb.norm.const_mul 2).mono' (hF'm x) (Eventually.of_forall (hbd x))
    have hE1 : Integrable (fun ξ => ex x ξ * (sg ξ * b ξ)) := by
      refine hb.norm.mono' ((hexc x).aestronglyMeasurable.mul
        (sg_meas.aestronglyMeasurable.mul hb.1)) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, hexn, one_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (sg_norm ξ)
    have hE2 : Integrable (fun ξ => ex x ξ * b ξ) := by
      refine hb.norm.mono' ((hexc x).aestronglyMeasurable.mul hb.1)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, hexn, one_mul]
    have heq : ∫ ξ, F' x ξ = (𝓕 (fun ξ => sg ξ * b ξ) x) • ContinuousLinearMap.id ℝ ℂ +
        (𝓕 b x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      ext1 v
      rw [ContinuousLinearMap.integral_apply hF'i, hfou, hfou]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply]
      rw [← integral_mul_const, ← integral_mul_const,
        ← integral_add (hE1.mul_const v) (hE2.mul_const _)]
      have h0 : ∀ᵐ ξ : ℂ, ξ ≠ 0 := by
        rw [ae_iff]; simp
      refine integral_congr_ae ?_
      filter_upwards [h0] with ξ hξ
      have hin : ((inner ℝ ξ v : ℝ) : ℂ) = (conj ξ * v + ξ * conj v) / 2 := by
        rw [Complex.inner, Complex.re_eq_add_conj]
        simp
        ring
      simp only [hF', hκ, hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, hin, sg]
      have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [heq] at hmain
    exact hmain

end
end OMA.P461467

end ModB2

section ModB3

open Filter Topology Set Manifold ContDiff MeasureTheory Convolution FourierTransform ComplexConjugate

namespace OMA.P461467
noncomputable section

def eps0 : ℝ := 1 / (4 * (8 * 33 * Vb) * Jc + 1)

lemma eps0_pos : 0 < eps0 := by
  unfold eps0
  have := Vb_nonneg
  have := Jc_nonneg
  positivity

lemma eps0_spec : Kc (fun _ => eps0) 3 * Jc ≤ 1/4 := by
  have h1 := Vb_nonneg
  have h2 := Jc_nonneg
  have h3 : Kc (fun _ => eps0) 3 = 8 * 33 * Vb * eps0 := by
    simp [Kc, Sc]; ring
  rw [h3]
  unfold eps0
  rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

def dl (C : ℕ → ℝ) (k : ℕ) : ℝ := 1 / (4 * |k * (Kc C (k+3) * Jc)| + 1)
def Bk (C : ℕ → ℝ) (k : ℕ) : ℝ := 1 + (2 * Real.pi) ^ k * ((dl C k)⁻¹) ^ k
def PP (m : ℂ → ℂ) (x : ℂ) : ℂ := 1 + ∑' j, 𝓕 (fun ξ => sg ξ * it (𝓕⁻ m) j ξ) x

lemma Bk_congr {C c : ℕ → ℝ} {k : ℕ} (h : ∀ j ≤ k+3, C j = c j) : Bk C k = Bk c k := by
  have : Kc C (k+3) = Kc c (k+3) := by
    unfold Kc Sc
    congr 3
    · simp [h 0 (by omega)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [h j (by have := Finset.mem_range.1 hj; omega)]
  unfold Bk dl
  rw [this]

set_option maxHeartbeats 1000000 in
theorem beltrami0 (C : ℕ → ℝ) {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hs : tsupport m ⊆ Metric.closedBall 0 1) (hC : ∀ k x, ‖iteratedFDeriv ℝ k m x‖ ≤ C k)
    (he : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ eps0) :
    ∃ ζ : ℂ → ℂ, ζ 0 = 0 ∧ ContDiff ℝ ∞ (PP m) ∧
      (∀ x, HasFDerivAt ζ (PP m x • ContinuousLinearMap.id ℝ ℂ +
        (m x * PP m x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x) ∧
      (∀ x, ‖PP m x - 1‖ ≤ 1/2) ∧ ∀ k x, ‖iteratedFDeriv ℝ k (PP m) x‖ ≤ Bk C k := by
  set δ : ℕ → ℝ := dl C with hδ'
  have hδ : δ = fun k => 1 / (4 * |k * (Kc C (k+3) * Jc)| + 1) := rfl
  have hδ0 : ∀ k, 0 < δ k := fun k => by rw [hδ]; positivity
  have hδ1 : ∀ k, δ k ≤ 1 := fun k => by
    rw [hδ]; simp only
    rw [div_le_one (by positivity)]
    have := abs_nonneg (k * (Kc C (k+3) * Jc)); linarith
  have hδ2 : ∀ k, δ k * k * (Kc C (k+3) * Jc) ≤ 1/4 := fun k => by
    rw [hδ]; simp only
    rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have := le_abs_self (k * (Kc C (k+3) * Jc)); linarith
  set B : ℕ → ℝ := fun k => (2 * Real.pi) ^ k * ((δ k)⁻¹) ^ k with hB
  have hB0 : ∀ k, 0 ≤ B k := fun k => by have := hδ0 k; rw [hB]; positivity
  have hBk : ∀ k, Bk C k = 1 + B k := fun k => rfl
  simp only [hBk]
  obtain ⟨hac, hmi⟩ := fourierInv_cont hm hs
  set a := 𝓕⁻ m with ha
  have h1 := fun k => wt_int hm hs k (c := C) (fun j _ => hC j)
  have h2 := wt_int hm hs 0 (c := fun _ => eps0) (fun j hj => he j (by omega))
  have hai : Integrable a := integrable_of_wt zero_le_one 0 hac.aestronglyMeasurable h2.1
  have hq : ∫ ξ, ‖a ξ‖ ≤ 1/4 := by
    have := h2.2.trans eps0_spec
    simpa [wt] using this
  have hw := fun k => wt_small hac k (hδ0 k).le (hδ1 k) (h1 k).1 (h1 k).2 hq (hδ2 k)
  have hFa : 𝓕 a = m := by
    refine Continuous.fourier_fourierInv_eq hm.continuous hmi ?_
    have h3 : Integrable (fun ξ => a (-ξ)) := hai.comp_neg
    refine h3.congr (Eventually.of_forall fun ξ => ?_)
    simp only [ha]
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  -- iterates
  have hit := fun k j => it_wt (hδ0 k).le k hac.aestronglyMeasurable (hw k).1 j
  have hsg := fun k j => sg_mul_wt (hδ0 k).le k (hit k j).1 (hit k j).2.1
  set p : ℕ → ℂ → ℂ := fun j => 𝓕 (fun ξ => sg ξ * it a j ξ) with hp
  have hhalf : ∀ k j, ∫ ξ, wt (δ k) k ξ * ‖it a j ξ‖ ≤ (1/2) ^ (j+1) := by
    intro k j
    refine (hit k j).2.2.trans (pow_le_pow_left₀ ?_ (hw k).2 _)
    exact integral_nonneg fun ξ => mul_nonneg (wt_nonneg (hδ0 k).le k ξ) (norm_nonneg _)
  have hpk : ∀ (k : ℕ) (j : ℕ), ContDiff ℝ k (p j) ∧
      ∀ x, ‖iteratedFDeriv ℝ k (p j) x‖ ≤ B k * (1/2) ^ (j+1) := by
    intro k j
    obtain ⟨g1, g2⟩ := fourier_deriv_bound (hδ0 k) k (hsg k j).1 (hsg k j).2.1
    refine ⟨g1, fun x => (g2 x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left ((hsg k j).2.2.trans (hhalf k j)) (hB0 k)
  have hgs : ∀ c : ℝ, Summable (fun j : ℕ => c * (1/2:ℝ) ^ (j+1)) := by
    intro c
    have : Summable (fun j : ℕ => (1/2:ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simp_rw [pow_succ]
    exact (this.mul_right (1/2)).mul_left c
  have hgt : ∀ c : ℝ, ∑' j : ℕ, c * (1/2:ℝ) ^ (j+1) = c := by
    intro c
    rw [tsum_mul_left]
    have : ∑' j : ℕ, (1/2:ℝ) ^ (j+1) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [this, mul_one]
  have hpc : ∀ j, ContDiff ℝ ∞ (p j) := fun j => contDiff_infty.2 fun k => (hpk k j).1
  have hSc : ContDiff ℝ ∞ (fun x => ∑' j, p j x) := by
    have := contDiff_tsum (𝕜 := ℝ) (N := ⊤) (f := p) (v := fun k j => B k * (1/2) ^ (j+1))
      (fun j => hpc j) (fun k _ => hgs (B k)) (fun k j x _ => (hpk k j).2 x)
    exact this
  have hSk : ∀ k x, ‖iteratedFDeriv ℝ k (fun x => ∑' j, p j x) x‖ ≤ B k := by
    intro k x
    rw [iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := ⊤) (f := p) (v := fun k j => B k * (1/2) ^ (j+1))
      (fun j => hpc j) (fun k _ => hgs (B k)) (fun k j x _ => (hpk k j).2 x) (by simp) x]
    refine (tsum_of_norm_bounded (hgs (B k)).hasSum (fun j => (hpk k j).2 x)).trans ?_
    rw [hgt]
  -- quarter bounds
  have hq0 : Integrable (fun ξ => wt 1 0 ξ * ‖a ξ‖) := h2.1
  have hq1 : ∫ ξ, wt 1 0 ξ * ‖a ξ‖ ≤ 1/4 := h2.2.trans eps0_spec
  have hit0 := fun j => it_wt zero_le_one 0 hac.aestronglyMeasurable hq0 j
  have hsg0 := fun j => sg_mul_wt zero_le_one 0 (hit0 j).1 (hit0 j).2.1
  have hquart : ∀ j, ∫ ξ, wt 1 0 ξ * ‖it a j ξ‖ ≤ (1/4) ^ (j+1) := by
    intro j
    refine (hit0 j).2.2.trans (pow_le_pow_left₀ ?_ hq1 _)
    exact integral_nonneg fun ξ => mul_nonneg (wt_nonneg zero_le_one 0 ξ) (norm_nonneg _)
  have hpq : ∀ j x, ‖p j x‖ ≤ (1/4) ^ (j+1) := by
    intro j x
    have := (fourier_deriv_bound one_pos 0 (hsg0 j).1 (hsg0 j).2.1).2 x
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans ?_
    simpa using (hsg0 j).2.2.trans (hquart j)
  have hrq : ∀ j x, ‖𝓕 (it a j) x‖ ≤ (1/4) ^ (j+1) := by
    intro j x
    have := (fourier_deriv_bound one_pos 0 (hit0 j).1 (hit0 j).2.1).2 x
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans ?_
    simpa using hquart j
  have hqs : Summable (fun j : ℕ => (1/4:ℝ) ^ (j+1)) := by
    have : Summable (fun j : ℕ => (1/4:ℝ) ^ j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simp_rw [pow_succ]
    exact this.mul_right (1/4)
  have hqt : ∑' j : ℕ, (1/4:ℝ) ^ (j+1) = 1/3 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  -- potentials
  have hiti : ∀ j, Integrable (it a j) := fun j => integrable_of_wt zero_le_one 0 (hit0 j).1 (hit0 j).2.1
  choose f hf0 hfd using fun j => pot (hiti j)
  have hps : ∀ x, Summable (fun j => p j x) := fun x =>
    Summable.of_norm_bounded hqs (fun j => hpq j x)
  have hrs : ∀ x, Summable (fun j => 𝓕 (it a j) x) := fun x =>
    Summable.of_norm_bounded hqs (fun j => hrq j x)
  have hrt : ∀ x, ∑' j, 𝓕 (it a j) x = m x * (1 + ∑' j, p j x) := by
    intro x
    rw [(hrs x).tsum_eq_zero_add]
    have : ∀ j, 𝓕 (it a (j+1)) x = m x * p j x := by
      intro j; rw [fourier_it hai j, hFa]
    simp_rw [this]
    rw [tsum_mul_left]
    show 𝓕 a x + _ = _
    rw [hFa]; ring
  have hsum := hasFDerivAt_tsum (𝕜 := ℝ) (f := f) (f' := fun j x =>
      (p j x) • ContinuousLinearMap.id ℝ ℂ + (𝓕 (it a j) x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    (u := fun j => 2 * (1/4:ℝ) ^ (j+1)) (x₀ := 0) (hqs.mul_left 2) (fun j x => hfd j x)
    (by
      intro j x
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have e1 : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have e2 : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 := by rw [Complex.conjCLE_norm]
      have e3 := hpq j x
      have e4 := hrq j x
      nlinarith [norm_nonneg (p j x), norm_nonneg (𝓕 (it a j) x)])
    (by simp [hf0])
  have hPP : PP m = fun x => 1 + ∑' j, p j x := rfl
  rw [hPP]
  refine ⟨fun x => x + ∑' j, f j x, by simp [hf0],
    contDiff_const.add hSc, fun x => ?_, fun x => ?_, fun k x => ?_⟩
  · have h5 := (hasFDerivAt_id (𝕜 := ℝ) x).add (hsum x)
    refine h5.congr_fderiv ?_
    have e1 : HasSum (fun j => (p j x) • ContinuousLinearMap.id ℝ ℂ +
        (𝓕 (it a j) x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ))
        ((∑' j, p j x) • ContinuousLinearMap.id ℝ ℂ +
        (∑' j, 𝓕 (it a j) x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) :=
      ((hps x).hasSum.smul_const _).add ((hrs x).hasSum.smul_const _)
    rw [e1.tsum_eq, hrt x]
    show _ = (1 + ∑' j, p j x) • ContinuousLinearMap.id ℝ ℂ + _ • _
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  · simp only [add_sub_cancel_left]
    refine (tsum_of_norm_bounded hqs.hasSum (fun j => hpq j x)).trans ?_
    rw [hqt]; norm_num
  · have h6 : iteratedFDeriv ℝ k (fun x => 1 + ∑' j, p j x) x =
        iteratedFDeriv ℝ k (fun _ : ℂ => (1:ℂ)) x + iteratedFDeriv ℝ k (fun x => ∑' j, p j x) x :=
      iteratedFDeriv_add_apply (contDiff_const.contDiffAt)
        ((hSc.of_le (by exact_mod_cast le_top)).contDiffAt)
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hSk k x))
    cases k with
    | zero => simp
    | succ k => rw [iteratedFDeriv_const_of_ne (by simp)]; simp

theorem beltrami {m : ℂ → ℂ} (hm : ContDiff ℝ ∞ m) (hs : tsupport m ⊆ Metric.closedBall 0 1)
    (he : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ eps0) :
    ∃ ζ P : ℂ → ℂ, ζ 0 = 0 ∧ ContDiff ℝ ∞ P ∧
      (∀ x, HasFDerivAt ζ (P x • ContinuousLinearMap.id ℝ ℂ +
        (m x * P x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x) ∧
      (∀ x, ‖P x - 1‖ ≤ 1/2) ∧ ∀ (c : ℕ → ℝ) (k : ℕ),
      (∀ j ≤ k + 3, ∀ x, ‖iteratedFDeriv ℝ j m x‖ ≤ c j) →
      ∀ x, ‖iteratedFDeriv ℝ k P x‖ ≤ Bk c k := by
  have hcs : HasCompactSupport m := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (subset_tsupport m |>.trans hs)
  have hb : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k m x‖ ≤ C := fun k =>
    (hm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv k)
  choose C hC using hb
  obtain ⟨ζ, h0, h1, h2, h3, -⟩ := beltrami0 C hm hs hC he
  refine ⟨ζ, PP m, h0, h1, h2, h3, fun c k hc x => ?_⟩
  obtain ⟨-, -, -, -, -, h4⟩ := beltrami0 (fun j => if j ≤ k+3 then c j else C j) hm hs
    (fun j x => by
      by_cases hj : j ≤ k + 3
      · simp only [hj, if_true]; exact hc j hj x
      · simp only [hj, if_false]; exact hC j x) he
  refine (h4 k x).trans (le_of_eq (Bk_congr fun j hj => ?_))
  simp [hj]

end
end OMA.P461467

end ModB3

section ModC1

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
section
variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

lemma JC.contDiffAt : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f0 : E → F} {z : E}, JC l (k+1) f f0 z → ContDiffAt ℝ k f0 z
  | 0, _, _, _, _, _, _, h => by
      refine contDiffAt_zero.2 ⟨_, h.2.2.1, fun y hy => ?_⟩
      exact (show DifferentiableAt ℝ _ y from hy).continuousAt.continuousWithinAt
  | k+1, _, _, _, f, f0, z, h => by
      have h1 := JC.contDiffAt h.2.2.2
      exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ f0, ⟨_, h.2.2.1, fun y hy =>
        (show DifferentiableAt ℝ _ y from hy).hasFDerivAt⟩, h1⟩

lemma JC.contDiffAt_infty {f : ι → E → F} {f0 : E → F} {z : E} (h : ∀ k, JC l k f f0 z) :
    ContDiffAt ℝ ∞ f0 z := _root_.contDiffAt_infty.2 fun k => (h (k+1)).contDiffAt

lemma JC.approx {f : ι → E → F} {f0 : E → F} {z0 : E} (h : JC l 1 f f0 z0) {c : NNReal}
    (hc : 0 < c) : ∃ r > 0, ∀ᶠ i in l,
    ApproximatesLinearOn (f i) (fderiv ℝ f0 z0) (Metric.ball z0 r) c := by
  have h1 : ∀ᶠ p : ι × E in l ×ˢ 𝓝 z0, DifferentiableAt ℝ (f p.1) p.2 ∧
      ‖fderiv ℝ (f p.1) p.2 - fderiv ℝ f0 z0‖ ≤ c := by
    refine h.2.1.and ?_
    have := h.2.2.2.tendsto.eventually (Metric.closedBall_mem_nhds (fderiv ℝ f0 z0)
      (NNReal.coe_pos.2 hc))
    filter_upwards [this] with p hp
    rwa [dist_eq_norm] at hp
  obtain ⟨r, hr, h2⟩ := ev_ball h1
  refine ⟨r, hr, h2.mono fun i hi x hx y hy => ?_⟩
  exact (convex_ball z0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => (hi w hw).1.hasFDerivAt.hasFDerivWithinAt) (fun w hw => (hi w hw).2) hy hx

/-- Inverse families. -/
theorem inv_family [CompleteSpace E] [Nontrivial E] [l.NeBot] {f : ι → E → F} {f0 : E → F} {z0 : E}
    (hf : ∀ᶠ z in 𝓝 z0, ∀ k, JC l k f f0 z) (A : E ≃L[ℝ] F) (hA : fderiv ℝ f0 z0 = A) :
    ∃ (η : ι → F → E) (η0 : F → E), η0 (f0 z0) = z0 ∧
      (∀ᶠ w in 𝓝 (f0 z0), ∀ k, JC l k η η0 w) ∧
      (∀ᶠ p in l ×ˢ 𝓝 (f0 z0), f p.1 (η p.1 p.2) = p.2) ∧
      (∀ᶠ p in l ×ˢ 𝓝 z0, η p.1 (f p.1 p.2) = p.2) ∧
      (∀ᶠ w in 𝓝 (f0 z0), f0 (η0 w) = w) ∧ (∀ᶠ z in 𝓝 z0, η0 (f0 z) = z) := by
  have hN0 : 0 < ‖(A.symm : F →L[ℝ] E)‖₊ := by
    have := A.symm.surjective.nontrivial
    rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    apply hv
    have : A.symm v = 0 := by
      have := congrArg (fun L : F →L[ℝ] E => L v) h0
      simpa using this
    simpa using this
  set N := ‖(A.symm : F →L[ℝ] E)‖₊ with hN
  set c : NNReal := N⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcN : c < N⁻¹ := NNReal.half_lt_self (by positivity)
  have hz0 := hf.self_of_nhds
  obtain ⟨r1, hr1, h1⟩ := (hz0 1).approx hc0
  obtain ⟨r2, hr2, h2⟩ := (JC.const_fun (l := l)
    ((JC.contDiffAt_infty hz0).of_le (by exact_mod_cast le_top) : ContDiffAt ℝ (1:ℕ) f0 z0)).approx hc0
  obtain ⟨r3, hr3, h3⟩ := Metric.eventually_nhds_iff_ball.1 hf
  set r := min r1 (min r2 r3) with hr
  have hr0 : 0 < r := lt_min hr1 (lt_min hr2 hr3)
  set s := Metric.ball z0 r with hs
  have hso : IsOpen s := Metric.isOpen_ball
  have ha : ∀ᶠ i in l, ApproximatesLinearOn (f i) (A : E →L[ℝ] F) s c := by
    filter_upwards [h1] with i hi
    rw [← hA]
    exact hi.mono_set (Metric.ball_subset_ball (min_le_left _ _))
  have ha0 : ApproximatesLinearOn f0 (A : E →L[ℝ] F) s c := by
    obtain ⟨i, hi⟩ := h2.exists
    rw [← hA]
    exact hi.mono_set (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
  have hJ : ∀ z ∈ s, ∀ k, JC l k f f0 z := fun z hz =>
    h3 z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  have hinj : ∀ {g : E → F}, ApproximatesLinearOn g (A : E →L[ℝ] F) s c → InjOn g s :=
    fun hg => hg.injOn (Or.inr hcN)
  -- ball in the image
  have hball : ∀ {g : E → F}, ApproximatesLinearOn g (A : E →L[ℝ] F) s c → ∀ z ∈ s, ∀ δ, 0 < δ →
      Metric.closedBall z δ ⊆ s → Metric.closedBall (g z) (((N:ℝ)⁻¹ - c) * δ) ⊆ g '' s := by
    intro g hg z hz δ hδ hsub
    have := hg.closedBall_subset_target (Or.inr hcN) hso hδ.le hsub
    simpa [hN] using this
  have hcr : 0 < (N:ℝ)⁻¹ - c := by
    have : (c:ℝ) < ((N⁻¹ : NNReal) : ℝ) := NNReal.coe_lt_coe.2 hcN
    rw [NNReal.coe_inv] at this; linarith
  set K := (N⁻¹ - c)⁻¹ with hK
  have hanti : ∀ {g : E → F}, ApproximatesLinearOn g (A : E →L[ℝ] F) s c → ∀ x ∈ s, ∀ y ∈ s,
      ‖x - y‖ ≤ K * ‖g x - g y‖ := by
    intro g hg x hx y hy
    have := (hg.antilipschitz (Or.inr hcN)).le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩
    simpa [dist_eq_norm, Subtype.dist_eq, hK, hN] using this
  classical
  set η : ι → F → E := fun i w => Function.invFunOn (f i) s w with hη
  set η0 : F → E := Function.invFunOn f0 s with hη0
  have hL : ∀ {g : E → F}, ApproximatesLinearOn g (A : E →L[ℝ] F) s c → ∀ z ∈ s,
      Function.invFunOn g s (g z) = z := fun hg z hz => (hinj hg).leftInvOn_invFunOn hz
  have hR : ∀ {g : E → F} {w}, w ∈ g '' s → g (Function.invFunOn g s w) = w ∧
      Function.invFunOn g s w ∈ s := fun hw => ⟨Function.invFunOn_eq hw, Function.invFunOn_mem hw⟩
  have hz0s : z0 ∈ s := Metric.mem_ball_self hr0
  -- images are neighbourhoods jointly
  have himg : ∀ z ∈ s, ∀ᶠ p : ι × F in l ×ˢ 𝓝 (f0 z), p.2 ∈ f p.1 '' s := by
    intro z hz
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hso.mem_nhds hz)
    have hε : 0 < ((N:ℝ)⁻¹ - c) * δ := mul_pos hcr hδ
    have e1 : ∀ᶠ i in l, dist (f i z) (f0 z) < ((N:ℝ)⁻¹ - c) * δ / 2 :=
      (JC.pt (hJ z hz 0)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have e2 : ∀ᶠ w in 𝓝 (f0 z), dist w (f0 z) < ((N:ℝ)⁻¹ - c) * δ / 2 :=
      Metric.ball_mem_nhds _ (half_pos hε)
    filter_upwards [(ha.and e1).prod_mk e2] with p hp
    refine hball hp.1.1 z hz δ hδ hsub ?_
    rw [Metric.mem_closedBall]
    have := dist_triangle_right p.2 (f p.1 z) (f0 z)
    linarith [hp.1.2, hp.2]
  have himg0 : ∀ z ∈ s, ∀ᶠ w in 𝓝 (f0 z), w ∈ f0 '' s := by
    intro z hz
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hso.mem_nhds hz)
    exact mem_of_superset (Metric.closedBall_mem_nhds _ (mul_pos hcr hδ)) (hball ha0 z hz δ hδ hsub)
  -- C0 convergence
  have hC0 : ∀ z ∈ s, Tendsto (fun p : ι × F => η p.1 p.2) (l ×ˢ 𝓝 (f0 z)) (𝓝 z) := by
    intro z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e1 : Tendsto (fun p : ι × F => (K:ℝ) * ‖p.2 - f p.1 z‖) (l ×ˢ 𝓝 (f0 z)) (𝓝 0) := by
      have : Tendsto (fun p : ι × F => p.2 - f p.1 z) (l ×ˢ 𝓝 (f0 z)) (𝓝 (f0 z - f0 z)) :=
        tendsto_snd.sub ((JC.pt (hJ z hz 0)).comp tendsto_fst)
      rw [sub_self] at this
      simpa using this.norm.const_mul (K:ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e1
    filter_upwards [himg z hz, ha.prod_inl _] with p hp hp2
    obtain ⟨h5, h6⟩ := hR hp
    have := hanti hp2 _ h6 z hz
    rwa [h5] at this
  have hC00 : ∀ z ∈ s, Tendsto η0 (𝓝 (f0 z)) (𝓝 z) := by
    intro z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e1 : Tendsto (fun w : F => (K:ℝ) * ‖w - f0 z‖) (𝓝 (f0 z)) (𝓝 0) := by
      have : Tendsto (fun w : F => w - f0 z) (𝓝 (f0 z)) (𝓝 (f0 z - f0 z)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      simpa using this.norm.const_mul (K:ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e1
    filter_upwards [himg0 z hz] with p hp
    obtain ⟨h5, h6⟩ := hR hp
    have := hanti ha0 _ h6 z hz
    rwa [h5] at this
  have hη0z : ∀ z ∈ s, η0 (f0 z) = z := fun z hz => hL ha0 z hz
  -- invertibility of the derivative
  have hinv : ∀ᶠ z in 𝓝 z0, fderiv ℝ f0 z ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    have hc1 : ContinuousAt (fderiv ℝ f0) z0 :=
      ((JC.contDiffAt_infty hz0).fderiv_right (m := 0) (by simp)).continuousAt
    exact hc1.eventually (by rw [hA]; exact A.nhds)
  obtain ⟨r4, hr4, h4⟩ := Metric.eventually_nhds_iff_ball.1 hinv
  set s' := Metric.ball z0 (min r r4) with hs'
  have hs's : s' ⊆ s := Metric.ball_subset_ball (min_le_left _ _)
  have main : ∀ z ∈ s', ∀ k, JC l k η η0 (f0 z) := by
    intro z hz k
    have hzs := hs's hz
    have hJz := hJ z hzs
    obtain ⟨B, hB⟩ := h4 z (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hJC0 : JC l 0 η η0 (f0 z) := by
      show Tendsto _ _ (𝓝 (η0 (f0 z)))
      rw [hη0z z hzs]; exact hC0 z hzs
    have hrange : range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 (fderiv ℝ f0 z) := by
      rw [← hB]; exact B.nhds
    -- derivatives of the inverse
    have d1 : ∀ᶠ p : ι × F in l ×ˢ 𝓝 (f0 z), HasFDerivAt (η p.1)
        (ContinuousLinearMap.inverse (fderiv ℝ (f p.1) (η p.1 p.2))) p.2 := by
      have e0 : ∀ᶠ q : ι × E in l ×ˢ 𝓝 z, (DifferentiableAt ℝ (f q.1) q.2) ∧
          fderiv ℝ (f q.1) q.2 ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
        (hJz 1).2.1.and ((hJz 1).2.2.2.tendsto.eventually hrange)
      have e1 : Tendsto (fun p : ι × F => (p.1, η p.1 p.2)) (l ×ˢ 𝓝 (f0 z)) (l ×ˢ 𝓝 z) :=
        tendsto_fst.prodMk (hC0 z hzs)
      filter_upwards [e1.eventually e0, ev_ev (himg z hzs), ha.prod_inl _, himg z hzs] with p hp h5 h6 h7
      obtain ⟨hd, B', hB'⟩ := hp
      have hd' := hd.hasFDerivAt
      rw [← hB'] at hd' ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      refine HasFDerivAt.of_local_left_inverse ?_ hd' (h5.mono fun y hy => (hR hy).1)
      -- continuity
      obtain ⟨h8, h9⟩ := hR h7
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have e2 : Tendsto (fun w : F => (K:ℝ) * ‖w - p.2‖) (𝓝 p.2) (𝓝 0) := by
        have : Tendsto (fun w : F => w - p.2) (𝓝 p.2) (𝓝 (p.2 - p.2)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at this
        simpa using this.norm.const_mul (K:ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e2
      filter_upwards [h5] with w hw
      obtain ⟨h10, h11⟩ := hR hw
      have := hanti h6 _ h11 _ h9
      rwa [h10, h8] at this
    have d2 : ∀ᶠ w in 𝓝 (f0 z), HasFDerivAt η0
        (ContinuousLinearMap.inverse (fderiv ℝ f0 (η0 w))) w := by
      have hc1 : ContinuousAt (fderiv ℝ f0) z :=
        ((JC.contDiffAt_infty hJz).fderiv_right (m := 0) (by simp)).continuousAt
      have e0 : ∀ᶠ q in 𝓝 z, (DifferentiableAt ℝ f0 q) ∧
          fderiv ℝ f0 q ∈ range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
        (hJz 1).2.2.1.and (hc1.eventually hrange)
      filter_upwards [(hC00 z hzs).eventually e0, (himg0 z hzs).eventually_nhds, himg0 z hzs]
        with w hp h5 h7
      obtain ⟨hd, B', hB'⟩ := hp
      have hd' := hd.hasFDerivAt
      rw [← hB'] at hd' ⊢
      rw [ContinuousLinearMap.inverse_equiv]
      refine HasFDerivAt.of_local_left_inverse ?_ hd' (h5.mono fun y hy => (hR hy).1)
      obtain ⟨h8, h9⟩ := hR h7
      have := hC00 _ h9
      rw [h8] at this
      exact this
    induction k with
    | zero => exact hJC0
    | succ k ih =>
      refine ⟨hJC0, d1.mono fun p hp => hp.differentiableAt, d2.mono fun p hp => hp.differentiableAt, ?_⟩
      have h7 : JC l k (fun i x => fderiv ℝ (f i) (η i x)) (fun x => fderiv ℝ f0 (η0 x)) (f0 z) :=
        JC.comp (by rw [hη0z z hzs]; exact (hJz (k+1)).2.2.2) ih
      have h8 : ContDiffAt ℝ k (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E)
          (fderiv ℝ f0 (η0 (f0 z))) := by
        rw [hη0z z hzs, ← hB]
        exact (contDiffAt_map_inverse (𝕜 := ℝ) B)
      refine JC.congr ?_ ?_ (JC.comp_left h8 h7)
      · exact d1.mono fun p hp => hp.fderiv.symm
      · exact d2.mono fun p hp => hp.fderiv.symm
  have hs'n : ∀ᶠ z in 𝓝 z0, z ∈ s' := Metric.ball_mem_nhds _ (lt_min hr0 hr4)
  refine ⟨η, η0, hη0z z0 hz0s, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := (hC00 z0 hz0s).eventually hs'n
    filter_upwards [e1, himg0 z0 hz0s] with w hw hw2
    have := main _ hw
    rwa [(hR hw2).1] at this
  · filter_upwards [himg z0 hz0s] with p hp using (hR hp).1
  · filter_upwards [ha.prod_mk (hso.mem_nhds hz0s)] with p hp using hL hp.1 _ hp.2
  · filter_upwards [himg0 z0 hz0s] with w hw using (hR hw).1
  · filter_upwards [hso.mem_nhds hz0s] with z hz using hη0z z hz

end
end OMA.P461467

end ModC1

section ModC2

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467

lemma ev_compact {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {K : Set X} (hK : IsCompact K)
    {P : ι × X → Prop} (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝 x, P p) : ∀ᶠ i in l, ∀ x ∈ K, P (i, x) := by
  refine hK.induction_on (p := fun K => ∀ᶠ i in l, ∀ x ∈ K, P (i, x)) (by simp)
    (fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)) (fun x hx => ?_)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h x hx)
  exact ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hb, ha.mono fun i hi y hy => hab hi hy⟩

section
variable {ι : Type*}

noncomputable def ml : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

lemma ml_apply (a b : ℂ) : ml a b = a * b := rfl

lemma ml_norm (a : ℂ) : ‖ml a‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ a

lemma hasFDerivAt_ml {g : ℂ → ℂ} {a x : ℂ} (h : HasDerivAt g a x) : HasFDerivAt g (ml a) x := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v <;> simp [ml_apply, mul_comm]

lemma hasDerivAt_ml {g : ℂ → ℂ} {a x : ℂ} (h : HasFDerivAt g (ml a) x) : HasDerivAt g a x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ h ?_
  ext v <;> simp [ml_apply, mul_comm]

lemma cauchy_bd {l : Filter ι} {G : ι → ℂ → ℂ} {z : ℂ} {C : ℝ}
    (h : ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 z, DifferentiableAt ℂ (G p.1) p.2 ∧ ‖G p.1 p.2‖ ≤ C) :
    ∃ C', ∀ᶠ p : ι × ℂ in l ×ˢ 𝓝 z, DifferentiableAt ℂ (deriv (G p.1)) p.2 ∧
      ‖deriv (G p.1) p.2‖ ≤ C' := by
  obtain ⟨r, hr, h1⟩ := ev_ball h
  refine ⟨C / (r/4), ev_of_ball (half_pos hr) (h1.mono fun i hi x hx => ?_)⟩
  have hd : DifferentiableOn ℂ (G i) (Metric.ball z r) := fun y hy =>
    (hi y hy).1.differentiableWithinAt
  have hx' : x ∈ Metric.ball z r := Metric.ball_subset_ball (by linarith) hx
  have hsub : Metric.closedBall x (r/4) ⊆ Metric.ball z r := by
    refine (Metric.closedBall_subset_ball' ?_)
    have := Metric.mem_ball.1 hx; linarith
  refine ⟨(hd.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hx'), ?_⟩
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
    (fun y hy => (hi y (hsub (Metric.sphere_subset_closedBall hy))).2)
  exact (hd.mono hsub).diffContOnCl_ball (subset_refl _)

lemma hol_ex (V : Ultrafilter ι) {W : Set ℂ} (hW : IsOpen W) : ∀ (k : ℕ) {G : ι → ℂ → ℂ},
    (∀ z ∈ W, ∃ C : ℝ, ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z,
      DifferentiableAt ℂ (G p.1) p.2 ∧ ‖G p.1 p.2‖ ≤ C) →
    ∃ G0 : ℂ → ℂ, ∀ z ∈ W, JC (V : Filter ι) k G G0 z
  | 0, G, h => by
      refine exists_lim V fun z hz => ?_
      obtain ⟨C, hC⟩ := h z hz
      obtain ⟨C', hC'⟩ := cauchy_bd hC
      refine ⟨max C C', ?_⟩
      filter_upwards [hC, hC'] with p h1 h2
      have h3 := hasFDerivAt_ml h1.1.hasDerivAt
      refine ⟨h3.differentiableAt, h1.2.trans (le_max_left _ _), ?_⟩
      rw [h3.fderiv]
      exact (ml_norm _).trans (h2.2.trans (le_max_right _ _))
  | k+1, G, h => by
      obtain ⟨G0, h0⟩ := hol_ex V hW 0 h
      obtain ⟨D, hD⟩ := hol_ex V hW k (G := fun i => deriv (G i)) (fun z hz => by
        obtain ⟨C, hC⟩ := h z hz
        exact cauchy_bd hC)
      refine ⟨G0, fun z hz => (JC.succ_of (D := fun z => ml (D z)) hW h0 ?_ ?_ z hz).1⟩
      · intro z hz
        obtain ⟨C, hC⟩ := h z hz
        exact hC.mono fun p hp => (hasFDerivAt_ml hp.1.hasDerivAt).differentiableAt
      · intro z hz
        obtain ⟨C, hC⟩ := h z hz
        refine JC.congr ?_ (Eventually.of_forall fun _ => rfl) ((hD z hz).clm ml)
        exact hC.mono fun p hp => (hasFDerivAt_ml hp.1.hasDerivAt).fderiv.symm

/-- Locally bounded holomorphic families converge with all derivatives. -/
theorem hol_lim (V : Ultrafilter ι) {W : Set ℂ} (hW : IsOpen W) {G : ι → ℂ → ℂ}
    (h : ∀ z ∈ W, ∃ C : ℝ, ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z,
      DifferentiableAt ℂ (G p.1) p.2 ∧ ‖G p.1 p.2‖ ≤ C) :
    ∃ G0 : ℂ → ℂ, (∀ z ∈ W, ∀ k, JC (V : Filter ι) k G G0 z) ∧ DifferentiableOn ℂ G0 W ∧
      ∀ z ∈ W, Tendsto (fun p : ι × ℂ => deriv (G p.1) p.2) ((V : Filter ι) ×ˢ 𝓝 z)
        (𝓝 (deriv G0 z)) := by
  obtain ⟨G0, h0⟩ := hol_ex V hW 0 h
  have h1 : ∀ z ∈ W, ∀ k, JC (V : Filter ι) k G G0 z := by
    intro z hz k
    obtain ⟨G1, h2⟩ := hol_ex V hW k h
    refine JC.congr (Eventually.of_forall fun _ => rfl) ?_ (h2 z hz)
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (h2 y hy).unique (h0 y hy)
  obtain ⟨D, hD⟩ := hol_ex V hW 0 (G := fun i => deriv (G i)) (fun z hz => by
    obtain ⟨C, hC⟩ := h z hz
    exact cauchy_bd hC)
  have h3 : ∀ z ∈ W, HasDerivAt G0 (D z) z := by
    intro z hz
    refine hasDerivAt_ml (JC.succ_of (k := 0) (f := G) (D := fun z => ml (D z)) hW h0 ?_ ?_ z hz).2
    · intro z hz
      obtain ⟨C, hC⟩ := h z hz
      exact hC.mono fun p hp => (hasFDerivAt_ml hp.1.hasDerivAt).differentiableAt
    · intro z hz
      obtain ⟨C, hC⟩ := h z hz
      refine JC.congr ?_ (Eventually.of_forall fun _ => rfl) ((hD z hz).clm ml)
      exact hC.mono fun p hp => (hasFDerivAt_ml hp.1.hasDerivAt).fderiv.symm
  refine ⟨G0, h1, fun z hz => (h3 z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  rw [(h3 z hz).deriv]
  exact hD z hz

/-- Hurwitz: a limit of nowhere zero holomorphic functions is nowhere zero or locally zero. -/
theorem hurwitz (V : Ultrafilter ι) {W : Set ℂ} (hW : IsOpen W) {G : ι → ℂ → ℂ} {G0 : ℂ → ℂ}
    (h0 : ∀ z ∈ W, Tendsto (fun p : ι × ℂ => G p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 (G0 z)))
    (hd : DifferentiableOn ℂ G0 W)
    (h : ∀ z ∈ W, ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z, DifferentiableAt ℂ (G p.1) p.2 ∧
      G p.1 p.2 ≠ 0) {w : ℂ} (hw : w ∈ W) (hz : G0 w = 0) : ∀ᶠ z in 𝓝 w, G0 z = 0 := by
  have han : AnalyticAt ℂ G0 w := hd.analyticAt (hW.mem_nhds hw)
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact h1
  exfalso
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hW.mem_nhds hw))
  set s := r / 2 with hs
  have hs0 : 0 < s := half_pos hr
  have hsub : Metric.closedBall w s ⊆ Metric.ball w r := Metric.closedBall_subset_ball (by linarith)
  have hcW : Metric.closedBall w s ⊆ W := fun x hx => (h2 x (hsub hx)).2
  have hcont : ContinuousOn (fun x => ‖G0 x‖) (Metric.sphere w s) :=
    (hd.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcW)).norm
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere w s).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hs0.le) hcont
  set c := ‖G0 x0‖ with hc
  have hc0 : 0 < c := by
    rw [hc, norm_pos_iff]
    refine (h2 x0 (hsub (Metric.sphere_subset_closedBall hx0))).1 ?_
    rintro rfl
    have := Metric.mem_sphere.1 hx0
    rw [dist_self] at this; linarith
  have e1 : ∀ᶠ i in (V : Filter ι), ∀ x ∈ Metric.sphere w s, c / 2 ≤ ‖G i x‖ := by
    refine ev_compact (P := fun p : ι × ℂ => c / 2 ≤ ‖G p.1 p.2‖) (isCompact_sphere w s) fun x hx => ?_
    have hx1 := (h0 x (hcW (Metric.sphere_subset_closedBall hx))).norm
    have : c / 2 < ‖G0 x‖ := lt_of_lt_of_le (half_lt_self hc0) (hmin hx)
    exact (hx1.eventually (lt_mem_nhds this)).mono fun p hp => hp.le
  have e2 : ∀ᶠ i in (V : Filter ι), ∀ x ∈ Metric.closedBall w s, DifferentiableAt ℂ (G i) x ∧
      G i x ≠ 0 :=
    ev_compact (P := fun p : ι × ℂ => DifferentiableAt ℂ (G p.1) p.2 ∧ G p.1 p.2 ≠ 0)
      (isCompact_closedBall w s) fun x hx => h x (hcW hx)
  have e3 : ∀ᶠ i in (V : Filter ι), ‖G i w‖ < c / 2 := by
    have := ((JC.pt (k := 0) (h0 w hw)).norm)
    rw [hz, norm_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hc0))
  obtain ⟨i, h3, h4, h5⟩ := (e1.and (e2.and e3)).exists
  have h6 : DiffContOnCl ℂ (fun x => (G i x)⁻¹) (Metric.ball w s) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hs0.ne']
    exact fun x hx => ((h4 x hx).1.inv (h4 x hx).2).differentiableWithinAt
  have h7 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball h6 (C := (c/2)⁻¹)
    (fun x hx => by
      rw [frontier_ball _ hs0.ne'] at hx
      rw [norm_inv]
      exact inv_anti₀ (half_pos hc0) (h3 x hx)) (subset_closure (Metric.mem_ball_self hs0))
  rw [norm_inv] at h7
  have h8 : 0 < ‖G i w‖ := norm_pos_iff.2 (h4 w (Metric.mem_closedBall_self hs0.le)).2
  have := (inv_le_inv₀ h8 (half_pos hc0)).1 h7
  linarith

end
end OMA.P461467

end ModC2

section ModC3

open Filter Topology Set Manifold ContDiff ComplexConjugate

namespace OMA.P461467

section gen
variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

theorem exists_lim_smooth_all (V : Ultrafilter ι) {W : Set E} (hW : IsOpen W)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : ι → E → F}
    (h : ∀ z ∈ W, ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ p : ι × E in (V : Filter ι) ×ˢ 𝓝 z,
      ContDiffAt ℝ j (f p.1) p.2 ∧ ‖iteratedFDeriv ℝ j (f p.1) p.2‖ ≤ C) :
    ∃ f0 : E → F, ∀ z ∈ W, ∀ k, JC (V : Filter ι) k f f0 z := by
  have h' : ∀ k : ℕ, ∃ f0 : E → F, ∀ z ∈ W, JC (V : Filter ι) k f f0 z := by
    intro k
    refine exists_lim_smooth V hW k fun z hz j hj => ?_
    obtain ⟨C, hC⟩ := h z hz j
    obtain ⟨C', hC'⟩ := h z hz (k+1)
    exact ⟨C, (hC'.and hC).mono fun p hp => ⟨hp.1.1, hp.2.2⟩⟩
  choose g hg using h'
  refine ⟨g 0, fun z hz k => ?_⟩
  refine JC.congr (Eventually.of_forall fun _ => rfl) ?_ (hg k z hz)
  filter_upwards [hW.mem_nhds hz] with y hy
  exact (hg k y hy).unique (hg 0 y hy)

lemma JC.param {c : ι → F} {c0 : F} (h : Tendsto c l (𝓝 c0)) (z : E) : ∀ k : ℕ,
    JC l k (fun i _ => c i) (fun _ => c0) z
  | 0 => h.comp tendsto_fst
  | k+1 => by
      refine ⟨h.comp tendsto_fst, Eventually.of_forall fun _ => differentiableAt_const _,
        Eventually.of_forall fun _ => differentiableAt_const _, ?_⟩
      refine JC.congr (Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun _ => ?_)
        (JC.const (0 : E →L[ℝ] F) z) <;> simp

lemma JC.reindex {ι' : Type*} {l' : Filter ι'} {π : ι' → ι} (hπ : Tendsto π l' l) :
    ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {f0 : E → F}
    {z : E}, JC l k f f0 z → JC l' k (fun i => f (π i)) f0 z
  | 0, _, _, _, _, _, _, h => Tendsto.comp h (hπ.prodMap tendsto_id)
  | _+1, _, _, _, _, _, _, h => ⟨h.1.comp (hπ.prodMap tendsto_id),
      (hπ.prodMap tendsto_id).eventually h.2.1, h.2.2.1, JC.reindex hπ h.2.2.2⟩

lemma exists_cle [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (h : ∀ v, L v = 0 → v = 0) :
    ∃ A : E ≃L[ℝ] E, L = A := by
  have hi : Function.Injective (L : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).2 h
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hi).toContinuousLinearEquiv, ?_⟩
  ext v; rfl

end gen

lemma ortho {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v) :
    ∃ A : E ≃L[ℝ] E, ∀ v w, b (A v) (A w) = inner ℝ v w := by
  let B : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun v w => b v w) (by simp) (by simp)
    (by simp) (by simp)
  have hB : ∀ v w, B v w = b v w := fun v w => rfl
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    ⟨fun x y => by simpa [hB] using hs x y⟩
  have hpos : ∀ i, 0 < b (v i) (v i) := fun i => hp _ (v.ne_zero i)
  let u : Fin (Module.finrank ℝ E) → ℝˣ := fun i =>
    Units.mk0 ((√(b (v i) (v i)))⁻¹) (inv_ne_zero (Real.sqrt_pos.2 (hpos i)).ne')
  let v' := v.unitsSMul u
  let e := (stdOrthonormalBasis ℝ E)
  let A := (e.toBasis.equiv v' (Equiv.refl _)).toContinuousLinearEquiv
  refine ⟨A, fun x y => ?_⟩
  have hA : ∀ i, A (e i) = (√(b (v i) (v i)))⁻¹ • v i := by
    intro i
    have : A (e.toBasis i) = v' i := e.toBasis.equiv_apply i v' (Equiv.refl _)
    rw [OrthonormalBasis.coe_toBasis] at this
    rw [this, Module.Basis.unitsSMul_apply]; rfl
  let B1 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => b (A v) (A w)) (by simp) (by simp)
    (by simp) (by simp)
  let B2 : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => inner ℝ v w)
    (by simp [inner_add_left]) (by simp [inner_smul_left]) (by simp [inner_add_right])
    (by simp [inner_smul_right])
  have key : B1 = B2 := by
    refine LinearMap.ext_basis e.toBasis e.toBasis fun i j => ?_
    show b (A (e.toBasis i)) (A (e.toBasis j)) = inner ℝ (e.toBasis i) (e.toBasis j)
    rw [OrthonormalBasis.coe_toBasis, hA, hA, e.inner_eq_ite]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have h1 := Real.mul_self_sqrt (hpos i).le
      have h2 := (Real.sqrt_pos.2 (hpos i)).ne'
      field_simp
      nlinarith
    · have : b (v i) (v j) = 0 := hv hij
      rw [this]; simp
  exact congrArg (fun L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ => L x y) key

/-- Beltrami coefficient of a quadratic form. -/
noncomputable def mu3 (q : ℝ × ℝ × ℝ) : ℂ :=
  ((q.1 - q.2.2 : ℝ) + (2 * q.2.1 : ℝ) * Complex.I) /
    ((q.1 + q.2.2 + 2 * √(q.1 * q.2.2 - q.2.1 ^ 2) : ℝ) : ℂ)

lemma mu3_smooth {q : ℝ × ℝ × ℝ} (h1 : 0 < q.1) (h2 : 0 < q.2.2)
    (h3 : 0 < q.1 * q.2.2 - q.2.1 ^ 2) : ContDiffAt ℝ ∞ mu3 q := by
  have e1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) q := contDiffAt_fst
  have e2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) q := contDiffAt_snd.fst
  have e3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) q := contDiffAt_snd.snd
  have e4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1 + q.2.2 + 2 * √(q.1 * q.2.2 - q.2.1 ^ 2)) q :=
    (e1.add e3).add (contDiffAt_const.mul (((e1.mul e3).sub (e2.pow 2)).sqrt h3.ne'))
  have hr : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ f q → ContDiffAt ℝ ∞ (fun x => (f x : ℂ)) q :=
    fun hf => (Complex.ofRealCLM.contDiff.contDiffAt.comp q hf :)
  have e5 : mu3 = fun q : ℝ × ℝ × ℝ => ((q.1 - q.2.2 : ℝ) + (2 * q.2.1 : ℝ) * Complex.I) *
    ((q.1 + q.2.2 + 2 * √(q.1 * q.2.2 - q.2.1 ^ 2) : ℝ) : ℂ)⁻¹ := by
    funext q; exact div_eq_mul_inv _ _
  rw [e5]
  refine ContDiffAt.mul ?_ ((hr e4).inv ?_)
  · exact (hr (e1.sub e3)).add ((hr (contDiffAt_const.mul e2)).mul contDiffAt_const)
  · rw [Complex.ofReal_ne_zero]
    have := Real.sqrt_nonneg (q.1 * q.2.2 - q.2.1 ^ 2)
    positivity

lemma mu3_id : mu3 (1, 0, 1) = 0 := by simp [mu3]

lemma mu3_spec {q : ℝ × ℝ × ℝ} (h1 : 0 < q.1) (h2 : 0 < q.2.2)
    (h3 : 0 < q.1 * q.2.2 - q.2.1 ^ 2) : ∃ c > 0, ∀ v w : ℂ,
    inner ℝ (v + mu3 q * conj v) (w + mu3 q * conj w) =
      c * (q.1 * (v.re * w.re) + q.2.1 * (v.re * w.im + v.im * w.re) + q.2.2 * (v.im * w.im)) := by
  obtain ⟨E, F, G⟩ := q
  simp only at h1 h2 h3
  set d := √(E * G - F ^ 2) with hd
  have hd2 : d * d = E * G - F ^ 2 := Real.mul_self_sqrt h3.le
  have hd0 : 0 < d := Real.sqrt_pos.2 h3
  have hs : 0 < E + G + 2 * d := by positivity
  refine ⟨4 / (E + G + 2 * d), by positivity, fun v w => ?_⟩
  have hre : (mu3 (E, F, G)).re = (E - G) / (E + G + 2 * d) := by
    simp only [mu3, ← hd]; rw [Complex.div_ofReal_re]; simp
  have him : (mu3 (E, F, G)).im = 2 * F / (E + G + 2 * d) := by
    simp only [mu3, ← hd]; rw [Complex.div_ofReal_im]; simp
  rw [Complex.inner]
  simp only [map_add, map_mul, Complex.conj_conj, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_im, Complex.mul_im, hre, him]
  field_simp
  ring_nf
  have hd3 : d ^ 2 = E * G - F ^ 2 := by rw [← hd2]; ring
  simp only [hd3]
  ring

end OMA.P461467

end ModC3

section ModC4

open Filter Topology Set Manifold ContDiff ComplexConjugate

namespace OMA.P461467
variable {ι : Type*}

abbrev Bi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

lemma iter_zero_off {m : ℂ → ℂ} (hs : tsupport m ⊆ Metric.closedBall 0 1) (j : ℕ) {x : ℂ}
    (hx : x ∉ Metric.closedBall (0:ℂ) 1) : iteratedFDeriv ℝ j m x = 0 := by
  by_contra h
  exact hx (hs (support_iteratedFDeriv_subset j (Function.mem_support.2 h)))

/-- Families of Beltrami solutions. -/
theorem beltrami_family (V : Ultrafilter ι) {m : ι → ℂ → ℂ} {m0 : ℂ → ℂ}
    (hs : ∀ i, tsupport (m i) ⊆ Metric.closedBall 0 1)
    (hsm : ∀ᶠ i in (V : Filter ι), ContDiff ℝ ∞ (m i))
    (he : ∀ᶠ i in (V : Filter ι), ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ eps0)
    (hJ : ∀ z ∈ Metric.closedBall (0:ℂ) 1, ∀ k, JC (V : Filter ι) k m m0 z)
    (hm0 : ∀ z, z ∉ Metric.closedBall (0:ℂ) 1 → m0 z = 0) :
    ∃ (ζ P : ι → ℂ → ℂ) (ζ0 P0 : ℂ → ℂ), (∀ z k, JC (V : Filter ι) k ζ ζ0 z) ∧
      ζ0 0 = 0 ∧ P0 0 ≠ 0 ∧
      (∀ᶠ i in (V : Filter ι), ∀ x, P i x ≠ 0 ∧
        HasFDerivAt (ζ i) (P i x • ContinuousLinearMap.id ℝ ℂ +
        (m i x * P i x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x) ∧
      (∀ x ∈ Metric.ball (0:ℂ) 1, HasFDerivAt ζ0 (P0 x • ContinuousLinearMap.id ℝ ℂ +
        (m0 x * P0 x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x) := by
  have h1 : ∀ i, ∃ ζ P : ℂ → ℂ, (ContDiff ℝ ∞ (m i) ∧
      ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ eps0) → (ζ 0 = 0 ∧ ContDiff ℝ ∞ P ∧
      (∀ x, HasFDerivAt ζ (P x • ContinuousLinearMap.id ℝ ℂ +
        (m i x * P x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) x) ∧
      (∀ x, ‖P x - 1‖ ≤ 1/2) ∧ ∀ (c : ℕ → ℝ) (k : ℕ),
      (∀ j ≤ k + 3, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ c j) →
      ∀ x, ‖iteratedFDeriv ℝ k P x‖ ≤ Bk c k) := by
    intro i
    by_cases h : (ContDiff ℝ ∞ (m i) ∧ ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ eps0)
    · obtain ⟨ζ, P, h2⟩ := beltrami h.1 (hs i) h.2
      exact ⟨ζ, P, fun _ => h2⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose ζ P hP using h1
  have hG := hsm.and he
  have hP' := hG.mono fun i hi => hP i hi
  -- uniform bounds of `m`
  have hb : ∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in (V : Filter ι), ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ c := by
    intro j
    have h2 : ∀ z ∈ Metric.closedBall (0:ℂ) 1, ContinuousAt (iteratedFDeriv ℝ j m0) z := by
      intro z hz
      exact (((hJ z hz (j+1)).contDiffAt).continuousAt_iteratedFDeriv le_rfl)
    obtain ⟨c, hc⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ j m0) (fun z hz => (h2 z hz).continuousWithinAt)
    refine ⟨max (c + 1) 0, le_max_right _ _, ?_⟩
    have h3 := ev_compact (l := (V : Filter ι)) (P := fun p : ι × ℂ => ‖iteratedFDeriv ℝ j (m p.1) p.2‖ < c + 1)
      (isCompact_closedBall (0:ℂ) 1) (fun z hz => by
        have := ((hJ z hz j).iter j le_rfl).norm
        exact this.eventually (gt_mem_nhds (by linarith [hc z hz])))
    filter_upwards [h3] with i hi x
    by_cases hx : x ∈ Metric.closedBall (0:ℂ) 1
    · exact (hi x hx).le.trans (le_max_left _ _)
    · rw [iter_zero_off (hs i) j hx, norm_zero]; exact le_max_right _ _
  choose c hc0 hc using hb
  have hc' : ∀ k : ℕ, ∀ᶠ i in (V : Filter ι), ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ c j := by
    intro k
    have := (Set.finite_Iic k).eventually_all (l := (V : Filter ι))
      (p := fun j i => ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ c j)
    exact this.2 fun j _ => hc j
  obtain ⟨P0, hP0⟩ := exists_lim_smooth_all V isOpen_univ (f := P) (fun z _ k => by
    refine ⟨Bk c k, ?_⟩
    have : ∀ᶠ i in (V : Filter ι), ∀ x, ContDiffAt ℝ k (P i) x ∧ ‖iteratedFDeriv ℝ k (P i) x‖ ≤ Bk c k := by
      filter_upwards [hP', hc' (k+3)] with i h2 h3 x
      exact ⟨(h2.2.1.of_le (by exact_mod_cast le_top)).contDiffAt, h2.2.2.2.2 c k h3 x⟩
    exact (this.prod_inl _).mono fun p hp => hp p.2)
  have hm0J : ∀ z k, JC (V : Filter ι) k m m0 z := by
    intro z k
    by_cases hz : z ∈ Metric.closedBall (0:ℂ) 1
    · exact hJ z hz k
    · have hz' : ∀ᶠ y in 𝓝 z, y ∉ Metric.closedBall (0:ℂ) 1 :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz
      refine JC.congr ?_ ?_ (JC.const (0:ℂ) z)
      · filter_upwards [hz'.prod_inr _] with p hp
        have := iter_zero_off (hs p.1) 0 hp
        have h5 := congrArg (fun L => L (fun _ => 0)) this
        simpa using h5.symm
      · filter_upwards [hz'] with y hy using (hm0 y hy).symm
  -- bounds of ζ
  have hPn : ∀ᶠ i in (V : Filter ι), ∀ x, ‖P i x‖ ≤ 3/2 := by
    filter_upwards [hP'] with i hi x
    have h2 := norm_add_le (P i x - 1) 1
    rw [sub_add_cancel, norm_one] at h2
    linarith [hi.2.2.2.1 x]
  have hmn : ∀ᶠ i in (V : Filter ι), ∀ x, ‖m i x‖ ≤ c 0 := by
    filter_upwards [hc 0] with i hi x
    simpa using hi x
  set K : ℝ := 3/2 + c 0 * (3/2) with hK
  have hK0 : 0 ≤ K := by have := hc0 0; positivity
  have hdn : ∀ᶠ i in (V : Filter ι), ∀ x, ‖P i x • ContinuousLinearMap.id ℝ ℂ +
        (m i x * P i x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ K := by
    filter_upwards [hPn, hmn] with i h2 h3 x
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul]
    have e1 : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have e2 : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ = 1 := Complex.conjCLE_norm
    rw [e2, mul_one]
    refine add_le_add ?_ ?_
    · calc _ ≤ 3/2 * 1 := mul_le_mul (h2 x) e1 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    · exact mul_le_mul (h3 x) (h2 x) (norm_nonneg _) (hc0 0)
  have hζb : ∀ᶠ i in (V : Filter ι), ∀ x, ‖ζ i x‖ ≤ K * ‖x‖ := by
    filter_upwards [hP', hdn] with i h2 h3 x
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (h2.2.2.1 w).hasFDerivWithinAt) (fun w _ => h3 w) (mem_univ 0) (mem_univ x)
    simpa [h2.1] using this
  obtain ⟨ζ0, hζ0⟩ := exists_lim V (f := ζ) (W := univ) (fun z _ => by
    refine ⟨max (K * (‖z‖ + 1)) K, ?_⟩
    have h2 : ∀ᶠ x in 𝓝 z, ‖x‖ < ‖z‖ + 1 := (continuous_norm.tendsto z).eventually
      (gt_mem_nhds (by linarith))
    filter_upwards [((hP'.and hdn).and hζb).prod_mk h2] with p hp
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hp
    refine ⟨(h3.2.2.1 p.2).differentiableAt, ?_, ?_⟩
    · exact ((h5 p.2).trans (mul_le_mul_of_nonneg_left h6.le hK0)).trans (le_max_left _ _)
    · rw [(h3.2.2.1 p.2).fderiv]; exact (h4 _).trans (le_max_right _ _))
  let cj : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L ml
  have hcj : ∀ a, cj a = a • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    intro a; ext v <;> simp [cj, ml_apply]
  have hid : ∀ a, ml a = a • ContinuousLinearMap.id ℝ ℂ := by
    intro a; ext v <;> simp [ml_apply]
  have hD : ∀ z k, JC (V : Filter ι) k (fun i x => P i x • ContinuousLinearMap.id ℝ ℂ +
        (m i x * P i x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (fun x => P0 x • ContinuousLinearMap.id ℝ ℂ +
        (m0 x * P0 x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    intro z k
    have := ((hP0 z trivial k).clm ml).add (((hm0J z k).bilin ml (hP0 z trivial k)).clm cj)
    simp only [ml_apply] at this
    simpa only [hcj, hid] using this
  have hsucc : ∀ k, ∀ z ∈ (univ : Set ℂ), JC (V : Filter ι) (k+1) ζ ζ0 z ∧ HasFDerivAt ζ0
      (P0 z • ContinuousLinearMap.id ℝ ℂ + (m0 z * P0 z) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    intro k
    refine JC.succ_of (D := fun x => P0 x • ContinuousLinearMap.id ℝ ℂ +
        (m0 x * P0 x) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) isOpen_univ hζ0 (fun z _ => ?_) (fun z _ => ?_)
    · exact (hP'.prod_inl _).mono fun p hp => (hp.2.2.1 p.2).differentiableAt
    · refine JC.congr ?_ (Eventually.of_forall fun _ => rfl) (hD z k)
      exact (hP'.prod_inl _).mono fun p hp => (hp.2.2.1 p.2).fderiv.symm
  refine ⟨ζ, P, ζ0, P0, fun z k => (hsucc k z trivial).1.of_succ, ?_, ?_, ?_,
    fun x _ => (hsucc 0 x trivial).2⟩
  · refine tendsto_nhds_unique (JC.pt (hζ0 0 trivial)) ?_
    refine tendsto_const_nhds.congr' (hP'.mono fun i hi => hi.1.symm)
  · have h2 : ‖P0 0 - 1‖ ≤ 1/2 :=
      le_of_tendsto (((JC.pt (hP0 0 trivial 0)).sub_const 1).norm) (hP'.mono fun i hi => hi.2.2.2.1 0)
    intro h3
    rw [h3] at h2; norm_num at h2
  · filter_upwards [hP'] with i hi x
    refine ⟨fun h3 => ?_, hi.2.2.1 x⟩
    have h2 := hi.2.2.2.1 x
    rw [h3] at h2; norm_num at h2

end OMA.P461467

end ModC4

section ModC5

open Filter Topology Set Manifold ContDiff ComplexConjugate

namespace OMA.P461467
variable {ι : Type*}

lemma bil_expand (b : Bi ℂ) (hs : ∀ v w, b v w = b w v) (A : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    b (A x) (A y) = b (A 1) (A 1) * (x.re * y.re) + b (A 1) (A Complex.I) *
      (x.re * y.im + x.im * y.re) + b (A Complex.I) (A Complex.I) * (x.im * y.im) := by
  have h1 : ∀ x : ℂ, A x = x.re • A 1 + x.im • A Complex.I := by
    intro x
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  rw [h1 x, h1 y]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hs (A Complex.I) (A 1)]
  ring

lemma inner_mul_left_c (P x y : ℂ) : inner ℝ (P * x) (P * y) = Complex.normSq P * inner ℝ x y := by
  rw [Complex.inner, Complex.inner, Complex.normSq_apply]
  simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 1000000 in
/-- Isothermal coordinates for a convergent family of metrics. -/
theorem iso (V : Ultrafilter ι) {h : ι → ℂ → Bi ℂ} {h0 : ℂ → Bi ℂ} {z0 : ℂ}
    (hJ : ∀ᶠ z in 𝓝 z0, ∀ k, JC (V : Filter ι) k h h0 z)
    (hsm : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (h p.1) p.2)
    (hsy : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ∀ v w, h p.1 p.2 v w = h p.1 p.2 w v)
    (hpos : ∀ v, v ≠ 0 → 0 < h0 z0 v v) :
    ∃ (ζ : ι → ℂ → ℂ) (ζ0 : ℂ → ℂ), (∀ z k, JC (V : Filter ι) k ζ ζ0 z) ∧
      (∃ A : ℂ ≃L[ℝ] ℂ, fderiv ℝ ζ0 z0 = A) ∧
      (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ∃ c > 0, ∀ v w,
        inner ℝ (fderiv ℝ (ζ p.1) p.2 v) (fderiv ℝ (ζ p.1) p.2 w) = c * h p.1 p.2 v w) := by
  have hsy0 : ∀ v w, h0 z0 v w = h0 z0 w v := by
    intro v w
    have e1 := JC.pt (hJ.self_of_nhds 0)
    have e2 : ∀ v w, Tendsto (fun i => h i z0 v w) (V : Filter ι) (𝓝 (h0 z0 v w)) := fun v w =>
      (((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) v).continuous).tendsto _).comp e1
    refine tendsto_nhds_unique (e2 v w) ((e2 w v).congr' ?_)
    have : ∀ᶠ i in (V : Filter ι), ∀ v w, h i z0 v w = h i z0 w v := by
      obtain ⟨r, hr, h1⟩ := ev_ball hsy
      exact h1.mono fun i hi => hi z0 (Metric.mem_ball_self hr)
    exact this.mono fun i hi => hi w v
  obtain ⟨A, hA⟩ := ortho (h0 z0) hsy0 hpos
  set T0 : ℂ → ℂ := fun y => z0 + A y with hT0
  have hT0s : ∀ y, ContDiffAt ℝ ∞ T0 y := fun y => (contDiff_const.add A.contDiff).contDiffAt
  have hT00 : T0 0 = z0 := by simp [hT0]
  have hT0c : Tendsto T0 (𝓝 0) (𝓝 z0) := by
    have := (hT0s 0).continuousAt.tendsto; rwa [hT00] at this
  set Q : Bi ℂ → ℝ × ℝ × ℝ := fun b => (b (A 1) (A 1), b (A 1) (A Complex.I), b (A Complex.I) (A Complex.I))
    with hQ
  have hQs : ContDiff ℝ ∞ Q := by
    have : ∀ v w : ℂ, ContDiff ℝ ∞ (fun b : Bi ℂ => b v w) := fun v w =>
      (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
    exact (this _ _).prodMk ((this _ _).prodMk (this _ _))
  set U : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2.2 ∧ 0 < q.1 * q.2.2 - q.2.1 ^ 2} with hU
  have hUo : IsOpen U := by
    have o1 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have o2 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2} := isOpen_lt continuous_const (by fun_prop)
    have o3 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1 * q.2.2 - q.2.1 ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    exact o1.and (o2.and o3)
  set μ : ι → ℂ → ℂ := fun i y => mu3 (Q (h i (T0 y))) with hμ
  set μ0 : ℂ → ℂ := fun y => mu3 (Q (h0 (T0 y))) with hμ0
  have hQ0 : Q (h0 z0) = (1, 0, 1) := by
    simp only [hQ, hA]
    norm_num [Complex.inner]
  have hU0 : Q (h0 z0) ∈ U := by rw [hQ0]; simp [hU]
  have hμ00 : μ0 0 = 0 := by simp only [hμ0]; rw [hT00, hQ0, mu3_id]
  have hμJ : ∀ᶠ y in 𝓝 (0:ℂ), ∀ k, JC (V : Filter ι) k μ μ0 y := by
    have c1 : ContinuousAt h0 z0 := (JC.contDiffAt_infty hJ.self_of_nhds).continuousAt
    have c2 : ∀ᶠ z in 𝓝 z0, Q (h0 z) ∈ U :=
      (hQs.continuous.continuousAt.comp c1).eventually (hUo.mem_nhds hU0)
    filter_upwards [hT0c.eventually hJ, hT0c.eventually c2] with y h1 h2 k
    have e1 : JC (V : Filter ι) k (fun i y => h i (T0 y)) (fun y => h0 (T0 y)) y :=
      JC.comp (h1 k) (JC.const_fun ((hT0s y).of_le (by exact_mod_cast le_top)))
    have e2 := JC.comp_left (hQs.contDiffAt.of_le (by exact_mod_cast le_top)) e1
    exact JC.comp_left ((mu3_smooth h2.1 h2.2.1 h2.2.2).of_le (by exact_mod_cast le_top)) e2
  have hT0j : Tendsto (fun p : ι × ℂ => (p.1, T0 p.2)) ((V : Filter ι) ×ˢ 𝓝 0) ((V : Filter ι) ×ˢ 𝓝 z0) :=
    tendsto_fst.prodMk (hT0c.comp tendsto_snd)
  have hR : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 (0:ℂ), ContDiffAt ℝ ∞ (μ p.1) p.2 ∧ Q (h p.1 (T0 p.2)) ∈ U := by
    have e1 : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, Q (h p.1 p.2) ∈ U :=
      ((hQs.continuous.tendsto _).comp (hJ.self_of_nhds 0).tendsto).eventually (hUo.mem_nhds hU0)
    filter_upwards [hT0j.eventually hsm, hT0j.eventually e1] with p h1 h2
    refine ⟨?_, h2⟩
    have e2 : ContDiffAt ℝ ∞ (fun y => h p.1 (T0 y)) p.2 := ContDiffAt.comp p.2 h1 (hT0s p.2)
    have e3 : ContDiffAt ℝ ∞ (fun y => Q (h p.1 (T0 y))) p.2 := hQs.contDiffAt.comp p.2 e2
    exact ContDiffAt.comp p.2 (mu3_smooth h2.1 h2.2.1 h2.2.2) e3
  obtain ⟨r1, hr1, hR1⟩ := ev_ball hR
  obtain ⟨r2, hr2, hR2⟩ := Metric.eventually_nhds_iff_ball.1 hμJ
  let χ : ContDiffBump (0:ℂ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hχs : ∀ y, ContDiffAt ℝ ∞ (fun x => χ x) y := fun y => χ.contDiff.contDiffAt
  -- smallness for small scales
  have hsmall : ∀ᶠ q : ι × ℝ in (V : Filter ι) ×ˢ 𝓝 (0:ℝ), ∀ j ≤ 3, ∀ y ∈ Metric.closedBall (0:ℂ) 1,
      ‖iteratedFDeriv ℝ j (fun y => χ y • μ q.1 (q.2 • y)) y‖ < eps0 := by
    refine ((Set.finite_Iic 3).eventually_all (l := (V : Filter ι) ×ˢ 𝓝 (0:ℝ))
      (p := fun j q => ∀ y ∈ Metric.closedBall (0:ℂ) 1,
      ‖iteratedFDeriv ℝ j (fun y => χ y • μ q.1 (q.2 • y)) y‖ < eps0)).2 fun j _ => ?_
    refine ev_compact (P := fun p : (ι × ℝ) × ℂ =>
      ‖iteratedFDeriv ℝ j (fun y => χ y • μ p.1.1 (p.1.2 • y)) p.2‖ < eps0)
      (isCompact_closedBall (0:ℂ) 1) fun y _ => ?_
    have e1 : JC ((V : Filter ι) ×ˢ 𝓝 (0:ℝ)) j (fun (q : ι × ℝ) (y : ℂ) => q.2 • y)
        (fun y => (0:ℝ) • y) y :=
      (JC.param (tendsto_snd : Tendsto (Prod.snd : ι × ℝ → ℝ) _ _) y j).smul (JC.const_fun contDiffAt_id)
    have e2 : JC ((V : Filter ι) ×ˢ 𝓝 (0:ℝ)) j (fun (q : ι × ℝ) (y : ℂ) => μ q.1 (q.2 • y))
        (fun y => μ0 ((0:ℝ) • y)) y := by
      refine JC.comp (g := fun q : ι × ℝ => μ q.1) ?_ e1
      rw [zero_smul]
      exact JC.reindex tendsto_fst (hμJ.self_of_nhds j)
    have e3 := (JC.const_fun (l := (V : Filter ι) ×ˢ 𝓝 (0:ℝ))
      ((hχs y).of_le (by exact_mod_cast le_top) : ContDiffAt ℝ j (fun x => χ x) y)).smul e2
    have e4 : (fun x => χ x • μ0 ((0:ℝ) • x)) = fun _ => 0 := by
      funext x; rw [zero_smul, hμ00, smul_zero]
    rw [e4] at e3
    have e5 := (e3.iter j le_rfl).norm
    have e6 : iteratedFDeriv ℝ j (fun _ : ℂ => (0:ℂ)) y = 0 := by
      have := iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := ℂ) (F := ℂ) (n := j)
      exact congrFun this y
    rw [e6, norm_zero] at e5
    exact e5.eventually (gt_mem_nhds eps0_pos)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hsmall
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  set ε := min δ (min r1 r2) / 2 with hε
  have hm0 : 0 < min δ (min r1 r2) := lt_min hδ (lt_min hr1 hr2)
  have hε0 : 0 < ε := half_pos hm0
  have hεm : ε < min δ (min r1 r2) := half_lt_self hm0
  have hεδ : ε < δ := hεm.trans_le (min_le_left _ _)
  have hε1 : ε < r1 := hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε < r2 := hεm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hεpb : pb ε := hδb ε (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hεδ)
  have hball : ∀ {r}, ε < r → ∀ y ∈ Metric.closedBall (0:ℂ) 1, ε • y ∈ Metric.ball (0:ℂ) r := by
    intro r hr y hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε0.le]
    rw [mem_closedBall_zero_iff] at hy
    nlinarith
  set m : ι → ℂ → ℂ := fun i y => χ y • μ i (ε • y) with hm
  set m0 : ℂ → ℂ := fun y => χ y • μ0 (ε • y) with hm0'
  have hts : tsupport (fun x => χ x) = Metric.closedBall (0:ℂ) 1 := χ.tsupport_eq
  have hms : ∀ i, tsupport (m i) ⊆ Metric.closedBall 0 1 := by
    intro i
    rw [← hts]
    exact tsupport_smul_subset_left (fun x => χ x) (fun y => μ i (ε • y))
  have hsc : ∀ y : ℂ, ContDiffAt ℝ ∞ (fun y : ℂ => ε • y) y := fun y =>
    (contDiff_const_smul ε).contDiffAt
  have hmsm : ∀ᶠ i in (V : Filter ι), ContDiff ℝ ∞ (m i) := by
    filter_upwards [hR1] with i hi
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport (m i)
    swap
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hy)
    have h1 := (hi _ (hball hε1 y (hms i hy))).1
    exact (hχs y).smul (ContDiffAt.comp y h1 (hsc y))
  have hme : ∀ᶠ i in (V : Filter ι), ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j (m i) x‖ ≤ eps0 := by
    filter_upwards [ha] with i hi j hj x
    by_cases hx : x ∈ Metric.closedBall (0:ℂ) 1
    · exact (hab hi hεpb j hj x hx).le
    · rw [iter_zero_off (hms i) j hx, norm_zero]; exact eps0_pos.le
  have hmJ : ∀ z ∈ Metric.closedBall (0:ℂ) 1, ∀ k, JC (V : Filter ι) k m m0 z := by
    intro z hz k
    have e2 : JC (V : Filter ι) k (fun i y => μ i (ε • y)) (fun y => μ0 (ε • y)) z :=
      JC.comp (hR2 _ (hball hε2 z hz) k) (JC.const_fun ((hsc z).of_le (by exact_mod_cast le_top)))
    exact (JC.const_fun ((hχs z).of_le (by exact_mod_cast le_top))).smul e2
  have hmz : ∀ z, z ∉ Metric.closedBall (0:ℂ) 1 → m0 z = 0 := by
    intro z hz
    have : χ z = 0 := by
      rw [← hts] at hz
      exact image_eq_zero_of_notMem_tsupport hz
    simp [hm0', this]
  obtain ⟨ζ, P, ζ0, P0, k1, k2, k3, k4, k5⟩ := beltrami_family V hms hmsm hme hmJ hmz
  set T : ℂ → ℂ := fun z => (ε⁻¹ • (A.symm : ℂ →L[ℝ] ℂ)) (z - z0) with hT
  have hTd : ∀ z, HasFDerivAt T (ε⁻¹ • (A.symm : ℂ →L[ℝ] ℂ)) z := fun z => by
    have := (ε⁻¹ • (A.symm : ℂ →L[ℝ] ℂ)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z0)
    exact this.congr_fderiv (by ext v <;> simp)
  have hTs : ∀ z, ContDiffAt ℝ ∞ T z := fun z =>
    ((ε⁻¹ • (A.symm : ℂ →L[ℝ] ℂ)).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hTz : T z0 = 0 := by simp [hT]
  have hTT : ∀ z, T0 (ε • T z) = z := by
    intro z
    simp [hT0, hT, smul_smul, hε0.ne']
  refine ⟨fun i z => ζ i (T z), fun z => ζ0 (T z), fun z k => JC.comp (k1 _ k)
    (JC.const_fun ((hTs z).of_le (by exact_mod_cast le_top))), ?_, ?_⟩
  · refine exists_cle _ fun v hv => ?_
    have e1 : HasFDerivAt ζ0 (P0 0 • ContinuousLinearMap.id ℝ ℂ) (T z0) := by
      rw [hTz]
      have := k5 0 (by simp)
      have h2 : m0 0 = 0 := by simp [hm0', hμ00]
      rw [h2] at this
      exact this.congr_fderiv (by ext v <;> simp)
    have e2 : HasFDerivAt (fun z => ζ0 (T z)) _ z0 := e1.comp z0 (hTd z0)
    rw [e2.fderiv] at hv
    simpa [k3, hε0.ne'] using hv
  · have e1 : ∀ᶠ z in 𝓝 z0, T z ∈ Metric.ball (0:ℂ) (1/2) :=
      (hTs z0).continuousAt.eventually (by rw [hTz]; exact Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [(k4.and hR1).prod_mk e1, hsy] with p hp hsyp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have h3' : T p.2 ∈ Metric.closedBall (0:ℂ) 1 :=
      Metric.closedBall_subset_closedBall (by norm_num) (Metric.ball_subset_closedBall h3)
    have h4 := (h2 _ (hball hε1 _ h3')).2
    rw [hTT] at h4
    obtain ⟨c, hc, h5⟩ := mu3_spec h4.1 h4.2.1 h4.2.2
    obtain ⟨hP, h6⟩ := h1 (T p.2)
    have h7 : m p.1 (T p.2) = mu3 (Q (h p.1 p.2)) := by
      simp only [hm, hμ]
      rw [hTT, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall h3), one_smul]
    rw [h7] at h6
    refine ⟨Complex.normSq (P p.1 (T p.2)) * c * (ε⁻¹ * ε⁻¹),
      mul_pos (mul_pos (Complex.normSq_pos.2 hP) hc) (by positivity), fun v w => ?_⟩
    have h8 : ∀ v, fderiv ℝ (fun z => ζ p.1 (T z)) p.2 v = P p.1 (T p.2) *
        ((ε⁻¹ • A.symm v) + mu3 (Q (h p.1 p.2)) * conj (ε⁻¹ • A.symm v)) := by
      intro v
      have : HasFDerivAt (fun z => ζ p.1 (T z)) _ p.2 := h6.comp p.2 (hTd p.2)
      rw [this.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
      ring
    show inner ℝ (fderiv ℝ (fun z => ζ p.1 (T z)) p.2 v) (fderiv ℝ (fun z => ζ p.1 (T z)) p.2 w) = _
    rw [h8, h8, inner_mul_left_c, h5]
    have h9 := bil_expand (h p.1 p.2) hsyp (A : ℂ →L[ℝ] ℂ) (ε⁻¹ • A.symm v) (ε⁻¹ • A.symm w)
    have h10 : h p.1 p.2 v w = (ε * ε) * h p.1 p.2 ((A : ℂ →L[ℝ] ℂ) (ε⁻¹ • A.symm v))
        ((A : ℂ →L[ℝ] ℂ) (ε⁻¹ • A.symm w)) := by
      simp only [map_smul, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp
    rw [h10, h9]
    simp only [hQ, ContinuousLinearEquiv.coe_coe]
    field_simp

end OMA.P461467

end ModC5

section ModC6

open Filter Topology Set Manifold ContDiff ComplexConjugate

namespace OMA.P461467

section gen
variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

lemma JC.contDiffAt_fam : ∀ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f0 : E → F} {z : E}, JC l (k+1) f f0 z →
    ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, ContDiffAt ℝ k (f p.1) p.2
  | 0, _, _, _, _, _, _, h => by
      filter_upwards [ev_ev h.2.1] with p hp
      refine contDiffAt_zero.2 ⟨_, hp, fun y hy => ?_⟩
      exact (show DifferentiableAt ℝ _ y from hy).continuousAt.continuousWithinAt
  | k+1, _, _, _, f, f0, z, h => by
      filter_upwards [ev_ev h.2.1, JC.contDiffAt_fam h.2.2.2] with p hp h2
      exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ (f p.1), ⟨_, hp, fun y hy =>
        (show DifferentiableAt ℝ _ y from hy).hasFDerivAt⟩, h2⟩

lemma cont_of_joint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    [l.NeBot] {f : ι → X → Y} {f0 : X → Y} {z : X}
    (h : Tendsto (fun p : ι × X => f p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (f0 z)))
    (h1 : ∀ᶠ y in 𝓝 z, Tendsto (fun i => f i y) l (𝓝 (f0 y))) : ContinuousAt f0 z := by
  refine (closed_nhds_basis (f0 z)).tendsto_right_iff.2 fun K hK => ?_
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h.eventually hK.1)
  filter_upwards [hb, h1] with y hy h2
  exact hK.2.mem_of_tendsto h2 (ha.mono fun i hi => hab hi hy)

lemma inv_smooth [CompleteSpace E] [Nontrivial E] {ψ : E → F} {y0 : E}
    (hf : ∀ᶠ z in 𝓝 y0, ContDiffAt ℝ ∞ ψ z) (A : E ≃L[ℝ] F) (hA : fderiv ℝ ψ y0 = A) :
    ∃ Φ : F → E, Φ (ψ y0) = y0 ∧ (∀ᶠ w in 𝓝 (ψ y0), ContDiffAt ℝ ∞ Φ w) ∧
      (∀ᶠ w in 𝓝 (ψ y0), ψ (Φ w) = w) ∧ (∀ᶠ y in 𝓝 y0, Φ (ψ y) = y) := by
  obtain ⟨η, η0, h1, h2, -, -, h3, h4⟩ := inv_family (l := (pure () : Filter Unit))
    (f := fun _ => ψ) (f0 := ψ) (z0 := y0) (hf.mono fun z hz k =>
      JC.const_fun (hz.of_le (by exact_mod_cast le_top))) A hA
  exact ⟨η0, h1, h2.mono fun w hw => JC.contDiffAt_infty hw, h3, h4⟩

lemma clm_tendsto {α : Type*} {m : Filter α} {L : α → E →L[ℝ] F} {L0 : E →L[ℝ] F} {v : α → E} {v0 : E}
    (hb : Tendsto L m (𝓝 L0)) (hv : Tendsto v m (𝓝 v0)) :
    Tendsto (fun a => L a (v a)) m (𝓝 (L0 v0)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L0, v0)).comp (hb.prodMk_nhds hv)

lemma bi_tendsto {α : Type*} {m : Filter α} {b : α → Bi E} {b0 : Bi E} {v w : α → E} {v0 w0 : E}
    (hb : Tendsto b m (𝓝 b0)) (hv : Tendsto v m (𝓝 v0)) (hw : Tendsto w m (𝓝 w0)) :
    Tendsto (fun a => b a (v a) (w a)) m (𝓝 (b0 v0 w0)) := clm_tendsto (clm_tendsto hb hv) hw

/-- The conformal factor converges when first derivatives converge. -/
lemma conf_lim [l.NeBot] [Nontrivial E] {G : E → Bi E} {h : ι → E → Bi E} {h0 : E → Bi E}
    {f : ι → E → E} {f0 : E → E} {ρ : ι → E → ℝ} {z : E}
    (hG : ContinuousAt G (f0 z)) (hh : JC l 0 h h0 z) (hpos : ∀ v, v ≠ 0 → 0 < h0 z v v)
    (hf : JC l 1 f f0 z) (hρ : ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, 0 < ρ p.1 p.2)
    (hc : ∀ᶠ p : ι × E in l ×ˢ 𝓝 z, ∀ v w, G (f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)
      (fderiv ℝ (f p.1) p.2 w) = ρ p.1 p.2 ^ 2 * h p.1 p.2 v w) :
    ∃ ρ0 : ℝ, 0 ≤ ρ0 ∧ Tendsto (fun p : ι × E => ρ p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 ρ0) ∧
      ∀ v w, G (f0 z) (fderiv ℝ f0 z v) (fderiv ℝ f0 z w) = ρ0 ^ 2 * h0 z v w := by
  have e1 : Tendsto (fun p : ι × E => G (f p.1 p.2)) (l ×ˢ 𝓝 z) (𝓝 (G (f0 z))) :=
    hG.tendsto.comp hf.1
  have e2 : ∀ v w, Tendsto (fun p : ι × E => G (f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)
      (fderiv ℝ (f p.1) p.2 w)) (l ×ˢ 𝓝 z) (𝓝 (G (f0 z) (fderiv ℝ f0 z v) (fderiv ℝ f0 z w))) :=
    fun v w => bi_tendsto e1 (clm_tendsto hf.2.2.2.tendsto tendsto_const_nhds)
      (clm_tendsto hf.2.2.2.tendsto tendsto_const_nhds)
  have e3 : ∀ v w, Tendsto (fun p : ι × E => h p.1 p.2 v w) (l ×ˢ 𝓝 z) (𝓝 (h0 z v w)) :=
    fun v w => bi_tendsto hh tendsto_const_nhds tendsto_const_nhds
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hp0 := hpos e he
  set R := G (f0 z) (fderiv ℝ f0 z e) (fderiv ℝ f0 z e) / h0 z e e with hR
  have e4 : Tendsto (fun p : ι × E => ρ p.1 p.2 ^ 2) (l ×ˢ 𝓝 z) (𝓝 R) := by
    refine ((e2 e e).div (e3 e e) hp0.ne').congr' ?_
    filter_upwards [hc, (e3 e e).eventually (lt_mem_nhds hp0)] with p h1 h2
    simp only [Pi.div_apply]
    rw [h1 e e]; field_simp
  have e5 : Tendsto (fun p : ι × E => ρ p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (√R)) := by
    refine ((Real.continuous_sqrt.tendsto R).comp e4).congr' ?_
    filter_upwards [hρ] with p hp
    exact Real.sqrt_sq hp.le
  have hR0 : 0 ≤ R := ge_of_tendsto e4 (Eventually.of_forall fun p => sq_nonneg _)
  refine ⟨√R, Real.sqrt_nonneg _, e5, fun v w => ?_⟩
  refine tendsto_nhds_unique (e2 v w) ?_
  rw [Real.sq_sqrt hR0]
  refine (e4.mul (e3 v w)).congr' ?_
  filter_upwards [hc] with p hp using (hp v w).symm

end gen

/-- The local compactness statement for conformal maps. -/
def LNF (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {ι : Type} (V : Ultrafilter ι) (G : E → Bi E) (h : ι → E → Bi E) (h0 : E → Bi E)
    (f : ι → E → E) (f0 : E → E) (ρ : ι → E → ℝ) (z0 : E) (Λ : ℝ),
    (∀ᶠ y in 𝓝 (f0 z0), ContDiffAt ℝ ∞ G y) → (∀ᶠ y in 𝓝 (f0 z0), ∀ v w, G y v w = G y w v) →
    (∀ v, v ≠ 0 → 0 < G (f0 z0) v v) →
    (∀ᶠ z in 𝓝 z0, ∀ k, JC (V : Filter ι) k h h0 z) →
    (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (h p.1) p.2) →
    (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ∀ v w, h p.1 p.2 v w = h p.1 p.2 w v) →
    (∀ v, v ≠ 0 → 0 < h0 z0 v v) →
    (∀ᶠ z in 𝓝 z0, JC (V : Filter ι) 0 f f0 z) →
    (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (f p.1) p.2) →
    (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, 0 < ρ p.1 p.2 ∧ ρ p.1 p.2 ≤ Λ) →
    (∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ∀ v w, G (f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)
      (fderiv ℝ (f p.1) p.2 w) = ρ p.1 p.2 ^ 2 * h p.1 p.2 v w) →
    (∀ᶠ z in 𝓝 z0, Tendsto (fun p : ι × E => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 0)) ∨
    ((∃ ρ0 > 0, Tendsto (fun p : ι × E => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z0) (𝓝 ρ0)) ∧
      ∀ k, JC (V : Filter ι) k f f0 z0)

lemma pos_nhds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b0 : Bi E) (hp : ∀ v, v ≠ 0 → 0 < b0 v v) : ∃ c > 0, ∀ᶠ b in 𝓝 b0, ∀ v, c * ‖v‖ ^ 2 ≤ b v v := by
  have h1 : ∀ᶠ b : Bi E in 𝓝 b0, ∀ v ∈ Metric.sphere (0:E) 1, 0 < b v v := by
    refine ev_compact (l := 𝓝 b0) (P := fun p : Bi E × E => 0 < p.1 p.2 p.2) (isCompact_sphere _ _) ?_
    intro v hv
    have : Tendsto (fun p : Bi E × E => p.1 p.2 p.2) (𝓝 b0 ×ˢ 𝓝 v) (𝓝 (b0 v v)) :=
      bi_tendsto tendsto_fst tendsto_snd tendsto_snd
    refine this.eventually (lt_mem_nhds (hp v ?_))
    rintro rfl; simp at hv
  by_cases hE : (Metric.sphere (0:E) 1).Nonempty
  swap
  · have : ∀ v : E, v = 0 := by
      intro v
      by_contra hv
      exact hE ⟨(‖v‖⁻¹) • v, by simp [norm_smul, hv]⟩
    exact ⟨1, one_pos, Eventually.of_forall fun b v => by rw [this v]; simp⟩
  obtain ⟨v0, hv0, hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hE
    (f := fun v => b0 v v) (by fun_prop)
  have hc : 0 < b0 v0 v0 := h1.self_of_nhds v0 hv0
  refine ⟨b0 v0 v0 / 2, half_pos hc, ?_⟩
  have h2 : ∀ᶠ b : Bi E in 𝓝 b0, ∀ v ∈ Metric.sphere (0:E) 1, b0 v0 v0 / 2 < b v v := by
    refine ev_compact (l := 𝓝 b0) (P := fun p : Bi E × E => b0 v0 v0 / 2 < p.1 p.2 p.2)
      (isCompact_sphere _ _) ?_
    intro v hv
    have : Tendsto (fun p : Bi E × E => p.1 p.2 p.2) (𝓝 b0 ×ˢ 𝓝 v) (𝓝 (b0 v v)) :=
      bi_tendsto tendsto_fst tendsto_snd tendsto_snd
    exact this.eventually (lt_mem_nhds ((half_lt_self hc).trans_le (hmin hv)))
  filter_upwards [h2] with b hb v
  by_cases hv : v = 0
  · simp [hv]
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have := (hb _ (show (‖v‖⁻¹) • v ∈ Metric.sphere (0:E) 1 by simp [norm_smul, hv])).le
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
  have h3 : ‖v‖⁻¹ * (‖v‖⁻¹ * b v v) * ‖v‖ ^ 2 = b v v := by field_simp
  rw [← h3]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

end OMA.P461467

end ModC6

section ModC7

open Filter Topology Set Manifold ContDiff ComplexConjugate

namespace OMA.P461467

lemma ev_near {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {P : ι × X → Prop} {z : X}
    (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p) : ∀ᶠ y in 𝓝 z, ∀ᶠ p in l ×ˢ 𝓝 y, P p := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  exact (eventually_eventually_nhds.2 hb).mono fun y hy =>
    eventually_prod_iff.2 ⟨pa, ha, pb, hy, hab⟩

lemma ev_pt {ι X : Type*} [TopologicalSpace X] {l : Filter ι} {P : ι × X → Prop} {z : X}
    (h : ∀ᶠ p in l ×ˢ 𝓝 z, P p) : ∀ᶠ i in l, P (i, z) := by
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
  exact ha.mono fun i hi => hab hi hb.self_of_nhds

lemma clm_c (L : ℂ →L[ℝ] ℂ) (x : ℂ) : L x = x.re • L 1 + x.im • L Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simp [Complex.re_add_im]

lemma hol_or_anti {H : ℂ → ℂ} {B : Set ℂ} (hB : IsPreconnected B)
    (hH : ∀ w ∈ B, ContDiffAt ℝ 1 H w)
    (hc : ∀ w ∈ B, ∃ c : ℝ, 0 < c ∧ ∀ x y, inner ℝ (fderiv ℝ H w x) (fderiv ℝ H w y) =
      c * inner ℝ x y) :
    (∀ w ∈ B, DifferentiableAt ℂ H w ∧ deriv H w ≠ 0) ∨
    (∀ w ∈ B, DifferentiableAt ℂ (fun w => conj (H w)) w ∧ deriv (fun w => conj (H w)) w ≠ 0) := by
  have h1 : ∀ w ∈ B, (fderiv ℝ H w Complex.I = Complex.I * fderiv ℝ H w 1 ∨
      fderiv ℝ H w Complex.I = - (Complex.I * fderiv ℝ H w 1)) := by
    intro w hw
    obtain ⟨h2, -⟩ := isConformalMap_iff_is_complex_or_conj_linear.1
      ((isConformalMap_iff _).2 (hc w hw))
    rcases h2 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [← hm]
      show m Complex.I = Complex.I * m 1
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    · right
      have hg : ∀ x, fderiv ℝ H w x = m (conj x) := by
        intro x
        have := congrArg (fun L : ℂ →L[ℝ] ℂ => L (conj x)) hm
        simpa using this.symm
      rw [hg, hg, map_one, Complex.conj_I, map_neg, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hne : ∀ w ∈ B, fderiv ℝ H w 1 ≠ 0 := by
    intro w hw h0
    obtain ⟨c, hc0, h2⟩ := hc w hw
    have := h2 1 1
    rw [h0] at this
    simp at this
    exact hc0.ne this
  have hcont : ContinuousOn (fderiv ℝ H) B := fun w hw =>
    ((hH w hw).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (fun w => fderiv ℝ H w Complex.I) B := hcont.clm_apply continuousOn_const
  have c2 : ContinuousOn (fun w => Complex.I * fderiv ℝ H w 1) B :=
    continuousOn_const.mul (hcont.clm_apply continuousOn_const)
  have hd : ∀ w ∈ B, HasFDerivAt H (fderiv ℝ H w) w := fun w hw =>
    ((hH w hw).differentiableAt (by simp)).hasFDerivAt
  have hsq := hB.eq_or_eq_neg_of_sq_eq c1 c2 (fun w hw => by
      rcases h1 w hw with h | h <;> simp [h]) (fun {w} hw =>
      mul_ne_zero Complex.I_ne_zero (hne w hw))
  rcases hsq with h | h
  · left
    intro w hw
    have h2 : HasFDerivAt H (ml (fderiv ℝ H w 1)) w := by
      refine (hd w hw).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      have h3 : fderiv ℝ H w Complex.I = Complex.I * fderiv ℝ H w 1 := h hw
      rw [clm_c, h3, ml_apply]
      conv_rhs => rw [← Complex.re_add_im x]
      simp only [Complex.real_smul]
      ring
    have h3 := hasDerivAt_ml h2
    exact ⟨h3.differentiableAt, by rw [h3.deriv]; exact hne w hw⟩
  · right
    intro w hw
    have h2 : HasFDerivAt (fun w => conj (H w)) (ml (conj (fderiv ℝ H w 1))) w := by
      have h4 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w (hd w hw)
      refine (h4.congr_fderiv (ContinuousLinearMap.ext fun x => ?_))
      have h3 : fderiv ℝ H w Complex.I = - (Complex.I * fderiv ℝ H w 1) := h hw
      show conj (fderiv ℝ H w x) = _
      rw [clm_c, h3, ml_apply]
      conv_rhs => rw [← Complex.re_add_im x]
      simp only [Complex.real_smul, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h3 := hasDerivAt_ml h2
    refine ⟨h3.differentiableAt, ?_⟩
    rw [h3.deriv]
    exact (map_ne_zero _).2 (hne w hw)

/-- Isothermal coordinate for one metric. -/
lemma iso_const {ι : Type*} (V : Ultrafilter ι) {G : ℂ → Bi ℂ} {y0 : ℂ}
    (hG : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ ∞ G y) (hs : ∀ᶠ y in 𝓝 y0, ∀ v w, G y v w = G y w v)
    (hp : ∀ v, v ≠ 0 → 0 < G y0 v v) :
    ∃ ψ : ℂ → ℂ, (∀ y, ContDiffAt ℝ ∞ ψ y) ∧ (∃ A : ℂ ≃L[ℝ] ℂ, fderiv ℝ ψ y0 = A) ∧
      ∀ᶠ y in 𝓝 y0, ∃ c > 0, ∀ v w, inner ℝ (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) = c * G y v w := by
  obtain ⟨Ψ, ψ, h1, ⟨A, hA⟩, h2⟩ := iso V (h := fun _ => G) (h0 := G) (z0 := y0)
    (hG.mono fun y hy k => JC.const_fun (hy.of_le (by exact_mod_cast le_top)))
    (hG.prod_inr _) (hs.prod_inr _) hp
  have hψ : ∀ y, ContDiffAt ℝ ∞ ψ y := fun y => JC.contDiffAt_infty (h1 y)
  refine ⟨ψ, hψ, ⟨A, hA⟩, ?_⟩
  have hc1 : ContinuousAt (fun y => fderiv ℝ ψ y 1) y0 :=
    clm_tendsto ((hψ y0).fderiv_right (m := 0) (by simp)).continuousAt.tendsto tendsto_const_nhds
  have hne : fderiv ℝ ψ y0 1 ≠ 0 := by rw [hA]; simp
  have hG1 : ∀ᶠ y in 𝓝 y0, 0 < G y 1 1 := by
    have : Tendsto (fun y => G y 1 1) (𝓝 y0) (𝓝 (G y0 1 1)) :=
      bi_tendsto hG.self_of_nhds.continuousAt.tendsto tendsto_const_nhds tendsto_const_nhds
    exact this.eventually (lt_mem_nhds (hp 1 one_ne_zero))
  filter_upwards [ev_near h2, hc1.eventually_ne hne, hG1] with y h3 h4 h5
  have h6 : ∀ v w, Tendsto (fun i => inner ℝ (fderiv ℝ (Ψ i) y v) (fderiv ℝ (Ψ i) y w))
      (V : Filter ι) (𝓝 (inner ℝ (fderiv ℝ ψ y v) (fderiv ℝ ψ y w))) := by
    intro v w
    have := (h1 y 1).2.2.2.pt
    exact (clm_tendsto this tendsto_const_nhds).inner (clm_tendsto this tendsto_const_nhds)
  refine ⟨inner ℝ (fderiv ℝ ψ y 1) (fderiv ℝ ψ y 1) / G y 1 1,
    div_pos (real_inner_self_pos.2 h4) h5, fun v w => ?_⟩
  have h7 := tendsto_nhds_unique ((h6 v w).mul_const (G y 1 1))
    (((h6 1 1).mul_const (G y v w)).congr' ?_)
  · field_simp
    linarith
  · filter_upwards [ev_pt h3] with i hi
    obtain ⟨c, hc, h8⟩ := hi
    rw [h8, h8]; ring

set_option maxHeartbeats 1000000 in
theorem lnf_complex : LNF ℂ := by
  intro ι V G h h0 f f0 ρ z0 Λ hG hGs hGp hJ hsm hsy hpos hf hfs hρ hc
  set y0 := f0 z0 with hy0
  have hf00 := hf.self_of_nhds
  have hfc : ContinuousAt f0 z0 := cont_of_joint hf00 (hf.mono fun z hz => hz.pt)
  obtain ⟨ψ, hψs, ⟨Aψ, hAψ⟩, hψc⟩ := iso_const V hG hGs hGp
  obtain ⟨ζ, ζ0, hζJ, ⟨Aζ, hAζ⟩, hζc⟩ := iso V hJ hsm hsy hpos
  obtain ⟨Φ, hΦ0, hΦs, hΦ1, hΦ2⟩ := inv_smooth (Eventually.of_forall hψs) Aψ hAψ
  obtain ⟨η, η0, h1, h2, h3, h4, h5, h6⟩ := inv_family (Eventually.of_forall hζJ) Aζ hAζ
  set w0 := ζ0 z0 with hw0
  set H : ι → ℂ → ℂ := fun i w => ψ (f i (η i w)) with hH
  have tη : Tendsto (fun p : ι × ℂ => (p.1, η p.1 p.2)) ((V : Filter ι) ×ˢ 𝓝 w0)
      ((V : Filter ι) ×ˢ 𝓝 z0) := by
    have := (h2.self_of_nhds 0).tendsto
    rw [h1] at this
    exact tendsto_fst.prodMk this
  have tf : Tendsto (fun p : ι × ℂ => f p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z0) (𝓝 y0) := hf00
  have tH : Tendsto (fun p : ι × ℂ => H p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 w0) (𝓝 (ψ y0)) :=
    ((hψs y0).continuousAt.tendsto.comp (tf.comp tη) :)
  have hHb : ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 w0, ‖H p.1 p.2‖ ≤ ‖ψ y0‖ + 1 :=
    (tH.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun p hp => hp.le
  have hHc : ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 w0, ContDiffAt ℝ 1 (H p.1) p.2 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y, inner ℝ (fderiv ℝ (H p.1) p.2 x) (fderiv ℝ (H p.1) p.2 y) =
        c * inner ℝ x y := by
    have h7 : ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 w0, ContDiffAt ℝ (1:ℕ) (η p.1) p.2 :=
      (h2.self_of_nhds 2).contDiffAt_fam
    have h8 : ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z0, ContDiffAt ℝ (1:ℕ) (ζ p.1) p.2 :=
      (hζJ z0 2).contDiffAt_fam
    filter_upwards [h7, ev_ev h3, tη.eventually hfs, tη.eventually hρ, tη.eventually hc,
      tη.eventually hζc, tη.eventually h8, (tf.comp tη).eventually hψc]
      with p a1 a2 a3 a4 a5 a6 a7 a8
    set z := η p.1 p.2 with hz
    have b1 : ContDiffAt ℝ 1 (H p.1) p.2 :=
      ContDiffAt.comp p.2 ((hψs (f p.1 z)).of_le (by simp))
        (ContDiffAt.comp p.2 (a3.of_le (by simp)) a1)
    refine ⟨b1, ?_⟩
    obtain ⟨c1, hc1, a6⟩ := a6
    obtain ⟨c2, hc2, a8⟩ := a8
    simp only [Function.comp] at a8 a6 a5 a4 a7 a3
    have d1 : HasFDerivAt (η p.1) (fderiv ℝ (η p.1) p.2) p.2 := (a1.differentiableAt (by simp)).hasFDerivAt
    have d2 : HasFDerivAt (f p.1) (fderiv ℝ (f p.1) z) z := (a3.differentiableAt (by simp)).hasFDerivAt
    have d3 : HasFDerivAt ψ (fderiv ℝ ψ (f p.1 z)) (f p.1 z) :=
      ((hψs _).differentiableAt (by simp)).hasFDerivAt
    have d4 : HasFDerivAt (ζ p.1) (fderiv ℝ (ζ p.1) z) z := (a7.differentiableAt (by simp)).hasFDerivAt
    have d5 : HasFDerivAt (H p.1) _ p.2 := d3.comp p.2 (d2.comp p.2 d1)
    have d6 : HasFDerivAt (fun w => ζ p.1 (η p.1 w)) _ p.2 := d4.comp p.2 d1
    have d7 : HasFDerivAt (fun w => ζ p.1 (η p.1 w)) (ContinuousLinearMap.id ℝ ℂ) p.2 :=
      (hasFDerivAt_id p.2).congr_of_eventuallyEq a2
    have d8 := d6.unique d7
    have d9 : ∀ x, fderiv ℝ (ζ p.1) z (fderiv ℝ (η p.1) p.2 x) = x := fun x =>
      congrArg (fun L : ℂ →L[ℝ] ℂ => L x) d8
    refine ⟨c2 * ρ p.1 z ^ 2 / c1, by have := a4.1; positivity, fun x y => ?_⟩
    rw [d5.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [a8, a5]
    have e1 := a6 (fderiv ℝ (η p.1) p.2 x) (fderiv ℝ (η p.1) p.2 y)
    rw [d9, d9] at e1
    rw [e1]; field_simp
  obtain ⟨r, hr, hB⟩ := ev_ball (hHb.and hHc)
  set B := Metric.ball w0 r with hBdef
  have hBo : IsOpen B := Metric.isOpen_ball
  have hw0B : w0 ∈ B := Metric.mem_ball_self hr
  have hτ : ∃ τ : ℂ ≃L[ℝ] ℂ, (∀ x, ‖τ x‖ = ‖x‖) ∧ ∀ᶠ i in (V : Filter ι), ∀ w ∈ B,
      DifferentiableAt ℂ (fun w => τ (H i w)) w ∧ deriv (fun w => τ (H i w)) w ≠ 0 := by
    have := hB.mono fun i hi => hol_or_anti (H := H i) (convex_ball w0 r).isPreconnected
      (fun w hw => (hi w hw).2.1) (fun w hw => (hi w hw).2.2)
    rcases Ultrafilter.eventually_or.1 this with h | h
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun x => rfl, h⟩
    · exact ⟨Complex.conjCLE, fun x => Complex.norm_conj x, h⟩
  obtain ⟨τ, hτn, hτ⟩ := hτ
  set K : ι → ℂ → ℂ := fun i w => τ (H i w) with hK
  have hKh : ∀ z ∈ B, ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z, DifferentiableAt ℂ (K p.1) p.2 ∧
      deriv (K p.1) p.2 ≠ 0 := by
    intro z hz
    filter_upwards [hτ.prod_mk (hBo.mem_nhds hz)] with p hp using hp.1 p.2 hp.2
  obtain ⟨K0, hKJ, hKd, hKder⟩ := hol_lim V hBo (G := K) (fun z hz => ⟨‖ψ y0‖ + 1, by
    filter_upwards [hτ.prod_mk (hBo.mem_nhds hz), hB.prod_mk (hBo.mem_nhds hz)] with p hp hp2
    exact ⟨(hp.1 p.2 hp.2).1, by simp only [hK]; rw [hτn]; exact (hp2.1 p.2 hp2.2).1⟩⟩)
  have hK00 : K0 w0 = τ (ψ y0) :=
    tendsto_nhds_unique (hKJ w0 hw0B 0) ((τ.continuous.tendsto _).comp tH)
  have hζ0c : ContinuousAt ζ0 z0 := (JC.contDiffAt_infty (hζJ z0)).continuousAt
  have hK0c : ContinuousAt K0 w0 := (JC.contDiffAt_infty (hKJ w0 hw0B)).continuousAt
  have hcomp : Tendsto (fun z => τ.symm (K0 (ζ0 z))) (𝓝 z0) (𝓝 (ψ y0)) := by
    have : Tendsto (fun z => τ.symm (K0 (ζ0 z))) (𝓝 z0) (𝓝 (τ.symm (K0 (ζ0 z0)))) :=
      (τ.symm.continuous.tendsto _).comp (hK0c.tendsto.comp hζ0c.tendsto)
    rwa [← hw0, hK00, τ.symm_apply_apply] at this
  have hS : ∀ᶠ z in 𝓝 z0, ∀ k, JC (V : Filter ι) k f (fun z => Φ (τ.symm (K0 (ζ0 z)))) z := by
    have e1 : ∀ᶠ p : ι × ℂ in (V : Filter ι) ×ˢ 𝓝 z0,
        Φ (τ.symm (K p.1 (ζ p.1 p.2))) = f p.1 p.2 := by
      filter_upwards [h4, tf.eventually hΦ2] with p hp1 hp2
      simp only [hK, hH]
      rw [τ.symm_apply_apply, hp1, hp2]
    filter_upwards [ev_near e1, hζ0c.eventually (hBo.mem_nhds hw0B), hcomp.eventually hΦs]
      with z hz1 hz2 hz3 k
    refine JC.congr (f := fun i z => Φ (τ.symm (K i (ζ i z)))) hz1 (Eventually.of_forall fun _ => rfl) ?_
    have e2 : JC (V : Filter ι) k (fun i z => K i (ζ i z)) (fun z => K0 (ζ0 z)) z :=
      JC.comp (hKJ _ hz2 k) (hζJ z k)
    exact JC.comp_left (hz3.of_le (by exact_mod_cast le_top)) (e2.clm (τ.symm : ℂ →L[ℝ] ℂ))
  have hfS : f0 =ᶠ[𝓝 z0] fun z => Φ (τ.symm (K0 (ζ0 z))) := by
    filter_upwards [hS, hf] with z hz1 hz2 using hz2.unique (hz1 0)
  have hfJ : ∀ᶠ z in 𝓝 z0, ∀ k, JC (V : Filter ι) k f f0 z := by
    filter_upwards [hS, hfS.eventuallyEq_nhds] with z hz1 hz2 k
    exact JC.congr (Eventually.of_forall fun _ => rfl) hz2.symm (hz1 k)
  have hpos' : ∀ᶠ z in 𝓝 z0, ∀ v, v ≠ 0 → 0 < h0 z v v := by
    obtain ⟨c, hc0, hc1⟩ := pos_nhds (h0 z0) hpos
    have : ContinuousAt h0 z0 := (JC.contDiffAt_infty hJ.self_of_nhds).continuousAt
    filter_upwards [this.eventually hc1] with z hz v hv
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hz v)
  have hlim : ∀ᶠ z in 𝓝 z0, ∃ ρ0 : ℝ, 0 ≤ ρ0 ∧
      Tendsto (fun p : ι × ℂ => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 ρ0) ∧
      ∀ v w, G (f0 z) (fderiv ℝ f0 z v) (fderiv ℝ f0 z w) = ρ0 ^ 2 * h0 z v w := by
    filter_upwards [hfc.eventually hG, hJ, hpos', hfJ, ev_near hρ, ev_near hc]
      with z z1 z2 z3 z4 z5 z6
    exact conf_lim z1.continuousAt (z2 0) z3 (z4 1) (z5.mono fun p hp => hp.1) z6
  obtain ⟨ρ0, hρ0, hρt, hρe⟩ := hlim.self_of_nhds
  rcases hρ0.lt_or_eq with hlt | heq
  · right
    exact ⟨⟨ρ0, hlt, hρt⟩, hfJ.self_of_nhds⟩
  left
  have hDf0 : fderiv ℝ f0 z0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    by_contra hv
    have := hGp _ hv
    rw [hρe v v, ← heq] at this
    simp at this
  have hζd : ∀ z, HasFDerivAt ζ0 (fderiv ℝ ζ0 z) z := fun z =>
    ((JC.contDiffAt_infty (hζJ z)).differentiableAt (by simp)).hasFDerivAt
  have hK0d : ∀ w ∈ B, HasFDerivAt K0 (ml (deriv K0 w)) w := fun w hw =>
    hasFDerivAt_ml ((hKd.differentiableAt (hBo.mem_nhds hw)).hasDerivAt)
  have hK0' : deriv K0 w0 = 0 := by
    have e1 : HasFDerivAt (fun z => ψ (f0 z)) (fderiv ℝ ψ y0 ∘L (0 : ℂ →L[ℝ] ℂ)) z0 := by
      have e2 : HasFDerivAt f0 (0 : ℂ →L[ℝ] ℂ) z0 := by
        rw [← hDf0]
        exact ((JC.contDiffAt_infty hfJ.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp z0 (((hψs _).differentiableAt (by simp)).hasFDerivAt) e2
    have e3 : HasFDerivAt (fun z => τ.symm (K0 (ζ0 z))) _ z0 :=
      (τ.symm : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z0 ((hK0d w0 hw0B).comp z0 (hζd z0))
    have e4 : (fun z => ψ (f0 z)) =ᶠ[𝓝 z0] fun z => τ.symm (K0 (ζ0 z)) := by
      filter_upwards [hfS, hcomp.eventually hΦ1] with z a1 a2
      rw [a1, a2]
    have e5 := (e3.congr_of_eventuallyEq e4).unique e1
    have e6 := congrArg (fun L : ℂ →L[ℝ] ℂ => L (Aζ.symm 1)) e5
    simp only [ContinuousLinearMap.comp_apply, hAζ, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ml_apply, mul_one, ContinuousLinearMap.zero_apply,
      map_zero] at e6
    simpa using e6
  have hhur := hurwitz V hBo (G := fun i => deriv (K i)) (G0 := deriv K0) hKder (hKd.deriv hBo)
    (fun z hz => by
      have e1 : ∀ᶠ i in (V : Filter ι), DifferentiableOn ℂ (deriv (K i)) B :=
        hτ.mono fun i hi => DifferentiableOn.deriv
          (fun w hw => (hi w hw).1.differentiableWithinAt) hBo
      filter_upwards [hKh z hz, e1.prod_mk (hBo.mem_nhds hz)] with p hp hp2
      exact ⟨hp2.1.differentiableAt (hBo.mem_nhds hp2.2), hp.2⟩) hw0B hK0'
  filter_upwards [hlim, hζ0c.eventually hhur, hζ0c.eventually (hBo.mem_nhds hw0B),
    hfS.eventuallyEq_nhds, hcomp.eventually hΦs, hpos'] with z ⟨ρ1, a1, a2, a3⟩ a4 a5 a6 a7 a8
  have e1 : fderiv ℝ f0 z = 0 := by
    rw [a6.fderiv_eq]
    have e3 : HasFDerivAt (fun z => Φ (τ.symm (K0 (ζ0 z)))) _ z :=
      (a7.differentiableAt (by simp)).hasFDerivAt.comp z
        ((τ.symm : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z ((hK0d _ a5).comp z (hζd z)))
    rw [e3.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [a4, ml_apply]
  have e2 := a3 1 1
  rw [e1] at e2
  have e4 : ρ1 = 0 := by
    have := a8 1 one_ne_zero
    simpa [this.ne'] using e2.symm
  rw [e4] at a2
  exact a2

end OMA.P461467

end ModC7

section ModC8

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback of bilinear forms by a linear map, linear in the form. -/
noncomputable def pb (A : E →L[ℝ] F) : Bi F →L[ℝ] Bi E :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] ℝ) (E →L[ℝ] ℝ)
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip A)) ∘L
    ((ContinuousLinearMap.compL ℝ E F (F →L[ℝ] ℝ)).flip A)

lemma pb_apply (A : E →L[ℝ] F) (b : Bi F) (v w : E) : pb A b v w = b (A v) (A w) := rfl

lemma pb_smooth (A : E →L[ℝ] F) (b : Bi F) : ContDiffAt ℝ ∞ (fun b : Bi F => pb A b) b :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Bi F) (F := Bi E) (n := ∞) (pb A)).contDiffAt

lemma ev_cle {ι : Type*} {l : Filter ι} (L : E ≃L[ℝ] F) {z0 : F} {P : ι × E → Prop}
    (h : ∀ᶠ p in l ×ˢ 𝓝 (L.symm z0), P p) : ∀ᶠ p in l ×ˢ 𝓝 z0, P (p.1, L.symm p.2) := by
  have : Tendsto (fun p : ι × F => (p.1, L.symm p.2)) (l ×ˢ 𝓝 z0) (l ×ˢ 𝓝 (L.symm z0)) :=
    tendsto_fst.prodMk ((L.symm.continuous.tendsto z0).comp tendsto_snd)
  exact this.eventually h

theorem LNF.transfer (L : E ≃L[ℝ] F) (hE : LNF E) : LNF F := by
  intro ι V G h h0 f f0 ρ z0 Λ hG hGs hGp hJ hsm hsy hpos hf hfs hρ hc
  have tL : ∀ z : F, Tendsto L (𝓝 (L.symm z)) (𝓝 z) := fun z => by
    have := L.continuous.tendsto (L.symm z); rwa [L.apply_symm_apply] at this
  have tLs : ∀ z : F, Tendsto (fun p : ι × E => (p.1, L p.2)) ((V : Filter ι) ×ˢ 𝓝 (L.symm z))
      ((V : Filter ι) ×ˢ 𝓝 z) := fun z => tendsto_fst.prodMk ((tL z).comp tendsto_snd)
  have tL' : ∀ z : F, Tendsto (fun p : ι × F => (p.1, L.symm p.2)) ((V : Filter ι) ×ˢ 𝓝 z)
      ((V : Filter ι) ×ˢ 𝓝 (L.symm z)) := fun z =>
    tendsto_fst.prodMk ((L.symm.continuous.tendsto z).comp tendsto_snd)
  have cL : ∀ z : E, ContDiffAt ℝ ∞ L z := fun z => L.contDiff.contDiffAt
  have cLs : ∀ z : F, ContDiffAt ℝ ∞ L.symm z := fun z => L.symm.contDiff.contDiffAt
  have hff : L.symm (f0 (L (L.symm z0))) = L.symm (f0 z0) := by rw [L.apply_symm_apply]
  have key := hE V (fun y => pb (L : E →L[ℝ] F) (G (L y))) (fun i x => pb (L : E →L[ℝ] F) (h i (L x)))
    (fun x => pb (L : E →L[ℝ] F) (h0 (L x))) (fun i x => L.symm (f i (L x)))
    (fun x => L.symm (f0 (L x))) (fun i x => ρ i (L x)) (L.symm z0) Λ
    (by
      simp only [hff]
      filter_upwards [(tL (f0 z0)).eventually hG] with y hy
      exact ContDiffAt.comp y (pb_smooth (L : E →L[ℝ] F) _) (ContDiffAt.comp y hy (cL y)))
    (by
      simp only [hff]
      filter_upwards [(tL (f0 z0)).eventually hGs] with y hy v w
      exact hy _ _)
    (by
      intro v hv
      simp only [L.apply_symm_apply, pb_apply]
      exact hGp _ (by simpa using hv))
    (by
      filter_upwards [(tL z0).eventually hJ] with x hx k
      exact (JC.comp (hx k) (JC.const_fun ((cL x).of_le (by exact_mod_cast le_top)))).clm _)
    (by
      filter_upwards [(tLs z0).eventually hsm] with p hp
      exact ContDiffAt.comp p.2 (pb_smooth (L : E →L[ℝ] F) _) (ContDiffAt.comp p.2 hp (cL p.2)))
    (by
      filter_upwards [(tLs z0).eventually hsy] with p hp v w
      exact hp _ _)
    (by
      intro v hv
      simp only [L.apply_symm_apply, pb_apply]
      exact hpos _ (by simpa using hv))
    (by
      filter_upwards [(tL z0).eventually hf] with x hx
      exact (JC.comp (k := 0) hx (JC.const_fun ((cL x).of_le (by simp)))).clm (L.symm : F →L[ℝ] E))
    (by
      filter_upwards [(tLs z0).eventually hfs] with p hp
      exact ContDiffAt.comp p.2 (cLs _) (ContDiffAt.comp p.2 hp (cL p.2)))
    ((tLs z0).eventually hρ)
    (by
      filter_upwards [(tLs z0).eventually hfs, (tLs z0).eventually hc] with p hp hp2 v w
      have h1 : HasFDerivAt (fun x => L.symm (f p.1 (L x))) _ p.2 :=
        (L.symm : F →L[ℝ] E).hasFDerivAt.comp p.2
          (((hp.differentiableAt (by simp)).hasFDerivAt).comp p.2 (L : E →L[ℝ] F).hasFDerivAt)
      rw [h1.fderiv]
      simp only [pb_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hp2 _ _)
  rcases key with key | ⟨⟨ρ0, h1, h2⟩, h3⟩
  · left
    filter_upwards [(L.symm.continuous.tendsto z0).eventually key] with z hz
    have := hz.comp (tL' z)
    simpa [Function.comp_def] using this
  · right
    refine ⟨⟨ρ0, h1, ?_⟩, fun k => ?_⟩
    · have := h2.comp (tL' z0)
      simpa [Function.comp_def] using this
    · have := (JC.comp (h3 k) (JC.const_fun (l := (V : Filter ι))
        ((cLs z0).of_le (by exact_mod_cast le_top) : ContDiffAt ℝ k L.symm z0))).clm (L : E →L[ℝ] F)
      simpa using this

end

theorem lnf_two : LNF (EuclideanSpace ℝ (Fin 2)) :=
  lnf_complex.transfer Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

end OMA.P461467

end ModC8

section ModD0

open ContDiff

namespace OMA.P461467

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance instBi1 : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
instance instBi2 : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
instance instBi3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instBi4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
instance instBi5 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instBi6 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
instance instBi7 : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
instance instBi8 : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
instance instBi9 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instBi10 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
instance instBi11 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
instance instBi12 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace

end

end OMA.P461467

end ModD0
section ModD1

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Pos (b : Bi E) : Prop := ∀ v, v ≠ 0 → 0 < b v v

lemma Pos.equiv {b : Bi E} (hp : Pos b) : ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] E →L[ℝ] ℝ) = b := by
  have hinj : Function.Injective (b : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h0
    have h1 := hp v h0
    have h2 : b v = 0 := hv
    rw [h2] at h1
    simp at h1
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (b : E →ₗ[ℝ] (E →L[ℝ] ℝ)) hinj hd).toContinuousLinearEquiv, ?_⟩
  ext v w
  rfl

def shp (b : Bi E) : (E →L[ℝ] ℝ) →L[ℝ] E := ContinuousLinearMap.inverse b

lemma shp_spec {b : Bi E} (hp : Pos b) (α : E →L[ℝ] ℝ) : b (shp b α) = α := by
  obtain ⟨e, rfl⟩ := hp.equiv
  simp [shp]

lemma shp_left {b : Bi E} (hp : Pos b) (v : E) : shp b (b v) = v := by
  obtain ⟨e, rfl⟩ := hp.equiv
  simp [shp]

lemma shp_smooth {b : Bi E} (hp : Pos b) {n : WithTop ℕ∞} : ContDiffAt ℝ n (shp (E := E)) b := by
  obtain ⟨e, rfl⟩ := hp.equiv
  exact contDiffAt_map_inverse e

lemma Pos.inj {b : Bi E} (hp : Pos b) {v w : E} (h : ∀ c, b v c = b w c) : v = w := by
  rw [← shp_left hp v, ← shp_left hp w]
  congr 1
  ext c
  exact h c

def fl : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv
def Fl : (E →L[ℝ] Bi E) →L[ℝ] (E →L[ℝ] Bi E) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv

def chr1 : (E →L[ℝ] Bi E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ (E →L[ℝ] Bi E) + Fl -
    (ContinuousLinearMap.compL ℝ E (Bi E) (Bi E) fl).comp Fl)

lemma chr1_apply (b : E →L[ℝ] Bi E) (v w c : E) :
    chr1 b v w c = (1/2:ℝ) * (b v w c + b w v c - b c v w) := by
  simp [chr1, Fl, fl]

def chr (b : Bi E) (b' : E →L[ℝ] Bi E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (shp b)).comp (chr1 b')

lemma chr_apply (b : Bi E) (b' : E →L[ℝ] Bi E) (v w : E) : chr b b' v w = shp b (chr1 b' v w) := rfl

def Gam (h : E → Bi E) (x : E) : E →L[ℝ] E →L[ℝ] E := chr (h x) (fderiv ℝ h x)

lemma Gam_spec {h : E → Bi E} {x : E} (hp : Pos (h x)) (v w c : E) :
    h x (Gam h x v w) c = (1/2:ℝ) * (fderiv ℝ h x v w c + fderiv ℝ h x w v c - fderiv ℝ h x c v w) := by
  rw [Gam, chr_apply, shp_spec hp, chr1_apply]

lemma fderiv_bi_symm {h : E → Bi E} {x : E} (hs : ∀ᶠ y in 𝓝 x, ∀ v w, h y v w = h y w v) 
    (hd : DifferentiableAt ℝ h x) (c v w : E) : fderiv ℝ h x c v w = fderiv ℝ h x c w v := by
  have h1 : ∀ v w : E, HasFDerivAt (fun y => h y v w)
      (((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp (fderiv ℝ h x)) x := by
    intro v w
    exact (((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).hasFDerivAt).comp x hd.hasFDerivAt
  have h2 := (h1 v w).congr_of_eventuallyEq (f₁ := fun y => h y w v) (hs.mono fun y hy => (hy v w).symm)
  have h3 := h2.unique (h1 w v)
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L c) h3
  simpa using h4

lemma Gam_symm {h : E → Bi E} {x : E} (hp : Pos (h x)) (hs : ∀ᶠ y in 𝓝 x, ∀ v w, h y v w = h y w v) 
    (hd : DifferentiableAt ℝ h x) (v w : E) : Gam h x v w = Gam h x w v := by
  apply hp.inj
  intro c
  rw [Gam_spec hp, Gam_spec hp, fderiv_bi_symm hs hd c v w]
  ring

lemma chr_smooth {b : Bi E} (hp : Pos b) (b' : E →L[ℝ] Bi E) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun p : Bi E × (E →L[ℝ] Bi E) => chr p.1 p.2) (b, b') := by
  unfold chr
  have h1 : ContDiffAt ℝ n (fun p : Bi E × (E →L[ℝ] Bi E) => shp p.1) (b, b') :=
    (shp_smooth hp).comp (b, b') contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun p : Bi E × (E →L[ℝ] Bi E) => 
      ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (shp p.1)) (b, b') :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp (b, b') h1
  have h3 : ContDiffAt ℝ n (fun p : Bi E × (E →L[ℝ] Bi E) => chr1 p.2) (b, b') :=
    (chr1 (E := E)).contDiff.contDiffAt.comp (b, b') contDiffAt_snd
  exact h2.clm_comp h3

lemma Gam_smooth {h : E → Bi E} {x : E} (hp : Pos (h x)) (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (Gam h) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ h) x := hh.fderiv_right (by simp)
  exact (chr_smooth (n := ∞) hp (fderiv ℝ h x)).comp x (hh.prodMk h1)

lemma JC.fd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {f0 : E → F} {z : E}
    (h : ∀ k, JC l k f f0 z) (k : ℕ) : JC l k (fun i => fderiv ℝ (f i)) (fderiv ℝ f0) z :=
  (h (k+1)).2.2.2

lemma Gam_JC {h : ι → E → Bi E} {h0 : E → Bi E} {z : E} (hp : Pos (h0 z)) (hh : ∀ k, JC l k h h0 z) (k : ℕ) :
    JC l k (fun i => Gam (h i)) (Gam h0) z := by
  have h1 : JC l k (fun i x => (h i x, fderiv ℝ (h i) x)) (fun x => (h0 x, fderiv ℝ h0 x)) z :=
    (hh k).prodMk (JC.fd hh k)
  exact JC.comp_left (g := fun p : Bi E × (E →L[ℝ] Bi E) => chr p.1 p.2)
    (f0 := fun x => (h0 x, fderiv ℝ h0 x)) (chr_smooth hp _) h1

/-- conformal relation at a point -/
structure Cf0 (h G : E → Bi E) (f : E → E) (r : E → ℝ) (x : E) : Prop where
  hh : ContDiffAt ℝ ∞ h x
  hG : ContDiffAt ℝ ∞ G (f x)
  hf : ContDiffAt ℝ ∞ f x
  hr : ContDiffAt ℝ ∞ r x
  hhs : ∀ᶠ y in 𝓝 x, ∀ v w, h y v w = h y w v
  hGs : ∀ᶠ y in 𝓝 (f x), ∀ v w, G y v w = G y w v
  hhp : Pos (h x)
  hGp : Pos (G (f x))
  rp : 0 < r x
  cf : ∀ v w, G (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = r x * h x v w

def al (r : E → ℝ) (x : E) : E →L[ℝ] ℝ := (-(1/(2 * r x))) • fderiv ℝ r x
def sh (h : E → Bi E) (r : E → ℝ) (x : E) : E := shp (h x) (al r x)
def XX (h : E → Bi E) (r : E → ℝ) (x a b : E) : E :=
  Gam h x a b - al r x a • b - al r x b • a + h x a b • sh h r x

lemma al_spec {r : E → ℝ} {x : E} (hr : 0 < r x) (v : E) : fderiv ℝ r x v = -2 * r x * al r x v := by
  simp only [al, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma Cf0.surj (H : Cf0 h G f r x) : Function.Surjective (fderiv ℝ f x) := by
  have hinj : Function.Injective (fderiv ℝ f x : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h0
    have h1 := mul_pos H.rp (H.hhp v h0)
    have h2 : fderiv ℝ f x v = 0 := hv
    rw [← H.cf, h2] at h1
    simp at h1
  exact LinearMap.surjective_of_injective hinj

lemma ddf_symm (hf : ContDiffAt ℝ ∞ f x) (a b : E) :
    fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a := by
  have h1 : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  exact h1 a b

lemma second_deriv (H : ∀ᶠ y in 𝓝 x, Cf0 h G f r y) (a b : E) :
    fderiv ℝ (fderiv ℝ f) x a b =
      fderiv ℝ f x (XX h r x a b) - Gam G (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) := by
  have H0 := H.self_of_nhds
  have dG : HasFDerivAt (fun y => G (f y)) ((fderiv ℝ G (f x)).comp (fderiv ℝ f x)) x :=
    (H0.hG.differentiableAt (by simp)).hasFDerivAt.comp x (H0.hf.differentiableAt (by simp)).hasFDerivAt
  have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := H0.hf.fderiv_right (by simp)
  have dY : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (hf1.differentiableAt (by simp)).hasFDerivAt
  have dYa : ∀ a, HasFDerivAt (fun y => fderiv ℝ f y a) ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    fun a => ((ContinuousLinearMap.apply ℝ E a).hasFDerivAt).comp x dY
  have dr := (H0.hr.differentiableAt (by simp)).hasFDerivAt
  have dh := (H0.hh.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ a b c, fderiv ℝ G (f x) (fderiv ℝ f x c) (fderiv ℝ f x a) (fderiv ℝ f x b)
      + G (f x) (fderiv ℝ (fderiv ℝ f) x c a) (fderiv ℝ f x b)
      + G (f x) (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x c b)
      = fderiv ℝ r x c * h x a b + r x * fderiv ℝ h x c a b := by
    intro a b c
    have h1 := (dG.clm_apply (dYa a)).clm_apply (dYa b)
    have h2 := dr.mul ((dh.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x))
    have h3 := h2.congr_of_eventuallyEq (f₁ := fun y => G (f y) (fderiv ℝ f y a) (fderiv ℝ f y b))
      (H.mono fun y hy => hy.cf a b)
    have h4 := congrArg (fun L : E →L[ℝ] ℝ => L c) (h1.unique h3)
    simp at h4
    linarith
  have Gs := H0.hGs.self_of_nhds
  have dGs := fderiv_bi_symm H0.hGs (H0.hG.differentiableAt (by simp))
  have hs := H0.hhs.self_of_nhds
  have dhs := fderiv_bi_symm H0.hhs (H0.hh.differentiableAt (by simp))
  have Fs := ddf_symm H0.hf
  rw [eq_sub_iff_add_eq]
  apply H0.hGp.inj
  intro c'
  obtain ⟨c, rfl⟩ := H0.surj c'
  rw [map_add, ContinuousLinearMap.add_apply, Gam_spec H0.hGp, H0.cf]
  simp only [XX, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, 
    ContinuousLinearMap.smul_apply, smul_eq_mul, Gam_spec H0.hhp]
  have e1 : h x (sh h r x) c = al r x c := by rw [sh, shp_spec H0.hhp]
  rw [e1]
  have k1 := key b c a
  have k2 := key a c b
  have k3 := key a b c
  rw [al_spec H0.rp] at k1 k2 k3
  rw [Fs b a] at k2
  rw [Fs c a, Fs c b, Gs (fderiv ℝ (fderiv ℝ f) x a c)] at k3
  have q1 := Gs (fderiv ℝ f x b) (fderiv ℝ (fderiv ℝ f) x a c)
  have q2 := Gs (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x b c)
  nlinarith [k1, k2, k3, q1, q2]

end
end OMA.P461467

end ModD1

section ModD2

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma al_smooth (hr : ContDiffAt ℝ ∞ r x) (h0 : 0 < r x) : ContDiffAt ℝ ∞ (al r) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ r) x := hr.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun x => -(1/(2 * r x))) x :=
    (contDiffAt_const.div (contDiffAt_const.mul hr) (by positivity)).neg
  exact h2.smul h1

lemma sh_smooth (hh : ContDiffAt ℝ ∞ h x) (hp : Pos (h x)) (hr : ContDiffAt ℝ ∞ r x) (h0 : 0 < r x) :
    ContDiffAt ℝ ∞ (sh h r) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x => shp (h x)) x := (shp_smooth hp).comp x hh
  exact h1.clm_apply (al_smooth hr h0)

lemma XX_smooth (H : Cf0 h G f r x) (a b : E) : ContDiffAt ℝ ∞ (fun y => XX h r y a b) x := by
  have h1 := al_smooth H.hr H.rp
  have h2 := sh_smooth H.hh H.hhp H.hr H.rp
  have h3 := Gam_smooth H.hhp H.hh
  have h4 := H.hh
  unfold XX
  fun_prop

/-- curvature-type expression -/
def RG (Γ : E → E →L[ℝ] E →L[ℝ] E) (p v w y : E) : E :=
  fderiv ℝ Γ p v w y - fderiv ℝ Γ p w v y + Γ p v (Γ p w y) - Γ p w (Γ p v y)

lemma curv (H : ∀ᶠ y in 𝓝 x, Cf0 h G f r y) (d a b : E) :
    fderiv ℝ f x (fderiv ℝ (fun y => XX h r y a b) x d + XX h r x d (XX h r x a b)
      - fderiv ℝ (fun y => XX h r y d b) x a - XX h r x a (XX h r x d b)) =
    RG (Gam G) (f x) (fderiv ℝ f x d) (fderiv ℝ f x a) (fderiv ℝ f x b) := by
  have H0 := H.self_of_nhds
  have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := H0.hf.fderiv_right (by simp)
  have dY : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (hf1.differentiableAt (by simp)).hasFDerivAt
  have dYa : ∀ a, HasFDerivAt (fun y => fderiv ℝ f y a) ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    fun a => ((ContinuousLinearMap.apply ℝ E a).hasFDerivAt).comp x dY
  have dG : HasFDerivAt (fun y => Gam G (f y)) ((fderiv ℝ (Gam G) (f x)).comp (fderiv ℝ f x)) x :=
    ((Gam_smooth H0.hGp H0.hG).differentiableAt (by simp)).hasFDerivAt.comp x 
      (H0.hf.differentiableAt (by simp)).hasFDerivAt
  have dX : ∀ a, HasFDerivAt (fun y => XX h r y a b) (fderiv ℝ (fun y => XX h r y a b) x) x :=
    fun a => ((XX_smooth H0 a b).differentiableAt (by simp)).hasFDerivAt
  -- the third derivative
  set g : E → E := fun y => fderiv ℝ f y b with hg
  have hgs : ContDiffAt ℝ ∞ g x := hf1.clm_apply contDiffAt_const
  have g1 : ∀ᶠ y in 𝓝 x, ∀ a, fderiv ℝ g y a = fderiv ℝ (fderiv ℝ f) y a b := by
    filter_upwards [H] with y hy a
    have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ f) y := hy.hf.fderiv_right (by simp)
    have h1 := ((ContinuousLinearMap.apply ℝ E b).hasFDerivAt).comp y (hf1.differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ g y = _ := h1.fderiv
    rw [h2]; rfl
  have third : ∀ d a, fderiv ℝ (fderiv ℝ g) x d a = 
      fderiv ℝ (fderiv ℝ f) x d (XX h r x a b) + fderiv ℝ f x (fderiv ℝ (fun y => XX h r y a b) x d)
      - (fderiv ℝ (Gam G) (f x) (fderiv ℝ f x d) (fderiv ℝ f x a) (fderiv ℝ f x b)
        + Gam G (f x) (fderiv ℝ (fderiv ℝ f) x d a) (fderiv ℝ f x b)
        + Gam G (f x) (fderiv ℝ f x a) (fderiv ℝ (fderiv ℝ f) x d b)) := by
    intro d a
    have hg1 : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hgs.fderiv_right (by simp)
    have k1 := ((ContinuousLinearMap.apply ℝ E a).hasFDerivAt).comp x (hg1.differentiableAt (by simp)).hasFDerivAt
    have k2 := (dY.clm_apply (dX a)).sub ((dG.clm_apply (dYa a)).clm_apply (dYa b))
    have k3 := k2.congr_of_eventuallyEq (f₁ := fun y => fderiv ℝ g y a) (by
      filter_upwards [H.eventually_nhds, g1] with y hy hy1
      rw [hy1, second_deriv hy a b]
      rfl)
    have k4 := congrArg (fun L : E →L[ℝ] E => L d) (k1.unique k3)
    simp at k4
    rw [k4]
    abel
  have sym := ddf_symm hgs d a
  rw [third d a, third a d, ddf_symm H0.hf d a, second_deriv H d (XX h r x a b), 
    second_deriv H a (XX h r x d b), second_deriv H d b, second_deriv H a b] at sym
  simp only [map_sub, map_add, RG] at sym ⊢
  rw [← sub_eq_zero] at sym ⊢
  rw [← sym]
  abel

end
end OMA.P461467

end ModD2

section ModD3

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

/-- the renormalised hessian -/
def TT (h : E → Bi E) (r : E → ℝ) (x a b : E) : ℝ :=
  fderiv ℝ (al r) x a b + al r x a * al r x b - (1/2) * al r x (sh h r x) * h x a b

def X0 (h : E → Bi E) (r : E → ℝ) (x a b : E) : E :=
  h x a b • sh h r x - al r x a • b - al r x b • a

def QQ (h : E → Bi E) (r : E → ℝ) (x d a b c : E) : ℝ :=
  h x (fderiv ℝ (Gam h) x d a b) c + fderiv ℝ h x d a b * al r x c
    - h x a b * fderiv ℝ h x d (sh h r x) c
    + h x (Gam h x d (Gam h x a b) + Gam h x d (X0 h r x a b) + X0 h r x d (Gam h x a b)) c

def WW (h G : E → Bi E) (f : E → E) (r : E → ℝ) (x d a b c : E) : ℝ :=
  (r x)⁻¹ * G (f x) (RG (Gam G) (f x) (fderiv ℝ f x d) (fderiv ℝ f x a) (fderiv ℝ f x b)) (fderiv ℝ f x c)

lemma al_symm (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ 0 < r y) (a b : E) :
    fderiv ℝ (al r) x a b = fderiv ℝ (al r) x b a := by
  obtain ⟨h1, h0⟩ := hr.self_of_nhds
  have d2 : ContDiffAt ℝ ∞ (fderiv ℝ r) x := h1.fderiv_right (by simp)
  have dal := ((al_smooth h1 h0).differentiableAt (by simp)).hasFDerivAt
  have dr := (h1.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ a b, fderiv ℝ (fderiv ℝ r) x a b = 4 * r x * al r x a * al r x b - 2 * r x * fderiv ℝ (al r) x a b := by
    intro a b
    have k1 := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt).comp x (d2.differentiableAt (by simp)).hasFDerivAt
    have k2 := (dr.const_mul (-2)).mul (dal.clm_apply (hasFDerivAt_const b x))
    have k3 := k2.congr_of_eventuallyEq (f₁ := fun y => fderiv ℝ r y b) (by
      filter_upwards [hr] with y hy
      exact al_spec hy.2 b)
    have k4 := congrArg (fun L : E →L[ℝ] ℝ => L a) (k1.unique k3)
    simp at k4
    rw [al_spec h0] at k4
    rw [k4]; ring
  have hs : IsSymmSndFDerivAt ℝ r x := h1.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have h3 := hs a b
  rw [key a b, key b a] at h3
  have h4 : r x * fderiv ℝ (al r) x a b = r x * fderiv ℝ (al r) x b a := by linarith
  exact mul_left_cancel₀ h0.ne' h4

lemma sh_deriv (H0 : Cf0 h G f r x) (d c : E) : 
    h x (fderiv ℝ (sh h r) x d) c = fderiv ℝ (al r) x d c - fderiv ℝ h x d (sh h r x) c := by
  have hev : ∀ᶠ y in 𝓝 x, Pos (h y) := by
    obtain ⟨c0, hc0, hc⟩ := pos_nhds (h x) H0.hhp
    filter_upwards [H0.hh.continuousAt.eventually hc] with y hy v hv
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hy v)
  have dal := ((al_smooth H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have dsh := ((sh_smooth H0.hh H0.hhp H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have dh := (H0.hh.differentiableAt (by simp)).hasFDerivAt
  have k1 := (dh.clm_apply dsh).clm_apply (hasFDerivAt_const c x)
  have k2 := dal.clm_apply (hasFDerivAt_const c x)
  have k3 := k2.congr_of_eventuallyEq (f₁ := fun y => h y (sh h r y) c) (by
    filter_upwards [hev] with y hy
    rw [sh, shp_spec hy])
  have k4 := congrArg (fun L : E →L[ℝ] ℝ => L d) (k1.unique k3)
  simp at k4
  linarith

lemma XX_deriv (H0 : Cf0 h G f r x) (d a b : E) : 
    fderiv ℝ (fun y => XX h r y a b) x d = fderiv ℝ (Gam h) x d a b - fderiv ℝ (al r) x d a • b
      - fderiv ℝ (al r) x d b • a + fderiv ℝ h x d a b • sh h r x + h x a b • fderiv ℝ (sh h r) x d := by
  have dal := ((al_smooth H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have dsh := ((sh_smooth H0.hh H0.hhp H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have dh := (H0.hh.differentiableAt (by simp)).hasFDerivAt
  have dG := ((Gam_smooth H0.hhp H0.hh).differentiableAt (by simp)).hasFDerivAt
  have ca := hasFDerivAt_const (𝕜 := ℝ) a x
  have cb := hasFDerivAt_const (𝕜 := ℝ) b x
  have k := ((((dG.clm_apply ca).clm_apply cb).sub ((dal.clm_apply ca).smul cb)).sub 
    ((dal.clm_apply cb).smul ca)).add (((dh.clm_apply ca).clm_apply cb).smul dsh)
  have k2 : fderiv ℝ (fun y => XX h r y a b) x = _ := k.fderiv
  rw [k2]
  simp
  abel

lemma KT_eq (H : ∀ᶠ y in 𝓝 x, Cf0 h G f r y) (d a b c : E) :
    TT h r x a b * h x d c + TT h r x d c * h x a b - TT h r x d b * h x a c - TT h r x a c * h x d b
      = WW h G f r x d a b c - (QQ h r x d a b c - QQ h r x a d b c) := by
  have H0 := H.self_of_nhds
  have hc := congrArg (fun v => (r x)⁻¹ * G (f x) v (fderiv ℝ f x c)) (curv H d a b)
  simp only [H0.cf] at hc
  rw [← mul_assoc, inv_mul_cancel₀ H0.rp.ne', one_mul] at hc
  have hs := H0.hhs.self_of_nhds
  have Ms := al_symm (H.mono fun y hy => ⟨hy.hr, hy.rp⟩)
  have e1 : ∀ c, h x (sh h r x) c = al r x c := fun c => by rw [sh, shp_spec H0.hhp]
  have Gs := Gam_symm H0.hhp H0.hhs (H0.hh.differentiableAt (by simp))
  rw [WW, ← hc, XX_deriv H0, XX_deriv H0]
  simp only [XX, X0, QQ, TT, map_add, map_sub, map_smul, ContinuousLinearMap.add_apply, 
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, sh_deriv H0, e1, hs d (sh h r x), hs a (sh h r x)]
  rw [Ms a d, hs a d, Gs a d]
  ring

end
end OMA.P461467

end ModD3

section ModD4

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

def TB (h : E → Bi E) (r : E → ℝ) (x : E) : Bi E :=
  fderiv ℝ (al r) x + (al r x).smulRight (al r x) - ((1/2) * al r x (sh h r x)) • h x

lemma TB_apply (a b : E) : TB h r x a b = TT h r x a b := by
  simp [TB, TT]

/-- the dual frame -/
def ww (b : Bi E) (m : Fin (Module.finrank ℝ E)) : E := shp b (innerSL ℝ (stdOrthonormalBasis ℝ E m))

def Tsol (b : Bi E) (R : E → E → E → E → ℝ) (a c : E) : ℝ :=
  (1/((Module.finrank ℝ E : ℝ)-2)) * (∑ m, R (ww b m) a c (stdOrthonormalBasis ℝ E m) 
    - b a c / (2*(Module.finrank ℝ E : ℝ)-2) * 
      ∑ l, ∑ m, R (ww b m) (ww b l) (stdOrthonormalBasis ℝ E l) (stdOrthonormalBasis ℝ E m))

lemma ww_spec {b : Bi E} (hp : Pos b) (m : Fin (Module.finrank ℝ E)) (v : E) : 
    b (ww b m) v = inner ℝ (stdOrthonormalBasis ℝ E m) v := by
  rw [ww, shp_spec hp]; rfl

lemma ww_sum {b : Bi E} (hp : Pos b) (a : E) : ∑ m, b a (stdOrthonormalBasis ℝ E m) • ww b m = a := by
  apply hp.inj
  intro c
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' c]
  simp [ww_spec hp, mul_comm]

lemma trace_solve (hn : 3 ≤ Module.finrank ℝ E) {b : Bi E} (hp : Pos b) (T : Bi E)
    (R : E → E → E → E → ℝ)
    (hR : ∀ d a b' c, T a b' * b d c + T d c * b a b' - T d b' * b a c - T a c * b d b' = R d a b' c) (a c : E) : 
    T a c = Tsol b R a c := by
  set e := stdOrthonormalBasis ℝ E with he
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hnn
  have hn3 : (3:ℝ) ≤ n := by rw [hnn]; exact_mod_cast hn
  set τ : ℝ := ∑ m, T (ww b m) (e m) with hτ
  have s1 : ∑ m, b (ww b m) (e m) = n := by
    simp [ww_spec hp, ← he, hnn]
  have s2 : ∀ a c, ∑ m, T (ww b m) c * b a (e m) = T a c := by
    intro a c
    conv_rhs => rw [← ww_sum hp a]
    simp [mul_comm, he]
  have s3 : ∀ a c, ∑ m, T a (e m) * b (ww b m) c = T a c := by
    intro a c
    conv_rhs => rw [← e.sum_repr' c]
    simp [mul_comm, ww_spec hp, ← he]
  have t1 : ∀ a c, ∑ m, R (ww b m) a c (e m) = (n - 2) * T a c + b a c * τ := by
    intro a c
    simp only [← hR, Finset.sum_sub_distrib, Finset.sum_add_distrib, s2, s3, ← Finset.mul_sum, ← Finset.sum_mul, s1]
    rw [← hτ]; ring
  have t2 : ∑ l, ∑ m, R (ww b m) (ww b l) (e l) (e m) = (2*n-2) * τ := by
    simp only [t1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, s1]
    rw [← hτ]; ring
  rw [Tsol, ← he, ← hnn, t1, t2]
  have h1 : n - 2 ≠ 0 := by linarith
  have h2 : 2*n - 2 ≠ 0 := by linarith
  rw [← mul_assoc, div_mul_cancel₀ _ h2]
  field_simp
  ring

lemma TT_eq (hn : 3 ≤ Module.finrank ℝ E) (H : ∀ᶠ y in 𝓝 x, Cf0 h G f r y) (a c : E) :
    TT h r x a c = Tsol (h x) (fun d a b c => WW h G f r x d a b c - (QQ h r x d a b c - QQ h r x a d b c)) a c := by
  rw [← TB_apply]
  apply trace_solve hn H.self_of_nhds.hhp
  intro d a b c
  simp only [TB_apply]
  exact KT_eq H d a b c

/-- uniform bounds at a point -/
structure Bd (κ : ℝ) (h G : E → Bi E) (f : E → E) (r : E → ℝ) (x : E) : Prop where
  b1 : ‖h x‖ ≤ κ
  b2 : ∀ v, ‖v‖^2 ≤ κ * h x v v
  b3 : ‖fderiv ℝ h x‖ ≤ κ
  b4 : ‖Gam h x‖ ≤ κ
  b5 : ‖fderiv ℝ (Gam h) x‖ ≤ κ
  b6 : ∀ d a b c, |WW h G f r x d a b c| ≤ κ * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖)

lemma op2 {F K L : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {A : F →L[ℝ] K →L[ℝ] L} {κ p q : ℝ} (hA : ‖A‖ ≤ κ) {v : F} {w : K} 
    (hv : ‖v‖ ≤ p) (hw : ‖w‖ ≤ q) : ‖A v w‖ ≤ κ * p * q := by
  have h1 := A.le_opNorm₂ v w
  have h2 : 0 ≤ ‖A‖ := A.opNorm_nonneg
  have h3 : 0 ≤ κ := h2.trans hA
  have h4 : 0 ≤ p := (norm_nonneg _).trans hv
  calc _ ≤ _ := h1
    _ ≤ κ * p * q := by gcongr

lemma shp_bound {b : Bi E} {κ : ℝ} (hκ : 0 ≤ κ) (hp : Pos b) (h2 : ∀ v, ‖v‖^2 ≤ κ * b v v) (α : E →L[ℝ] ℝ) : 
    ‖shp b α‖ ≤ κ * ‖α‖ := by
  have h1 := h2 (shp b α)
  rw [shp_spec hp] at h1
  have h3 := le_trans (le_abs_self _) (α.le_opNorm (shp b α))
  rcases eq_or_lt_of_le (norm_nonneg (shp b α)) with h0 | h0
  · rw [← h0]; positivity
  · have : ‖shp b α‖ * ‖shp b α‖ ≤ (κ * ‖α‖) * ‖shp b α‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hκ]
    exact le_of_mul_le_mul_right this h0

lemma QQ_bound {κ : ℝ} (hκ : 0 ≤ κ) (hp : Pos (h x)) (B : Bd κ h G f r x) (d a b c : E) :
    |QQ h r x d a b c| ≤ (κ^2 + κ + 2 * κ^3 + 2 * κ^2 * (κ^2 + 2)) * (1 + ‖al r x‖) * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖) := by
  set A := ‖al r x‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hs : ‖sh h r x‖ ≤ κ * A := shp_bound hκ hp B.b2 _
  set P := ‖d‖ * ‖a‖ * ‖b‖ * ‖c‖ with hP
  have hP0 : 0 ≤ P := by positivity
  have hX : ∀ v w : E, ‖X0 h r x v w‖ ≤ (κ^2+2) * A * ‖v‖ * ‖w‖ := by
    intro v w
    have e1 : ‖h x v w • sh h r x‖ ≤ (κ * ‖v‖ * ‖w‖) * (κ * A) := by
      rw [norm_smul]
      exact mul_le_mul (op2 B.b1 le_rfl le_rfl) hs (norm_nonneg _) (by positivity)
    have e2 : ∀ v w : E, ‖al r x v • w‖ ≤ (A * ‖v‖) * ‖w‖ := by
      intro v w
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((al r x).le_opNorm v) (norm_nonneg _)
    calc _ ≤ ‖h x v w • sh h r x‖ + ‖al r x v • w‖ + ‖al r x w • v‖ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
      _ ≤ (κ * ‖v‖ * ‖w‖) * (κ * A) + (A * ‖v‖) * ‖w‖ + (A * ‖w‖) * ‖v‖ := by gcongr <;> first | exact e1 | exact e2 _ _
      _ = _ := by ring
  have hG : ∀ v w : E, ‖Gam h x v w‖ ≤ κ * ‖v‖ * ‖w‖ := fun v w => op2 B.b4 le_rfl le_rfl
  have t1 : ‖h x (fderiv ℝ (Gam h) x d a b) c‖ ≤ κ * (κ * ‖d‖ * ‖a‖ * ‖b‖) * ‖c‖ := by
    refine op2 B.b1 ?_ le_rfl
    refine op2 (K := E) (κ := κ * ‖d‖) ?_ le_rfl le_rfl
    exact le_trans ((fderiv ℝ (Gam h) x).le_opNorm d) (by gcongr; exact B.b5)
  have t2 : ‖fderiv ℝ h x d a b * al r x c‖ ≤ (κ * ‖d‖ * ‖a‖ * ‖b‖) * (A * ‖c‖) := by
    rw [norm_mul]
    refine mul_le_mul ?_ ((al r x).le_opNorm c) (norm_nonneg _) (by positivity)
    refine op2 (K := E) (κ := κ * ‖d‖) ?_ le_rfl le_rfl
    exact le_trans ((fderiv ℝ h x).le_opNorm d) (by gcongr; exact B.b3)
  have t3 : ‖h x a b * fderiv ℝ h x d (sh h r x) c‖ ≤ (κ * ‖a‖ * ‖b‖) * (κ * ‖d‖ * (κ * A) * ‖c‖) := by
    rw [norm_mul]
    refine mul_le_mul (op2 B.b1 le_rfl le_rfl) ?_ (norm_nonneg _) (by positivity)
    refine op2 (K := E) (κ := κ * ‖d‖) ?_ hs le_rfl
    exact le_trans ((fderiv ℝ h x).le_opNorm d) (by gcongr; exact B.b3)
  have t4 : ‖h x (Gam h x d (Gam h x a b)) c‖ ≤ κ * (κ * ‖d‖ * (κ * ‖a‖ * ‖b‖)) * ‖c‖ :=
    op2 B.b1 (op2 B.b4 le_rfl (hG _ _)) le_rfl
  have t5 : ‖h x (Gam h x d (X0 h r x a b)) c‖ ≤ κ * (κ * ‖d‖ * ((κ^2+2) * A * ‖a‖ * ‖b‖)) * ‖c‖ :=
    op2 B.b1 (op2 B.b4 le_rfl (hX _ _)) le_rfl
  have t6 : ‖h x (X0 h r x d (Gam h x a b)) c‖ ≤ κ * ((κ^2+2) * A * ‖d‖ * (κ * ‖a‖ * ‖b‖)) * ‖c‖ := by
    refine op2 B.b1 ((hX _ _).trans ?_) le_rfl
    gcongr
    exact hG _ _
  have hsum : |QQ h r x d a b c| ≤ κ^2 * P + κ * A * P + κ^3 * A * P + κ^3 * P + 2 * κ^2 * (κ^2+2) * A * P := by
    simp only [Real.norm_eq_abs] at t1 t2 t3 t4 t5 t6
    rw [QQ, map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply]
    rw [abs_le] at *
    constructor <;> nlinarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]
  refine hsum.trans ?_
  have : 0 ≤ κ^2 * A * P := by positivity
  have : 0 ≤ κ * P := by positivity
  have : 0 ≤ κ^3 * P := by positivity
  have : 0 ≤ κ^3 * A * P := by positivity
  have : 0 ≤ κ^2 * (κ^2+2) * P := by positivity
  nlinarith

lemma Tsol_bound (hn : 3 ≤ Module.finrank ℝ E) {κ B : ℝ} (hκ : 0 ≤ κ) (hB : 0 ≤ B) {b : Bi E} (hp : Pos b) (h1 : ‖b‖ ≤ κ) 
    (h2 : ∀ v, ‖v‖^2 ≤ κ * b v v)
    (R : E → E → E → E → ℝ) (hR : ∀ d a b c, |R d a b c| ≤ B * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖)) (a c : E) :
    |Tsol b R a c| ≤ (Module.finrank ℝ E * κ + κ * (Module.finrank ℝ E * (Module.finrank ℝ E * κ^2))) * B * (‖a‖ * ‖c‖) := by
  have hw : ∀ m, ‖ww b m‖ ≤ κ := by
    intro m
    refine (shp_bound hκ hp h2 _).trans ?_
    simp
  have he : ∀ m, ‖stdOrthonormalBasis ℝ E m‖ = 1 := fun m => (stdOrthonormalBasis ℝ E).norm_eq_one m
  have hn3 : (3:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
  have s1 : |∑ m, R (ww b m) a c (stdOrthonormalBasis ℝ E m)| ≤ Module.finrank ℝ E * (B * (κ * ‖a‖ * ‖c‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (B * (κ * ‖a‖ * ‖c‖)) ?_).trans (by simp)
    intro m _
    refine (hR _ _ _ _).trans ?_
    rw [he, mul_one]
    gcongr
    exact hw m
  have s2 : |∑ l, ∑ m, R (ww b m) (ww b l) (stdOrthonormalBasis ℝ E l) (stdOrthonormalBasis ℝ E m)| ≤
      Module.finrank ℝ E * (Module.finrank ℝ E * (B * κ^2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Module.finrank ℝ E * (B * κ^2)) ?_).trans (by simp)
    intro l _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (B * κ^2) ?_).trans (by simp)
    intro m _
    refine (hR _ _ _ _).trans ?_
    rw [he, he, mul_one, mul_one, sq]
    gcongr
    · exact hw m
    · exact hw l
  have s3 : |b a c| ≤ κ * ‖a‖ * ‖c‖ := op2 h1 le_rfl le_rfl
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have k1 : |1/(n-2)| ≤ 1 := by
    rw [abs_of_pos (by apply div_pos <;> linarith), div_le_one (by linarith)]; linarith
  have k2 : |b a c / (2*n-2)| ≤ κ * ‖a‖ * ‖c‖ := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2*n-2)]
    refine (div_le_self (abs_nonneg _) (by linarith)).trans s3
  rw [Tsol, abs_mul]
  calc _ ≤ 1 * (|∑ m, R (ww b m) a c (stdOrthonormalBasis ℝ E m)| + |b a c / (2*n-2) * 
      ∑ l, ∑ m, R (ww b m) (ww b l) (stdOrthonormalBasis ℝ E l) (stdOrthonormalBasis ℝ E m)|) :=
        mul_le_mul k1 (abs_sub _ _) (abs_nonneg _) zero_le_one
    _ ≤ n * (B * (κ * ‖a‖ * ‖c‖)) + (κ * ‖a‖ * ‖c‖) * (n * (n * (B * κ^2))) := by
        rw [one_mul, abs_mul]
        exact add_le_add s1 (mul_le_mul k2 s2 (abs_nonneg _) (by positivity))
    _ = _ := by ring

lemma TT_bound (hn : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 < C ∧ 
    ∀ (h G : E → Bi E) (f : E → E) (r : E → ℝ) (x : E), (∀ᶠ y in 𝓝 x, Cf0 h G f r y) → Bd κ h G f r x → 
      ∀ a c, |TT h r x a c| ≤ C * (1 + ‖al r x‖) * (‖a‖ * ‖c‖) := by
  set q := κ^2 + κ + 2 * κ^3 + 2 * κ^2 * (κ^2 + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  set m := (Module.finrank ℝ E * κ + κ * (Module.finrank ℝ E * (Module.finrank ℝ E * κ^2))) with hm
  have hm0 : 0 ≤ m := by positivity
  refine ⟨m * (κ + 2 * q) + 1, by positivity, fun h G f r x H B a c => ?_⟩
  have hA : 0 ≤ ‖al r x‖ := norm_nonneg _
  have H0 := H.self_of_nhds
  rw [TT_eq hn H]
  refine (Tsol_bound hn hκ (B := (κ + 2 * q) * (1 + ‖al r x‖)) (by positivity) H0.hhp B.b1 B.b2 _ ?_ a c).trans ?_
  · intro d a b c
    have h1 := B.b6 d a b c
    have h2 := QQ_bound hκ H0.hhp B d a b c
    have h3 := QQ_bound hκ H0.hhp B a d b c
    rw [← hq] at h2 h3
    have hP : 0 ≤ ‖d‖ * ‖a‖ * ‖b‖ * ‖c‖ := by positivity
    have h4 : 0 ≤ κ * ‖al r x‖ * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖) := by positivity
    rw [show ‖a‖ * ‖d‖ * ‖b‖ * ‖c‖ = ‖d‖ * ‖a‖ * ‖b‖ * ‖c‖ by ring] at h3
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · have : 0 ≤ ‖a‖ * ‖c‖ := by positivity
    have : 0 ≤ (1 + ‖al r x‖) * (‖a‖ * ‖c‖) := by positivity
    rw [← hm]
    nlinarith

end
end OMA.P461467

end ModD4

section ModD5

open Filter Topology Set Manifold ContDiff

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma taylor2 {g g' g'' : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T) (h1 : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t)
    (h2 : ∀ t ∈ Icc 0 T, HasDerivAt g' (g'' t) t) (h3 : ∀ t ∈ Icc 0 T, g'' t ≤ B) : 
    g T ≤ g 0 + g' 0 * T + B/2 * T^2 := by
  have a1 : AntitoneOn (fun t => g' t - B * t) (Icc 0 T) := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => g' t - B * t) (g'' t - B) t := fun t ht => by
      have := (h2 t ht).sub ((hasDerivAt_id t).const_mul B)
      rw [mul_one] at this
      exact this
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g'' t - B) (convex_Icc 0 T) 
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) 
      (fun t ht => ?_)
    linarith [h3 t (interior_subset ht)]
  have a2 : AntitoneOn (fun t => g t - g' 0 * t - B/2 * t^2) (Icc 0 T) := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => g t - g' 0 * t - B/2 * t^2) (g' t - g' 0 - B * t) t := fun t ht => by
      have := ((h1 t ht).sub ((hasDerivAt_id t).const_mul (g' 0))).sub ((hasDerivAt_pow 2 t).const_mul (B/2))
      refine this.congr_deriv ?_
      norm_num; ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t - g' 0 - B * t) (convex_Icc 0 T) 
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) 
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have := a1 (left_mem_Icc.2 hT) ht' ht'.1
    simp at this
    linarith
  have := a2 (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp at this
  linarith

lemma gronwall {s : Set E} (hs : Convex ℝ s) {S : E → ℝ} {S' : E → E →L[ℝ] ℝ} {C : ℝ} 
    (hd : ∀ x ∈ s, HasFDerivAt S (S' x) x) (h0 : ∀ x ∈ s, 0 < S x) (hC : ∀ x ∈ s, ‖S' x‖ ≤ C * S x) {x y : E} 
    (hx : x ∈ s) (hy : y ∈ s) : S y ≤ S x * Real.exp (C * ‖y - x‖) := by
  have h1 : ∀ x ∈ s, HasFDerivWithinAt (fun x => Real.log (S x)) ((S x)⁻¹ • S' x) s x := fun x hx =>
    ((hd x hx).log (h0 x hx).ne').hasFDerivWithinAt
  have h2 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := C) h1 (fun x hx => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (h0 x hx).le, inv_mul_le_iff₀ (h0 x hx), mul_comm]
    exact hC x hx) hx hy
  have h3 := le_trans (le_abs_self _) h2
  have h4 : Real.log (S y) ≤ Real.log (S x) + C * ‖y - x‖ := by linarith
  have h5 := Real.exp_le_exp.2 h4
  rwa [Real.exp_add, Real.exp_log (h0 y hy), Real.exp_log (h0 x hx)] at h5

def uu (r : E → ℝ) (x : E) : ℝ := (√(r x))⁻¹
def NN (h : E → Bi E) (r : E → ℝ) (x : E) : ℝ := al r x (sh h r x)
def SS (h : E → Bi E) (r : E → ℝ) (x : E) : ℝ := uu r x * (1 + NN h r x)

lemma uu_pos (h0 : 0 < r x) : 0 < uu r x := inv_pos.2 (Real.sqrt_pos.2 h0)

lemma uu_deriv (hr : ContDiffAt ℝ ∞ r x) (h0 : 0 < r x) : HasFDerivAt (uu r) (uu r x • al r x) x := by
  have dr := (hr.differentiableAt (by simp)).hasFDerivAt
  have hs := Real.sqrt_pos.2 h0
  have k1 := (dr.sqrt h0.ne')
  have k2 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt x k1
  refine k2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, al_spec h0, uu]
  have : r x = √(r x) ^ 2 := (Real.sq_sqrt h0.le).symm
  set s := √(r x)
  rw [this]
  field_simp

lemma NN_eq (H0 : Cf0 h G f r x) : NN h r x = h x (sh h r x) (sh h r x) := by
  conv_rhs => rw [sh, shp_spec H0.hhp]
  rfl

lemma NN_nonneg (H0 : Cf0 h G f r x) : 0 ≤ NN h r x := by
  rw [NN_eq H0]
  by_cases h0 : sh h r x = 0
  · simp [h0]
  · exact (H0.hhp _ h0).le

lemma NN_deriv (H0 : Cf0 h G f r x) : ∃ L : E →L[ℝ] ℝ, HasFDerivAt (NN h r) L x ∧ 
    ∀ v, L v = 2 * TT h r x v (sh h r x) - al r x v * NN h r x - fderiv ℝ h x v (sh h r x) (sh h r x) := by
  have dal := ((al_smooth H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have dsh := ((sh_smooth H0.hh H0.hhp H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, dal.clm_apply dsh, fun v => ?_⟩
  have hs := H0.hhs.self_of_nhds
  have e1 : ∀ c, h x (sh h r x) c = al r x c := fun c => by rw [sh, shp_spec H0.hhp]
  have e2 : al r x (fderiv ℝ (sh h r) x v) = fderiv ℝ (al r) x v (sh h r x) - fderiv ℝ h x v (sh h r x) (sh h r x) := by
    rw [← e1, hs, sh_deriv H0]
  simp [e2, TT, NN, hs v, e1]
  ring

lemma al_sq {κ : ℝ} (hκ : 0 ≤ κ) (H0 : Cf0 h G f r x) (B : Bd κ h G f r x) : ‖al r x‖^2 ≤ κ^3 * NN h r x := by
  have h1 : al r x = h x (sh h r x) := by rw [sh, shp_spec H0.hhp]
  have h2 : ‖al r x‖ ≤ κ * ‖sh h r x‖ := by
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm (h x) _).trans (by gcongr; exact B.b1)
  have h3 := B.b2 (sh h r x)
  rw [← NN_eq H0] at h3
  calc _ ≤ (κ * ‖sh h r x‖)^2 := by gcongr
    _ = κ^2 * ‖sh h r x‖^2 := by ring
    _ ≤ κ^2 * (κ * NN h r x) := by gcongr
    _ = _ := by ring

lemma SS_deriv (hn : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ C : ℝ, 0 < C ∧ 
    ∀ (h G : E → Bi E) (f : E → E) (r : E → ℝ) (x : E), (∀ᶠ y in 𝓝 x, Cf0 h G f r y) → Bd κ h G f r x → 
      ∃ L : E →L[ℝ] ℝ, HasFDerivAt (SS h r) L x ∧ ‖L‖ ≤ C * SS h r x := by
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨C, hC, hT⟩ := TT_bound (E := E) hn hκ0
  refine ⟨(1 + 4 * C * κ + κ^3) * (1 + κ^3), by positivity, fun h G f r x H B => ?_⟩
  have H0 := H.self_of_nhds
  obtain ⟨L, hL, hLv⟩ := NN_deriv H0
  have hu := uu_pos H0.rp
  have hN := NN_nonneg H0
  have h1 := (uu_deriv H0.hr H0.rp).mul (hL.const_add 1)
  refine ⟨_, h1, ?_⟩
  set A := ‖al r x‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hA2 := al_sq hκ0 H0 B
  rw [← hA] at hA2
  have hs : ‖sh h r x‖ ≤ κ * A := shp_bound hκ0 H0.hhp B.b2 _
  have hA1 : A ≤ 1 + A^2 := by nlinarith [sq_nonneg (A-1)]
  have hm : 1 + A^2 ≤ (1 + κ^3) * (1 + NN h r x) := by nlinarith [pow_nonneg hκ0 3]
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold SS; positivity) fun v => ?_
  have e : (uu r x • L + (1 + NN h r x) • uu r x • al r x) v = 
      uu r x * (al r x v + 2 * TT h r x v (sh h r x) - fderiv ℝ h x v (sh h r x) (sh h r x)) := by
    simp [hLv]; ring
  rw [e, norm_mul, Real.norm_of_nonneg hu.le, SS]
  have b1 : |al r x v| ≤ A * ‖v‖ := (al r x).le_opNorm v
  have b2 : |TT h r x v (sh h r x)| ≤ C * (1 + A) * (‖v‖ * (κ * A)) := (hT h G f r x H B v _).trans (by gcongr)
  have b3 : |fderiv ℝ h x v (sh h r x) (sh h r x)| ≤ κ * ‖v‖ * (κ * A) * (κ * A) := by
    refine op2 (F := E) (K := E) (L := ℝ) (A := fderiv ℝ h x v) (κ := κ * ‖v‖) ?_ hs hs
    exact le_trans ((fderiv ℝ h x).le_opNorm v) (by gcongr; exact B.b3)
  have b4 : ‖al r x v + 2 * TT h r x v (sh h r x) - fderiv ℝ h x v (sh h r x) (sh h r x)‖ ≤ 
      (1 + 4 * C * κ + κ^3) * (1 + A^2) * ‖v‖ := by
    have hv := norm_nonneg v
    have c1 : A * ‖v‖ ≤ (1 + A^2) * ‖v‖ := by gcongr
    have c2 : (1 + A) * A ≤ 2 * (1 + A^2) := by nlinarith [sq_nonneg (A-1)]
    have c3 : C * (1 + A) * (‖v‖ * (κ * A)) ≤ 2 * C * κ * (1 + A^2) * ‖v‖ := by
      calc _ = C * κ * ‖v‖ * ((1 + A) * A) := by ring
        _ ≤ C * κ * ‖v‖ * (2 * (1 + A^2)) := by gcongr
        _ = _ := by ring
    have c4 : κ * ‖v‖ * (κ * A) * (κ * A) ≤ κ^3 * (1 + A^2) * ‖v‖ := by
      calc _ = κ^3 * ‖v‖ * A^2 := by ring
        _ ≤ κ^3 * ‖v‖ * (1 + A^2) := by gcongr; linarith
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    rw [abs_le] at *
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  calc _ ≤ uu r x * ((1 + 4 * C * κ + κ^3) * (1 + A^2) * ‖v‖) := by gcongr
    _ ≤ uu r x * ((1 + 4 * C * κ + κ^3) * ((1 + κ^3) * (1 + NN h r x)) * ‖v‖) := by gcongr
    _ = _ := by ring

end
end OMA.P461467

end ModD5

section ModD6

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma second_along (H0 : Cf0 h G f r x) (v : E) : ∃ L : E →L[ℝ] ℝ, 
    HasFDerivAt (fun x => uu r x * al r x v) L x ∧ L v = uu r x * (TT h r x v v + (1/2) * NN h r x * h x v v) := by
  have dal := ((al_smooth H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, (uu_deriv H0.hr H0.rp).mul (dal.clm_apply (hasFDerivAt_const v x)), ?_⟩
  simp [TT, NN]
  ring

set_option maxHeartbeats 4000000 in
lemma harnack1 (hn : 3 ≤ Module.finrank ℝ E) {κ c R K : ℝ} (hκ : 1 ≤ κ) (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) : 
    ∃ K' : ℝ, ∀ (h G : E → Bi E) (f : E → E) (r : E → ℝ) (z : E), 
      (∀ x ∈ ball z R, (∀ᶠ y in 𝓝 x, Cf0 h G f r y) ∧ Bd κ h G f r x ∧ c ≤ uu r x) → uu r z ≤ K → SS h r z ≤ K' := by
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨CT, hCT, hT⟩ := TT_bound (E := E) hn hκ0
  obtain ⟨CS, hCS, hS⟩ := SS_deriv (E := E) hn hκ
  set L := √(2 * κ^3 * K * Real.exp (2 * CS * κ) / c) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = 2 * κ^3 * K * Real.exp (2 * CS * κ) / c := Real.sq_sqrt (by positivity)
  set U := K * Real.exp (2 * L * κ) with hU
  have hU0 : 0 < U := by positivity
  set Φ : ℝ → ℝ := fun ε => K * ((ε^2+1) * Real.exp (2 * CS * κ * ε) * (1 + 2 * κ^3 * ε) - 1) 
    + 2 * U * CT * κ * (ε^2 + L * ε) with hΦ
  have hΦc : ContinuousAt Φ 0 := by
    have : Continuous Φ := by fun_prop
    exact this.continuousAt
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have e1 : ∀ᶠ ε in 𝓝 (0:ℝ), Φ ε < c := hΦc.eventually (by rw [hΦ0]; exact Iio_mem_nhds hc)
  have e2 : ∀ᶠ ε in 𝓝 (0:ℝ), 2 * ε * κ < R := by
    have : ContinuousAt (fun ε : ℝ => 2 * ε * κ) 0 := by fun_prop
    exact this.eventually (by
      have h0 : (fun ε : ℝ => 2 * ε * κ) 0 = 0 := by simp
      rw [h0]; exact Iio_mem_nhds hR)
  obtain ⟨ε1, hε1, hall⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  set ε0 := min (ε1/2) 1 with hε0
  have hε00 : 0 < ε0 := by positivity
  refine ⟨K * (1 + 1/ε0^2), fun h G f r z H hz => ?_⟩
  obtain ⟨Hz, Bz, cz⟩ := H z (mem_ball_self hR)
  have Hz0 := Hz.self_of_nhds
  have hN0 := NN_nonneg Hz0
  have hu0 := uu_pos Hz0.rp
  by_contra hcon
  push_neg at hcon
  have hNbig : 1/ε0^2 < NN h r z := by
    by_contra hh
    push_neg at hh
    have : SS h r z ≤ K * (1 + 1/ε0^2) := by
      unfold SS; gcongr
    linarith
  have hNpos : 0 < NN h r z := lt_trans (by positivity) hNbig
  set ε := 1/√(NN h r z) with hε
  have hsN := Real.sqrt_pos.2 hNpos
  have hεpos : 0 < ε := by positivity
  have hN : NN h r z = 1/ε^2 := by
    rw [hε, div_pow, Real.sq_sqrt hN0]; simp
  have hεlt : ε < ε0 := by
    rw [hN] at hNbig
    have := (one_div_lt_one_div (by positivity) (by positivity)).1 hNbig
    exact lt_of_pow_lt_pow_left₀ 2 hε00.le this
  have hε1' : ε ≤ 1 := hεlt.le.trans (min_le_right _ _)
  obtain ⟨f1, f2⟩ := hall (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    have := min_le_left (ε1/2) 1
    linarith)
  set v := -(ε • sh h r z) with hv
  have hal : al r z v = - (1/ε) := by
    have : al r z (sh h r z) = 1/ε^2 := hN
    rw [hv, map_neg, map_smul, this, smul_eq_mul]
    field_simp
  have hvv : h z v v = 1 := by
    have : h z (sh h r z) (sh h r z) = 1/ε^2 := by rw [← NN_eq Hz0, hN]
    simp only [hv, map_neg, map_smul, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, this, smul_eq_mul, neg_neg]
    field_simp
  have hvn : ‖v‖^2 ≤ κ := by
    have := Bz.b2 v
    rwa [hvv, mul_one] at this
  have hvn1 : ‖v‖ ≤ κ := by
    have : ‖v‖^2 ≤ κ^2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hκ0 two_ne_zero).1 this
  set s := closedBall z (2 * ε * κ) with hs
  have hsR : s ⊆ ball z R := closedBall_subset_ball f2
  have hsc : Convex ℝ s := convex_closedBall _ _
  have hzs : z ∈ s := mem_closedBall_self (by positivity)
  have hxs : ∀ x ∈ s, ‖x - z‖ ≤ 2 * ε * κ := fun x hx => mem_closedBall_iff_norm.1 hx
  -- bounds on s
  have S1 : ∀ x ∈ s, SS h r x ≤ uu r z * (1 + 1/ε^2) * Real.exp (2 * CS * κ * ε) := by
    intro x hx
    choose! S' hS1 hS2 using fun (x : E) (hx : x ∈ s) => hS h G f r x (H x (hsR hx)).1 (H x (hsR hx)).2.1
    have hpos : ∀ x ∈ s, 0 < SS h r x := fun x hx => by
      have H0 := (H x (hsR hx)).1.self_of_nhds
      have := NN_nonneg H0
      have := uu_pos H0.rp
      unfold SS; positivity
    refine (gronwall hsc hS1 hpos hS2 hzs hx).trans ?_
    have h1 : SS h r z = uu r z * (1 + 1/ε^2) := by rw [SS, hN]
    rw [h1]
    have h2 : CS * ‖x - z‖ ≤ 2 * CS * κ * ε := by
      calc CS * ‖x - z‖ ≤ CS * (2 * ε * κ) := mul_le_mul_of_nonneg_left (hxs x hx) hCS.le
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
  have A1 : ∀ x ∈ s, ‖al r x‖ ≤ L/ε := by
    intro x hx
    obtain ⟨H1, B1, c1⟩ := H x (hsR hx)
    have H0 := H1.self_of_nhds
    have hNx := NN_nonneg H0
    have a1 := al_sq hκ0 H0 B1
    have a2 : c * NN h r x ≤ SS h r x := by
      unfold SS
      nlinarith
    have a3 : SS h r x ≤ K * (2/ε^2) * Real.exp (2 * CS * κ) := by
      refine (S1 x hx).trans ?_
      have : 1 + 1/ε^2 ≤ 2/ε^2 := by
        rw [show (2:ℝ)/ε^2 = 1/ε^2 + 1/ε^2 by ring]
        have : 1 ≤ 1/ε^2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          exact pow_le_one₀ hεpos.le hε1'
        linarith
      have h3 : 2 * CS * κ * ε ≤ 2 * CS * κ := mul_le_of_le_one_right (by positivity) hε1'
      exact mul_le_mul (mul_le_mul hz this (by positivity) hK.le) (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)
    have a4 : NN h r x ≤ K * (2/ε^2) * Real.exp (2 * CS * κ) / c := by
      rw [le_div_iff₀ hc]; linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    calc _ ≤ κ^3 * NN h r x := a1
      _ ≤ κ^3 * (K * (2/ε^2) * Real.exp (2 * CS * κ) / c) := by gcongr
      _ = L^2/ε^2 := by rw [hL2]; ring
      _ = (L/ε)^2 := (div_pow L ε 2).symm
  have U1 : ∀ x ∈ s, uu r x ≤ U := by
    intro x hx
    have h1 := gronwall (C := L/ε) hsc (fun x hx => uu_deriv (H x (hsR hx)).1.self_of_nhds.hr (H x (hsR hx)).1.self_of_nhds.rp)
      (fun x hx => uu_pos (H x (hsR hx)).1.self_of_nhds.rp) (fun x hx => by
        have := uu_pos (H x (hsR hx)).1.self_of_nhds.rp
        rw [norm_smul, Real.norm_of_nonneg this.le, mul_comm]
        gcongr
        exact A1 x hx) hzs hx
    refine h1.trans ?_
    rw [hU]
    have h2 : L/ε * ‖x - z‖ ≤ 2 * L * κ := by
      calc L/ε * ‖x - z‖ ≤ L/ε * (2 * ε * κ) := mul_le_mul_of_nonneg_left (hxs x hx) (by positivity)
        _ = _ := by field_simp
    exact mul_le_mul hz (Real.exp_le_exp.2 h2) (Real.exp_pos _).le hK.le
  have h1 : ∀ x ∈ s, h x v v ≤ 1 + 2 * κ^3 * ε := by
    intro x hx
    have := hsc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := h) (C := κ) 
      (fun x hx => ((H x (hsR hx)).1.self_of_nhds.hh.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) 
      (fun x hx => (H x (hsR hx)).2.1.b3) hzs hx
    have h2 : ‖(h x - h z) v v‖ ≤ (κ * ‖x - z‖) * ‖v‖ * ‖v‖ := op2 this le_rfl le_rfl
    have h3 := (le_abs_self _).trans h2
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, hvv] at h3
    have h4 : (κ * ‖x - z‖) * ‖v‖ * ‖v‖ ≤ (κ * (2 * ε * κ)) * κ := by
      rw [mul_assoc, ← sq]
      gcongr
      exact hxs x hx
    nlinarith
  -- along the ray
  have hγ : ∀ t ∈ Icc 0 (2 * ε), z + t • v ∈ s := by
    intro t ht
    rw [hs, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_mul ht.2 hvn1 (norm_nonneg _) (by positivity)
  have dγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  choose! L2 hL21 hL22 using fun (x : E) (hx : x ∈ s) => second_along (H x (hsR hx)).1.self_of_nhds v
  have hT2 := taylor2 (g := fun t => uu r (z + t • v)) (g' := fun t => uu r (z + t • v) * al r (z + t • v) v) 
    (g'' := fun t => L2 (z + t • v) v) (T := 2 * ε) 
    (B := U * (CT * (1 + L/ε) * κ) + (1/2) * (uu r z * (1 + 1/ε^2) * Real.exp (2 * CS * κ * ε)) * (1 + 2 * κ^3 * ε)) 
    (by positivity) (fun t ht => by
      have H0 := (H _ (hsR (hγ t ht))).1.self_of_nhds
      exact (uu_deriv H0.hr H0.rp).comp_hasDerivAt t (dγ t)) (fun t ht => 
      HasFDerivAt.comp_hasDerivAt (l := fun x => uu r x * al r x v) t (hL21 _ (hγ t ht)) (dγ t)) (fun t ht => by
      set x := z + t • v with hx
      have hxs := hγ t ht
      rw [← hx] at hxs
      obtain ⟨H1, B1, c1⟩ := H x (hsR hxs)
      have H0 := H1.self_of_nhds
      have hux := uu_pos H0.rp
      have hNx := NN_nonneg H0
      have hhp : 0 ≤ h x v v := by
        by_contra hh
        push_neg at hh
        have := B1.b2 v
        nlinarith [sq_nonneg ‖v‖]
      rw [hL22 x hxs, mul_add]
      have b1 : uu r x * TT h r x v v ≤ U * (CT * (1 + L/ε) * κ) := by
        have := (le_abs_self _).trans (hT h G f r x H1 B1 v v)
        calc _ ≤ uu r x * (CT * (1 + ‖al r x‖) * (‖v‖ * ‖v‖)) := by gcongr
          _ ≤ U * (CT * (1 + L/ε) * κ) := by
            rw [← sq]
            gcongr
            · exact U1 x hxs
            · exact A1 x hxs
      have b2 : uu r x * (1/2 * NN h r x * h x v v) ≤ 
          (1/2) * (uu r z * (1 + 1/ε^2) * Real.exp (2 * CS * κ * ε)) * (1 + 2 * κ^3 * ε) := by
        calc _ = (1/2) * (uu r x * NN h r x) * h x v v := by ring
          _ ≤ (1/2) * (SS h r x) * (1 + 2 * κ^3 * ε) := by
            have : uu r x * NN h r x ≤ SS h r x := by unfold SS; nlinarith
            have := h1 x hxs
            have : 0 ≤ SS h r x := by unfold SS; positivity
            gcongr
          _ ≤ _ := by
            have := S1 x hxs
            gcongr
      exact add_le_add b1 b2)
  simp only [zero_smul, add_zero, hal] at hT2
  have hend := (H _ (hsR (hγ (2 * ε) (right_mem_Icc.2 (by positivity))))).2.2
  have hfin : uu r z + uu r z * -(1/ε) * (2 * ε) + (U * (CT * (1 + L/ε) * κ) + (1/2) * (uu r z * (1 + 1/ε^2) * 
      Real.exp (2 * CS * κ * ε)) * (1 + 2 * κ^3 * ε)) / 2 * (2 * ε)^2 = 
      uu r z * ((ε^2+1) * Real.exp (2 * CS * κ * ε) * (1 + 2 * κ^3 * ε) - 1) + 2 * U * CT * κ * (ε^2 + L * ε) := by
    field_simp
    ring
  rw [hfin] at hT2
  have hpos : 0 ≤ (ε^2+1) * Real.exp (2 * CS * κ * ε) * (1 + 2 * κ^3 * ε) - 1 := by
    have a1 : 1 ≤ Real.exp (2 * CS * κ * ε) := Real.one_le_exp (by positivity)
    have a2 : 1 ≤ ε^2 + 1 := by nlinarith
    have a3 : 1 ≤ 1 + 2 * κ^3 * ε := by linarith [show 0 ≤ 2 * κ^3 * ε by positivity]
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a2 a1) a3
    linarith
  have : uu r z * ((ε^2+1) * Real.exp (2 * CS * κ * ε) * (1 + 2 * κ^3 * ε) - 1) ≤ 
      K * ((ε^2+1) * Real.exp (2 * CS * κ * ε) * (1 + 2 * κ^3 * ε) - 1) := by gcongr
  simp only [hΦ] at f1
  linarith

lemma harnack (hn : 3 ≤ Module.finrank ℝ E) {κ c R K : ℝ} (hκ : 1 ≤ κ) (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) : 
    ∃ K' : ℝ, ∀ (h G : E → Bi E) (f : E → E) (r : E → ℝ) (z : E), 
      (∀ x ∈ ball z (2*R), (∀ᶠ y in 𝓝 x, Cf0 h G f r y) ∧ Bd κ h G f r x ∧ c ≤ uu r x) → 
      ∀ x ∈ ball z R, uu r x ≤ K → ∀ y ∈ ball z R, SS h r y ≤ K' := by
  obtain ⟨CS, hCS, hS⟩ := SS_deriv (E := E) hn hκ
  obtain ⟨K1, hK1⟩ := harnack1 (E := E) hn hκ hc hR hK
  refine ⟨K1 * Real.exp (CS * (2 * R)), fun h G f r z H x hx hxK y hy => ?_⟩
  have hsub : ball z R ⊆ ball z (2*R) := ball_subset_ball (by linarith)
  have h1 := hK1 h G f r x (fun w hw => H w (by
    rw [mem_ball] at *
    linarith [dist_triangle w x z])) hxK
  choose! S' hS1 hS2 using fun (x : E) (hx : x ∈ ball z R) => hS h G f r x (H x (hsub hx)).1 (H x (hsub hx)).2.1
  have hpos : ∀ x ∈ ball z R, 0 < SS h r x := fun x hx => by
    have H0 := (H x (hsub hx)).1.self_of_nhds
    have := NN_nonneg H0
    have := uu_pos H0.rp
    unfold SS; positivity
  refine (gronwall (convex_ball z R) hS1 hpos hS2 hx hy).trans ?_
  have h2 : ‖y - x‖ ≤ 2 * R := by
    rw [mem_ball] at *
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x z]
  have h3 := (hpos x hx).le.trans h1
  gcongr

end
end OMA.P461467

end ModD6

section ModD7

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

abbrev XS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E × (E →L[ℝ] E) × (E →L[ℝ] ℝ) × ℝ
abbrev AS (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := 
  Bi E × (E →L[ℝ] Bi E) × (E →L[ℝ] E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)

def jt (h : E → Bi E) (x : E) : AS E := (h x, fderiv ℝ h x, Gam h x, fderiv ℝ (Gam h) x)
def st (f : E → E) (r : E → ℝ) (x : E) : XS E := (f x, fderiv ℝ f x, al r x, r x)

def XF (H : Bi E) (s : (E →L[ℝ] ℝ) →L[ℝ] E) (α : E →L[ℝ] ℝ) (a b : E) : E := H a b • s α - α a • b - α b • a

def QF (H : Bi E) (H' : E →L[ℝ] Bi E) (Γ : E →L[ℝ] E →L[ℝ] E) (Γ' : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) 
    (s : (E →L[ℝ] ℝ) →L[ℝ] E) (α : E →L[ℝ] ℝ) (d a b c : E) : ℝ :=
  H (Γ' d a b) c + H' d a b * α c - H a b * H' d (s α) c + H (Γ d (Γ a b) + Γ d (XF H s α a b) + XF H s α d (Γ a b)) c

def WF (g : Bi E) (Γ : E →L[ℝ] E →L[ℝ] E) (Γ' : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (Y : E →L[ℝ] E) (r : ℝ) (d a b c : E) : ℝ :=
  r⁻¹ * g (Γ' (Y d) (Y a) (Y b) - Γ' (Y a) (Y d) (Y b) + Γ (Y d) (Γ (Y a) (Y b)) - Γ (Y a) (Γ (Y d) (Y b))) (Y c)

def asm {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (F : E → K) : E →L[ℝ] K := 
  ∑ m, (innerSL ℝ (stdOrthonormalBasis ℝ E m)).smulRight (F (stdOrthonormalBasis ℝ E m))

lemma asm_eq {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] (L : E →L[ℝ] K) : asm (fun v => L v) = L := by
  ext v
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' v]
  simp [asm]

lemma asm_smooth {K P : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup P] [NormedSpace ℝ P] 
    {F : P → E → K} {p : P} (h : ∀ v, ContDiffAt ℝ ∞ (fun q => F q v) p) : ContDiffAt ℝ ∞ (fun q => asm (F q)) p := by
  unfold asm
  refine ContDiffAt.sum fun m _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ E K (innerSL ℝ (stdOrthonormalBasis ℝ E m))).contDiff.contDiffAt).comp p 
    (h (stdOrthonormalBasis ℝ E m))

def SF (G : E → Bi E) (p : AS E × XS E) : E →L[ℝ] XS E :=
  let H := p.1.1
  let H' := p.1.2.1
  let Γ := p.1.2.2.1
  let Γ' := p.1.2.2.2
  let y := p.2.1
  let Y := p.2.2.1
  let α := p.2.2.2.1
  let r := p.2.2.2.2
  let s := shp H
  Y.prod ((asm fun a => asm fun b => Y (Γ a b + XF H s α a b) - Gam G y (Y a) (Y b)).prod 
    ((asm fun a => asm fun b => Tsol H (fun d a b c => WF (G y) (Gam G y) (fderiv ℝ (Gam G) y) Y r d a b c - 
      (QF H H' Γ Γ' s α d a b c - QF H H' Γ Γ' s α a d b c)) a b - α a * α b + (1/2) * α (s α) * H a b).prod 
    ((-2 * r) • α)))

lemma prod_smooth {K L P : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {A : P → E →L[ℝ] K} {B : P → E →L[ℝ] L} {p : P} (hA : ContDiffAt ℝ ∞ A p)
    (hB : ContDiffAt ℝ ∞ B p) : ContDiffAt ℝ ∞ (fun q => (A q).prod (B q)) p :=
  ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := K) (G := L) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt).comp p
    (hA.prodMk hB)

section smooth
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

lemma QF_smooth {H : P → Bi E} {H' : P → E →L[ℝ] Bi E} {Γ : P → E →L[ℝ] E →L[ℝ] E} {Γ' : P → E →L[ℝ] E →L[ℝ] E →L[ℝ] E}
    {s : P → (E →L[ℝ] ℝ) →L[ℝ] E} {α : P → E →L[ℝ] ℝ} {d a b c : P → E} (h1 : ContDiffAt ℝ ∞ H p) (h2 : ContDiffAt ℝ ∞ H' p)
    (h3 : ContDiffAt ℝ ∞ Γ p) (h4 : ContDiffAt ℝ ∞ Γ' p) (h5 : ContDiffAt ℝ ∞ s p) (h6 : ContDiffAt ℝ ∞ α p) 
    (hd : ContDiffAt ℝ ∞ d p) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p) : 
    ContDiffAt ℝ ∞ (fun q => QF (H q) (H' q) (Γ q) (Γ' q) (s q) (α q) (d q) (a q) (b q) (c q)) p := by
  unfold QF XF
  fun_prop

lemma WF_smooth {g : P → Bi E} {Γ : P → E →L[ℝ] E →L[ℝ] E} {Γ' : P → E →L[ℝ] E →L[ℝ] E →L[ℝ] E}
    {Y : P → E →L[ℝ] E} {r : P → ℝ} {d a b c : P → E} (h1 : ContDiffAt ℝ ∞ g p) 
    (h3 : ContDiffAt ℝ ∞ Γ p) (h4 : ContDiffAt ℝ ∞ Γ' p) (h5 : ContDiffAt ℝ ∞ Y p) (h6 : ContDiffAt ℝ ∞ r p) (h0 : r p ≠ 0)
    (hd : ContDiffAt ℝ ∞ d p) (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p) : 
    ContDiffAt ℝ ∞ (fun q => WF (g q) (Γ q) (Γ' q) (Y q) (r q) (d q) (a q) (b q) (c q)) p := by
  unfold WF
  refine (h6.inv h0).mul ?_
  fun_prop

lemma Tsol_smooth {H : P → Bi E} {R : P → E → E → E → E → ℝ} (h1 : ContDiffAt ℝ ∞ H p) (hp : Pos (H p)) 
    (hR : ∀ d a b c : P → E, ContDiffAt ℝ ∞ d p → ContDiffAt ℝ ∞ a p → ContDiffAt ℝ ∞ b p → ContDiffAt ℝ ∞ c p → 
      ContDiffAt ℝ ∞ (fun q => R q (d q) (a q) (b q) (c q)) p) (a b : E) : ContDiffAt ℝ ∞ (fun q => Tsol (H q) (R q) a b) p := by
  have hs : ContDiffAt ℝ ∞ (fun q => shp (H q)) p := (shp_smooth hp).comp p h1
  have hw : ∀ m, ContDiffAt ℝ ∞ (fun q => ww (H q) m) p := fun m => hs.clm_apply contDiffAt_const
  unfold Tsol
  refine contDiffAt_const.mul (ContDiffAt.sub ?_ (ContDiffAt.mul ?_ ?_))
  · exact ContDiffAt.sum fun m _ => hR _ _ _ _ (hw m) contDiffAt_const contDiffAt_const contDiffAt_const
  · exact ((h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).div_const _
  · exact ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ => hR _ _ _ _ (hw m) (hw l) contDiffAt_const contDiffAt_const

end smooth

lemma SF_smooth {p : AS E × XS E} (hp : Pos p.1.1) (hG : ContDiffAt ℝ ∞ G p.2.1) (hGp : Pos (G p.2.1)) (hr : p.2.2.2.2 ≠ 0) : 
    ContDiffAt ℝ ∞ (SF G) p := by
  have a1 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.1.1) p := by fun_prop
  have a2 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.1.2.1) p := by fun_prop
  have a3 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.1.2.2.1) p := by fun_prop
  have a4 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.1.2.2.2) p := by fun_prop
  have b1 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.2.1) p := by fun_prop
  have b2 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.2.2.1) p := by fun_prop
  have b3 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.2.2.2.1) p := by fun_prop
  have b4 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => q.2.2.2.2) p := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun q : AS E × XS E => shp q.1.1) p := (shp_smooth hp).comp p a1
  have g1 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => G q.2.1) p := hG.comp p b1
  have hΓ := Gam_smooth hGp hG
  have g2 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => Gam G q.2.1) p := 
    ContDiffAt.comp (g := Gam G) (f := fun q : AS E × XS E => q.2.1) p hΓ b1
  have hΓ' : ContDiffAt ℝ ∞ (fderiv ℝ (Gam G)) p.2.1 := hΓ.fderiv_right (by simp)
  have g3 : ContDiffAt ℝ ∞ (fun q : AS E × XS E => fderiv ℝ (Gam G) q.2.1) p := 
    ContDiffAt.comp (g := fderiv ℝ (Gam G)) (f := fun q : AS E × XS E => q.2.1) p hΓ' b1
  unfold SF
  refine prod_smooth b2 (prod_smooth ?_ (prod_smooth ?_ ?_))
  · refine asm_smooth fun a => asm_smooth fun b => ?_
    unfold XF
    refine ContDiffAt.sub ?_ ((g2.clm_apply (b2.clm_apply contDiffAt_const)).clm_apply (b2.clm_apply contDiffAt_const))
    refine b2.clm_apply ?_
    refine ((a3.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add ((ContDiffAt.sub ?_ ?_).sub ?_)
    · exact ((a1.clm_apply contDiffAt_const).clm_apply contDiffAt_const).smul (hs.clm_apply b3)
    · exact (b3.clm_apply contDiffAt_const).smul contDiffAt_const
    · exact (b3.clm_apply contDiffAt_const).smul contDiffAt_const
  · refine asm_smooth fun a => asm_smooth fun b => ?_
    refine ContDiffAt.add (ContDiffAt.sub ?_ ((b3.clm_apply contDiffAt_const).mul (b3.clm_apply contDiffAt_const))) ?_
    · refine Tsol_smooth a1 hp (fun d a b c hd ha hb hc => ?_) a b
      exact (WF_smooth g1 g2 g3 b2 b4 hr hd ha hb hc).sub ((QF_smooth a1 a2 a3 a4 hs b3 hd ha hb hc).sub 
        (QF_smooth a1 a2 a3 a4 hs b3 ha hd hb hc))
    · exact (contDiffAt_const.mul (b3.clm_apply (hs.clm_apply b3))).mul ((a1.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  · exact (contDiffAt_const.mul b4).smul b3

lemma st_deriv (hn : 3 ≤ Module.finrank ℝ E) (H : ∀ᶠ y in 𝓝 x, Cf0 h G f r y) : 
    HasFDerivAt (st f r) (SF G (jt h x, st f r x)) x := by
  have H0 := H.self_of_nhds
  have d1 := (H0.hf.differentiableAt (by simp)).hasFDerivAt
  have hf1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := H0.hf.fderiv_right (by simp)
  have d2 := (hf1.differentiableAt (by simp)).hasFDerivAt
  have d3 := ((al_smooth H0.hr H0.rp).differentiableAt (by simp)).hasFDerivAt
  have d4 := (H0.hr.differentiableAt (by simp)).hasFDerivAt
  refine (d1.prodMk (d2.prodMk (d3.prodMk d4))).congr_fderiv ?_
  unfold SF
  congr 1
  congr 1
  · rw [← asm_eq (fderiv ℝ (fderiv ℝ f) x)]
    congr 1
    funext a
    rw [← asm_eq (fderiv ℝ (fderiv ℝ f) x a)]
    congr 1
    funext b
    rw [second_deriv H]
    congr 2
    simp only [XX, XF, jt, st, sh]
    abel
  congr 1
  · rw [← asm_eq (fderiv ℝ (al r) x)]
    congr 1
    funext a
    rw [← asm_eq (fderiv ℝ (al r) x a)]
    congr 1
    funext b
    have h1 := TT_eq hn H a b
    have h2 : fderiv ℝ (al r) x a b = TT h r x a b - al r x a * al r x b + (1/2) * al r x (sh h r x) * h x a b := by
      rw [TT]; ring
    rw [h2, h1]
    rfl
  · ext v
    simp only [st, ContinuousLinearMap.smul_apply, smul_eq_mul, al_spec H0.rp]

end
end OMA.P461467

end ModD7

section ModD8

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma bdd_of_ultra {α Y : Type} [NormedAddCommGroup Y] {F : Filter α} {g : α → Y} 
    (h : ∀ U : Ultrafilter α, (U : Filter α) ≤ F → ∃ y, Tendsto g U (𝓝 y)) : ∃ C : ℝ, ∀ᶠ p in F, ‖g p‖ ≤ C := by
  by_contra hc
  push Not at hc
  have hne : (F ⊓ comap (fun p => ‖g p‖) atTop).NeBot := by
    rw [neBot_iff]
    intro h0
    obtain ⟨s, hs, t, ht, hst⟩ := (Filter.inf_eq_bot_iff).1 h0
    obtain ⟨u, hu, hut⟩ := mem_comap.1 ht
    obtain ⟨C, hC⟩ := mem_atTop_sets.1 hu
    apply hc C
    filter_upwards [hs] with p hp hlt
    have : p ∈ s ∩ t := ⟨hp, hut (hC _ hlt.le)⟩
    rw [hst] at this
    exact this
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (F ⊓ comap (fun p => ‖g p‖) atTop)
  obtain ⟨y, hy⟩ := h U (hU.trans inf_le_left)
  have h1 : Tendsto (fun p => ‖g p‖) U atTop := tendsto_comap.mono_left (hU.trans inf_le_right)
  exact not_tendsto_nhds_of_tendsto_atTop h1 _ hy.norm

lemma boot_JC {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] [l.NeBot]
    {W : Set E} (hW : IsOpen W) {a : ι → E → A} {a0 : E → A} {Ξ : ι → E → X} {Ξ0 : E → X} {S : A × X → E →L[ℝ] X}
    (ha : ∀ z ∈ W, ∀ k, JC l k a a0 z) (h0 : ∀ z ∈ W, JC l 0 Ξ Ξ0 z)
    (hd : ∀ z ∈ W, ∀ᶠ p in l ×ˢ 𝓝 z, HasFDerivAt (Ξ p.1) (S (a p.1 p.2, Ξ p.1 p.2)) p.2)
    (hS : ∀ z ∈ W, ContDiffAt ℝ ∞ S (a0 z, Ξ0 z)) (k : ℕ) : ∀ z ∈ W, JC l k Ξ Ξ0 z := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro z hz
    refine (JC.succ_of (D := fun z => S (a0 z, Ξ0 z)) hW h0 (fun z hz => (hd z hz).mono fun p hp => hp.differentiableAt) 
      (fun z hz => ?_) z hz).1
    have h1 : JC l k (fun i x => S (a i x, Ξ i x)) (fun x => S (a0 x, Ξ0 x)) z :=
      JC.comp_left (g := S) (f0 := fun x => (a0 x, Ξ0 x)) ((hS z hz).of_le (by exact_mod_cast le_top)) ((ha z hz k).prodMk (ih z hz))
    exact h1.congr ((hd z hz).mono fun p hp => hp.fderiv.symm) (Eventually.of_forall fun _ => rfl)

lemma jt_JC {h : ι → E → Bi E} {h0 : E → Bi E} {z : E} (hp : Pos (h0 z)) (hh : ∀ k, JC l k h h0 z) (k : ℕ) : 
    JC l k (fun i => jt (h i)) (jt h0) z := 
  (hh k).prodMk ((JC.fd hh k).prodMk ((Gam_JC hp hh k).prodMk (JC.fd (Gam_JC hp hh) k)))

lemma Y_bound {κ : ℝ} (hκ : 0 ≤ κ) (H0 : Cf0 h G f r x) (h1 : ‖h x‖ ≤ κ) (h2 : ∀ v, ‖v‖^2 ≤ κ * G (f x) v v) (v : E) : 
    ‖fderiv ℝ f x v‖ ≤ κ * √(r x) * ‖v‖ := by
  have hr := H0.rp.le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h3 : h x v v ≤ κ * ‖v‖ * ‖v‖ := (le_abs_self _).trans (op2 h1 le_rfl le_rfl)
  calc _ ≤ κ * G (f x) (fderiv ℝ f x v) (fderiv ℝ f x v) := h2 _
    _ = κ * (r x * h x v v) := by rw [H0.cf]
    _ ≤ κ * (r x * (κ * ‖v‖ * ‖v‖)) := by gcongr
    _ = (κ * √(r x) * ‖v‖)^2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hr]; ring

lemma WW_bound {κ L : ℝ} (hκ : 0 ≤ κ) (H0 : Cf0 h G f r x) (h1 : ‖h x‖ ≤ κ) (h2 : ∀ v, ‖v‖^2 ≤ κ * G (f x) v v)
    (h3 : ‖G (f x)‖ ≤ κ) (h4 : ‖Gam G (f x)‖ ≤ κ) (h5 : ‖fderiv ℝ (Gam G) (f x)‖ ≤ κ) (hL : r x ≤ L) (d a b c : E) : 
    |WW h G f r x d a b c| ≤ (κ * (2 * κ + 2 * κ^2) * κ^4 * L) * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖) := by
  have hr := H0.rp
  set m := κ * √(r x) with hm
  have hm0 : 0 ≤ m := by positivity
  have hY : ∀ v, ‖fderiv ℝ f x v‖ ≤ m * ‖v‖ := fun v => Y_bound hκ H0 h1 h2 v
  have hR : ∀ v w y : E, ‖RG (Gam G) (f x) v w y‖ ≤ (2 * κ + 2 * κ^2) * (‖v‖ * ‖w‖ * ‖y‖) := by
    intro v w y
    have e1 : ∀ v w y : E, ‖fderiv ℝ (Gam G) (f x) v w y‖ ≤ κ * ‖v‖ * ‖w‖ * ‖y‖ := by
      intro v w y
      refine op2 (F := E) (K := E) (L := E) (A := fderiv ℝ (Gam G) (f x) v) (κ := κ * ‖v‖) ?_ le_rfl le_rfl
      exact le_trans ((fderiv ℝ (Gam G) (f x)).le_opNorm v) (by gcongr)
    have e2 : ∀ v w y : E, ‖Gam G (f x) v (Gam G (f x) w y)‖ ≤ κ * ‖v‖ * (κ * ‖w‖ * ‖y‖) := fun v w y => 
      op2 h4 le_rfl (op2 h4 le_rfl le_rfl)
    unfold RG
    calc _ ≤ ‖fderiv ℝ (Gam G) (f x) v w y‖ + ‖fderiv ℝ (Gam G) (f x) w v y‖ + ‖Gam G (f x) v (Gam G (f x) w y)‖ 
          + ‖Gam G (f x) w (Gam G (f x) v y)‖ := 
          norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ κ * ‖v‖ * ‖w‖ * ‖y‖ + κ * ‖w‖ * ‖v‖ * ‖y‖ + κ * ‖v‖ * (κ * ‖w‖ * ‖y‖) + κ * ‖w‖ * (κ * ‖v‖ * ‖y‖) := 
          add_le_add (add_le_add (add_le_add (e1 _ _ _) (e1 _ _ _)) (e2 _ _ _)) (e2 _ _ _)
      _ = _ := by ring
  have h6 : ‖G (f x) (RG (Gam G) (f x) (fderiv ℝ f x d) (fderiv ℝ f x a) (fderiv ℝ f x b)) (fderiv ℝ f x c)‖ ≤ 
      κ * ((2 * κ + 2 * κ^2) * ((m * ‖d‖) * (m * ‖a‖) * (m * ‖b‖))) * (m * ‖c‖) := by
    refine op2 h3 ((hR _ _ _).trans ?_) (hY c)
    have := hY d
    have := hY a
    have := hY b
    gcongr
  rw [WW, abs_mul, abs_of_pos (inv_pos.2 hr)]
  have hm4 : m^4 = κ^4 * r x ^ 2 := by
    rw [hm, mul_pow, show √(r x) ^ 4 = (√(r x) ^ 2)^2 by ring, Real.sq_sqrt hr.le]
  calc _ ≤ (r x)⁻¹ * (κ * ((2 * κ + 2 * κ^2) * ((m * ‖d‖) * (m * ‖a‖) * (m * ‖b‖))) * (m * ‖c‖)) := by gcongr; exact h6
    _ = (r x)⁻¹ * (κ * (2 * κ + 2 * κ^2) * m^4) * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖) := by ring
    _ = (κ * (2 * κ + 2 * κ^2) * κ^4 * r x) * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖) := by rw [hm4]; field_simp
    _ ≤ _ := by gcongr

lemma ev_bdd {α Y : Type} [NormedAddCommGroup Y] {F : Filter α} {g : α → Y} {y : Y} (h : Tendsto g F (𝓝 y)) : 
    ∀ᶠ p in F, ‖g p‖ ≤ ‖y‖ + 1 := by
  filter_upwards [h.norm.eventually (Iio_mem_nhds (lt_add_one ‖y‖))] with p hp using le_of_lt hp

lemma ev_Cf0 [Nontrivial E] {h : ι → E → Bi E} {h0 : E → Bi E} {f : ι → E → E} {f0 : E → E} {ρ : ι → E → ℝ} {z0 : E}
    (g1 : ∀ᶠ y in 𝓝 (f0 z0), ContDiffAt ℝ ∞ G y) (g2 : ∀ᶠ y in 𝓝 (f0 z0), ∀ v w, G y v w = G y w v) 
    (g3 : Pos (G (f0 z0))) (h1 : JC l 0 h h0 z0) (h2 : ∀ᶠ p in l ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (h p.1) p.2)
    (h3 : ∀ᶠ p in l ×ˢ 𝓝 z0, ∀ v w, h p.1 p.2 v w = h p.1 p.2 w v) (h4 : Pos (h0 z0)) (f1 : JC l 0 f f0 z0)
    (f2 : ∀ᶠ p in l ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (f p.1) p.2) (r1 : ∀ᶠ p in l ×ˢ 𝓝 z0, 0 < ρ p.1 p.2)
    (c1 : ∀ᶠ p in l ×ˢ 𝓝 z0, ∀ v w, G (f p.1 p.2) (fderiv ℝ (f p.1) p.2 v)
      (fderiv ℝ (f p.1) p.2 w) = ρ p.1 p.2 ^ 2 * h p.1 p.2 v w) :
    ∀ᶠ p in l ×ˢ 𝓝 z0, Cf0 (h p.1) G (f p.1) (fun x => ρ p.1 x ^ 2) p.2 := by
  have f1' : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z0) (𝓝 (f0 z0)) := f1
  have h1' : Tendsto (fun p : ι × E => h p.1 p.2) (l ×ˢ 𝓝 z0) (𝓝 (h0 z0)) := h1
  have pos_ev : ∀ {b0 : Bi E}, Pos b0 → ∀ᶠ b in 𝓝 b0, Pos b := by
    intro b0 hp
    obtain ⟨c0, hc0, hc⟩ := pos_nhds b0 hp
    filter_upwards [hc] with y hy v hv
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hy v)
  obtain ⟨e, he⟩ := exists_ne (0:E)
  have G0 := g1.self_of_nhds
  have hhp := h1'.eventually (pos_ev h4)
  have hGp := f1'.eventually (G0.continuousAt.eventually (pos_ev g3))
  filter_upwards [h2, f1'.eventually g1, f2, ev_ev h3, f1'.eventually g2.eventually_nhds, hhp, hGp, r1, ev_ev c1, ev_ev hhp] 
    with p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine ⟨a1, a2, a3, ?_, a4, a5, a6, a7, by positivity, a9.self_of_nhds⟩
  have hY : ContDiffAt ℝ ∞ (fderiv ℝ (f p.1)) p.2 := a3.fderiv_right (by simp)
  have hGf : ContDiffAt ℝ ∞ (fun x => G (f p.1 x)) p.2 := a2.comp p.2 a3
  have k1 : ContDiffAt ℝ ∞ (fun x => G (f p.1 x) (fderiv ℝ (f p.1) x e) (fderiv ℝ (f p.1) x e) / h p.1 x e e) p.2 := by
    refine ContDiffAt.div ?_ ((a1.clm_apply contDiffAt_const).clm_apply contDiffAt_const) (a6 e he).ne'
    exact (hGf.clm_apply (hY.clm_apply contDiffAt_const)).clm_apply (hY.clm_apply contDiffAt_const)
  refine k1.congr_of_eventuallyEq ?_
  filter_upwards [a9, a10] with y hy hy2
  rw [hy, mul_div_cancel_right₀ _ (hy2 e he).ne']

lemma JC_bdd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {f : ι → E → Y} {f0 : E → Y} {z : E} (h : JC l k f f0 z) : 
    ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z, ‖f p.1 p.2‖ ≤ C := ⟨_, ev_bdd h.tendsto⟩

lemma Gam_bdd {h : ι → E → Bi E} {h0 : E → Bi E} {z : E} (hp : Pos (h0 z)) (hh : ∀ k, JC l k h h0 z) :
    ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z, ‖Gam (h p.1) p.2‖ ≤ C := JC_bdd (Gam_JC hp hh 0)

lemma dGam_bdd {h : ι → E → Bi E} {h0 : E → Bi E} {z : E} (hp : Pos (h0 z)) (hh : ∀ k, JC l k h h0 z) :
    ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z, ‖fderiv ℝ (Gam (h p.1)) p.2‖ ≤ C := JC_bdd (JC.fd (Gam_JC hp hh) 0)

lemma ev_Bd {h : ι → E → Bi E} {h0 : E → Bi E} {f : ι → E → E} {f0 : E → E} {r : ι → E → ℝ} {z0 : E} {L : ℝ}
    (hL : 0 ≤ L) (g1 : ContDiffAt ℝ ∞ G (f0 z0)) (g3 : Pos (G (f0 z0))) (h1 : ∀ k, JC l k h h0 z0) 
    (h4 : Pos (h0 z0)) (f1 : JC l 0 f f0 z0) (r1 : ∀ᶠ p in l ×ˢ 𝓝 z0, r p.1 p.2 ≤ L)
    (c1 : ∀ᶠ p in l ×ˢ 𝓝 z0, Cf0 (h p.1) G (f p.1) (r p.1) p.2) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ᶠ p in l ×ˢ 𝓝 z0, Bd κ (h p.1) G (f p.1) (r p.1) p.2 ∧ ∀ v, ‖fderiv ℝ (f p.1) p.2 v‖ ≤ κ * ‖v‖ := by
  have f1' : Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 z0) (𝓝 (f0 z0)) := f1
  have t1 : Tendsto (fun p : ι × E => h p.1 p.2) (l ×ˢ 𝓝 z0) (𝓝 (h0 z0)) := h1 0
  have hΓ := Gam_smooth g3 g1
  have hΓ' : ContDiffAt ℝ ∞ (fderiv ℝ (Gam G)) (f0 z0) := hΓ.fderiv_right (by simp)
  obtain ⟨k1, a1⟩ : ∃ k : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z0, ‖h p.1 p.2‖ ≤ k := ⟨_, ev_bdd t1⟩
  obtain ⟨k2, a2⟩ : ∃ k : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z0, ‖fderiv ℝ (h p.1) p.2‖ ≤ k := ⟨_, ev_bdd (JC.fd h1 0).tendsto⟩
  obtain ⟨k3, a3⟩ := Gam_bdd h4 h1
  obtain ⟨k4, a4⟩ := dGam_bdd h4 h1
  obtain ⟨k5, a5⟩ : ∃ k : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z0, ‖G (f p.1 p.2)‖ ≤ k := ⟨_, ev_bdd (g1.continuousAt.tendsto.comp f1')⟩
  obtain ⟨k6, a6⟩ : ∃ k : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z0, ‖Gam G (f p.1 p.2)‖ ≤ k := ⟨_, ev_bdd (hΓ.continuousAt.tendsto.comp f1')⟩
  obtain ⟨k7, a7⟩ : ∃ k : ℝ, ∀ᶠ p in l ×ˢ 𝓝 z0, ‖fderiv ℝ (Gam G) (f p.1 p.2)‖ ≤ k := 
    ⟨_, ev_bdd (hΓ'.continuousAt.tendsto.comp f1')⟩
  obtain ⟨c0, hc0, hc⟩ := pos_nhds (h0 z0) h4
  obtain ⟨c2, hc2, hc'⟩ := pos_nhds (G (f0 z0)) g3
  have a8 := t1.eventually hc
  have a9 := (g1.continuousAt.tendsto.comp f1').eventually hc'
  clear hc hc' hΓ hΓ' t1 f1' f1 h1
  obtain ⟨κ1, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ : ∃ κ1 : ℝ, 1 ≤ κ1 ∧ k1 ≤ κ1 ∧ k2 ≤ κ1 ∧ k3 ≤ κ1 ∧ k4 ≤ κ1 ∧ 
      k5 ≤ κ1 ∧ k6 ≤ κ1 ∧ k7 ≤ κ1 ∧ 1/c0 ≤ κ1 ∧ 1/c2 ≤ κ1 := by
    refine ⟨1 + |k1| + |k2| + |k3| + |k4| + |k5| + |k6| + |k7| + |1/c0| + |1/c2|, ?_⟩
    have := abs_nonneg k1; have := abs_nonneg k2; have := abs_nonneg k3; have := abs_nonneg k4
    have := abs_nonneg k5; have := abs_nonneg k6; have := abs_nonneg k7; have := abs_nonneg (1/c0); have := abs_nonneg (1/c2)
    have := le_abs_self k1; have := le_abs_self k2; have := le_abs_self k3; have := le_abs_self k4
    have := le_abs_self k5; have := le_abs_self k6; have := le_abs_self k7; have := le_abs_self (1/c0); have := le_abs_self (1/c2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hκ10 : 0 ≤ κ1 := zero_le_one.trans m0
  obtain ⟨q, hq⟩ : ∃ q, q = κ1 * (2 * κ1 + 2 * κ1^2) * κ1^4 * L := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = κ1 * √L := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hκκ : κ1 ≤ κ1 + q + s := by linarith
  have conv : ∀ {b : Bi E} {c κ : ℝ}, 0 < c → 1/c ≤ κ → (∀ v, c * ‖v‖^2 ≤ b v v) → ∀ v, ‖v‖^2 ≤ κ * b v v := by
    intro b c κ hc hκ hb v
    have h1 := hb v
    have h2 : 0 ≤ b v v := le_trans (by positivity) h1
    calc ‖v‖^2 = 1/c * (c * ‖v‖^2) := by field_simp
      _ ≤ 1/c * b v v := by gcongr
      _ ≤ κ * b v v := by gcongr
  refine ⟨κ1 + q + s, m0.trans hκκ, ?_⟩
  filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9, r1, c1] with p a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 H0
  have cG : ∀ v, ‖v‖^2 ≤ κ1 * G (f p.1 p.2) v v := conv hc2 m9 a9
  constructor
  · refine ⟨a1.trans (m1.trans hκκ), conv hc0 (m8.trans hκκ) a8, a2.trans (m2.trans hκκ), a3.trans (m3.trans hκκ), 
      a4.trans (m4.trans hκκ), fun d a b c => ?_⟩
    refine (WW_bound hκ10 H0 (a1.trans m1) cG (a5.trans m5) (a6.trans m6) (a7.trans m7) a10 d a b c).trans ?_
    rw [← hq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hκ10, hs0]) (by positivity)
  · intro v
    refine (Y_bound hκ10 H0 (a1.trans m1) cG v).trans ?_
    have h5 : κ1 * √(r p.1 p.2) ≤ κ1 * √L := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a10) hκ10
    refine mul_le_mul_of_nonneg_right (h5.trans ?_) (norm_nonneg v)
    rw [← hs]
    linarith only [hκ10, hq0]

end
end OMA.P461467

end ModD8

section ModD9

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467
noncomputable section
variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E}

lemma ev_on {P : ι × E → Prop} {W : Set E} {z : E} (h : ∀ᶠ i in l, ∀ x ∈ W, P (i, x)) (hW : W ∈ 𝓝 z) : 
    ∀ᶠ p in l ×ˢ 𝓝 z, P p :=
  eventually_prod_iff.2 ⟨_, h, _, hW, fun hx _ hy => hx _ hy⟩

lemma ultra_lim {α Y : Type} [NormedAddCommGroup Y] [ProperSpace Y] (U : Ultrafilter α) {g : α → Y} {C : ℝ} 
    (h : ∀ᶠ p in (U : Filter α), ‖g p‖ ≤ C) : ∃ y, Tendsto g U (𝓝 y) := by
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0:Y) C).ultrafilter_le_nhds (U.map g) (by
    rw [le_principal_iff]
    exact h.mono fun p hp => by simpa using hp)
  exact ⟨y, hy⟩

/-- the bounded case: bootstrap on an open set -/
lemma lnf_boot (hn : 3 ≤ Module.finrank ℝ E) (V : Ultrafilter ι) {W : Set E} (hW : IsOpen W)
    {h : ι → E → Bi E} {h0 : E → Bi E} {f : ι → E → E} {f0 : E → E} {r : ι → E → ℝ} {A m : ℝ} (hm : 0 < m)
    (h1 : ∀ z ∈ W, ∀ k, JC (V : Filter ι) k h h0 z) (h4 : ∀ z ∈ W, Pos (h0 z)) (f1 : ∀ z ∈ W, JC (V : Filter ι) 0 f f0 z)
    (g1 : ∀ z ∈ W, ContDiffAt ℝ ∞ G (f0 z)) (g3 : ∀ z ∈ W, Pos (G (f0 z)))
    (H : ∀ᶠ i in (V : Filter ι), ∀ x ∈ W, Cf0 (h i) G (f i) (r i) x)
    (B : ∀ᶠ i in (V : Filter ι), ∀ x ∈ W, ‖fderiv ℝ (f i) x‖ ≤ A ∧ ‖al (r i) x‖ ≤ A ∧ r i x ≤ A ∧ m ≤ r i x) :
    ∀ z ∈ W, (∀ k, JC (V : Filter ι) k f f0 z) ∧ ∃ r0 > 0, Tendsto (fun p : ι × E => r p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 r0) := by
  have hd : ∀ z ∈ W, ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, HasFDerivAt (st (f p.1) (r p.1)) 
      (SF G (jt (h p.1) p.2, st (f p.1) (r p.1) p.2)) p.2 := by
    intro z hz
    refine ev_on (W := W) ?_ (hW.mem_nhds hz)
    filter_upwards [H] with i hi x hx
    exact st_deriv hn (by filter_upwards [hW.mem_nhds hx] with y hy using hi y hy)
  have hbd : ∀ z ∈ W, ∃ C, ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, ‖st (f p.1) (r p.1) p.2‖ ≤ C := by
    intro z hz
    refine ⟨max (‖f0 z‖ + 1) A, ?_⟩
    have e1 : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, ‖f p.1 p.2‖ ≤ ‖f0 z‖ + 1 := ev_bdd (f1 z hz)
    filter_upwards [e1, ev_on (P := fun p => ‖fderiv ℝ (f p.1) p.2‖ ≤ A ∧ ‖al (r p.1) p.2‖ ≤ A ∧ r p.1 p.2 ≤ A ∧ m ≤ r p.1 p.2) 
      B (hW.mem_nhds hz)] with p a1 a2
    obtain ⟨b1, b2, b3, b4⟩ := a2
    simp only [st, Prod.norm_def]
    refine max_le (a1.trans (le_max_left _ _)) (max_le (b1.trans (le_max_right _ _)) (max_le (b2.trans (le_max_right _ _)) ?_))
    rw [Real.norm_of_nonneg (hm.le.trans b4)]
    exact b3.trans (le_max_right _ _)
  have hlow : ∀ z ∈ W, ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, m ≤ r p.1 p.2 := fun z hz => 
    (ev_on (P := fun p => ‖fderiv ℝ (f p.1) p.2‖ ≤ A ∧ ‖al (r p.1) p.2‖ ≤ A ∧ r p.1 p.2 ≤ A ∧ m ≤ r p.1 p.2) 
      B (hW.mem_nhds hz)).mono fun p hp => hp.2.2.2
  have hsm : ∀ z ∈ W, ∀ ξ : XS E, ξ.1 = f0 z → m ≤ ξ.2.2.2 → ContDiffAt ℝ ∞ (SF G) (jt h0 z, ξ) := by
    intro z hz ξ h1 h2
    exact SF_smooth (p := (jt h0 z, ξ)) (h4 z hz) (by simpa [h1] using g1 z hz) (by simpa [h1] using g3 z hz) 
      (hm.trans_le h2).ne'
  obtain ⟨Ξ0, hΞ⟩ := exists_lim V (f := fun i => st (f i) (r i)) (W := W) (by
    intro z hz
    obtain ⟨C, hC⟩ := hbd z hz
    obtain ⟨C', hC'⟩ := bdd_of_ultra (F := (V : Filter ι) ×ˢ 𝓝 z) 
      (g := fun p => SF G (jt (h p.1) p.2, st (f p.1) (r p.1) p.2)) (by
        intro U hU
        obtain ⟨ξ, hξ⟩ := ultra_lim U (g := fun p : ι × E => st (f p.1) (r p.1) p.2) (hU hC)
        have t1 : Tendsto (fun p : ι × E => jt (h p.1) p.2) U (𝓝 (jt h0 z)) := Tendsto.mono_left (jt_JC (h4 z hz) (h1 z hz) 0) hU
        have e1 : ξ.1 = f0 z := tendsto_nhds_unique ((continuous_fst.tendsto ξ).comp hξ) (Tendsto.mono_left (f1 z hz) hU)
        have e2 : m ≤ ξ.2.2.2 := ge_of_tendsto ((continuous_snd.snd.snd.tendsto ξ).comp hξ) (hU (hlow z hz))
        exact ⟨_, (hsm z hz ξ e1 e2).continuousAt.tendsto.comp (t1.prodMk_nhds hξ)⟩)
    refine ⟨max C C', ?_⟩
    filter_upwards [hC, hC', hd z hz] with p a1 a2 a3
    refine ⟨a3.differentiableAt, a1.trans (le_max_left _ _), ?_⟩
    rw [a3.fderiv]
    exact a2.trans (le_max_right _ _))
  have e1 : ∀ z ∈ W, (Ξ0 z).1 = f0 z := fun z hz => 
    tendsto_nhds_unique ((continuous_fst.tendsto _).comp (hΞ z hz)) (f1 z hz)
  have e2 : ∀ z ∈ W, m ≤ (Ξ0 z).2.2.2 := fun z hz => 
    ge_of_tendsto ((continuous_snd.snd.snd.tendsto _).comp (hΞ z hz)) (hlow z hz)
  have hb := boot_JC (l := (V : Filter ι)) hW (a := fun i => jt (h i)) (a0 := jt h0) (Ξ := fun i => st (f i) (r i)) (Ξ0 := Ξ0) (S := SF G) 
    (fun z hz => jt_JC (h4 z hz) (h1 z hz)) hΞ hd (fun z hz => hsm z hz _ (e1 z hz) (e2 z hz))
  intro z hz
  refine ⟨fun k => ?_, (Ξ0 z).2.2.2, hm.trans_le (e2 z hz), (continuous_snd.snd.snd.tendsto _).comp (hΞ z hz)⟩
  refine ((hb k z hz).clm (ContinuousLinearMap.fst ℝ E ((E →L[ℝ] E) × (E →L[ℝ] ℝ) × ℝ))).congr (Eventually.of_forall fun p => rfl) ?_
  filter_upwards [hW.mem_nhds hz] with y hy using e1 y hy

set_option maxHeartbeats 1000000 in
theorem lnf_ge3 (hn : 3 ≤ Module.finrank ℝ E) : LNF E := by
  intro ι V G h h0 f f0 ρ z0 Λ g1 g2 g3 h1 h2 h3 h4 f1 f2 r1 c1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΛ : 0 < Λ := by
    obtain ⟨p, hp⟩ := r1.exists
    exact hp.1.trans_le hp.2
  set r : ι → E → ℝ := fun i x => ρ i x ^ 2 with hr
  have h1z := h1.self_of_nhds
  have f1z := f1.self_of_nhds
  have ev1 := ev_Cf0 g1 g2 g3 (h1z 0) h2 h3 h4 f1z f2 (r1.mono fun p hp => hp.1) c1
  obtain ⟨κ, hκ, ev2⟩ := ev_Bd (r := r) (L := Λ^2) (by positivity) g1.self_of_nhds g3 h1z h4 f1z 
    (r1.mono fun p hp => pow_le_pow_left₀ hp.1.le hp.2 2) ev1
  have hκ0 : 0 ≤ κ := by linarith
  have f0c : ContinuousAt f0 z0 := cont_of_joint (l := (V : Filter ι)) f1z (f1.mono fun y hy => hy.pt)
  have h0c : ContinuousAt h0 z0 := (JC.contDiffAt_infty h1z).continuousAt
  have pos_ev : ∀ {b0 : Bi E}, Pos b0 → ∀ᶠ b in 𝓝 b0, Pos b := by
    intro b0 hp
    obtain ⟨c0, hc0, hc⟩ := pos_nhds b0 hp
    filter_upwards [hc] with y hy v hv
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hy v)
  obtain ⟨R1, hR1, b1⟩ := ev_ball ((ev_ev ev1).and (ev2.and r1))
  obtain ⟨R2, hR2, b2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (f1.and ((f0c.eventually g1).and 
    ((f0c.eventually (g1.self_of_nhds.continuousAt.eventually (pos_ev g3))).and (h0c.eventually (pos_ev h4))))))
  set R := min R1 R2 / 2 with hR
  have hR0 : 0 < R := by positivity
  have s1 : ball z0 (2*R) ⊆ ball z0 R1 := ball_subset_ball (by rw [hR]; linarith [min_le_left R1 R2])
  have s2 : ball z0 R ⊆ ball z0 R2 := ball_subset_ball (by rw [hR]; linarith [min_le_right R1 R2])
  have s3 : ball z0 R ⊆ ball z0 (2*R) := ball_subset_ball (by linarith)
  have huu : ∀ i x, 0 < ρ i x → uu (r i) x = (ρ i x)⁻¹ := by
    intro i x hx
    rw [uu, hr, Real.sqrt_sq hx.le]
  have hgood : ∀ᶠ i in (V : Filter ι), ∀ x ∈ ball z0 (2*R), (∀ᶠ y in 𝓝 x, Cf0 (h i) G (f i) (r i) y) ∧ 
      Bd κ (h i) G (f i) (r i) x ∧ 1/Λ ≤ uu (r i) x := by
    filter_upwards [b1] with i hi x hx
    obtain ⟨a1, a2, a3⟩ := hi x (s1 hx)
    refine ⟨a1, a2.1, ?_⟩
    rw [huu i x a3.1, one_div]
    exact inv_anti₀ a3.1 a3.2
  have hUS : ∀ i x, Cf0 (h i) G (f i) (r i) x → uu (r i) x ≤ SS (h i) (r i) x := by
    intro i x H0
    have := NN_nonneg H0
    have := uu_pos H0.rp
    unfold SS; nlinarith
  by_cases hb : ∃ K > 0, ∀ᶠ i in (V : Filter ι), uu (r i) z0 ≤ K
  · right
    obtain ⟨K, hK, hKe⟩ := hb
    obtain ⟨K', hK'⟩ := harnack (E := E) hn (κ := κ) (c := 1/Λ) hκ (by positivity) hR0 hK
    have hS : ∀ᶠ i in (V : Filter ι), ∀ y ∈ ball z0 R, SS (h i) (r i) y ≤ K' := by
      filter_upwards [hgood, hKe] with i a1 a2
      exact hK' (h i) G (f i) (r i) z0 a1 z0 (mem_ball_self hR0) a2
    have hK'0 : 0 < K' := by
      obtain ⟨i, a1, a2⟩ := (hS.and hgood).exists
      have H0 := (a2 z0 (mem_ball_self (by positivity))).1.self_of_nhds
      exact (uu_pos H0.rp).trans_le ((hUS i z0 H0).trans (a1 z0 (mem_ball_self hR0)))
    have key := lnf_boot (G := G) hn V (W := ball z0 R) isOpen_ball (h := h) (h0 := h0) (f := f) (f0 := f0) (r := r) 
      (A := κ + (1 + κ^3 * (K' * Λ)) + Λ^2) (m := (1/K')^2) (by positivity) 
      (fun z hz => (b2 z (s2 hz)).1) (fun z hz => (b2 z (s2 hz)).2.2.2.2) (fun z hz => (b2 z (s2 hz)).2.1) 
      (fun z hz => (b2 z (s2 hz)).2.2.1) (fun z hz => (b2 z (s2 hz)).2.2.2.1) 
      (hgood.mono fun i hi x hx => (hi x (s3 hx)).1.self_of_nhds) (by
        filter_upwards [hgood, hS, b1] with i a1 a2 a3 x hx
        obtain ⟨H1, B1, c1⟩ := a1 x (s3 hx)
        have H0 := H1.self_of_nhds
        obtain ⟨_, ⟨_, b4⟩, b5, b6⟩ := a3 x (s1 (s3 hx))
        have hS1 := a2 x hx
        have hN := NN_nonneg H0
        have hu := uu_pos H0.rp
        have p1 : 0 ≤ κ^3 * (K' * Λ) := by positivity
        have p2 : 0 ≤ Λ^2 := by positivity
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := ContinuousLinearMap.opNorm_le_bound (fderiv ℝ (f i) x) hκ0 b4
          linarith
        · have q1 := al_sq hκ0 H0 B1
          have q2 : NN (h i) (r i) x ≤ K' * Λ := by
            have : 1/Λ * NN (h i) (r i) x ≤ SS (h i) (r i) x := by
              unfold SS; nlinarith
            have q3 : 1/Λ * NN (h i) (r i) x ≤ K' := this.trans hS1
            calc NN (h i) (r i) x = (1/Λ * NN (h i) (r i) x) * Λ := by field_simp
              _ ≤ _ := by gcongr
          have q4 : κ^3 * NN (h i) (r i) x ≤ κ^3 * (K' * Λ) := by gcongr
          nlinarith [sq_nonneg (‖al (r i) x‖ - 1), norm_nonneg (al (r i) x)]
        · have : r i x ≤ Λ^2 := pow_le_pow_left₀ b5.le b6 2
          linarith
        · have q1 := (hUS i x H0).trans hS1
          rw [huu i x b5] at q1
          have q2 : 1/K' ≤ ρ i x := by
            rw [one_div]; exact inv_le_of_inv_le₀ b5 q1
          exact pow_le_pow_left₀ (by positivity) q2 2)
    obtain ⟨k1, r0, hr0, k2⟩ := key z0 (mem_ball_self hR0)
    refine ⟨⟨√r0, Real.sqrt_pos.2 hr0, ?_⟩, k1⟩
    refine ((Real.continuous_sqrt.tendsto r0).comp k2).congr' ?_
    filter_upwards [r1] with p hp
    exact Real.sqrt_sq hp.1.le
  · left
    push Not at hb
    filter_upwards [ball_mem_nhds z0 hR0] with z hz
    have r2 : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, 0 < ρ p.1 p.2 := 
      ev_on (W := ball z0 R) (b1.mono fun i hi x hx => (hi x (s1 (s3 hx))).2.2.1) (isOpen_ball.mem_nhds hz)
    refine tendsto_order.2 ⟨fun a ha => r2.mono fun p hp => ha.trans hp, fun ε hε => ?_⟩
    obtain ⟨K', hK'⟩ := harnack (E := E) hn (κ := κ) (c := 1/Λ) hκ (by positivity) hR0 (K := 1/ε) (by positivity)
    have e1 : ∀ᶠ i in (V : Filter ι), ¬ uu (r i) z0 ≤ max K' 1 := 
      (hb (max K' 1) (by positivity)).mono fun i hi => not_le.2 hi
    refine ev_on (W := ball z0 R) ?_ (isOpen_ball.mem_nhds hz)
    filter_upwards [e1, hgood, b1] with i a1 a2 a3 x hx
    by_contra hcon
    push Not at hcon
    apply a1
    have q := hK' (h i) G (f i) (r i) z0 a2 x hx (by
      rw [huu i x (a3 x (s1 (s3 hx))).2.2.1, one_div]
      exact inv_anti₀ hε hcon) z0 (mem_ball_self hR0)
    exact (hUS i z0 (a2 z0 (mem_ball_self (by positivity))).1.self_of_nhds).trans (q.trans (le_max_left _ _))

end
end OMA.P461467

end ModD9

section ModE1

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/788c73118f5e47a20e818f9496931043ff90016c/proofs/mo-461957.lean#L691-L735 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/788c73118f5e47a20e818f9496931043ff90016c/statements/mo-461957.lean
section Src

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold (𝓡 d) ∞ M]

def mc (g : SmoothMetric d M) (a : M) (y : Coordinates d) : Bi (Coordinates d) :=
  letI : RiemannianBundle (TangentSpace (𝓡 d) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let φ := chartAt (Coordinates d) a
  let D := mfderiv (𝓡 d) (𝓡 d) φ.symm y
  ((ContinuousLinearMap.compL ℝ (Coordinates d) (TangentSpace (𝓡 d) (φ.symm y)) ℝ).flip D).comp
    ((g.inner (φ.symm y)).comp D)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem contDiffOn_mc (g : SmoothMetric d M) (a : M) :
    ContDiffOn ℝ ∞ (mc g a) (chartAt (Coordinates d) a).target := by
  let F := Coordinates d
  let T : M → Type _ := TangentSpace (𝓡 d)
  let G := F →L[ℝ] F →L[ℝ] ℝ
  let τ := trivializationAt G (fun x ↦ T x →L[ℝ] T x →L[ℝ] ℝ) a
  let φ := chartAt F a
  have hbase : τ.baseSet = φ.source := by
    simp [τ, G, T, φ, F, TangentBundle.trivializationAt_baseSet]
  have hG := (τ.contMDiffOn_section_baseSet_iff (s := g.inner)).mp g.contMDiff.contMDiffOn
  have hMs : MapsTo φ.symm φ.target τ.baseSet := hbase ▸ φ.mapsTo_symm
  have h := contMDiffOn_iff_contDiffOn.mp
    (hG.comp (contMDiffOn_chart_symm (I := 𝓡 d) (x := a)) hMs)
  apply h.congr
  intro y hy
  have hy' : φ.symm y ∈ φ.source := φ.map_target hy
  have hD := TangentBundle.symmL_trivializationAt (I := 𝓡 d) (x₀ := a) hy'
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hD
  change _ = mfderiv (𝓡 d) (𝓡 d) φ.symm (φ (φ.symm y)) at hD
  rw [φ.right_inv hy] at hD
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change mc g a y v w = (τ ⟨φ.symm y, g.inner (φ.symm y)⟩).2 v w
  have ht : φ.symm y ∈ (trivializationAt F T a).baseSet := by
    simpa only [F, T, TangentBundle.trivializationAt_baseSet] using hy'
  change mc g a y v w =
    (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun x ↦ T x →L[ℝ] T x →L[ℝ] ℝ) a
      ⟨φ.symm y, g.inner (φ.symm y)⟩).2 v w
  rw [hom_trivializationAt_apply]
  change mc g a y v w =
    ContinuousLinearMap.inCoordinates F T (F →L[ℝ] ℝ) (fun x ↦ T x →L[ℝ] ℝ)
      a (φ.symm y) a (φ.symm y) (g.inner (φ.symm y)) v w
  rw [inCoordinates_apply_eq₂ ht ht (Set.mem_univ _)]
  have hDv (u : F) : (trivializationAt F T a).symm (φ.symm y) u =
      mfderiv (𝓡 d) (𝓡 d) φ.symm y u := by
    rw [← Trivialization.symmL_apply (R := ℝ) (e := trivializationAt F T a) ht, hD]
    rfl
  rw [hDv, hDv]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  rfl

end Src

section Cf

variable (n : ℕ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]
variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Coordinates n) Z]

/-- derivative as a map of the model space -/
def dm (f : X → Y) (x : X) : Coordinates n →L[ℝ] Coordinates n :=
  mfderiv (𝓡 n) (𝓡 n) f x

abbrev Sm (f : X → Y) (x : X) : Prop := ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x

variable {n}

lemma Sm.md {f : X → Y} {x : X} (h : Sm n f x) : MDifferentiableAt (𝓡 n) (𝓡 n) f x :=
  h.mdifferentiableAt (by simp)

lemma Sm.comp {f : X → Y} {g : Y → Z} {x : X} (hg : Sm n g (f x)) (hf : Sm n f x) :
    Sm n (fun x => g (f x)) x := ContMDiffAt.comp x hg hf

lemma dm_comp {f : X → Y} {g : Y → Z} {x : X} (hg : MDifferentiableAt (𝓡 n) (𝓡 n) g (f x))
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) :
    dm n (fun x => g (f x)) x = (dm n g (f x)).comp (dm n f x) :=
  mfderiv_comp x hg hf

lemma dm_congr {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) : dm n f x = dm n g x :=
  Filter.EventuallyEq.mfderiv_eq h

lemma dm_eq (f : Coordinates n → Coordinates n) (x : Coordinates n) :
    dm n f x = fderiv ℝ f x := mfderiv_eq_fderiv

lemma dm_id (x : X) : dm n (fun x : X => x) x = ContinuousLinearMap.id ℝ _ :=
  mfderiv_id

lemma sm_iff {f : Coordinates n → Coordinates n} {x : Coordinates n} :
    Sm n f x ↔ ContDiffAt ℝ ∞ f x := contMDiffAt_iff_contDiffAt

def Cfm (a : X → Bi (Coordinates n)) (b : Y → Bi (Coordinates n)) (f : X → Y) (r : ℝ) (x : X) :
    Prop := ∀ v w, b (f x) (dm n f x v) (dm n f x w) = r ^ 2 * a x v w

lemma Cfm.comp {a : X → Bi (Coordinates n)} {b : Y → Bi (Coordinates n)}
    {c : Z → Bi (Coordinates n)} {f : X → Y} {g : Y → Z} {r s : ℝ} {x : X}
    (h1 : Cfm a b f r x) (h2 : Cfm b c g s (f x)) (hf : Sm n f x) (hg : Sm n g (f x)) :
    Cfm a c (fun x => g (f x)) (s * r) x := by
  intro v w
  rw [dm_comp hg.md hf.md]
  have := h2 (dm n f x v) (dm n f x w)
  have h3 := h1 v w
  simp only [ContinuousLinearMap.comp_apply]
  rw [this, h3]
  ring

lemma Cfm.congr {a : X → Bi (Coordinates n)} {b : Y → Bi (Coordinates n)}
    {f g : X → Y} {r : ℝ} {x : X}
    (h1 : Cfm a b f r x) (h : f =ᶠ[𝓝 x] g) : Cfm a b g r x := by
  intro v w
  rw [← dm_congr h, ← h.eq_of_nhds]
  exact h1 v w

lemma Cfm.congr_left {a a' : X → Bi (Coordinates n)} {b : Y → Bi (Coordinates n)}
    {f : X → Y} {r : ℝ} {x : X}
    (h1 : Cfm a b f r x) (h : a x = a' x) : Cfm a' b f r x := by
  intro v w
  rw [← h]
  exact h1 v w

lemma Cfm.inj {a : X → Bi (Coordinates n)} {b : Y → Bi (Coordinates n)}
    {f : X → Y} {r : ℝ} {x : X}
    (h1 : Cfm a b f r x) (hr : 0 < r) (ha : Pos (a x)) (v : Coordinates n)
    (hv : dm n f x v = 0) : v = 0 := by
  by_contra h
  have h2 := ha v h
  have h3 := h1 v v
  rw [hv] at h3
  simp only [map_zero] at h3
  have : 0 < r ^ 2 * a x v v := by positivity
  linarith

/-- uniqueness of the factor -/
lemma Cfm.unique {a : X → Bi (Coordinates n)} {b : Y → Bi (Coordinates n)}
    {f : X → Y} {r s : ℝ} {x : X} (hn : 0 < n)
    (h1 : Cfm a b f r x) (h2 : Cfm a b f s x) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : Pos (a x)) :
    r = s := by
  have h3 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ) : Coordinates n) ≠ 0 := by
    simp
  have h4 := ha _ h3
  have h5 := (h1 (EuclideanSpace.single ⟨0, hn⟩ 1) (EuclideanSpace.single ⟨0, hn⟩ 1)).symm.trans
    (h2 _ _)
  have h6 := mul_right_cancel₀ h4.ne' h5
  exact (pow_left_inj₀ hr hs two_ne_zero).1 h6

end Cf

end

end OMA.P461467

end ModE1

section ModE2

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- metric as a map to the model bilinear forms -/
def gi (g : SmoothMetric n M) (x : M) : Bi (Coordinates n) := g.inner x

lemma gi_symm (g : SmoothMetric n M) (x : M) (v w : Coordinates n) :
    gi g x v w = gi g x w v := g.symm x v w

lemma gi_pos (g : SmoothMetric n M) (x : M) : Pos (gi g x) := fun v hv => g.pos x v hv

variable (n) in
abbrev ct (q : M) : OpenPartialHomeomorph M (Coordinates n) := chartAt (Coordinates n) q

lemma mem_ct (q : M) : q ∈ (ct n q).source := mem_chart_source _ q

lemma sm_ct {q x : M} (hx : x ∈ (ct n q).source) : Sm n (ct n q) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hx

lemma sm_cts {q : M} {z : Coordinates n} (hz : z ∈ (ct n q).target) : Sm n (ct n q).symm z :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hz

lemma ct_near {q x : M} (hx : x ∈ (ct n q).source) :
    ∀ᶠ y in 𝓝 x, (ct n q).symm (ct n q y) = y :=
  (ct n q).eventually_left_inverse hx

lemma cts_near {q : M} {z : Coordinates n} (hz : z ∈ (ct n q).target) :
    ∀ᶠ y in 𝓝 z, (ct n q) ((ct n q).symm y) = y :=
  (ct n q).eventually_right_inverse hz

lemma dm_cts_ct {q x : M} (hx : x ∈ (ct n q).source) (v : Coordinates n) :
    dm n (ct n q).symm (ct n q x) (dm n (ct n q) x v) = v := by
  have h1 := dm_comp (sm_cts ((ct n q).map_source hx)).md (sm_ct hx).md
  have h2 := dm_congr (n := n) (ct_near hx)
  rw [h1, dm_id] at h2
  exact DFunLike.congr_fun h2 v

lemma dm_ct_cts {q : M} {z : Coordinates n} (hz : z ∈ (ct n q).target) (v : Coordinates n) :
    dm n (ct n q) ((ct n q).symm z) (dm n (ct n q).symm z v) = v := by
  have h1 := dm_comp (sm_ct ((ct n q).map_target hz)).md (sm_cts hz).md
  have h2 := dm_congr (n := n) (cts_near hz)
  rw [h1, dm_id] at h2
  exact DFunLike.congr_fun h2 v

lemma mc_eq (g : SmoothMetric n M) (q : M) (z v w : Coordinates n) :
    mc g q z v w = gi g ((ct n q).symm z) (dm n (ct n q).symm z v) (dm n (ct n q).symm z w) := rfl

lemma cfm_cts (g : SmoothMetric n M) (q : M) (z : Coordinates n) :
    Cfm (mc g q) (gi g) (ct n q).symm 1 z := by
  intro v w
  rw [mc_eq]; ring

lemma cfm_ct (g : SmoothMetric n M) {q x : M} (hx : x ∈ (ct n q).source) :
    Cfm (gi g) (mc g q) (ct n q) 1 x := by
  intro v w
  rw [mc_eq, dm_cts_ct hx, dm_cts_ct hx, (ct n q).left_inv hx]; ring

lemma mc_symm (g : SmoothMetric n M) (q : M) (z v w : Coordinates n) :
    mc g q z v w = mc g q z w v := by
  rw [mc_eq, mc_eq, gi_symm]

lemma mc_pos (g : SmoothMetric n M) {q : M} {z : Coordinates n} (hz : z ∈ (ct n q).target) :
    Pos (mc g q z) := by
  intro v hv
  rw [mc_eq]
  apply gi_pos
  intro h
  apply hv
  rw [← dm_ct_cts hz v, h, map_zero]

lemma mc_smooth (g : SmoothMetric n M) {q : M} {z : Coordinates n} (hz : z ∈ (ct n q).target) :
    ContDiffAt ℝ ∞ (mc g q) z :=
  (contDiffOn_mc g q).contDiffAt ((ct n q).open_target.mem_nhds hz)

lemma joint_of_unif {ι X Y : Type*} {l : Filter ι} [TopologicalSpace X] [PseudoMetricSpace Y]
    {F : ι → X → Y} {F0 : X → Y} {K : Set X} {z : X} (hK : K ∈ 𝓝 z)
    (h : TendstoUniformlyOn F F0 l K) (hc : ContinuousAt F0 z) :
    Tendsto (fun p : ι × X => F p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (F0 z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.1 h (ε/2) (by positivity)
  have h2 := (Metric.tendsto_nhds.1 hc (ε/2) (by positivity)).and hK
  filter_upwards [h1.prod_mk h2] with p hp
  have h3 := hp.1 p.2 hp.2.2
  have h4 := hp.2.1
  rw [dist_comm] at h3
  linarith [dist_triangle (F p.1 p.2) (F0 p.2) (F0 z)]

lemma le_inf (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma mc_coef (g : SmoothMetric n M) (p : M) (a b : Fin n) (z : Coordinates n) :
    metricCoefficient g p a b z = mc g p z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
  rfl

lemma coef_smooth (g : SmoothMetric n M) (p : M) (a b : Fin n) {y : Coordinates n}
    (hy : y ∈ (ct n p).target) : ContDiffAt ℝ ∞ (metricCoefficient g p a b) y :=
  ((mc_smooth g hy).clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma coef_JC {γi : ℕ → SmoothMetric n M} {γ : SmoothMetric n M}
    (h : MetricsConvergeSmoothly γi γ) (p : M) {z : Coordinates n} (hz : z ∈ (ct n p).target)
    (a b : Fin n) (k : ℕ) :
    JC atTop k (fun i => metricCoefficient (γi i) p a b) (metricCoefficient γ p a b) z := by
  apply JC.of_iter
  · have h1 : ∀ᶠ y in 𝓝 z, y ∈ (ct n p).target := (ct n p).open_target.mem_nhds hz
    filter_upwards [tendsto_snd.eventually h1] with q hq
    exact (coef_smooth _ _ _ _ hq).of_le (le_inf k)
  · exact (coef_smooth _ _ _ _ hz).of_le (le_inf k)
  · intro j hj
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds ((ct n p).open_target.mem_nhds hz)
    have h2 := (coef_smooth γ p a b hz).iteratedFDeriv_right (m := 0) (i := j)
      (by simpa using le_inf j)
    exact joint_of_unif hK (h p a b j K hKc hKs) h2.continuousAt

lemma mc_JC {γi : ℕ → SmoothMetric n M} {γ : SmoothMetric n M}
    (h : MetricsConvergeSmoothly γi γ) (p : M) {z : Coordinates n} (hz : z ∈ (ct n p).target)
    (k : ℕ) : JC atTop k (fun i => mc (γi i) p) (mc γ p) z := by
  apply JC.of_apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  intro a
  apply JC.of_apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  intro b
  have e : ∀ g : SmoothMetric n M, (fun x => mc g p x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis a)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis b)) = metricCoefficient g p a b := by
    intro g
    funext x
    rw [mc_coef]
    simp
  have h5 := coef_JC h p hz a b k
  rw [← e γ, show (fun i => metricCoefficient (γi i) p a b) = _ from funext fun i => (e (γi i)).symm]
    at h5
  exact h5

end

end OMA.P461467

end ModE2

section ModE3

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

lemma cont_trap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → F} {S : Set ℝ}
    {D : ℝ} (hD : 0 ≤ D) (hS : IsClosed S) (hφ : ContinuousOn φ S) (h0 : (0:ℝ) ∈ S)
    (h : ∀ t ∈ S, t ∈ Ico (0:ℝ) 1 → ‖φ t - φ 0‖ ≤ D →
      S ∈ 𝓝[>] t ∧ ∃ φ', HasDerivAt φ φ' t ∧ ‖φ'‖ < D) :
    (1:ℝ) ∈ S ∧ ‖φ 1 - φ 0‖ ≤ D := by
  let A : Set ℝ := {t ∈ S | ‖φ t - φ 0‖ ≤ D * t}
  have hA : IsClosed A := by
    apply hS.isClosed_le
    · exact (hφ.sub continuousOn_const).norm
    · exact (continuous_const.mul continuous_id).continuousOn
  have h1 : Icc (0:ℝ) 1 ⊆ A := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hA.inter isClosed_Icc)
    · exact ⟨h0, by simp⟩
    · rintro t ⟨⟨htS, ht⟩, ht0, ht1⟩
      have h2 : ‖φ t - φ 0‖ ≤ D := ht.trans (by nlinarith)
      obtain ⟨h3, φ', h4, h5⟩ := h t htS ⟨ht0, ht1⟩ h2
      have h6 := (hasDerivAt_iff_isLittleO.1 h4).def (sub_pos.2 h5)
      filter_upwards [h3, nhdsWithin_le_nhds h6, self_mem_nhdsWithin]
        with s hs1 hs2 hs3
      refine ⟨hs1, ?_⟩
      have hs4 : 0 < s - t := sub_pos.2 hs3
      rw [Real.norm_of_nonneg hs4.le] at hs2
      have h7 : ‖(s - t) • φ'‖ = (s - t) * ‖φ'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs4.le]
      have h8 : φ s - φ 0 = (φ s - φ t - (s - t) • φ') + (s - t) • φ' + (φ t - φ 0) := by abel
      rw [h8]
      refine (norm_add_le _ _).trans ?_
      have h9 := norm_add_le (φ s - φ t - (s - t) • φ') ((s - t) • φ')
      rw [h7] at h9
      nlinarith
  have h2 := h1 (⟨by norm_num, le_refl _⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1)
  exact ⟨h2.1, by simpa using h2.2⟩

variable {ι : Type} {l : Filter ι}
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- local hypotheses for a family of conformal maps from the model space to `M` -/
structure Fam (l : Filter ι) (g : SmoothMetric n M) (h : ι → Coordinates n → Bi (Coordinates n))
    (h0 : Coordinates n → Bi (Coordinates n)) (f : ι → Coordinates n → M)
    (ρ : ι → Coordinates n → ℝ) (Λ : ℝ) (z0 : Coordinates n) : Prop where
  hh : ∀ᶠ z in 𝓝 z0, ∀ k, JC l k h h0 z
  hs : ∀ᶠ p in l ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (h p.1) p.2
  hy : ∀ᶠ p in l ×ˢ 𝓝 z0, ∀ v w, h p.1 p.2 v w = h p.1 p.2 w v
  hp : Pos (h0 z0)
  hf : ∀ᶠ p in l ×ˢ 𝓝 z0, Sm n (f p.1) p.2
  hr : ∀ᶠ p in l ×ˢ 𝓝 z0, 0 < ρ p.1 p.2 ∧ ρ p.1 p.2 ≤ Λ
  hc : ∀ᶠ p in l ×ˢ 𝓝 z0, Cfm (h p.1) (gi g) (f p.1) (ρ p.1 p.2) p.2

/-- pointwise data in a chart -/
lemma chart_cfm {g : SmoothMetric n M} {h : Coordinates n → Bi (Coordinates n)}
    {f : Coordinates n → M} {r : ℝ} {x : Coordinates n} {q : M}
    (hf : Sm n f x) (hc : Cfm h (gi g) f r x) (hq : f x ∈ (ct n q).source) :
    ContDiffAt ℝ ∞ (fun y => ct n q (f y)) x ∧ ∀ v w, mc g q (ct n q (f x))
      (fderiv ℝ (fun y => ct n q (f y)) x v) (fderiv ℝ (fun y => ct n q (f y)) x w) =
        r ^ 2 * h x v w := by
  refine ⟨sm_iff.1 (Sm.comp (sm_ct hq) hf), ?_⟩
  have h1 := Cfm.comp hc (cfm_ct g hq) hf (sm_ct hq)
  intro v w
  have h2 := h1 v w
  rw [one_mul, dm_eq] at h2
  exact h2

lemma fderiv_bd {g : SmoothMetric n M} {h : Coordinates n → Bi (Coordinates n)}
    {f : Coordinates n → M} {r c H Λ : ℝ} {x : Coordinates n} {q : M}
    (hf : Sm n f x) (hc : Cfm h (gi g) f r x) (hq : f x ∈ (ct n q).source) (hc0 : 0 < c)
    (hb : ∀ v, c * ‖v‖ ^ 2 ≤ mc g q (ct n q (f x)) v v) (hH : ‖h x‖ ≤ H) (hr : 0 < r) (hΛ : r ≤ Λ) :
    ‖fderiv ℝ (fun y => ct n q (f y)) x‖ ≤ r * √(H / c) := by
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h1 := hb (fderiv ℝ (fun y => ct n q (f y)) x v)
  rw [(chart_cfm hf hc hq).2 v v] at h1
  have h2 : h x v v ≤ H * ‖v‖ * ‖v‖ := by
    refine (le_abs_self _).trans ?_
    exact op2 hH le_rfl le_rfl
  have h3 : ‖fderiv ℝ (fun y => ct n q (f y)) x v‖ ^ 2 ≤ (r * √(H / c) * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have : c * ‖fderiv ℝ (fun y => ct n q (f y)) x v‖ ^ 2 ≤ r ^ 2 * (H * ‖v‖ * ‖v‖) :=
      h1.trans (by gcongr)
    rw [show r ^ 2 * (H / c) * ‖v‖ ^ 2 = (r ^ 2 * (H * ‖v‖ * ‖v‖)) / c by ring, le_div_iff₀ hc0]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3

lemma chart_ball (g : SmoothMetric n M) (q : M) : ∃ ε > 0, ∃ c > 0,
    closedBall (ct n q q) ε ⊆ (ct n q).target ∧
    ∀ y ∈ closedBall (ct n q q) ε, ∀ v, c * ‖v‖ ^ 2 ≤ mc g q y v v := by
  have h1 : ct n q q ∈ (ct n q).target := (ct n q).map_source (mem_ct q)
  obtain ⟨c, hc, h2⟩ := pos_nhds (mc g q (ct n q q)) (mc_pos g h1)
  have h3 := (mc_smooth g h1).continuousAt.eventually h2
  have h4 := h3.and ((ct n q).open_target.mem_nhds h1)
  obtain ⟨ε, hε, h5⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h4
  exact ⟨ε, hε, c, hc, fun y hy => (h5 hy).2, fun y hy => (h5 hy).1⟩

theorem eq_cont [T2Space M] {g : SmoothMetric n M} {h h0 f ρ Λ z0}
    (H : Fam l g h h0 f ρ Λ z0) {q : M} (hq : Tendsto (fun i => f i z0) l (𝓝 q)) :
    Tendsto (fun p : ι × Coordinates n => f p.1 p.2) (l ×ˢ 𝓝 z0) (𝓝 q) := by
  obtain ⟨ε0, hε0, c, hc, hK, hb⟩ := chart_ball g q
  have hqt : ct n q q ∈ (ct n q).target := (ct n q).map_source (mem_ct q)
  -- the main claim
  have key : ∀ ε > 0, ε ≤ ε0 → ∀ᶠ p in l ×ˢ 𝓝 z0, f p.1 p.2 ∈ (ct n q).source ∧
      ‖ct n q (f p.1 p.2) - ct n q q‖ ≤ ε := by
    intro ε hε hεε
    have hh := (H.hh.self_of_nhds 0).tendsto
    have h1 := ev_bdd hh
    obtain ⟨r, hr, h2⟩ := ev_ball ((h1.and H.hf).and (H.hr.and H.hc))
    set Hh := ‖h0 z0‖ + 1
    by_cases hl : l.NeBot
    swap
    · rw [not_neBot] at hl
      simp [hl]
    have hΛ : 0 < Λ := by
      obtain ⟨i, hi⟩ := h2.exists
      have := (hi z0 (mem_ball_self hr)).2.1
      linarith [this.1, this.2]
    set C := Λ * √(Hh / c)
    have hC : 0 ≤ C := by positivity
    set δ := min r (ε / (2 * (C + 1)))
    have hδ : 0 < δ := by positivity
    have h3 : ∀ᶠ i in l, f i z0 ∈ (ct n q).source ∧ ‖ct n q (f i z0) - ct n q q‖ < ε / 2 := by
      have h4 : ∀ᶠ y in 𝓝 q, y ∈ (ct n q).source := (ct n q).open_source.mem_nhds (mem_ct q)
      have h5 : ∀ᶠ y in 𝓝 q, ‖ct n q y - ct n q q‖ < ε / 2 := by
        have := (ct n q).continuousAt (mem_ct q)
        have := (Metric.tendsto_nhds.1 this (ε / 2) (by positivity))
        simpa only [dist_eq_norm] using this
      exact hq.eventually (h4.and h5)
    apply ev_of_ball hδ
    filter_upwards [h2, h3] with i h2 h3 x hx
    set K1 : Set M := (ct n q).symm '' closedBall (ct n q q) ε
    have hKt : closedBall (ct n q q) ε ⊆ (ct n q).target := (closedBall_subset_closedBall hεε).trans hK
    have hK1c : IsClosed K1 :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((ct n q).continuousOn_symm.mono hKt)).isClosed
    have hK1 : ∀ y, y ∈ K1 ↔ y ∈ (ct n q).source ∧ ct n q y ∈ closedBall (ct n q q) ε := by
      intro y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(ct n q).map_target (hKt hz), by rwa [(ct n q).right_inv (hKt hz)]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨_, h2, (ct n q).left_inv h1⟩
    let γ : ℝ → Coordinates n := fun t => z0 + t • (x - z0)
    have hγc : Continuous γ := by fun_prop
    have hxn : ‖x - z0‖ < δ := by simpa [dist_eq_norm] using hx
    have hγb : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball z0 r := by
      intro t ht
      simp only [γ, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg ht.1]
      have : t * ‖x - z0‖ ≤ 1 * ‖x - z0‖ := by
        apply mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      linarith [min_le_left r (ε / (2 * (C + 1)))]
    set S : Set ℝ := {t | t ∈ Icc (0:ℝ) 1 ∧ f i (γ t) ∈ K1}
    have hfc : ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt (fun t => f i (γ t)) t := by
      intro t ht
      have h6 := ((h2 _ (hγb t ht)).1.2 : Sm n (f i) (γ t)).continuousAt
      exact ContinuousAt.comp (f := γ) (g := f i) h6 hγc.continuousAt
    have hS : IsClosed S := by
      have : ContinuousOn (fun t => f i (γ t)) (Icc 0 1) := fun t ht =>
        (hfc t ht).continuousWithinAt
      exact this.preimage_isClosed_of_isClosed isClosed_Icc hK1c
    have hφc : ∀ t ∈ S, ContinuousAt (fun t => ct n q (f i (γ t))) t := by
      intro t ht
      exact ContinuousAt.comp (f := fun t => f i (γ t)) (g := ct n q)
        ((ct n q).continuousAt ((hK1 _).1 ht.2).1) (hfc t ht.1)
    have hγ0 : γ 0 = z0 := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    have hD0 : (C + 1) * δ ≤ ε / 2 := by
      have : δ ≤ ε / (2 * (C + 1)) := min_le_right _ _
      calc (C + 1) * δ ≤ (C + 1) * (ε / (2 * (C + 1))) := by gcongr
        _ = ε / 2 := by field_simp
    have h0S : (0:ℝ) ∈ S := by
      refine ⟨by simp, ?_⟩
      rw [hγ0, hK1]
      refine ⟨h3.1, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      linarith [h3.2]
    obtain ⟨h7, h8⟩ := cont_trap (φ := fun t => ct n q (f i (γ t))) (S := S) (D := (C + 1) * δ)
      (by positivity) hS (fun t ht => (hφc t ht).continuousWithinAt) h0S (by
        intro t ht ht1 ht2
        have hsrc := ((hK1 _).1 ht.2).1
        constructor
        · have h9 : ‖ct n q (f i (γ t)) - ct n q q‖ < ε := by
            have h10 := norm_sub_le_norm_sub_add_norm_sub (ct n q (f i (γ t))) (ct n q (f i z0))
              (ct n q q)
            simp only [hγ0] at ht2
            linarith [h3.2]
          have h11 : ∀ᶠ s in 𝓝 t, f i (γ s) ∈ (ct n q).source :=
            (hfc t ht.1).eventually ((ct n q).open_source.mem_nhds hsrc)
          have h12 : ∀ᶠ s in 𝓝 t, ‖ct n q (f i (γ s)) - ct n q q‖ < ε :=
            ((hφc t ht).sub continuousAt_const).norm.eventually (gt_mem_nhds h9)
          have h13 : ∀ᶠ s in 𝓝[>] t, s ∈ Icc (0:ℝ) 1 := by
            filter_upwards [Ioo_mem_nhdsGT ht1.2] with s hs
            exact ⟨ht1.1.trans hs.1.le, hs.2.le⟩
          filter_upwards [nhdsWithin_le_nhds h11, nhdsWithin_le_nhds h12, h13] with s a1 a2 a3
          refine ⟨a3, (hK1 _).2 ⟨a1, ?_⟩⟩
          rw [mem_closedBall, dist_eq_norm]
          exact a2.le
        · obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h2 _ (hγb t ht.1)
          have hd := (chart_cfm b2 b4 hsrc).1
          have hγd : HasDerivAt γ (x - z0) t := by
            have := ((hasDerivAt_id t).smul_const (x - z0)).const_add z0
            simp only [one_smul, id] at this
            exact this
          have hd2 := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd
          refine ⟨_, hd2, ?_⟩
          have hbd := fderiv_bd (H := Hh) b2 b4 hsrc hc
            (hb _ (closedBall_subset_closedBall hεε ((hK1 _).1 ht.2).2)) b1 b3.1 b3.2
          have h14 : ‖fderiv ℝ (fun y => ct n q (f i y)) (γ t)‖ ≤ C := by
            refine hbd.trans ?_
            exact mul_le_mul_of_nonneg_right b3.2 (Real.sqrt_nonneg _)
          refine (ContinuousLinearMap.le_opNorm _ _).trans_lt ?_
          have h15 : ‖fderiv ℝ (fun y => ct n q (f i y)) (γ t)‖ * ‖x - z0‖ ≤ C * δ :=
            mul_le_mul h14 hxn.le (norm_nonneg _) hC
          linarith)
    have h9 := (hK1 _).1 h7.2
    rw [hγ1] at h9
    refine ⟨h9.1, ?_⟩
    rw [← dist_eq_norm]
    exact h9.2
  -- conclusion
  have h1 : Tendsto (fun p : ι × Coordinates n => ct n q (f p.1 p.2)) (l ×ˢ 𝓝 z0)
      (𝓝 (ct n q q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (min (ε / 2) ε0) (by positivity) (min_le_right _ _)] with p hp
    rw [dist_eq_norm]
    linarith [hp.2, min_le_left (ε / 2) ε0]
  have h2 := ((ct n q).continuousAt_symm hqt).tendsto.comp h1
  rw [(ct n q).left_inv (mem_ct q)] at h2
  refine h2.congr' ?_
  filter_upwards [key ε0 hε0 le_rfl] with p hp
  exact (ct n q).left_inv hp.1

end

end OMA.P461467

end ModE3

section ModE4

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

lemma lnf {n : ℕ} (hn : 2 ≤ n) : LNF (Coordinates n) := by
  rcases hn.eq_or_lt with h | h
  · subst h
    exact lnf_two
  · apply lnf_ge3
    have : Module.finrank ℝ (Coordinates n) = n := by simp
    omega

lemma all_or {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsPreconnected W) {P : X → Prop}
    (h : ∀ x ∈ W, (∀ᶠ z in 𝓝 x, P z) ∨ (∀ᶠ z in 𝓝 x, ¬ P z)) :
    (∀ x ∈ W, P x) ∨ (∀ x ∈ W, ¬ P x) := by
  have h1 : W ⊆ {x | ∀ᶠ z in 𝓝 x, P z} ∪ {x | ∀ᶠ z in 𝓝 x, ¬ P z} := h
  have h2 : IsOpen {x | ∀ᶠ z in 𝓝 x, P z} := isOpen_setOf_eventually_nhds
  have h3 : IsOpen {x | ∀ᶠ z in 𝓝 x, ¬ P z} := isOpen_setOf_eventually_nhds
  have h4 : Disjoint {x | ∀ᶠ z in 𝓝 x, P z} {x | ∀ᶠ z in 𝓝 x, ¬ P z} := by
    rw [Set.disjoint_left]
    intro x hx hx2
    exact hx2.self_of_nhds hx.self_of_nhds
  rcases hW.subset_or_subset h2 h3 h4 h1 with h5 | h5
  · exact Or.inl fun x hx => (h5 hx).self_of_nhds
  · exact Or.inr fun x hx => (h5 hx).self_of_nhds

variable {ι : Type}
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

abbrev JT (V : Ultrafilter ι) (f : ι → Coordinates n → M) (f0 : Coordinates n → M)
    (z : Coordinates n) : Prop :=
  Tendsto (fun p : ι × Coordinates n => f p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 (f0 z))

lemma JT.pt {V : Ultrafilter ι} {f : ι → Coordinates n → M} {f0 : Coordinates n → M}
    {z : Coordinates n} (h : JT V f f0 z) : Tendsto (fun i => f i z) V (𝓝 (f0 z)) :=
  h.comp (tendsto_id.prodMk tendsto_const_nhds)

lemma JT.cont {V : Ultrafilter ι} {f : ι → Coordinates n → M} {f0 : Coordinates n → M}
    {z : Coordinates n} (h : ∀ᶠ y in 𝓝 z, JT V f f0 y) : ContinuousAt f0 z :=
  cont_of_joint h.self_of_nhds (h.mono fun y hy => JT.pt hy)

theorem dich1 (hn : 2 ≤ n) {V : Ultrafilter ι} {g : SmoothMetric n M} {h h0 f ρ Λ z0}
    (H : Fam (V : Filter ι) g h h0 f ρ Λ z0) {f0 : Coordinates n → M}
    (hj : ∀ᶠ z in 𝓝 z0, JT V f f0 z) {q : M} (hq : f0 z0 ∈ (ct n q).source) :
    (∀ᶠ z in 𝓝 z0, Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z)
      (𝓝 0)) ∨
    ((∃ ρ0 > 0, Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z0)
      (𝓝 ρ0)) ∧ ∀ k, JC (V : Filter ι) k (fun i x => ct n q (f i x)) (fun x => ct n q (f0 x)) z0) := by
  have hqt : ct n q (f0 z0) ∈ (ct n q).target := (ct n q).map_source hq
  have hsrc : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, f p.1 p.2 ∈ (ct n q).source :=
    hj.self_of_nhds.eventually ((ct n q).open_source.mem_nhds hq)
  have hc0 : ContinuousAt f0 z0 := JT.cont hj
  have ht : ∀ᶠ y in 𝓝 (ct n q (f0 z0)), y ∈ (ct n q).target := (ct n q).open_target.mem_nhds hqt
  have key : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0, ContDiffAt ℝ ∞ (fun y => ct n q (f p.1 y)) p.2 ∧
      ∀ v w, mc g q (ct n q (f p.1 p.2)) (fderiv ℝ (fun y => ct n q (f p.1 y)) p.2 v)
        (fderiv ℝ (fun y => ct n q (f p.1 y)) p.2 w) = ρ p.1 p.2 ^ 2 * h p.1 p.2 v w := by
    filter_upwards [hsrc, H.hf, H.hc] with p h1 h2 h3
    exact chart_cfm h2 h3 h1
  refine lnf hn V (mc g q) h h0 (fun i x => ct n q (f i x)) (fun x => ct n q (f0 x)) ρ z0 Λ
    (ht.mono fun y hy => mc_smooth g hy) (Eventually.of_forall fun y v w => mc_symm g q y v w)
    (mc_pos g hqt) H.hh H.hs H.hy H.hp ?_ (key.mono fun p hp => hp.1) H.hr (key.mono fun p hp => hp.2)
  have h1 : ∀ᶠ z in 𝓝 z0, f0 z ∈ (ct n q).source := hc0.eventually ((ct n q).open_source.mem_nhds hq)
  filter_upwards [hj, h1] with z h2 h3
  exact ((ct n q).continuousAt h3).tendsto.comp h2

/-- if the factors go to zero then the limit is locally constant -/
theorem zero_const {V : Ultrafilter ι} {g : SmoothMetric n M} {h h0 f ρ Λ z0}
    (H : Fam (V : Filter ι) g h h0 f ρ Λ z0) {f0 : Coordinates n → M}
    (hj : ∀ᶠ z in 𝓝 z0, JT V f f0 z)
    (hz : ∀ᶠ z in 𝓝 z0, Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z)
      (𝓝 0)) : ∀ᶠ z in 𝓝 z0, f0 z = f0 z0 := by
  set q := f0 z0
  obtain ⟨ε, hε, c, hc, hK, hb⟩ := chart_ball g q
  have hc0 : ContinuousAt f0 z0 := JT.cont hj
  have h1 : ∀ᶠ y in 𝓝 q, y ∈ (ct n q).source ∧ ct n q y ∈ closedBall (ct n q q) ε :=
    (show ∀ᶠ y in 𝓝 q, y ∈ (ct n q).source from
      (ct n q).open_source.mem_nhds (mem_ct q)).and
      (((ct n q).continuousAt (mem_ct q)).eventually (closedBall_mem_nhds _ hε))
  have h2 := ev_bdd (H.hh.self_of_nhds 0).tendsto
  have h3 : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z0,
      DifferentiableAt ℝ (fun y => ct n q (f p.1 y)) p.2 ∧
      ‖fderiv ℝ (fun y => ct n q (f p.1 y)) p.2‖ ≤ ρ p.1 p.2 * √((‖h0 z0‖ + 1) / c) := by
    filter_upwards [hj.self_of_nhds.eventually h1, H.hf, H.hc, H.hr, h2] with p a1 a2 a3 a4 a5
    exact ⟨(chart_cfm a2 a3 a1.1).1.differentiableAt (by simp),
      fderiv_bd a2 a3 a1.1 hc (hb _ a1.2) a5 a4.1 a4.2⟩
  have h4 := ((ev_near h3).and hz).and (hj.and (hc0.eventually h1))
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  have h6 : ∀ z ∈ ball z0 r, HasFDerivAt (fun x => ct n q (f0 x))
      (0 : Coordinates n →L[ℝ] Coordinates n) z := by
    intro z hz
    refine hasFDerivAt_lim (l := (V : Filter ι)) (f := fun i x => ct n q (f i x))
      (D := fun _ => 0) isOpen_ball ?_ ?_ ?_ hz
    · intro z hz
      obtain ⟨-, a3, a4⟩ := h5 z hz
      exact ((ct n q).continuousAt a4.1).tendsto.comp a3
    · intro z hz
      exact (h5 z hz).1.1.mono fun p hp => hp.1
    · intro z hz
      obtain ⟨⟨a1, a2⟩, -⟩ := h5 z hz
      refine squeeze_zero_norm' (a1.mono fun p hp => hp.2) ?_
      simpa using a2.mul_const (√((‖h0 z0‖ + 1) / c))
  filter_upwards [ball_mem_nhds z0 hr] with z hz
  have h7 := (convex_ball z0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    (fun x hx => (h6 x hx).hasFDerivWithinAt) (fun x hx => by simp) (mem_ball_self hr) hz
  have h8 : ct n q (f0 z) = ct n q (f0 z0) := by
    rw [zero_mul] at h7
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)
  exact (ct n q).injOn (h5 z hz).2.2.1 (mem_ct q) h8

/-- non degenerate limit at a point -/
structure Nd (V : Ultrafilter ι) (g : SmoothMetric n M) (h0 : Coordinates n → Bi (Coordinates n))
    (f : ι → Coordinates n → M) (ρ : ι → Coordinates n → ℝ) (f0 : Coordinates n → M)
    (ρ0 : Coordinates n → ℝ) (z : Coordinates n) : Prop where
  pos : 0 < ρ0 z
  lim : Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 (ρ0 z))
  sm : Sm n f0 z
  cf : Cfm h0 (gi g) f0 (ρ0 z) z
  jc : ∀ q : M, f0 z ∈ (ct n q).source → ∀ k,
    JC (V : Filter ι) k (fun i x => ct n q (f i x)) (fun x => ct n q (f0 x)) z

lemma sm_of_chart {f0 : Coordinates n → M} {z : Coordinates n} {q : M}
    (hc : ContinuousAt f0 z) (hq : f0 z ∈ (ct n q).source)
    (h : ContDiffAt ℝ ∞ (fun x => ct n q (f0 x)) z) : Sm n f0 z := by
  have h1 : Sm n (fun x => (ct n q).symm (ct n q (f0 x))) z :=
    Sm.comp (sm_cts ((ct n q).map_source hq)) (sm_iff.2 h)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((ct n q).open_source.mem_nhds hq)] with y hy
  exact ((ct n q).left_inv hy).symm

lemma cfm_of_chart {g : SmoothMetric n M} {h0 : Coordinates n → Bi (Coordinates n)} {r : ℝ}
    {f0 : Coordinates n → M} {z : Coordinates n} {q : M}
    (hc : ContinuousAt f0 z) (hq : f0 z ∈ (ct n q).source)
    (h : ContDiffAt ℝ ∞ (fun x => ct n q (f0 x)) z)
    (h1 : ∀ v w, mc g q (ct n q (f0 z)) (fderiv ℝ (fun x => ct n q (f0 x)) z v)
      (fderiv ℝ (fun x => ct n q (f0 x)) z w) = r ^ 2 * h0 z v w) : Cfm h0 (gi g) f0 r z := by
  have h2 : Cfm h0 (mc g q) (fun x => ct n q (f0 x)) r z := by
    intro v w
    rw [dm_eq]
    exact h1 v w
  have h3 := Cfm.comp h2 (cfm_cts g q _) (sm_iff.2 h) (sm_cts ((ct n q).map_source hq))
  rw [one_mul] at h3
  refine h3.congr ?_
  filter_upwards [hc.eventually ((ct n q).open_source.mem_nhds hq)] with y hy
  exact (ct n q).left_inv hy

theorem dich (hn : 2 ≤ n) {V : Ultrafilter ι} {g : SmoothMetric n M} {h h0 f ρ Λ}
    {W : Set (Coordinates n)} (hW : IsOpen W) (hWc : IsPreconnected W)
    (H : ∀ z ∈ W, Fam (V : Filter ι) g h h0 f ρ Λ z) {f0 : Coordinates n → M}
    (hj : ∀ z ∈ W, Tendsto (fun i => f i z) V (𝓝 (f0 z))) :
    (∀ z ∈ W, JT V f f0 z) ∧ (((∀ z ∈ W, Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2)
      ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 0)) ∧ ∀ z ∈ W, ∀ y ∈ W, f0 z = f0 y) ∨
      ∃ ρ0, ∀ z ∈ W, Nd V g h0 f ρ f0 ρ0 z) := by
  have hJ : ∀ z ∈ W, JT V f f0 z := fun z hz => eq_cont (H z hz) (hj z hz)
  have hJe : ∀ z ∈ W, ∀ᶠ y in 𝓝 z, JT V f f0 y := fun z hz =>
    Filter.mem_of_superset (hW.mem_nhds hz) hJ
  refine ⟨hJ, ?_⟩
  have h1 := all_or hWc (P := fun z => Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2)
      ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 0)) (by
    intro z hz
    rcases dich1 hn (H z hz) (hJe z hz) (mem_ct (f0 z)) with h2 | h2
    · exact Or.inl h2
    · right
      obtain ⟨⟨r, hr, h3⟩, -⟩ := h2
      have h4 := ev_near (h3.eventually (lt_mem_nhds (half_lt_self hr)))
      filter_upwards [h4] with y hy hy2
      have h5 := hy2.eventually (gt_mem_nhds (half_pos hr))
      obtain ⟨p, h6, h7⟩ := (hy.and h5).exists
      exact lt_asymm h6 h7)
  rcases h1 with h1 | h1
  · left
    refine ⟨h1, ?_⟩
    have h2 : ∀ z ∈ W, ∀ᶠ y in 𝓝 z, f0 y = f0 z := fun z hz =>
      zero_const (H z hz) (hJe z hz) (Filter.mem_of_superset (hW.mem_nhds hz) h1)
    intro z hz y hy
    have h3 := all_or hWc (P := fun x => f0 x = f0 y) (by
      intro x hx
      by_cases h4 : f0 x = f0 y
      · left
        filter_upwards [h2 x hx] with a ha
        rw [ha, h4]
      · right
        filter_upwards [h2 x hx] with a ha
        rwa [ha])
    rcases h3 with h3 | h3
    · exact h3 z hz
    · exact absurd rfl (h3 y hy)
  · right
    have h2 : ∀ z ∈ W, ∀ q, f0 z ∈ (ct n q).source →
      ((∃ ρ0 > 0, Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2) ((V : Filter ι) ×ˢ 𝓝 z)
      (𝓝 ρ0)) ∧ ∀ k, JC (V : Filter ι) k (fun i x => ct n q (f i x)) (fun x => ct n q (f0 x)) z) := by
      intro z hz q hq
      rcases dich1 hn (H z hz) (hJe z hz) hq with h3 | h3
      · exact absurd h3.self_of_nhds (h1 z hz)
      · exact h3
    have h3 : ∀ z, ∃ r, z ∈ W → 0 < r ∧ Tendsto (fun p : ι × Coordinates n => ρ p.1 p.2)
        ((V : Filter ι) ×ˢ 𝓝 z) (𝓝 r) := by
      intro z
      by_cases hz : z ∈ W
      · obtain ⟨⟨r, hr, h4⟩, -⟩ := h2 z hz _ (mem_ct _)
        exact ⟨r, fun _ => ⟨hr, h4⟩⟩
      · exact ⟨0, fun h => absurd h hz⟩
    choose ρ0 hρ0 using h3
    refine ⟨ρ0, fun z hz => ?_⟩
    have hc := JT.cont (hJe z hz)
    have hq := mem_ct (n := n) (f0 z)
    have h4 := (h2 z hz _ hq).2
    have h5 := JC.contDiffAt_infty h4
    refine ⟨(hρ0 z hz).1, (hρ0 z hz).2, sm_of_chart hc hq h5, ?_, fun q hq => (h2 z hz q hq).2⟩
    have hsrc : ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 z, f p.1 p.2 ∈ (ct n (f0 z)).source :=
      (hJ z hz).eventually ((ct n (f0 z)).open_source.mem_nhds hq)
    haveI : Nontrivial (Coordinates n) := by
      haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      infer_instance
    obtain ⟨r, hr, h6, h7⟩ := conf_lim (l := (V : Filter ι)) (G := mc g (f0 z)) (h := h) (h0 := h0)
      (f := fun i x => ct n (f0 z) (f i x)) (f0 := fun x => ct n (f0 z) (f0 x)) (ρ := ρ) (z := z)
      (mc_smooth g ((ct n (f0 z)).map_source hq)).continuousAt ((H z hz).hh.self_of_nhds 0)
      (H z hz).hp (h4 1) ((H z hz).hr.mono fun p hp => hp.1) (by
        filter_upwards [hsrc, (H z hz).hf, (H z hz).hc] with p h1 h2 h3
        exact (chart_cfm h2 h3 h1).2)
    have h8 : r = ρ0 z := tendsto_nhds_unique h6 (hρ0 z hz).2
    rw [h8] at h7
    exact cfm_of_chart hc hq h5 h7

end

end OMA.P461467

end ModE4

section ModE5

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {ι : Type}
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

omit [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
lemma pt_lim {ι X : Type*} (V : Ultrafilter ι) (f : ι → X → M) :
    ∃ f0 : X → M, ∀ z, Tendsto (fun i => f i z) V (𝓝 (f0 z)) := by
  have : ∀ z, ∃ y, Tendsto (fun i => f i z) V (𝓝 y) := by
    intro z
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (V.map (fun i => f i z)) (by simp)
    exact ⟨y, hy⟩
  choose f0 h using this
  exact ⟨f0, h⟩

lemma nontriv (hn : 0 < n) : Nontrivial (Coordinates n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-- openness of images, uniformly in the family -/
theorem ol (hn : 0 < n) {V : Ultrafilter ι} {g : SmoothMetric n M} {h0 f ρ f0 ρ0 z0}
    (hN : ∀ᶠ z in 𝓝 z0, Nd V g h0 f ρ f0 ρ0 z) (hJ : ∀ᶠ z in 𝓝 z0, JT V f f0 z)
    (hp : Pos (h0 z0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in (V : Filter ι) ×ˢ 𝓝 (f0 z0), ∃ z ∈ ball z0 ε, f p.1 z = p.2 := by
  haveI := nontriv hn
  set q := f0 z0
  have hq : f0 z0 ∈ (ct n q).source := mem_ct q
  have hc := JT.cont hJ
  have hN0 := hN.self_of_nhds
  have h1 : ∀ᶠ z in 𝓝 z0, ∀ k, JC (V : Filter ι) k (fun i x => ct n q (f i x))
      (fun x => ct n q (f0 x)) z := by
    filter_upwards [hN, hc.eventually ((ct n q).open_source.mem_nhds hq)] with z a1 a2
    exact a1.jc q a2
  have h2 : Cfm h0 (mc g q) (fun x => ct n q (f0 x)) (ρ0 z0) z0 := by
    have := Cfm.comp hN0.cf (cfm_ct g hq) hN0.sm (sm_ct hq)
    rwa [one_mul] at this
  obtain ⟨A, hA⟩ := exists_cle (fderiv ℝ (fun x => ct n q (f0 x)) z0) (by
    intro v hv
    refine h2.inj hN0.pos hp v ?_
    rwa [dm_eq])
  obtain ⟨η, η0, h3, h4, h5, h6, h7, h8⟩ := inv_family h1 A hA
  have h9 := (h4.self_of_nhds 0).tendsto
  rw [h3] at h9
  have h10 : Tendsto (fun p : ι × M => (p.1, ct n q p.2)) ((V : Filter ι) ×ˢ 𝓝 q)
      ((V : Filter ι) ×ˢ 𝓝 (ct n q (f0 z0))) :=
    tendsto_fst.prodMk (((ct n q).continuousAt hq).tendsto.comp tendsto_snd)
  have h11 := h9.comp h10
  have h12 : Tendsto (fun p : ι × M => (p.1, η p.1 (ct n q p.2))) ((V : Filter ι) ×ˢ 𝓝 q)
      ((V : Filter ι) ×ˢ 𝓝 z0) := tendsto_fst.prodMk h11
  have hsrc := h12.eventually (hJ.self_of_nhds.eventually ((ct n q).open_source.mem_nhds hq))
  filter_upwards [hsrc, h12.eventually (tendsto_snd.eventually (ball_mem_nhds z0 hε)),
    h10.eventually h5, tendsto_snd.eventually ((ct n q).open_source.mem_nhds hq)] with p a1 a2 a3 a4
  exact ⟨_, a2, (ct n q).injOn a1 a4 a3⟩

variable (n) in
/-- the flat metric -/
def eb : Bi (Coordinates n) := innerSL ℝ

lemma eb_apply (v w : Coordinates n) : eb n v w = inner ℝ v w := rfl

lemma eb_pos : Pos (eb n) := fun v hv => by
  rw [eb_apply]; exact real_inner_self_pos.2 hv

lemma fam_flat {l : Filter ι} {g : SmoothMetric n M} {f : ι → Coordinates n → M}
    {ρ : ι → Coordinates n → ℝ} {Λ : ℝ} {z0 : Coordinates n}
    (hf : ∀ᶠ p in l ×ˢ 𝓝 z0, Sm n (f p.1) p.2)
    (hr : ∀ᶠ p in l ×ˢ 𝓝 z0, 0 < ρ p.1 p.2 ∧ ρ p.1 p.2 ≤ Λ)
    (hc : ∀ᶠ p in l ×ˢ 𝓝 z0, Cfm (fun _ => eb n) (gi g) (f p.1) (ρ p.1 p.2) p.2) :
    Fam l g (fun _ _ => eb n) (fun _ => eb n) f ρ Λ z0 where
  hh := Eventually.of_forall fun z k => JC.const _ _
  hs := Eventually.of_forall fun _ => contDiffAt_const
  hy := Eventually.of_forall fun _ v w => by
    rw [eb_apply, eb_apply, real_inner_comm]
  hp := eb_pos
  hf := hf
  hr := hr
  hc := hc

lemma aff_sm (A : Coordinates n →L[ℝ] Coordinates n) (a : Coordinates n) (s : ℝ)
    (y : Coordinates n) : Sm n (fun y => a + s • A y) y := by
  rw [sm_iff]; fun_prop

lemma aff_dm (A : Coordinates n →L[ℝ] Coordinates n) (a : Coordinates n) (s : ℝ)
    (y : Coordinates n) : dm n (fun y => a + s • A y) y = s • A := by
  rw [dm_eq]
  exact ((A.hasFDerivAt.const_smul s).const_add a).fderiv

lemma cfm_aff (m : Coordinates n → Bi (Coordinates n)) (A : Coordinates n →L[ℝ] Coordinates n)
    (a : Coordinates n) (s : ℝ) (y : Coordinates n) :
    Cfm (fun y => pb A (m (a + s • A y))) m (fun y => a + s • A y) s y := by
  intro v w
  rw [aff_dm, pb_apply]
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

lemma aff_pre {g : SmoothMetric n M} {φ : Coordinates n → M} {r : ℝ} {a : Coordinates n} {s : ℝ}
    {z : Coordinates n} (hs : Sm n φ (a + s • z))
    (hc : Cfm (fun _ => eb n) (gi g) φ r (a + s • z)) :
    Sm n (fun z => φ (a + s • z)) z ∧
      Cfm (fun _ => eb n) (gi g) (fun z => φ (a + s • z)) (s * r) z := by
  have h1 := aff_sm (ContinuousLinearMap.id ℝ (Coordinates n)) a s z
  have h2 := cfm_aff (fun _ => eb n) (ContinuousLinearMap.id ℝ (Coordinates n)) a s z
  refine ⟨Sm.comp (f := fun z => a + s • z) hs h1, ?_⟩
  have h3 := Cfm.comp (c := gi g) (g := φ) (f := fun z => a + s • z) h2 hc h1 hs
  rw [mul_comm s r]
  exact h3

/-- smoothness of the squared factor -/
lemma rsq_smooth (hn : 0 < n) {g : SmoothMetric n M} {h : Coordinates n → Bi (Coordinates n)}
    {f : Coordinates n → M} {r : Coordinates n → ℝ} {z : Coordinates n}
    (hh : ContDiffAt ℝ ∞ h z) (hp : Pos (h z)) (hf : ∀ᶠ y in 𝓝 z, Sm n f y)
    (hc : ∀ᶠ y in 𝓝 z, Cfm h (gi g) f (r y) y) : ContDiffAt ℝ ∞ (fun y => r y ^ 2) z := by
  set q := f z
  have hq : f z ∈ (ct n q).source := mem_ct q
  set e : Coordinates n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ)
  have he : e ≠ 0 := by simp [e]
  have hsrc : ∀ᶠ y in 𝓝 z, f y ∈ (ct n q).source :=
    hf.self_of_nhds.continuousAt.eventually ((ct n q).open_source.mem_nhds hq)
  have hF := (chart_cfm hf.self_of_nhds hc.self_of_nhds hq).1
  have hF1 : ContDiffAt ℝ ∞ (fderiv ℝ (fun y => ct n q (f y))) z :=
    hF.fderiv_right (by simp)
  have hm : ContDiffAt ℝ ∞ (fun y => mc g q (ct n q (f y))) z :=
    ContDiffAt.comp (g := mc g q) (f := fun y => ct n q (f y)) z
      (mc_smooth g ((ct n q).map_source hq)) hF
  have hnum : ContDiffAt ℝ ∞ (fun y => mc g q (ct n q (f y))
      (fderiv ℝ (fun y => ct n q (f y)) y e) (fderiv ℝ (fun y => ct n q (f y)) y e)) z :=
    (hm.clm_apply (hF1.clm_apply contDiffAt_const)).clm_apply (hF1.clm_apply contDiffAt_const)
  have hden : ContDiffAt ℝ ∞ (fun y => h y e e) z :=
    (hh.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hz := hp e he
  refine (hnum.div hden hz.ne').congr_of_eventuallyEq ?_
  filter_upwards [hsrc, hf, hc, hden.continuousAt.eventually (lt_mem_nhds hz)] with y a1 a2 a3 a4
  change r y ^ 2 = _ / h y e e
  beta_reduce
  rw [(chart_cfm a2 a3 a1).2 e e]
  field_simp

lemma r_cont (hn : 0 < n) {g : SmoothMetric n M} {h : Coordinates n → Bi (Coordinates n)}
    {f : Coordinates n → M} {r : Coordinates n → ℝ} {z : Coordinates n}
    (hh : ContDiffAt ℝ ∞ h z) (hp : Pos (h z)) (hf : ∀ᶠ y in 𝓝 z, Sm n f y)
    (hc : ∀ᶠ y in 𝓝 z, Cfm h (gi g) f (r y) y) (hr : ∀ᶠ y in 𝓝 z, 0 ≤ r y) :
    ContinuousAt r z := by
  have h1 := (rsq_smooth hn hh hp hf hc).continuousAt.sqrt
  refine h1.congr ?_
  filter_upwards [hr] with y hy
  exact Real.sqrt_sq hy

/-- sequences of conformal maps of the manifold -/
structure Sq (V : Ultrafilter ℕ) (g γ : SmoothMetric n M) (γi : ℕ → SmoothMetric n M)
    (G : ℕ → M → M) (ρ : ℕ → M → ℝ) : Prop where
  hV : (V : Filter ℕ) ≤ atTop
  hγ : MetricsConvergeSmoothly γi γ
  sm : ∀ i x, Sm n (G i) x
  pos : ∀ i x, 0 < ρ i x
  cf : ∀ i x, Cfm (gi (γi i)) (gi g) (G i) (ρ i x) x
  inj : ∀ i, Function.Injective (G i)

/-- a map read in a source chart -/
lemma Sq.chart {V : Ultrafilter ℕ} {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ) (i : ℕ) (p : M) {z : Coordinates n}
    (hz : z ∈ (ct n p).target) : Sm n (fun z => G i ((ct n p).symm z)) z ∧
      Cfm (mc (γi i) p) (gi g) (fun z => G i ((ct n p).symm z)) (ρ i ((ct n p).symm z)) z := by
  refine ⟨Sm.comp (S.sm i _) (sm_cts hz), ?_⟩
  have := Cfm.comp (cfm_cts (γi i) p z) (S.cf i _) (sm_cts hz) (S.sm i _)
  rwa [mul_one] at this

/-- bounded factors: the family in a chart -/
lemma Sq.fam {V : Ultrafilter ℕ} {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ) (p : M) {z : Coordinates n}
    (hz : z ∈ (ct n p).target) {Λ : ℝ} (hΛ : ∀ᶠ i in V, ∀ x, ρ i x ≤ Λ) :
    Fam (V : Filter ℕ) g (fun i => mc (γi i) p) (mc γ p) (fun i z => G i ((ct n p).symm z))
      (fun i z => ρ i ((ct n p).symm z)) Λ z := by
  have ht : ∀ᶠ y in 𝓝 z, y ∈ (ct n p).target := (ct n p).open_target.mem_nhds hz
  have ht2 : ∀ᶠ q in (V : Filter ℕ) ×ˢ 𝓝 z, q.2 ∈ (ct n p).target := tendsto_snd.eventually ht
  constructor
  · filter_upwards [ht] with y hy k
    exact (mc_JC S.hγ p hy k).mono_left S.hV
  · exact ht2.mono fun q hq => mc_smooth _ hq
  · exact Eventually.of_forall fun q v w => mc_symm _ _ _ _ _
  · exact mc_pos γ hz
  · exact ht2.mono fun q hq => (S.chart q.1 p hq).1
  · filter_upwards [tendsto_fst.eventually hΛ] with q hq
    exact ⟨S.pos _ _, hq _⟩
  · exact ht2.mono fun q hq => (S.chart q.1 p hq).2

lemma aff_joint {V : Ultrafilter ℕ} {z : ℕ → Coordinates n} {z0 : Coordinates n} {s : ℕ → ℝ}
    (hz : Tendsto z V (𝓝 z0)) (hs : Tendsto s V (𝓝 0)) (A : Coordinates n →L[ℝ] Coordinates n)
    (y : Coordinates n) (k : ℕ) :
    JC (V : Filter ℕ) k (fun i y => z i + s i • A y) (fun _ => z0) y := by
  have h1 := (JC.param hz y k).add ((JC.param hs y k).smul (JC.const_fun (l := (V : Filter ℕ))
    (A.contDiff.contDiffAt (x := y) (n := k))))
  refine h1.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun x => ?_)
  simp

lemma jc_pb {V : Ultrafilter ℕ} {k : ℕ} {m : ℕ → Coordinates n → Bi (Coordinates n)}
    {m0 : Coordinates n → Bi (Coordinates n)} {z0 y : Coordinates n}
    {a : ℕ → Coordinates n → Coordinates n} (A : Coordinates n →L[ℝ] Coordinates n)
    (h1 : JC (V : Filter ℕ) k m m0 z0) (h2 : JC (V : Filter ℕ) k a (fun _ => z0) y) :
    JC (V : Filter ℕ) k (fun i y => pb A (m i (a i y))) (fun _ => pb A (m0 z0)) y := by
  have h3 : JC (V : Filter ℕ) k (fun i y => m i (a i y)) (fun _ => m0 z0) y :=
    JC.comp (g := m) (g0 := m0) (f0 := fun _ => z0) h1 h2
  exact JC.clm (pb A) h3

/-- blow up family -/
theorem Sq.blow {V : Ultrafilter ℕ} {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ) (p : M) {z : ℕ → Coordinates n}
    (hz : Tendsto z V (𝓝 (ct n p p))) {s : ℕ → ℝ} (hs : Tendsto s V (𝓝 0))
    (hs0 : ∀ᶠ i in V, 0 < s i) {Λ : ℝ} {N : Set M} (hN : N ∈ 𝓝 p)
    (hρ : ∀ᶠ i in V, ∀ x ∈ N, s i * ρ i x ≤ Λ) (A : Coordinates n →L[ℝ] Coordinates n)
    (hA : ∀ v w, mc γ p (ct n p p) (A v) (A w) = inner ℝ v w) (y : Coordinates n) :
    Fam (V : Filter ℕ) g (fun i y => pb A (mc (γi i) p (z i + s i • A y))) (fun _ => eb n)
      (fun i y => G i ((ct n p).symm (z i + s i • A y)))
      (fun i y => s i * ρ i ((ct n p).symm (z i + s i • A y))) Λ y := by
  have hpt : ct n p p ∈ (ct n p).target := (ct n p).map_source (mem_ct p)
  have hJ := fun y => (aff_joint hz hs A y 0).tendsto
  have ht2 : ∀ᶠ q in (V : Filter ℕ) ×ˢ 𝓝 y, z q.1 + s q.1 • A q.2 ∈ (ct n p).target :=
    (hJ y).eventually ((ct n p).open_target.mem_nhds hpt)
  have hN2 : ∀ᶠ q in (V : Filter ℕ) ×ˢ 𝓝 y, (ct n p).symm (z q.1 + s q.1 • A q.2) ∈ N := by
    have h1 := ((ct n p).continuousAt_symm hpt).tendsto
    rw [(ct n p).left_inv (mem_ct p)] at h1
    exact (h1.comp (hJ y)).eventually hN
  have he : pb A (mc γ p (ct n p p)) = eb n := by
    ext v w
    rw [pb_apply, hA, eb_apply]
  constructor
  · refine Eventually.of_forall fun y k => ?_
    have h1 : JC (V : Filter ℕ) k (fun i => mc (γi i) p) (mc γ p) (ct n p p) :=
      (mc_JC S.hγ p hpt k).mono_left S.hV
    have h2 := jc_pb A h1 (aff_joint hz hs A y k)
    rw [he] at h2
    exact h2
  · filter_upwards [ht2] with q hq
    have h1 := ContDiffAt.comp (g := mc (γi q.1) p) (f := fun y => z q.1 + s q.1 • A y) q.2
      (mc_smooth (γi q.1) hq) (sm_iff.1 (aff_sm A (z q.1) (s q.1) q.2))
    exact ContDiffAt.comp (g := fun b => pb A b) q.2 (pb_smooth A _) h1
  · refine Eventually.of_forall fun q v w => ?_
    rw [pb_apply, pb_apply, mc_symm]
  · exact eb_pos
  · filter_upwards [ht2] with q hq
    exact Sm.comp (f := fun y => z q.1 + s q.1 • A y)
      (g := fun z => G q.1 ((ct n p).symm z)) (S.chart q.1 p hq).1 (aff_sm _ _ _ _)
  · filter_upwards [hN2, tendsto_fst.eventually hρ, tendsto_fst.eventually hs0] with q a1 a2 a3
    exact ⟨mul_pos a3 (S.pos _ _), a2 _ a1⟩
  · filter_upwards [ht2] with q hq
    have := Cfm.comp (f := fun y => z q.1 + s q.1 • A y)
      (g := fun z => G q.1 ((ct n p).symm z)) (cfm_aff (mc (γi q.1) p) A (z q.1) (s q.1) q.2)
      (S.chart q.1 p hq).2 (aff_sm _ _ _ _) (S.chart q.1 p hq).1
    rwa [mul_comm] at this

end

end OMA.P461467

end ModE5

section ModE6

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- injective conformal maps of the flat space -/
structure Pl (g : SmoothMetric n M) (φ : Coordinates n → M) (r : Coordinates n → ℝ) : Prop where
  sm : ∀ y, Sm n φ y
  cf : ∀ y, Cfm (fun _ => eb n) (gi g) φ (r y) y
  pos : ∀ y, 0 < r y
  le1 : ∀ y, r y ≤ 1
  inj : Function.Injective φ

lemma Pl.cont {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 0 < n) : Continuous r :=
  continuous_iff_continuousAt.2 fun z => r_cont hn (h := fun _ => eb n) contDiffAt_const eb_pos
    (Eventually.of_forall P.sm) (Eventually.of_forall P.cf) (Eventually.of_forall fun y => (P.pos y).le)

lemma Pl.cφ {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) : Continuous φ :=
  continuous_iff_continuousAt.2 fun z => (P.sm z).continuousAt

lemma Pl.open {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 0 < n) (a : Coordinates n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (φ a), ∃ z ∈ ball a ε, φ z = x := by
  have hN : ∀ z, Nd (hyperfilter ℕ) g (fun _ => eb n) (fun _ => φ) (fun _ => r) φ r z := by
    intro z
    refine ⟨P.pos z, (P.cont hn).continuousAt.tendsto.comp tendsto_snd, P.sm z, P.cf z, ?_⟩
    intro q hq k
    exact JC.const_fun ((sm_iff.1 (Sm.comp (sm_ct hq) (P.sm z))).of_le (le_inf k))
  have h1 := ol hn (V := hyperfilter ℕ) (f := fun _ => φ) (f0 := φ) (z0 := a)
    (Eventually.of_forall hN)
    (Eventually.of_forall fun z => P.cφ.continuousAt.tendsto.comp tendsto_snd) eb_pos hε
  obtain ⟨pa, h2, pb, h3, h4⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨i, hi⟩ := h2.exists
  exact h3.mono fun x hx => h4 hi hx

lemma Pl.open_ball {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 0 < n) (R : ℝ) : IsOpen (φ '' ball 0 R) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (0 : Coordinates n)) (ε := R)) a ha
  filter_upwards [P.open hn a hε] with x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, h1 hz, rfl⟩

/-- point picking -/
lemma pick {r : Coordinates n → ℝ} (hr : Continuous r) (hp : ∀ y, 0 < r y) {y : Coordinates n}
    {ε : ℝ} (hε : 0 < ε) (hy : ε ≤ ‖y‖ * r y) : ∃ η d, 0 < d ∧ ‖η - y‖ + d ≤ ‖y‖ / 2 ∧
      ε / 2 ≤ r η * d ∧ ∀ z ∈ ball η (d / 2), r z ≤ 2 * r η := by
  have hy0 : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h] at hy; linarith
    · exact h
  obtain ⟨η, hη, hmax⟩ := (isCompact_closedBall y (‖y‖ / 2)).exists_isMaxOn
    ⟨y, mem_closedBall_self (by positivity)⟩
    (f := fun z => r z * (‖y‖ / 2 - ‖z - y‖)) (by fun_prop)
  have h1 := hmax (mem_closedBall_self (x := y) (by positivity : 0 ≤ ‖y‖ / 2))
  simp only [mem_setOf_eq, sub_self, norm_zero, sub_zero] at h1
  have h2 : ε / 2 ≤ r η * (‖y‖ / 2 - ‖η - y‖) := by linarith
  have hd : 0 < ‖y‖ / 2 - ‖η - y‖ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (hp η).le h
    linarith
  refine ⟨η, ‖y‖ / 2 - ‖η - y‖, hd, by linarith, h2, ?_⟩
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h3 : ‖z - y‖ ≤ ‖z - η‖ + ‖η - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h4 : z ∈ closedBall y (‖y‖ / 2) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have h5 := hmax h4
  simp only [mem_setOf_eq] at h5
  have h6 : (‖y‖ / 2 - ‖η - y‖) / 2 ≤ ‖y‖ / 2 - ‖z - y‖ := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (hp z).le
  have h8 : r z * ((‖y‖ / 2 - ‖η - y‖) / 2) ≤ r η * (‖y‖ / 2 - ‖η - y‖) := h7.trans h5
  have h9 : r z * (‖y‖ / 2 - ‖η - y‖) ≤ (2 * r η) * (‖y‖ / 2 - ‖η - y‖) := by linarith
  exact le_of_mul_le_mul_right h9 hd

theorem Pl.sd {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) : ∃ R, ∀ y, R ≤ ‖y‖ → ‖y‖ * r y < ε := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, ∃ y : Coordinates n, (k : ℝ) ≤ ‖y‖ ∧ ε ≤ ‖y‖ * r y := fun k => hcon k
  choose y hy1 hy2 using h1
  have h2 := fun k => pick (P.cont (by omega)) P.pos hε (hy2 k)
  choose η d hd h3 h4 h5 using h2
  have hrη := fun k => P.pos (η k)
  set V : Ultrafilter ℕ := hyperfilter ℕ
  have hV : (V : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let f : ℕ → Coordinates n → M := fun k z => φ (η k + (r (η k))⁻¹ • z)
  let ρ : ℕ → Coordinates n → ℝ := fun k z => (r (η k))⁻¹ * r (η k + (r (η k))⁻¹ • z)
  have hin : ∀ k, ∀ z ∈ ball (0 : Coordinates n) (ε / 4), ‖(r (η k))⁻¹ • z‖ < d k / 2 := by
    intro k z hz
    rw [mem_ball_zero_iff] at hz
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hrη k).le, inv_mul_lt_iff₀ (hrη k)]
    linarith [h4 k]
  obtain ⟨f0, hf0⟩ := pt_lim V f
  have hF : ∀ z ∈ ball (0 : Coordinates n) (ε / 4),
      Fam (V : Filter ℕ) g (fun _ _ => eb n) (fun _ => eb n) f ρ 2 z := by
    intro z hz
    apply fam_flat
    · exact Eventually.of_forall fun p => (aff_pre (P.sm _) (P.cf _)).1
    · filter_upwards [tendsto_snd.eventually (isOpen_ball.mem_nhds hz)] with p hp
      refine ⟨mul_pos (inv_pos.2 (hrη _)) (P.pos _), ?_⟩
      have := h5 p.1 (η p.1 + (r (η p.1))⁻¹ • p.2) (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hin _ _ hp)
      rw [inv_mul_le_iff₀ (hrη _)]
      linarith
    · exact Eventually.of_forall fun p => (aff_pre (P.sm _) (P.cf _)).2
  have h0 : (0 : Coordinates n) ∈ ball (0 : Coordinates n) (ε / 4) := mem_ball_self (by positivity)
  obtain ⟨hJ, h6⟩ := dich hn isOpen_ball (convex_ball _ _).isPreconnected hF (fun z _ => hf0 z)
  rcases h6 with ⟨h6, -⟩ | ⟨ρ0, h6⟩
  · have h7 := (h6 0 h0).comp (tendsto_id.prodMk tendsto_const_nhds : Tendsto (fun i : ℕ => (i, (0 : Coordinates n)))
      (V : Filter ℕ) ((V : Filter ℕ) ×ˢ 𝓝 0))
    have h8 : Tendsto (fun _ : ℕ => (1:ℝ)) (V : Filter ℕ) (𝓝 0) := by
      refine h7.congr fun k => ?_
      simp only [Function.comp, ρ, smul_zero, add_zero]
      exact inv_mul_cancel₀ (hrη k).ne'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h8)
  · have hb : ball (0 : Coordinates n) (ε / 4) ∈ 𝓝 (0 : Coordinates n) := isOpen_ball.mem_nhds h0
    have h7 := ev_pt (ol (by omega) (Filter.mem_of_superset hb h6) (Filter.mem_of_superset hb hJ)
      eb_pos (by positivity : 0 < ε / 4))
    obtain ⟨k, z, hz, hk⟩ := h7.exists
    have h8 : ∀ᶠ l : ℕ in (V : Filter ℕ), 3 * ‖y k‖ ≤ (l : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).filter_mono hV
    obtain ⟨l, ⟨w, hw, hl⟩, h9⟩ := (h7.and h8).exists
    have h10 := P.inj (hk.trans hl.symm)
    simp only at h10
    have a1 := hin k z hz
    have a2 := hin l w hw
    have a3 := h3 k
    have a4 := h3 l
    have a5 : ‖η k + (r (η k))⁻¹ • z‖ ≤ ‖η k - y k‖ + ‖y k‖ + ‖(r (η k))⁻¹ • z‖ := by
      refine (norm_add_le _ _).trans ?_
      have : ‖η k‖ ≤ ‖η k - y k‖ + ‖y k‖ := by
        simpa using norm_add_le (η k - y k) (y k)
      linarith
    have a6 : ‖y l‖ ≤ ‖η l + (r (η l))⁻¹ • w‖ + ‖(r (η l))⁻¹ • w‖ + ‖η l - y l‖ := by
      have : y l = (η l + (r (η l))⁻¹ • w) - (r (η l))⁻¹ • w - (η l - y l) := by abel
      calc ‖y l‖ = ‖(η l + (r (η l))⁻¹ • w) - (r (η l))⁻¹ • w - (η l - y l)‖ := by rw [← this]
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    rw [← h10] at a6
    linarith [hd k, hd l, hy1 l]

end

end OMA.P461467

end ModE6

section ModE7

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

lemma rank_gt (hn : 2 ≤ n) : 1 < Module.rank ℝ (Coordinates n) := by
  rw [← Module.finrank_eq_rank]
  have : Module.finrank ℝ (Coordinates n) = n := by simp
  rw [this]
  exact_mod_cast hn

/-- rescaled factors go to zero -/
lemma Pl.resc {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 2 ≤ n) {z : Coordinates n} (hz : z ≠ 0) :
    Tendsto (fun p : ℕ × Coordinates n => ((p.1 : ℝ) + 1) * r (0 + ((p.1 : ℝ) + 1) • p.2))
      (atTop ×ˢ 𝓝 z) (𝓝 0) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := P.sd hn (by positivity : 0 < ε * (‖z‖ / 2))
  have h1 : ∀ᶠ y : Coordinates n in 𝓝 z, ‖z‖ / 2 < ‖y‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hz0))
  have h2 : ∀ᶠ k : ℕ in atTop, R / (‖z‖ / 2) ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h2.prod_mk h1] with p hp
  obtain ⟨h3, h4⟩ := hp
  have hk : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have h5 : ‖(0 : Coordinates n) + ((p.1 : ℝ) + 1) • p.2‖ = ((p.1 : ℝ) + 1) * ‖p.2‖ := by
    rw [zero_add, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h6 := hR (0 + ((p.1 : ℝ) + 1) • p.2) (by
    rw [h5]
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith)
  rw [h5] at h6
  have h7 := P.pos (0 + ((p.1 : ℝ) + 1) • p.2)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  have h8 : ((p.1 : ℝ) + 1) * r (0 + ((p.1 : ℝ) + 1) • p.2) * (‖z‖ / 2) ≤
      ((p.1 : ℝ) + 1) * r (0 + ((p.1 : ℝ) + 1) • p.2) * ‖p.2‖ :=
    mul_le_mul_of_nonneg_left h4.le (by positivity)
  exact lt_of_mul_lt_mul_right (by linarith : _ * (‖z‖ / 2) < ε * (‖z‖ / 2)) (by positivity)

/-- large spheres shrink to a point outside of the image -/
theorem Pl.sph {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 2 ≤ n) : ∃ p, (∀ y, φ y ≠ p) ∧ ∀ U ∈ 𝓝 p, ∀ R : ℝ, ∃ k : ℝ, R ≤ k ∧ 0 < k ∧
      ∀ y, ‖y‖ = k → φ y ∈ U := by
  haveI := nontriv (n := n) (by omega)
  set V : Ultrafilter ℕ := hyperfilter ℕ
  have hV : (V : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let f : ℕ → Coordinates n → M := fun k z => φ (0 + ((k : ℝ) + 1) • z)
  let ρ : ℕ → Coordinates n → ℝ := fun k z => ((k : ℝ) + 1) * r (0 + ((k : ℝ) + 1) • z)
  obtain ⟨f0, hf0⟩ := pt_lim V f
  have hr0 : ∀ z ∈ ({0}ᶜ : Set (Coordinates n)), Tendsto (fun p : ℕ × Coordinates n => ρ p.1 p.2)
      ((V : Filter ℕ) ×ˢ 𝓝 z) (𝓝 0) := fun z hz =>
    (P.resc hn hz).mono_left (prod_mono_left _ hV)
  have hF : ∀ z ∈ ({0}ᶜ : Set (Coordinates n)),
      Fam (V : Filter ℕ) g (fun _ _ => eb n) (fun _ => eb n) f ρ 1 z := by
    intro z hz
    apply fam_flat
    · exact Eventually.of_forall fun p => (aff_pre (P.sm _) (P.cf _)).1
    · filter_upwards [(hr0 z hz).eventually (gt_mem_nhds one_pos)] with p hp
      exact ⟨mul_pos (by positivity) (P.pos _), hp.le⟩
    · exact Eventually.of_forall fun p => (aff_pre (P.sm _) (P.cf _)).2
  obtain ⟨hJ, h6⟩ := dich hn isOpen_compl_singleton
    (isConnected_compl_singleton_of_one_lt_rank (rank_gt hn) 0).isPreconnected hF
    (fun z _ => hf0 z)
  obtain ⟨e, he⟩ : ∃ e : Coordinates n, ‖e‖ = 1 := exists_norm_eq _ zero_le_one
  have he0 : e ∈ ({0}ᶜ : Set (Coordinates n)) := by
    intro h
    rw [mem_singleton_iff] at h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  rcases h6 with ⟨-, h6⟩ | ⟨ρ0, h6⟩
  swap
  · have h7 := h6 e he0
    exact absurd (tendsto_nhds_unique h7.lim (hr0 e he0)) h7.pos.ne'
  refine ⟨f0 e, ?_, ?_⟩
  · intro a ha
    have h1 := P.open (by omega) a one_pos
    rw [ha] at h1
    have h2 := (hf0 e).eventually h1
    have h3 : ∀ᶠ k : ℕ in (V : Filter ℕ), ‖a‖ + 1 ≤ (k : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).filter_mono hV
    obtain ⟨k, ⟨z, hz, h4⟩, h5⟩ := (h2.and h3).exists
    have h7 := P.inj h4
    rw [mem_ball, dist_eq_norm] at hz
    have h8 : ‖z‖ = k + 1 := by
      rw [h7, zero_add, norm_smul, he, Real.norm_of_nonneg (by positivity), mul_one]
    have h9 : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by simpa using norm_add_le (z - a) a
    linarith
  · intro U hU R
    have h1 : ∀ᶠ k in (V : Filter ℕ), ∀ z ∈ sphere (0 : Coordinates n) 1, f k z ∈ U := by
      refine ev_compact (P := fun p : ℕ × Coordinates n => f p.1 p.2 ∈ U) (isCompact_sphere _ _) ?_
      intro z hz
      have hz0 : z ∈ ({0}ᶜ : Set (Coordinates n)) := by
        intro h
        rw [mem_singleton_iff] at h
        rw [h] at hz
        simp at hz
      have h2 := hJ z hz0
      rw [JT, h6 z hz0 e he0] at h2
      exact h2.eventually hU
    have h3 : ∀ᶠ k : ℕ in (V : Filter ℕ), R ≤ (k : ℝ) :=
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).filter_mono hV
    obtain ⟨k, h4, h5⟩ := (h1.and h3).exists
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨k + 1, by linarith, hk, fun y hy => ?_⟩
    have h7 := h4 (((k : ℝ) + 1)⁻¹ • y) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hk.le, hy]
      exact inv_mul_cancel₀ hk.ne')
    simp only [f] at h7
    rwa [zero_add, smul_inv_smul₀ hk.ne'] at h7

theorem Pl.cl {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) (hn : 2 ≤ n) : ∃ p, (∀ y, φ y ≠ p) ∧ (∀ y, φ y ∈ connectedComponent p) ∧
      (∀ x ∈ connectedComponent p, x ≠ p → ∃ y, φ y = x) ∧
      ∀ U ∈ 𝓝 p, ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → φ y ∈ U := by
  haveI := nontriv (n := n) (by omega)
  obtain ⟨p, hp, hs⟩ := P.sph hn
  have hcomp0 : ∀ y, φ y ∈ connectedComponent (φ 0) := by
    intro y
    have : IsPreconnected (range φ) := isPreconnected_range P.cφ
    exact this.subset_connectedComponent (mem_range_self 0) (mem_range_self y)
  have hpc : p ∈ connectedComponent (φ 0) := by
    rw [← isClosed_connectedComponent.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨k, -, hk, h1⟩ := hs U hU 0
    obtain ⟨y, hy⟩ : ∃ y : Coordinates n, ‖y‖ = k := exists_norm_eq _ hk.le
    exact ⟨φ y, h1 y hy, hcomp0 y⟩
  have hce := connectedComponent_eq hpc
  have key : ∀ U0 ∈ 𝓝 p, ∃ R : ℝ, 0 < R ∧ (∀ y, R ≤ ‖y‖ → φ y ∈ U0) ∧
      ∀ x ∈ connectedComponent p, x ∉ U0 → ∃ y, φ y = x := by
    intro U0 hU0
    have hpt : ct n p p ∈ (ct n p).target := (ct n p).map_source (mem_ct p)
    have h1 : ∀ᶠ w in 𝓝 (ct n p p), w ∈ (ct n p).target ∧ (ct n p).symm w ∈ U0 ∩ {φ 0}ᶜ := by
      have h2 := (ct n p).continuousAt_symm hpt
      have h3 : U0 ∩ {φ 0}ᶜ ∈ 𝓝 ((ct n p).symm (ct n p p)) := by
        rw [(ct n p).left_inv (mem_ct p)]
        exact Filter.inter_mem hU0 (isOpen_compl_singleton.mem_nhds (hp 0).symm)
      have h4 : ∀ᶠ w in 𝓝 (ct n p p), w ∈ (ct n p).target := (ct n p).open_target.mem_nhds hpt
      exact h4.and (h2.eventually h3)
    obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    set c := ct n p p
    have hKt : closedBall c ε ⊆ (ct n p).target := fun w hw => (h2 hw).1
    set U := (ct n p).symm '' ball c ε
    set K := (ct n p).symm '' closedBall c ε
    set S := (ct n p).symm '' sphere c ε
    have hUo : IsOpen U :=
      (ct n p).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hKt)
    have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
      ((ct n p).continuousOn_symm.mono hKt)).isClosed
    have hSc : IsPreconnected S := (isPreconnected_sphere (rank_gt hn) _ _).image _
      ((ct n p).continuousOn_symm.mono (sphere_subset_closedBall.trans hKt))
    have hUK : U ⊆ K := image_mono ball_subset_closedBall
    have hKS : K = U ∪ S := by
      rw [← image_union, ball_union_sphere]
    have hUS : Disjoint U S := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have := (ct n p).symm.injOn (hKt (sphere_subset_closedBall hb))
        (hKt (ball_subset_closedBall ha)) hab
      rw [mem_sphere, this] at hb
      rw [mem_ball] at ha
      exact ha.ne hb
    have hKU0 : K ⊆ U0 := by
      rintro _ ⟨w, hw, rfl⟩
      exact (h2 hw).2.1
    have hK0 : φ 0 ∉ K := by
      rintro ⟨w, hw, hw2⟩
      exact (h2 hw).2.2 hw2
    have hpU : p ∈ U := ⟨c, mem_ball_self hε, (ct n p).left_inv (mem_ct p)⟩
    obtain ⟨k, -, hk, h3⟩ := hs U (hUo.mem_nhds hpU) 0
    set B := φ '' ball 0 k
    set B' := φ '' closedBall 0 k
    have hBo : IsOpen B := P.open_ball (by omega) k
    have hBc : IsClosed B' := ((isCompact_closedBall _ _).image P.cφ).isClosed
    have hBB : B ⊆ B' := image_mono ball_subset_closedBall
    have hB' : ∀ x ∈ B', x ∈ B ∨ x ∈ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall_zero_iff] at hy
      rcases hy.lt_or_eq with h | h
      · exact Or.inl ⟨y, by rwa [mem_ball_zero_iff], rfl⟩
      · exact Or.inr (h3 y h)
    have h4 : S ⊆ B ∪ B'ᶜ := by
      intro x hx
      by_cases hxB : x ∈ B'
      · rcases hB' x hxB with h | h
        · exact Or.inl h
        · exact absurd hx (Set.disjoint_left.1 hUS h)
      · exact Or.inr hxB
    have h5 : Disjoint B B'ᶜ := by
      rw [Set.disjoint_left]
      exact fun x hx hx2 => hx2 (hBB hx)
    rcases hSc.subset_or_subset hBo hBc.isOpen_compl h5 h4 with h6 | h6
    · have h7 : B ∪ U = B' ∪ K := by
        apply Set.Subset.antisymm (union_subset_union hBB hUK)
        rintro x (hx | hx)
        · exact hB' x hx
        · rw [hKS] at hx
          rcases hx with hx | hx
          · exact Or.inr hx
          · exact Or.inl (h6 hx)
      have h8 : IsClopen (B ∪ U) := by
        constructor
        · rw [h7]; exact hBc.union hKc
        · exact hBo.union hUo
      have h9 := h8.connectedComponent_subset (Or.inr hpU)
      refine ⟨k, hk, ?_, ?_⟩
      · intro y hy
        have h10 := hcomp0 y
        rw [hce] at h10
        rcases h9 h10 with ⟨z, hz, h11⟩ | h11
        · have := P.inj h11
          rw [mem_ball_zero_iff, this] at hz
          linarith
        · exact hKU0 (hUK h11)
      · intro x hx hx2
        rcases h9 hx with ⟨z, hz, h11⟩ | h11
        · exact ⟨z, h11⟩
        · exact absurd (hKU0 (hUK h11)) hx2
    · exfalso
      have h7 : B' \ U = B \ K := by
        ext x
        constructor
        · rintro ⟨hx, hx2⟩
          refine ⟨(hB' x hx).resolve_right hx2, ?_⟩
          rw [hKS]
          rintro (hx3 | hx3)
          · exact hx2 hx3
          · exact h6 hx3 hx
        · rintro ⟨hx, hx2⟩
          exact ⟨hBB hx, fun h => hx2 (hUK h)⟩
      have h8 : IsClopen (B' \ U) := by
        constructor
        · exact hBc.sdiff hUo
        · rw [h7]; exact hBo.sdiff hKc
      have h9 := h8.connectedComponent_subset (x := φ 0) (by
        rw [h7]
        exact ⟨⟨0, mem_ball_self hk, rfl⟩, hK0⟩)
      exact (h9 hpc).2 hpU
  refine ⟨p, hp, fun y => hce ▸ hcomp0 y, ?_, ?_⟩
  · intro x hx hxp
    obtain ⟨R, -, -, h1⟩ := key {x}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hxp))
    exact h1 x hx (by simp)
  · intro U hU
    obtain ⟨R, hR, h1, -⟩ := key U hU
    exact ⟨R, hR, h1⟩

end

end OMA.P461467

end ModE7

section ModE8

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- two segments going around the centre -/
lemma punct_seg (hn : 2 ≤ Module.finrank ℝ E) {x0 x y : E} {R : ℝ} (hx : x ∈ ball x0 R)
    (hy : y ∈ ball x0 R) (hx0 : x ≠ x0) (hy0 : y ≠ x0) :
    ∃ w ∈ ball x0 R, w ≠ x0 ∧ x0 ∉ segment ℝ x w ∧ x0 ∉ segment ℝ w y := by
  have hR : 0 < R := pos_of_mem_ball hx
  by_cases h : x0 ∈ segment ℝ x y
  swap
  · refine ⟨x, hx, hx0, ?_, h⟩
    rw [segment_same]
    exact fun h => hx0 h.symm
  obtain ⟨a, b, ha, hb, hab, h1⟩ := h
  have hu : x - x0 ≠ 0 := sub_ne_zero.2 hx0
  have hv : y - x0 ≠ 0 := sub_ne_zero.2 hy0
  have h2 : a • (x - x0) + b • (y - x0) = 0 := by
    have : a • (x - x0) + b • (y - x0) = (a • x + b • y) - (a + b) • x0 := by module
    rw [this, h1, hab, one_smul, sub_self]
  obtain ⟨e, he⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by omega) hu
  rw [LinearIndependent.pair_iff] at he
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [h2] at hab; norm_num at hab
    · exact hu h2
  set δ := R / (2 * (‖e‖ + 1))
  have hδ : 0 < δ := by positivity
  have he0 : e ≠ 0 := by
    rintro rfl
    have := (he 0 1 (by simp)).2
    exact one_ne_zero this
  refine ⟨x0 + δ • e, ?_, ?_, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    have : δ * (‖e‖ + 1) = R / 2 := by simp only [δ]; field_simp
    nlinarith [norm_nonneg e]
  · intro h
    rw [add_eq_left, smul_eq_zero] at h
    exact h.elim hδ.ne' he0
  · rintro ⟨a', b', ha', hb', hab', h3⟩
    have h4 : a' • (x - x0) + (b' * δ) • e = 0 := by
      have : a' • (x - x0) + (b' * δ) • e = (a' • x + b' • (x0 + δ • e)) - (a' + b') • x0 := by module
      rw [this, h3, hab', one_smul, sub_self]
    obtain ⟨h5, h6⟩ := he _ _ h4
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rw [h5, h7] at hab'; norm_num at hab'
    · exact hδ.ne' h7
  · rintro ⟨a', b', ha', hb', hab', h3⟩
    have h4 : a' • (δ • e) + b' • (y - x0) = 0 := by
      have : a' • (δ • e) + b' • (y - x0) = (a' • (x0 + δ • e) + b' • y) - (a' + b') • x0 := by module
      rw [this, h3, hab', one_smul, sub_self]
    have h5 : (-(b' * a)) • (x - x0) + (b * a' * δ) • e = 0 := by
      have : (-(b' * a)) • (x - x0) + (b * a' * δ) • e =
        b • (a' • (δ • e) + b' • (y - x0)) - b' • (a • (x - x0) + b • (y - x0)) := by module
      rw [this, h4, h2]; simp
    obtain ⟨h6, h7⟩ := he _ _ h5
    have h8 : a' = 0 := by
      rcases mul_eq_zero.1 h7 with h7 | h7
      · exact (mul_eq_zero.1 h7).resolve_left hb0
      · exact absurd h7 hδ.ne'
    have h9 : a = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h6) with h | h
      · rw [h8, h] at hab'; norm_num at hab'
      · exact h
    rw [h9, zero_smul, zero_add, smul_eq_zero] at h2
    exact h2.elim hb0 hv

lemma ev_punct {P : E → Prop} {x0 : E} (h : ∀ᶠ x in 𝓝[≠] x0, P x) :
    ∃ R > 0, ∀ x ∈ ball x0 R, x ≠ x0 → P x := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨R, hR, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨R, hR, fun x hx hx0 => h1 x hx hx0⟩

lemma ev_punct_near {P : E → Prop} {x0 : E} (h : ∀ᶠ x in 𝓝[≠] x0, P x) :
    ∀ᶠ x in 𝓝[≠] x0, ∀ᶠ y in 𝓝 x, P y := by
  have h1 := eventually_eventually_nhdsWithin.2 h
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
  rwa [(isOpen_compl_singleton (x := x0)).nhdsWithin_eq hx0] at hx

lemma seg_ball {x0 x y : E} {R : ℝ} (hx : x ∈ ball x0 R) (hy : y ∈ ball x0 R) :
    segment ℝ x y ⊆ ball x0 R := (convex_ball x0 R).segment_subset hx hy

lemma ss_bdd (hn : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 1 ≤ κ) {h G : E → Bi E} {f : E → E}
    {r : E → ℝ} {x0 : E} (H : ∀ᶠ x in 𝓝[≠] x0, Cf0 h G f r x)
    (B : ∀ᶠ x in 𝓝[≠] x0, Bd κ h G f r x) : ∃ C, 0 < C ∧ ∀ᶠ x in 𝓝[≠] x0, SS h r x ≤ C := by
  obtain ⟨C, hC, h1⟩ := SS_deriv (E := E) hn hκ
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨R, hR, h2⟩ := ev_punct ((ev_punct_near H).and B)
  have hpos : ∀ x ∈ ball x0 R, x ≠ x0 → 0 < SS h r x := by
    intro x hx hx0
    have H0 := (h2 x hx hx0).1.self_of_nhds
    exact mul_pos (uu_pos H0.rp) (by linarith [NN_nonneg H0])
  choose! S' h3 h4 using fun x (hx : x ∈ ball x0 R ∧ x ≠ x0) =>
    h1 h G f r x (h2 x hx.1 hx.2).1 (h2 x hx.1 hx.2).2
  have h5 : ∀ x ∈ ball x0 R, ∀ y ∈ ball x0 R, x0 ∉ segment ℝ x y →
      SS h r y ≤ SS h r x * Real.exp (C * (2 * R)) := by
    intro x hx y hy hxy
    have h6 : ∀ z ∈ segment ℝ x y, z ∈ ball x0 R ∧ z ≠ x0 := fun z hz =>
      ⟨seg_ball hx hy hz, fun h => hxy (h ▸ hz)⟩
    have hx1 := h6 x (left_mem_segment ℝ x y)
    refine (gronwall (convex_segment x y) (fun z hz => h3 z (h6 z hz))
      (fun z hz => hpos z (h6 z hz).1 (h6 z hz).2) (fun z hz => h4 z (h6 z hz))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hpos x hx1.1 hx1.2).le
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [mem_ball, dist_eq_norm] at hx hy
    have : ‖y - x‖ ≤ ‖y - x0‖ + ‖x - x0‖ := by
      have := norm_sub_le (y - x0) (x - x0)
      simpa using this
    linarith
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = R / 2 := exists_norm_eq _ (by positivity)
  have hb : x0 + e ∈ ball x0 R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he]; linarith
  have hb0 : x0 + e ≠ x0 := by
    intro h
    rw [add_eq_left] at h
    rw [h, norm_zero] at he
    linarith
  refine ⟨SS h r (x0 + e) * Real.exp (C * (2 * R)) * Real.exp (C * (2 * R)), ?_, ?_⟩
  · have := hpos _ hb hb0
    positivity
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds x0 hR] with x hx hx0
    obtain ⟨w, hw, hw0, h6, h7⟩ := punct_seg (by omega) hb hx hb0 hx0
    refine (h5 w hw x hx h7).trans ?_
    exact mul_le_mul_of_nonneg_right (h5 _ hb w hw h6) (Real.exp_pos _).le

open Classical in
/-- extension of a solution of a total differential system through a point -/
theorem ext_pt (hn : 2 ≤ Module.finrank ℝ E) {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] {Ξ : E → X} {S : A × X → E →L[ℝ] X}
    {a : E → A} {x0 : E} (h1 : ∀ᶠ x in 𝓝[≠] x0, HasFDerivAt Ξ (S (a x, Ξ x)) x)
    {C : ℝ} (h2 : ∀ᶠ x in 𝓝[≠] x0, ‖Ξ x‖ ≤ C)
    (h3 : ∀ U : Ultrafilter E, (U : Filter E) ≤ 𝓝[≠] x0 → ∀ ξ, Tendsto Ξ U (𝓝 ξ) →
      ContDiffAt ℝ ∞ S (a x0, ξ)) (h4 : ContDiffAt ℝ ∞ a x0) :
    ∃ ξ, Tendsto Ξ (𝓝[≠] x0) (𝓝 ξ) ∧ ContDiffAt ℝ ∞ S (a x0, ξ) ∧
      ContDiffAt ℝ ∞ (Function.update Ξ x0 ξ) x0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C1, h5⟩ := bdd_of_ultra (F := 𝓝[≠] x0) (g := fun x => S (a x, Ξ x)) (by
    intro U hU
    obtain ⟨ξ, hξ⟩ := ultra_lim U (hU h2)
    have h6 : Tendsto (fun x => (a x, Ξ x)) U (𝓝 (a x0, ξ)) :=
      (h4.continuousAt.tendsto.mono_left (hU.trans nhdsWithin_le_nhds)).prodMk_nhds hξ
    exact ⟨_, (h3 U hU ξ hξ).continuousAt.tendsto.comp h6⟩)
  obtain ⟨R, hR, h6⟩ := ev_punct (h1.and h5)
  have hC1 : 0 ≤ C1 := by
    obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = R / 2 := exists_norm_eq _ (by positivity)
    refine (norm_nonneg _).trans (h6 (x0 + e) ?_ ?_).2
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, he]; linarith
    · intro h
      rw [add_eq_left] at h
      rw [h, norm_zero] at he
      linarith
  have h7 : ∀ x ∈ ball x0 R, ∀ y ∈ ball x0 R, x0 ∉ segment ℝ x y → ‖Ξ y - Ξ x‖ ≤ C1 * ‖y - x‖ := by
    intro x hx y hy hxy
    have h8 : ∀ z ∈ segment ℝ x y, z ∈ ball x0 R ∧ z ≠ x0 := fun z hz =>
      ⟨seg_ball hx hy hz, fun h => hxy (h ▸ hz)⟩
    exact (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (h6 z (h8 z hz).1 (h8 z hz).2).1.hasFDerivWithinAt)
      (fun z hz => (h6 z (h8 z hz).1 (h8 z hz).2).2) (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)
  have hd : ∀ {δ : ℝ} {x y : E}, x ∈ ball x0 δ → y ∈ ball x0 δ → ‖y - x‖ ≤ 2 * δ := by
    intro δ x y hx hy
    rw [mem_ball, dist_eq_norm] at hx hy
    have := norm_sub_le (y - x0) (x - x0)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have h8 : ∀ δ ≤ R, ∀ x ∈ ball x0 δ, ∀ y ∈ ball x0 δ, x ≠ x0 → y ≠ x0 →
      ‖Ξ y - Ξ x‖ ≤ C1 * (2 * δ) + C1 * (2 * δ) := by
    intro δ hδ x hx y hy hx0 hy0
    obtain ⟨w, hw, hw0, h9, h10⟩ := punct_seg hn hx hy hx0 hy0
    have hs := ball_subset_ball hδ (x := x0)
    have k1 := h7 x (hs hx) w (hs hw) h9
    have k2 := h7 w (hs hw) y (hs hy) h10
    have k3 := norm_add_le (Ξ y - Ξ w) (Ξ w - Ξ x)
    rw [sub_add_sub_cancel] at k3
    have k4 := mul_le_mul_of_nonneg_left (hd hx hw) hC1
    have k5 := mul_le_mul_of_nonneg_left (hd hw hy) hC1
    linarith
  -- the limit
  set U := Ultrafilter.of (𝓝[≠] x0)
  have hU : (U : Filter E) ≤ 𝓝[≠] x0 := Ultrafilter.of_le _
  obtain ⟨ξ, hξ⟩ := ultra_lim U (hU h2)
  have hlim : Tendsto Ξ (𝓝[≠] x0) (𝓝 ξ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := min R (ε / (8 * (C1 + 1)))
    have hδ : 0 < δ := by positivity
    have hδ2 : C1 * (2 * δ) + C1 * (2 * δ) ≤ ε / 2 := by
      have : δ ≤ ε / (8 * (C1 + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have k1 : ∀ᶠ x in 𝓝[≠] x0, x ∈ ball x0 δ ∧ x ≠ x0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x0 hδ), self_mem_nhdsWithin]
        with x a1 a2
      exact ⟨a1, a2⟩
    have k1' : ∀ᶠ x in (U : Filter E), x ∈ ball x0 δ ∧ x ≠ x0 := hU k1
    obtain ⟨y, ⟨k2, k3⟩, k4⟩ := (k1'.and
      (Metric.tendsto_nhds.1 hξ (ε / 2) (by positivity))).exists
    filter_upwards [k1] with x hx
    have k5 := h8 δ (min_le_left _ _) y k2 x hx.1 k3 hx.2
    have k6 := dist_triangle (Ξ x) (Ξ y) ξ
    rw [dist_eq_norm (Ξ x) (Ξ y)] at k6
    linarith
  have hS := h3 U hU ξ hξ
  refine ⟨ξ, hlim, hS, ?_⟩
  set Ψ := Function.update Ξ x0 ξ
  have hΨ0 : Ψ x0 = ξ := Function.update_self _ _ _
  have hΨc : ContinuousAt Ψ x0 := continuousAt_update_same.2 hlim
  have hΨ : ∀ x, x ≠ x0 → Ψ =ᶠ[𝓝 x] Ξ := by
    intro x hx
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact Function.update_of_ne hy _ _
  have hSc : ContinuousAt (fun x => S (a x, Ψ x)) x0 := by
    have k1 : ContinuousAt (fun x => (a x, Ψ x)) x0 := h4.continuousAt.prodMk hΨc
    have k2 : ContinuousAt S (a x0, Ψ x0) := by rw [hΨ0]; exact hS.continuousAt
    exact ContinuousAt.comp (g := S) (f := fun x => (a x, Ψ x)) k2 k1
  have h9 : ∀ x ∈ ball x0 R, x ≠ x0 → HasFDerivAt Ψ (S (a x, Ψ x)) x := by
    intro x hx hx0
    have := (h6 x hx hx0).1
    rw [(hΨ x hx0).eq_of_nhds]
    exact this.congr_of_eventuallyEq (hΨ x hx0)
  have h10 : HasFDerivAt Ψ (S (a x0, Ψ x0)) x0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    set D := S (a x0, Ψ x0)
    have k1 : ∀ᶠ x in 𝓝 x0, ‖S (a x, Ψ x) - D‖ < ε := by
      have := Metric.tendsto_nhds.1 hSc.tendsto ε hε
      simpa only [dist_eq_norm] using this
    obtain ⟨δ, hδ, k2⟩ := Metric.eventually_nhds_iff_ball.1 (k1.and (ball_mem_nhds x0 hR))
    filter_upwards [ball_mem_nhds x0 hδ] with x hx
    by_cases hx0 : x = x0
    · simp [hx0]
    let γ : ℝ → E := fun t => x + t • (x0 - x)
    have hγ1 : Tendsto γ (𝓝[<] 1) (𝓝 x0) := by
      have : ContinuousAt γ 1 := by fun_prop
      have h := this.tendsto
      simp only [γ, one_smul, add_sub_cancel] at h
      exact h.mono_left nhdsWithin_le_nhds
    have k3 : ∀ᶠ t in 𝓝[<] (1:ℝ), ‖(Ψ (γ t) - D (γ t)) - (Ψ x - D x)‖ ≤ ε * ‖x0 - x‖ := by
      have : Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT one_pos
      filter_upwards [this] with t ht
      have k4 : ∀ z ∈ segment ℝ x (γ t), z ∈ ball x0 δ ∧ z ≠ x0 := by
        intro z hz
        rw [segment_eq_image'] at hz
        obtain ⟨s, hs, rfl⟩ := hz
        have e1 : x + s • (γ t - x) - x0 = (1 - s * t) • (x - x0) := by
          simp only [γ]; module
        have hst : s * t < 1 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        have hst0 : 0 ≤ s * t := mul_nonneg hs.1 ht.1.le
        constructor
        · rw [mem_ball, dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (by linarith)]
          rw [mem_ball, dist_eq_norm] at hx
          nlinarith [norm_nonneg (x - x0)]
        · intro h
          have h' : x + s • (γ t - x) - x0 = 0 := sub_eq_zero.2 h
          rw [e1, smul_eq_zero] at h'
          rcases h' with h' | h'
          · linarith
          · exact hx0 (sub_eq_zero.1 h')
      have k5 := (convex_segment x (γ t)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => Ψ z - D z) (f' := fun z => S (a z, Ψ z) - D) (C := ε)
        (fun z hz => ((h9 z (k2 z (k4 z hz).1).2 (k4 z hz).2).sub D.hasFDerivAt).hasFDerivWithinAt)
        (fun z hz => (k2 z (k4 z hz).1).1.le) (left_mem_segment ℝ x (γ t))
        (right_mem_segment ℝ x (γ t))
      refine k5.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
      simp only [γ, add_sub_cancel_left, norm_smul]
      rw [Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg (x0 - x), ht.2]
    have k6 : Tendsto (fun t => ‖(Ψ (γ t) - D (γ t)) - (Ψ x - D x)‖) (𝓝[<] 1)
        (𝓝 ‖(Ψ x0 - D x0) - (Ψ x - D x)‖) :=
      (((hΨc.tendsto.comp hγ1).sub ((D.continuous.tendsto x0).comp hγ1)).sub
        tendsto_const_nhds).norm
    have k7 := le_of_tendsto k6 k3
    have e2 : Ψ x - Ψ x0 - D (x - x0) = -((Ψ x0 - D x0) - (Ψ x - D x)) := by
      rw [map_sub]; abel
    rw [e2, norm_neg, norm_sub_rev x x0]
    exact k7
  have h11 : ∀ᶠ x in 𝓝 x0, HasFDerivAt Ψ (S (a x, Ψ x)) x := by
    filter_upwards [ball_mem_nhds x0 hR] with x hx
    by_cases hx0 : x = x0
    · rw [hx0]; exact h10
    · exact h9 x hx hx0
  have h12 : ∀ k : ℕ, ContDiffAt ℝ k Ψ x0 := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero, contDiffAt_zero]
      refine ⟨ball x0 R, ball_mem_nhds x0 hR, fun x hx => ?_⟩
      by_cases hx0 : x = x0
      · rw [hx0]; exact hΨc.continuousWithinAt
      · exact (h9 x hx hx0).continuousAt.continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun x => S (a x, Ψ x), ?_, ?_⟩
      · exact ⟨_, h11, fun x hx => hx⟩
      · have k1 : ContDiffAt ℝ k S (a x0, Ψ x0) := by rw [hΨ0]; exact hS.of_le (le_inf k)
        exact ContDiffAt.comp (g := S) (f := fun x => (a x, Ψ x)) x0 k1
          ((h4.of_le (le_inf k)).prodMk ih)
  exact contDiffAt_infty.2 h12

end

end OMA.P461467

end ModE8

section ModE9

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x0 y0 : E}

variable (E) in
def fE : Bi E := innerSL ℝ

lemma fE_apply (v w : E) : fE E v w = inner ℝ v w := rfl

lemma fE_pos : Pos (fE E) := fun v hv => by
  rw [fE_apply]; exact real_inner_self_pos.2 hv

lemma cf0_mk [Nontrivial E] {ρ : E → ℝ} {x : E}
    (g1 : ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ G y) (g2 : ∀ᶠ y in 𝓝 (f x), ∀ v w, G y v w = G y w v)
    (g3 : Pos (G (f x))) (h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y)
    (h3 : ∀ᶠ y in 𝓝 x, ∀ v w, h y v w = h y w v) (h4 : Pos (h x))
    (f2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (r1 : ∀ᶠ y in 𝓝 x, 0 < ρ y)
    (c1 : ∀ᶠ y in 𝓝 x, ∀ v w, G (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) = ρ y ^ 2 * h y v w) :
    Cf0 h G f (fun x => ρ x ^ 2) x := by
  have hs : Tendsto (Prod.snd : Unit × E → E) (pure () ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have h5 := ev_Cf0 (l := (pure () : Filter Unit)) (h := fun _ => h) (h0 := h) (f := fun _ => f)
    (f0 := f) (ρ := fun _ => ρ) (z0 := x) (G := G) g1 g2 g3
    (JC.const_fun (h2.self_of_nhds.of_le (by simp)))
    (hs.eventually h2) (hs.eventually h3) h4
    (JC.const_fun (f2.self_of_nhds.of_le (by simp)))
    (hs.eventually f2) (hs.eventually r1) (hs.eventually c1)
  have h6 := ev_pt h5
  simpa using h6

lemma pos_ev_k {b0 : Bi E} (hp : Pos b0) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ b in 𝓝 b0, ∀ v, ‖v‖ ^ 2 ≤ κ * b v v := by
  obtain ⟨c, hc, h1⟩ := pos_nhds b0 hp
  refine ⟨1 / c, by positivity, h1.mono fun b hb v => ?_⟩
  have := hb v
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith

lemma ww_flat (d a b c : E) (x : E) : WW h (fun _ => fE E) f r x d a b c = 0 := by
  have h1 : ∀ y : E, Gam (fun _ : E => fE E) y = 0 := by
    intro y
    ext v w
    apply Pos.inj (fE_pos (E := E))
    intro c
    have := Gam_spec (h := fun _ : E => fE E) (x := y) fE_pos v w c
    simpa using this
  have h2 : Gam (fun _ : E => fE E) = fun _ => 0 := funext h1
  simp [WW, RG, h2]

lemma bd_punct (hh : ContDiffAt ℝ ∞ h x0) (hp : Pos (h x0)) {q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ᶠ x in 𝓝[≠] x0, ∀ d a b c, |WW h G f r x d a b c| ≤ q * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖)) :
    ∃ κ, 1 ≤ κ ∧ ∀ᶠ x in 𝓝[≠] x0, Bd κ h G f r x := by
  have hle : 𝓝[≠] x0 ≤ 𝓝 x0 := nhdsWithin_le_nhds
  have e1 : ContDiffAt ℝ ∞ (fderiv ℝ h) x0 := hh.fderiv_right (by simp)
  have e2 := Gam_smooth hp hh
  have e3 : ContDiffAt ℝ ∞ (fderiv ℝ (Gam h)) x0 := e2.fderiv_right (by simp)
  have a1 := ev_bdd (hh.continuousAt.tendsto.mono_left hle)
  have a2 := ev_bdd (e1.continuousAt.tendsto.mono_left hle)
  have a3 := ev_bdd (e2.continuousAt.tendsto.mono_left hle)
  have a4 := ev_bdd (e3.continuousAt.tendsto.mono_left hle)
  obtain ⟨k0, hk0, hk⟩ := pos_ev_k hp
  have a5 := (hh.continuousAt.tendsto.mono_left hle).eventually hk
  generalize ‖h x0‖ + 1 = k1 at a1
  generalize ‖fderiv ℝ h x0‖ + 1 = k2 at a2
  generalize ‖Gam h x0‖ + 1 = k3 at a3
  generalize ‖fderiv ℝ (Gam h) x0‖ + 1 = k4 at a4
  obtain ⟨κ, m0, m1, m2, m3, m4, m5, m6⟩ : ∃ κ : ℝ, 1 ≤ κ ∧ k1 ≤ κ ∧ k2 ≤ κ ∧ k3 ≤ κ ∧ k4 ≤ κ ∧
      k0 ≤ κ ∧ q ≤ κ := by
    refine ⟨1 + |k1| + |k2| + |k3| + |k4| + k0 + q, ?_⟩
    have := abs_nonneg k1; have := abs_nonneg k2; have := abs_nonneg k3; have := abs_nonneg k4
    have := le_abs_self k1; have := le_abs_self k2; have := le_abs_self k3; have := le_abs_self k4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨κ, m0, ?_⟩
  filter_upwards [a1, a2, a3, a4, a5, hw] with x b1 b2 b3 b4 b5 b6
  refine ⟨b1.trans m1, fun v => (b5 v).trans ?_, b2.trans m2, b3.trans m3, b4.trans m4,
    fun d a b c => (b6 d a b c).trans (mul_le_mul_of_nonneg_right m6 (by positivity))⟩
  have h2 : 0 ≤ h x v v := by
    have := b5 v
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg ‖v‖]
  exact mul_le_mul_of_nonneg_right m5 h2

lemma ww_punct (hh : ContDiffAt ℝ ∞ h x0) (g1 : ContDiffAt ℝ ∞ G y0) (g3 : Pos (G y0))
    (hf : Tendsto f (𝓝[≠] x0) (𝓝 y0)) {L : ℝ} (hL : 0 ≤ L) (hr : ∀ᶠ x in 𝓝[≠] x0, r x ≤ L)
    (H : ∀ᶠ x in 𝓝[≠] x0, Cf0 h G f r x) : ∃ q, 0 ≤ q ∧
    ∀ᶠ x in 𝓝[≠] x0, (∀ d a b c, |WW h G f r x d a b c| ≤ q * (‖d‖ * ‖a‖ * ‖b‖ * ‖c‖)) ∧
      ∀ v, ‖fderiv ℝ f x v‖ ≤ q * ‖v‖ := by
  have hle : 𝓝[≠] x0 ≤ 𝓝 x0 := nhdsWithin_le_nhds
  have e2 := Gam_smooth g3 g1
  have e3 : ContDiffAt ℝ ∞ (fderiv ℝ (Gam G)) y0 := e2.fderiv_right (by simp)
  have a1 := ev_bdd (hh.continuousAt.tendsto.mono_left hle)
  have a2 := ev_bdd (g1.continuousAt.tendsto.comp hf)
  have a3 := ev_bdd (e2.continuousAt.tendsto.comp hf)
  have a4 := ev_bdd (e3.continuousAt.tendsto.comp hf)
  obtain ⟨k0, hk0, hk⟩ := pos_ev_k g3
  have a5 := (g1.continuousAt.tendsto.comp hf).eventually hk
  generalize ‖h x0‖ + 1 = k1 at a1
  generalize ‖G y0‖ + 1 = k2 at a2
  generalize ‖Gam G y0‖ + 1 = k3 at a3
  generalize ‖fderiv ℝ (Gam G) y0‖ + 1 = k4 at a4
  obtain ⟨κ, m0, m1, m2, m3, m4, m5⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ k1 ≤ κ ∧ k2 ≤ κ ∧ k3 ≤ κ ∧ k4 ≤ κ ∧
      k0 ≤ κ := by
    refine ⟨|k1| + |k2| + |k3| + |k4| + k0, ?_⟩
    have := abs_nonneg k1; have := abs_nonneg k2; have := abs_nonneg k3; have := abs_nonneg k4
    have := le_abs_self k1; have := le_abs_self k2; have := le_abs_self k3; have := le_abs_self k4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  set q1 := κ * (2 * κ + 2 * κ^2) * κ^4 * L with hq1
  have hq0 : 0 ≤ q1 := by positivity
  have hs0 : 0 ≤ κ * √L := by positivity
  refine ⟨q1 + κ * √L, by positivity, ?_⟩
  filter_upwards [a1, a2, a3, a4, a5, hr, H] with x b1 b2 b3 b4 b5 b6 H0
  have cG : ∀ v, ‖v‖^2 ≤ κ * G (f x) v v := by
    intro v
    refine (b5 v).trans ?_
    have h2 : 0 ≤ G (f x) v v := by
      have := b5 v
      simp only [Function.comp] at this
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg ‖v‖]
    exact mul_le_mul_of_nonneg_right m5 h2
  constructor
  · intro d a b c
    refine (WW_bound m0 H0 (b1.trans m1) cG (b2.trans m2) (b3.trans m3) (b4.trans m4) b6 d a b c).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro v
    refine (Y_bound m0 H0 (b1.trans m1) cG v).trans ?_
    have h5 : κ * √(r x) ≤ κ * √L := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b6) m0
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)

lemma uu_sq {ρ : E → ℝ} {x : E} (h : 0 < ρ x) : uu (fun x => ρ x ^ 2) x = (ρ x)⁻¹ := by
  simp only [uu]
  rw [Real.sqrt_sq h.le]

lemma jt_smooth (hh : ContDiffAt ℝ ∞ h x0) (hp : Pos (h x0)) : ContDiffAt ℝ ∞ (jt h) x0 := by
  have e1 : ContDiffAt ℝ ∞ (fderiv ℝ h) x0 := hh.fderiv_right (by simp)
  have e2 := Gam_smooth hp hh
  have e3 : ContDiffAt ℝ ∞ (fderiv ℝ (Gam h)) x0 := e2.fderiv_right (by simp)
  exact hh.prodMk (e1.prodMk (e2.prodMk e3))

/-- the local inverse of a conformal map is conformal -/
lemma inv_cf [Nontrivial E] {F : E → E} {ρ : E → ℝ} {z : E} (F1 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y)
    (hr : 0 < ρ z) (F2 : ∀ v w, G (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) = ρ z ^ 2 * fE E v w)
    (hf : ∀ᶠ y in 𝓝 z, f (F y) = y) : ContDiffAt ℝ ∞ f (F z) ∧
      ∀ v w, fE E (fderiv ℝ f (F z) v) (fderiv ℝ f (F z) w) = ((ρ z)⁻¹) ^ 2 * G (F z) v w := by
  obtain ⟨A, hA⟩ := exists_cle (fderiv ℝ F z) (by
    intro v hv
    by_contra h
    have h1 := F2 v v
    rw [hv] at h1
    simp only [map_zero] at h1
    have := mul_pos (pow_pos hr 2) (fE_pos v h)
    linarith)
  obtain ⟨Φ, h1, h2, h3, h4⟩ := inv_smooth F1 A hA
  have h5 : f =ᶠ[𝓝 (F z)] Φ := by
    have h6 : Tendsto Φ (𝓝 (F z)) (𝓝 z) := by
      have := h2.self_of_nhds.continuousAt.tendsto
      rwa [h1] at this
    filter_upwards [h3, h6.eventually hf] with y a1 a2
    rw [a1] at a2
    exact a2
  have h6 : ContDiffAt ℝ ∞ f (F z) := h2.self_of_nhds.congr_of_eventuallyEq h5
  refine ⟨h6, ?_⟩
  have h7 : (fderiv ℝ f (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp z (h6.differentiableAt (by simp)) (F1.self_of_nhds.differentiableAt (by simp))]
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := f ∘ F) (f := fun y => y) hf]
    exact fderiv_id'
  have h8 : ∀ v, fderiv ℝ f (F z) (A v) = v := by
    intro v
    have := DFunLike.congr_fun h7 v
    rw [hA] at this
    exact this
  intro v w
  obtain ⟨v, rfl⟩ := A.surjective v
  obtain ⟨w, rfl⟩ := A.surjective w
  rw [h8, h8]
  have h9 := F2 v w
  rw [hA] at h9
  have h10 : G (F z) (A v) (A w) = ρ z ^ 2 * fE E v w := h9
  rw [h10]
  field_simp

end

end OMA.P461467

end ModE9

section ModE10

open Filter Topology Set Manifold ContDiff Metric

namespace OMA.P461467

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G : E → Bi E} {F f : E → E} {ρ : E → ℝ} {z0 y0 : E}

lemma uu_le_SS {h G : E → Bi E} {f : E → E} {r : E → ℝ} {x : E} (H : Cf0 h G f r x) :
    uu r x ≤ SS h r x := by
  have h1 := uu_pos H.rp
  have h2 := NN_nonneg H
  simp only [SS]
  nlinarith

lemma step1 (hn : 3 ≤ Module.finrank ℝ E)
    (F1 : ∀ᶠ z in 𝓝[≠] z0, ContDiffAt ℝ ∞ F z) (r1 : ∀ᶠ z in 𝓝[≠] z0, 0 < ρ z)
    (F2 : ∀ᶠ z in 𝓝[≠] z0, ∀ v w, G (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) = ρ z ^ 2 * fE E v w)
    (F3 : Tendsto F (𝓝[≠] z0) (𝓝[≠] y0)) (f3 : Tendsto f (𝓝[≠] y0) (𝓝[≠] z0))
    (f1 : ∀ᶠ z in 𝓝[≠] z0, f (F z) = z) (f2 : ∀ᶠ y in 𝓝[≠] y0, F (f y) = y)
    (g1 : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ ∞ G y) (g2 : ∀ᶠ y in 𝓝 y0, ∀ v w, G y v w = G y w v)
    (g3 : ∀ᶠ y in 𝓝 y0, Pos (G y)) : ∃ C, 0 < C ∧ ∀ᶠ z in 𝓝[≠] z0, ρ z ≤ C := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hle : 𝓝[≠] y0 ≤ 𝓝 y0 := nhdsWithin_le_nhds
  have a1 : ∀ᶠ y in 𝓝[≠] y0, ContDiffAt ℝ ∞ f y ∧ 0 < (ρ (f y))⁻¹ ∧
      ∀ v w, fE E (fderiv ℝ f y v) (fderiv ℝ f y w) = ((ρ (f y))⁻¹) ^ 2 * G y v w := by
    filter_upwards [f3.eventually (ev_punct_near F1), f3.eventually r1, f3.eventually F2,
      f3.eventually (ev_punct_near f1), f2] with y b1 b2 b3 b4 b5
    have h1 := inv_cf b1 b2 b3 b4
    rw [b5] at h1
    exact ⟨h1.1, inv_pos.2 b2, h1.2⟩
  have a2 : ∀ᶠ y in 𝓝[≠] y0, Cf0 G (fun _ => fE E) f (fun y => ((ρ (f y))⁻¹) ^ 2) y := by
    filter_upwards [ev_punct_near a1, ev_punct_near (hle g1), ev_punct_near (hle g2),
      hle g3] with y b1 b2 b3 b4
    exact cf0_mk (G := fun _ => fE E) (ρ := fun y => (ρ (f y))⁻¹)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ v w => by rw [fE_apply, fE_apply, real_inner_comm]) fE_pos b2 b3 b4
      (b1.mono fun _ h => h.1) (b1.mono fun _ h => h.2.1) (b1.mono fun _ h => h.2.2)
  obtain ⟨κ, hκ, a3⟩ := bd_punct (G := fun _ => fE E) (f := f)
    (r := fun y => ((ρ (f y))⁻¹) ^ 2) g1.self_of_nhds g3.self_of_nhds le_rfl
    (Eventually.of_forall fun x d a b c => by rw [ww_flat]; simp)
  obtain ⟨C, hC, a4⟩ := ss_bdd hn hκ a2 a3
  refine ⟨C, hC, ?_⟩
  have a5 : ∀ᶠ y in 𝓝[≠] y0, ρ (f y) ≤ C := by
    filter_upwards [a1, a2, a4] with y b1 b2 b3
    have h1 := (uu_le_SS b2).trans b3
    have h2 := uu_sq (ρ := fun y => (ρ (f y))⁻¹) b1.2.1
    rw [h2, inv_inv] at h1
    exact h1
  filter_upwards [F3.eventually a5, f1] with z b1 b2
  rwa [b2] at b1

open Classical in
theorem rse (hn : 3 ≤ Module.finrank ℝ E)
    (F1 : ∀ᶠ z in 𝓝[≠] z0, ContDiffAt ℝ ∞ F z) (r1 : ∀ᶠ z in 𝓝[≠] z0, 0 < ρ z)
    (F2 : ∀ᶠ z in 𝓝[≠] z0, ∀ v w, G (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) = ρ z ^ 2 * fE E v w)
    (F3 : Tendsto F (𝓝[≠] z0) (𝓝[≠] y0)) (f3 : Tendsto f (𝓝[≠] y0) (𝓝[≠] z0))
    (f1 : ∀ᶠ z in 𝓝[≠] z0, f (F z) = z) (f2 : ∀ᶠ y in 𝓝[≠] y0, F (f y) = y)
    (g1 : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ ∞ G y) (g2 : ∀ᶠ y in 𝓝 y0, ∀ v w, G y v w = G y w v)
    (g3 : ∀ᶠ y in 𝓝 y0, Pos (G y)) :
    ContDiffAt ℝ ∞ (Function.update F z0 y0) z0 ∧
      ∀ v, fderiv ℝ (Function.update F z0 y0) z0 v = 0 → v = 0 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC, r2⟩ := step1 hn F1 r1 F2 F3 f3 f1 f2 g1 g2 g3
  have F3' : Tendsto F (𝓝[≠] z0) (𝓝 y0) := F3.mono_right nhdsWithin_le_nhds
  set r : E → ℝ := fun z => ρ z ^ 2 with hr
  have a2 : ∀ᶠ z in 𝓝[≠] z0, Cf0 (fun _ => fE E) G F r z := by
    filter_upwards [ev_punct_near F1, ev_punct_near r1, ev_punct_near F2,
      F3'.eventually g1.eventually_nhds, F3'.eventually g2.eventually_nhds, F3'.eventually g3]
      with z b1 b2 b3 b4 b5 b6
    exact cf0_mk (h := fun _ => fE E) b4 b5 b6 (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ v w => by rw [fE_apply, fE_apply, real_inner_comm]) fE_pos b1 b2 b3
  have r3 : ∀ᶠ z in 𝓝[≠] z0, r z ≤ C ^ 2 := by
    filter_upwards [r1, r2] with z b1 b2
    exact pow_le_pow_left₀ b1.le b2 2
  have hc : ContDiffAt ℝ ∞ (fun _ : E => fE E) z0 := contDiffAt_const
  obtain ⟨q, hq, a3⟩ := ww_punct hc g1.self_of_nhds g3.self_of_nhds F3' (sq_nonneg C) r3 a2
  obtain ⟨κ, hκ, a4⟩ := bd_punct (G := G) (f := F) (r := r) hc fE_pos hq (a3.mono fun _ h => h.1)
  obtain ⟨C2, hC2, a5⟩ := ss_bdd hn hκ a2 a4
  have hκ0 : 0 ≤ κ := by linarith
  -- lower bound for the factor and bound for al
  have a6 : ∀ᶠ z in 𝓝[≠] z0, C2⁻¹ ^ 2 ≤ r z ∧ ‖al r z‖ ≤ √(κ ^ 3 * (C2 * C)) := by
    filter_upwards [r1, r2, a2, a4, a5] with z b1 b2 b3 b4 b5
    have h1 := uu_sq (ρ := ρ) b1
    have h2 := (uu_le_SS b3).trans b5
    have hu := uu_pos b3.rp
    have h3 : uu r z = (ρ z)⁻¹ := h1
    have h4 : C2⁻¹ ≤ ρ z := by
      rw [h3] at h2
      exact inv_le_of_inv_le₀ b1 h2
    refine ⟨pow_le_pow_left₀ (by positivity) h4 2, ?_⟩
    apply Real.le_sqrt_of_sq_le
    refine (al_sq hκ0 b3 b4).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h5 : (ρ z)⁻¹ * (1 + NN (fun _ => fE E) r z) ≤ C2 := by
      rw [← h3]; exact b5
    rw [inv_mul_le_iff₀ b1] at h5
    have h6 : ρ z * C2 ≤ C * C2 := mul_le_mul_of_nonneg_right b2 hC2.le
    linarith
  have hst : ∀ᶠ z in 𝓝[≠] z0, HasFDerivAt (st F r) (SF G (jt (fun _ => fE E) z, st F r z)) z := by
    filter_upwards [ev_punct_near a2] with z hz
    exact st_deriv hn hz
  have hb : ∀ᶠ z in 𝓝[≠] z0, ‖st F r z‖ ≤ max (‖y0‖ + 1) (max q (max (√(κ ^ 3 * (C2 * C))) (C ^ 2))) := by
    filter_upwards [ev_bdd F3', a3, a6, r3, a2] with z b1 b2 b3 b4 b5
    simp only [st, Prod.norm_def]
    refine max_le_max b1 (max_le_max ?_ (max_le_max b3.2 ?_))
    · exact ContinuousLinearMap.opNorm_le_bound _ hq b2.2
    · rw [Real.norm_of_nonneg b5.rp.le]; exact b4
  haveI : ProperSpace (XS E) := FiniteDimensional.proper_real (XS E)
  have hlimU : ∀ U : Ultrafilter E, (U : Filter E) ≤ 𝓝[≠] z0 → ∀ ξ : XS E,
      Tendsto (st F r) U (𝓝 ξ) → ξ.1 = y0 ∧ 0 < ξ.2.2.2 := by
    intro U hU ξ hξ
    constructor
    · exact tendsto_nhds_unique ((continuous_fst.tendsto ξ).comp hξ) (F3'.mono_left hU)
    · have h1 : Tendsto r U (𝓝 ξ.2.2.2) :=
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto ξ).comp hξ
      have h2 : C2⁻¹ ^ 2 ≤ ξ.2.2.2 := ge_of_tendsto h1 (hU (a6.mono fun _ h => h.1))
      exact lt_of_lt_of_le (by positivity) h2
  obtain ⟨ξ, hξ, -, hs⟩ := ext_pt (by omega) (Ξ := st F r) (S := SF G)
    (a := jt (fun _ => fE E)) hst hb (by
      intro U hU ξ hξ
      obtain ⟨h1, h2⟩ := hlimU U hU ξ hξ
      refine SF_smooth (p := (jt (fun _ => fE E) z0, ξ)) fE_pos ?_ ?_ h2.ne'
      · simp only [h1]; exact g1.self_of_nhds
      · simp only [h1]; exact g3.self_of_nhds) (jt_smooth hc fE_pos)
  obtain ⟨h1, h2⟩ := hlimU (Ultrafilter.of (𝓝[≠] z0)) (Ultrafilter.of_le _) ξ
    (hξ.mono_left (Ultrafilter.of_le _))
  have h3 : Function.update F z0 y0 = fun x => (Function.update (st F r) z0 ξ x).1 := by
    funext x
    by_cases hx : x = z0
    · rw [hx, Function.update_self, Function.update_self, h1]
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]; rfl
  have h4 : ContDiffAt ℝ ∞ (Function.update F z0 y0) z0 := by
    rw [h3]; exact hs.fst
  refine ⟨h4, ?_⟩
  have h5 : ContinuousAt (fderiv ℝ (Function.update F z0 y0)) z0 :=
    (h4.fderiv_right (m := ∞) (by simp)).continuousAt
  have h6 : Tendsto (fderiv ℝ F) (𝓝[≠] z0) (𝓝 (fderiv ℝ (Function.update F z0 y0) z0)) := by
    refine (h5.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact Function.update_of_ne hy _ _
  have h7 : Tendsto r (𝓝[≠] z0) (𝓝 ξ.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto ξ).comp hξ
  intro v hv
  have h8 : Tendsto (fun z => G (F z) (fderiv ℝ F z v) (fderiv ℝ F z v)) (𝓝[≠] z0)
      (𝓝 (G y0 0 0)) := by
    have k1 : Tendsto (fun z => fderiv ℝ F z v) (𝓝[≠] z0) (𝓝 0) := by
      rw [← hv]
      exact ((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp h6
    exact bi_tendsto (g1.self_of_nhds.continuousAt.tendsto.comp F3') k1 k1
  have h9 : Tendsto (fun z => r z * fE E v v) (𝓝[≠] z0) (𝓝 (ξ.2.2.2 * fE E v v)) :=
    h7.mul_const _
  have h10 := tendsto_nhds_unique (h8.congr' (F2.mono fun z hz => hz v v)) h9
  by_contra hne
  have := mul_pos h2 (fE_pos v hne)
  rw [← h10] at this
  simp at this

end

end OMA.P461467

end ModE10

section ModE11

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- the image is a component without a point -/
structure Cl (φ : Coordinates n → M) (p : M) : Prop where
  ne : ∀ y, φ y ≠ p
  mem : ∀ y, φ y ∈ connectedComponent p
  surj : ∀ x ∈ connectedComponent p, x ≠ p → ∃ y, φ y = x
  lim : ∀ U ∈ 𝓝 p, ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → φ y ∈ U

lemma comp_open (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] (x : M) :
    IsOpen (connectedComponent x) := by
  haveI := ChartedSpace.locallyConnectedSpace (Coordinates n) M
  exact isOpen_connectedComponent

lemma Cl.near {φ : Coordinates n → M} {p : M} (C : Cl φ p) (hφ : Continuous φ) (R : ℝ) :
    ∀ᶠ x in 𝓝 p, x ≠ p → ∃ w, R < ‖w‖ ∧ φ w = x := by
  have h1 : IsClosed (φ '' closedBall 0 R) := ((isCompact_closedBall _ _).image hφ).isClosed
  have h2 : p ∉ φ '' closedBall 0 R := by
    rintro ⟨y, -, hy⟩
    exact C.ne y hy
  filter_upwards [h1.isOpen_compl.mem_nhds h2, (comp_open n p).mem_nhds mem_connectedComponent]
    with x a1 a2 a3
  obtain ⟨w, rfl⟩ := C.surj x a2 a3
  refine ⟨w, ?_, rfl⟩
  by_contra h
  push Not at h
  exact a1 ⟨w, by rwa [mem_closedBall_zero_iff], rfl⟩

open Classical in
/-- the dilation of the manifold -/
def Dt (φ : Coordinates n → M) (t : ℝ) (x : M) : M :=
  if h : ∃ y, φ y = x then φ (t • h.choose) else x

lemma Dt_φ {φ : Coordinates n → M} (hφ : Function.Injective φ) (t : ℝ) (y : Coordinates n) :
    Dt φ t (φ y) = φ (t • y) := by
  have h : ∃ z, φ z = φ y := ⟨y, rfl⟩
  simp only [Dt, dif_pos h]
  rw [hφ h.choose_spec]

lemma Dt_out {φ : Coordinates n → M} (t : ℝ) {x : M} (h : ∀ y, φ y ≠ x) : Dt φ t x = x := by
  have h1 : ¬ ∃ y, φ y = x := by push Not; exact h
  simp only [Dt, dif_neg h1]

lemma Dt_mul {φ : Coordinates n → M} (hφ : Function.Injective φ) (s t : ℝ) (x : M) :
    Dt φ s (Dt φ t x) = Dt φ (s * t) x := by
  by_cases h : ∃ y, φ y = x
  · obtain ⟨y, rfl⟩ := h
    rw [Dt_φ hφ, Dt_φ hφ, Dt_φ hφ, smul_smul]
  · push Not at h
    rw [Dt_out t h, Dt_out s h, Dt_out (s * t) h]

lemma Dt_one {φ : Coordinates n → M} (hφ : Function.Injective φ) (x : M) : Dt φ 1 x = x := by
  by_cases h : ∃ y, φ y = x
  · obtain ⟨y, rfl⟩ := h
    rw [Dt_φ hφ, one_smul]
  · push Not at h
    exact Dt_out 1 h

lemma Dt_cont_p {φ : Coordinates n → M} {p : M} (C : Cl φ p) (hφ : Continuous φ)
    (hi : Function.Injective φ) {t : ℝ} (ht : 0 < t) : Tendsto (Dt φ t) (𝓝 p) (𝓝 p) := by
  intro U hU
  obtain ⟨R, hR, h1⟩ := C.lim U hU
  have h0 := C.near hφ (R / t)
  rw [mem_map]
  filter_upwards [h0] with x hx
  by_cases h : x = p
  · rw [mem_preimage, h, Dt_out t C.ne]
    exact mem_of_mem_nhds hU
  · obtain ⟨w, hw, rfl⟩ := hx h
    rw [mem_preimage, Dt_φ hi]
    apply h1
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [div_lt_iff₀ ht] at hw
    linarith

/-- inversion -/
def iv (z : Coordinates n) : Coordinates n := EuclideanGeometry.inversion 0 1 z

lemma iv_norm (z : Coordinates n) : ‖iv z‖ = ‖z‖⁻¹ := by
  have := EuclideanGeometry.dist_inversion_center (0 : Coordinates n) z 1
  simpa [iv] using this

lemma iv_iv (z : Coordinates n) : iv (iv z) = z :=
  EuclideanGeometry.inversion_inversion 0 one_ne_zero z

lemma iv_smul {t : ℝ} (ht : 0 < t) (z : Coordinates n) : iv (t⁻¹ • z) = t • iv z := by
  by_cases hz : z = 0
  · simp [iv, hz]
  have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  simp only [iv, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add,
    add_zero, norm_smul, smul_smul, norm_inv, Real.norm_of_nonneg ht.le]
  congr 1
  field_simp

lemma iv_cf {z : Coordinates n} (hz : z ≠ 0) : Sm n iv z ∧
    Cfm (fun _ => eb n) (fun _ => eb n) iv (‖z‖⁻¹ ^ 2) z := by
  have h1 := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : Coordinates n)) (R := 1) hz
  constructor
  · rw [sm_iff]
    exact ContDiffAt.inversion contDiffAt_const contDiffAt_const contDiffAt_id hz
  · intro v w
    have h2 : fderiv ℝ (iv : Coordinates n → Coordinates n) z = _ := h1.fderiv
    rw [dm_eq, h2, eb_apply, eb_apply]
    simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right]
    simp
    ring

lemma iv_tendsto (hn : 0 < n) : Tendsto (fun z : Coordinates n => ‖iv z‖) (𝓝[≠] 0) atTop := by
  simp only [iv_norm]
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero)

theorem rs3 (hn : 3 ≤ n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) : Sm n (Dt φ t) p := by
  classical
  haveI := nontriv (n := n) (by omega)
  haveI : Nonempty (Coordinates n) := ⟨0⟩
  set y0 := ct n p p
  have hpt : y0 ∈ (ct n p).target := (ct n p).map_source (mem_ct p)
  have hsrc : (ct n p).source ∈ 𝓝 p := (ct n p).open_source.mem_nhds (mem_ct p)
  let θ : M → Coordinates n := Function.invFun φ
  have hθ : ∀ y, θ (φ y) = y := Function.leftInverse_invFun P.inj
  let F : Coordinates n → Coordinates n := fun z => ct n p (φ (iv z))
  let f : Coordinates n → Coordinates n := fun y => iv (θ ((ct n p).symm y))
  let ρ : Coordinates n → ℝ := fun z => r (iv z) * ‖z‖⁻¹ ^ 2
  have hz0 : ∀ᶠ z : Coordinates n in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  have hlim : ∀ U ∈ 𝓝 p, ∀ᶠ z : Coordinates n in 𝓝[≠] 0, φ (iv z) ∈ U := by
    intro U hU
    obtain ⟨R, -, h1⟩ := C.lim U hU
    filter_upwards [(iv_tendsto (n := n) (by omega)).eventually_ge_atTop R] with z hz
    exact h1 _ hz
  have hs1 := hlim _ hsrc
  have hsymm : Tendsto (ct n p).symm (𝓝 y0) (𝓝 p) := by
    have := ((ct n p).continuousAt_symm hpt).tendsto
    rwa [(ct n p).left_inv (mem_ct p)] at this
  have htg : ∀ᶠ y in 𝓝 y0, y ∈ (ct n p).target := (ct n p).open_target.mem_nhds hpt
  -- points near p
  have hy : ∀ R : ℝ, ∀ᶠ y in 𝓝[≠] y0, ∃ w, R < ‖w‖ ∧ φ w = (ct n p).symm y := by
    intro R
    filter_upwards [nhdsWithin_le_nhds (hsymm.eventually (C.near P.cφ R)), nhdsWithin_le_nhds htg,
      self_mem_nhdsWithin] with y a1 a2 a3
    apply a1
    intro h
    apply a3
    rw [mem_singleton_iff, ← (ct n p).right_inv a2, h]
  have key : ∀ z, z ≠ 0 → φ (iv z) ∈ (ct n p).source → Sm n F z ∧
      Cfm (fun _ => eb n) (mc g p) F (ρ z) z := by
    intro z hz hs
    obtain ⟨b1, b2⟩ := iv_cf hz
    have c1 : Sm n (fun z => φ (iv z)) z := Sm.comp (P.sm _) b1
    refine ⟨Sm.comp (sm_ct hs) c1, ?_⟩
    have c2 := Cfm.comp b2 (P.cf (iv z)) b1 (P.sm _)
    have c3 := Cfm.comp c2 (cfm_ct g hs) c1 (sm_ct hs)
    rwa [one_mul] at c3
  have F1 : ∀ᶠ z in 𝓝[≠] (0 : Coordinates n), ContDiffAt ℝ ∞ F z := by
    filter_upwards [hz0, hs1] with z a1 a2
    exact sm_iff.1 (key z a1 a2).1
  have hF0 : ∀ z, φ (iv z) ∈ (ct n p).source → F z ≠ y0 := by
    intro z hz h
    exact C.ne _ ((ct n p).injOn hz (mem_ct p) h)
  obtain ⟨h1, h2⟩ := rse (E := Coordinates n) (G := mc g p) (F := F) (f := f) (ρ := ρ) (z0 := 0)
    (y0 := y0) (by have : Module.finrank ℝ (Coordinates n) = n := by simp
                   omega) F1 (by
      filter_upwards [hz0] with z hz
      have := norm_pos_iff.2 hz
      exact mul_pos (P.pos _) (by positivity)) (by
      filter_upwards [hz0, hs1] with z a1 a2 v w
      have := (key z a1 a2).2 v w
      rw [dm_eq] at this
      exact this) (by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun z => φ (iv z)) (𝓝[≠] (0 : Coordinates n)) (𝓝 p) := fun U hU => hlim U hU
        exact ((ct n p).continuousAt (mem_ct p)).tendsto.comp this
      · filter_upwards [hs1] with z hz
        exact hF0 z hz) (by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hy ε⁻¹] with y hy
        obtain ⟨w, hw, hw2⟩ := hy
        simp only [f]
        rw [← hw2, hθ, dist_zero_right, iv_norm]
        exact inv_lt_of_inv_lt₀ hε hw
      · filter_upwards [hy 0] with y hy
        obtain ⟨w, hw, hw2⟩ := hy
        simp only [f]
        rw [← hw2, hθ, mem_compl_singleton_iff, ← norm_ne_zero_iff, iv_norm]
        exact inv_ne_zero hw.ne') (by
      filter_upwards [hs1] with z hz
      simp only [f, F]
      rw [(ct n p).left_inv hz, hθ, iv_iv]) (by
      filter_upwards [hy 0, nhdsWithin_le_nhds htg] with y hy hy2
      obtain ⟨w, hw, hw2⟩ := hy
      simp only [f, F]
      rw [← hw2, hθ, iv_iv, hw2, (ct n p).right_inv hy2])
    (htg.mono fun y hy => mc_smooth g hy) (Eventually.of_forall fun y v w => mc_symm g p y v w)
    (htg.mono fun y hy => mc_pos g hy)
  obtain ⟨Fh, hF00, hFne, h1, h2⟩ : ∃ Fh : Coordinates n → Coordinates n, Fh 0 = y0 ∧
      (∀ z, z ≠ 0 → Fh z = F z) ∧ ContDiffAt ℝ ∞ Fh 0 ∧ ∀ v, fderiv ℝ Fh 0 v = 0 → v = 0 := by
    refine ⟨_, ?_, ?_, h1, h2⟩
    · unfold Function.update; exact dif_pos rfl
    · intro z hz; unfold Function.update; exact dif_neg hz
  have h3 : ∀ᶠ z in 𝓝 (0 : Coordinates n), ContDiffAt ℝ ∞ Fh z := by
    have h4 := eventually_nhdsWithin_iff.1 F1
    filter_upwards [h4] with z hz
    by_cases h0 : z = 0
    · rw [h0]; exact h1
    · refine (hz h0).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with y hy
      exact hFne y hy
  obtain ⟨A, hA⟩ := exists_cle _ h2
  obtain ⟨Φ, k1, k2, k3, k4⟩ := inv_smooth h3 A hA
  rw [hF00] at k1 k2 k3
  -- the formula near p
  let Q : M → Coordinates n := fun x => Fh (t⁻¹ • Φ (ct n p x))
  have hQp : t⁻¹ • Φ (ct n p p) = 0 := by
    change t⁻¹ • Φ y0 = 0
    rw [k1, smul_zero]
  have hQ : Sm n Q p := by
    have m1 : Sm n (fun x => Φ (ct n p x)) p :=
      Sm.comp (g := Φ) (sm_iff.2 k2.self_of_nhds) (sm_ct (mem_ct p))
    have m2 : Sm n (fun y : Coordinates n => t⁻¹ • y) (Φ (ct n p p)) := by
      rw [sm_iff]; fun_prop
    have m3 : Sm n (fun x => t⁻¹ • Φ (ct n p x)) p :=
      Sm.comp (g := fun y : Coordinates n => t⁻¹ • y) m2 m1
    refine Sm.comp (g := Fh) ?_ m3
    rw [hQp]
    exact sm_iff.2 h1
  have hQ0 : Q p = y0 := by
    simp only [Q]
    rw [hQp, hF00]
  have h5 : Sm n (fun x => (ct n p).symm (Q x)) p := by
    refine Sm.comp (g := (ct n p).symm) ?_ hQ
    rw [hQ0]
    exact sm_cts hpt
  refine h5.congr_of_eventuallyEq ?_
  obtain ⟨δ, hδ, k5⟩ := Metric.eventually_nhds_iff_ball.1 k4
  obtain ⟨R, hR, h6⟩ := C.lim _ hsrc
  filter_upwards [C.near P.cφ (max δ⁻¹ (R / t)), hsrc] with x a1 a2
  by_cases hxp : x = p
  · rw [hxp, hQ0, Dt_out t C.ne, (ct n p).left_inv (mem_ct p)]
  · obtain ⟨w, hw, rfl⟩ := a1 hxp
    have hw1 : δ⁻¹ < ‖w‖ := (le_max_left _ _).trans_lt hw
    have hw2 : R / t < ‖w‖ := (le_max_right _ _).trans_lt hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw1
      exact absurd hw1 (not_lt.2 (by positivity))
    have hi0 : iv w ≠ 0 := by
      rw [← norm_ne_zero_iff, iv_norm]
      exact inv_ne_zero (norm_ne_zero_iff.2 hw0)
    have b1 : Fh (iv w) = ct n p (φ w) := by
      rw [hFne _ hi0]
      simp only [F]
      rw [iv_iv]
    have b2 : Φ (ct n p (φ w)) = iv w := by
      rw [← b1]
      apply k5
      rw [mem_ball_zero_iff, iv_norm]
      exact inv_lt_of_inv_lt₀ hδ hw1
    have hi1 : t⁻¹ • iv w ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') hi0
    have b3 : Q (φ w) = ct n p (φ (t • w)) := by
      simp only [Q]
      rw [b2, hFne _ hi1]
      simp only [F]
      rw [iv_smul ht, iv_iv]
    rw [b3, Dt_φ P.inj, (ct n p).left_inv]
    apply h6
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [div_lt_iff₀ ht] at hw2
    linarith

end

end OMA.P461467

end ModE11

section ModE12

open Filter Topology Set Manifold ContDiff Metric Bundle ComplexConjugate

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

lemma punct_conn {w0 : ℂ} {ε : ℝ} : IsPreconnected (ball w0 ε \ {w0}) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
  obtain ⟨w, hw, hw0, h1, h2⟩ := punct_seg (E := ℂ) (by simp) hx hy hx0 hy0
  refine ⟨segment ℝ x w ∪ segment ℝ w y, ?_, Or.inl (left_mem_segment ℝ x w),
    Or.inr (right_mem_segment ℝ w y), ?_⟩
  · rintro z (hz | hz)
    · exact ⟨seg_ball hx hw hz, fun h => h1 (by rw [mem_singleton_iff] at h; exact h ▸ hz)⟩
    · exact ⟨seg_ball hw hy hz, fun h => h2 (by rw [mem_singleton_iff] at h; exact h ▸ hz)⟩
  · exact IsPreconnected.union w (right_mem_segment ℝ x w) (left_mem_segment ℝ w y)
      (convex_segment x w).isPreconnected (convex_segment w y).isPreconnected

lemma rem_hol {H : ℂ → ℂ} {w0 : ℂ} {ε : ℝ} (hε : 0 < ε) (hc : ContinuousAt H w0)
    (h : ∀ w ∈ ball w0 ε \ {w0}, DifferentiableAt ℂ H w) : ContDiffAt ℝ ∞ H w0 := by
  have hb : ball w0 ε ∈ 𝓝 w0 := ball_mem_nhds w0 hε
  have h1 : DifferentiableOn ℂ H (ball w0 ε) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb).1
      ⟨fun w hw => (h w hw).differentiableWithinAt, hc⟩
  have h2 : ContDiffAt ℂ ∞ H w0 := (h1.analyticAt hb).contDiffAt
  exact h2.restrict_scalars ℝ

theorem rs2c {G : ℂ → Bi ℂ} {y0 : ℂ} {D : ℂ → ℂ} (g1 : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ ∞ G y)
    (g2 : ∀ᶠ y in 𝓝 y0, ∀ v w, G y v w = G y w v) (g3 : Pos (G y0)) (D0 : D y0 = y0)
    (Dc : ContinuousAt D y0)
    (D1 : ∀ᶠ y in 𝓝[≠] y0, ContDiffAt ℝ ∞ D y ∧ ∃ c > 0, ∀ v w,
      G (D y) (fderiv ℝ D y v) (fderiv ℝ D y w) = c * G y v w) : ContDiffAt ℝ ∞ D y0 := by
  obtain ⟨ψ, s1, ⟨A, hA⟩, s2⟩ := iso_const (hyperfilter ℕ) g1 g2 g3
  obtain ⟨Φ, k1, k2, k3, k4⟩ := inv_smooth (Eventually.of_forall s1) A hA
  set w0 := ψ y0
  have Dt' : Tendsto D (𝓝 y0) (𝓝 y0) := by
    have := Dc.tendsto
    rwa [D0] at this
  have Φt : Tendsto Φ (𝓝 w0) (𝓝 y0) := by
    have := k2.self_of_nhds.continuousAt.tendsto
    rwa [k1] at this
  let H : ℂ → ℂ := fun w => ψ (D (Φ w))
  have H0 : H w0 = w0 := by simp only [H]; rw [k1, D0]
  have Hc : ContinuousAt H w0 := by
    have : Tendsto H (𝓝 w0) (𝓝 (ψ y0)) :=
      (s1 y0).continuousAt.tendsto.comp (Dt'.comp Φt)
    rw [ContinuousAt, H0]
    exact this
  have h1 : ∀ᶠ w in 𝓝 w0, w ≠ w0 → ContDiffAt ℝ ∞ H w ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x y, inner ℝ (fderiv ℝ H w x) (fderiv ℝ H w y) = c * inner ℝ x y := by
    filter_upwards [k2, k3.eventually_nhds, Φt.eventually (eventually_nhdsWithin_iff.1 D1),
      Φt.eventually s2, (Dt'.comp Φt).eventually s2] with w a1 a2 a3 a4 a5 hw
    have hne : Φ w ≠ y0 := by
      intro h
      apply hw
      rw [← a2.self_of_nhds, h]
    obtain ⟨b1, c1, hc1, b2⟩ := a3 hne
    obtain ⟨c2, hc2, b3⟩ := a4
    obtain ⟨c3, hc3, b4⟩ := a5
    simp only [Function.comp] at b4
    have e1 : HasFDerivAt Φ (fderiv ℝ Φ w) w := (a1.differentiableAt (by simp)).hasFDerivAt
    have e2 : HasFDerivAt D (fderiv ℝ D (Φ w)) (Φ w) := (b1.differentiableAt (by simp)).hasFDerivAt
    have e3 : HasFDerivAt ψ (fderiv ℝ ψ (D (Φ w))) (D (Φ w)) :=
      ((s1 _).differentiableAt (by simp)).hasFDerivAt
    have e4 : HasFDerivAt ψ (fderiv ℝ ψ (Φ w)) (Φ w) :=
      ((s1 _).differentiableAt (by simp)).hasFDerivAt
    have e5 : HasFDerivAt H ((fderiv ℝ ψ (D (Φ w))).comp ((fderiv ℝ D (Φ w)).comp (fderiv ℝ Φ w))) w :=
      e3.comp w (e2.comp w e1)
    have e6 : (fderiv ℝ ψ (Φ w)).comp (fderiv ℝ Φ w) = ContinuousLinearMap.id ℝ ℂ :=
      ((e4.comp w e1).congr_of_eventuallyEq (f₁ := fun w => w)
        (a2.mono fun y hy => hy.symm)).unique (hasFDerivAt_id w)
    refine ⟨?_, c3 * c1 * c2⁻¹, by positivity, ?_⟩
    · exact ContDiffAt.comp (g := ψ) (f := fun w => D (Φ w)) w (s1 _)
        (ContDiffAt.comp (g := D) (f := Φ) w b1 a1)
    · intro x y
      rw [e5.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [b4, b2]
      have e7 : ∀ v, fderiv ℝ ψ (Φ w) (fderiv ℝ Φ w v) = v := fun v => DFunLike.congr_fun e6 v
      have e8 := b3 (fderiv ℝ Φ w x) (fderiv ℝ Φ w y)
      rw [e7, e7] at e8
      rw [e8]
      field_simp
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have Hs : ContDiffAt ℝ ∞ H w0 := by
    rcases hol_or_anti (H := H) (B := ball w0 ε \ {w0}) punct_conn
      (fun w hw => (h2 w hw.1 hw.2).1.of_le (by simp)) (fun w hw => (h2 w hw.1 hw.2).2) with h3 | h3
    · exact rem_hol hε Hc fun w hw => (h3 w hw).1
    · have h4 : ContDiffAt ℝ ∞ (fun w => conj (H w)) w0 :=
        rem_hol hε (Complex.continuous_conj.continuousAt.comp Hc) fun w hw => (h3 w hw).1
      have h5 := ContDiffAt.comp (g := fun z : ℂ => Complex.conjCLE z) w0
        (Complex.conjCLE.contDiff.contDiffAt) h4
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp
  have h3 : ContDiffAt ℝ ∞ (fun y => Φ (H (ψ y))) y0 := by
    refine ContDiffAt.comp (g := Φ) (f := fun y => H (ψ y)) y0 ?_
      (ContDiffAt.comp (g := H) (f := ψ) y0 Hs (s1 y0))
    change ContDiffAt ℝ ∞ Φ (H w0)
    rw [H0]
    exact k2.self_of_nhds
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [k4, Dt'.eventually k4] with y a1 a2
  simp only [H]
  rw [a1, a2]

theorem rs2e {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : E ≃L[ℝ] ℂ)
    {G : E → Bi E} {y0 : E} {D : E → E} (g1 : ∀ᶠ y in 𝓝 y0, ContDiffAt ℝ ∞ G y)
    (g2 : ∀ᶠ y in 𝓝 y0, ∀ v w, G y v w = G y w v) (g3 : Pos (G y0)) (D0 : D y0 = y0)
    (Dc : ContinuousAt D y0)
    (D1 : ∀ᶠ y in 𝓝[≠] y0, ContDiffAt ℝ ∞ D y ∧ ∃ c > 0, ∀ v w,
      G (D y) (fderiv ℝ D y v) (fderiv ℝ D y w) = c * G y v w) : ContDiffAt ℝ ∞ D y0 := by
  have hL : L.symm (L y0) = y0 := L.symm_apply_apply y0
  have t1 : Tendsto L.symm (𝓝 (L y0)) (𝓝 y0) := by
    have := L.symm.continuous.tendsto (L y0)
    rwa [hL] at this
  have t2 : Tendsto L.symm (𝓝[≠] (L y0)) (𝓝[≠] y0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨t1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy h
    apply hy
    rw [mem_singleton_iff] at h
    rw [mem_singleton_iff, ← h, L.apply_symm_apply]
  have h1 := rs2c (G := fun y => pb (L.symm : ℂ →L[ℝ] E) (G (L.symm y))) (y0 := L y0)
    (D := fun y => L (D (L.symm y))) (by
      filter_upwards [t1.eventually g1] with y hy
      exact ContDiffAt.comp (g := fun b => pb (L.symm : ℂ →L[ℝ] E) b) y (pb_smooth _ _)
        (ContDiffAt.comp (g := G) (f := fun y => L.symm y) y hy L.symm.contDiff.contDiffAt))
    (by
      filter_upwards [t1.eventually g2] with y hy v w
      rw [pb_apply, pb_apply, hy])
    (by
      intro v hv
      rw [pb_apply, hL]
      apply g3
      intro h
      apply hv
      exact (L.symm.map_eq_zero_iff).1 h)
    (by simp only [hL, D0]) (by
      have : ContinuousAt D (L.symm (L y0)) := by rw [hL]; exact Dc
      exact L.continuous.continuousAt.comp (ContinuousAt.comp (g := D) (f := fun y => L.symm y) this
        L.symm.continuous.continuousAt)) (by
      filter_upwards [t2.eventually D1] with y hy
      obtain ⟨h1, c, hc, h2⟩ := hy
      have e1 : HasFDerivAt (fun y => L (D (L.symm y)))
          ((L : E →L[ℝ] ℂ).comp ((fderiv ℝ D (L.symm y)).comp (L.symm : ℂ →L[ℝ] E))) y :=
        L.hasFDerivAt.comp y ((h1.differentiableAt (by simp)).hasFDerivAt.comp y L.symm.hasFDerivAt)
      refine ⟨?_, c, hc, ?_⟩
      · exact ContDiffAt.comp (g := fun z => L z) y L.contDiff.contDiffAt
          (ContDiffAt.comp (g := D) (f := fun y => L.symm y) y h1 L.symm.contDiff.contDiffAt)
      · intro v w
        rw [e1.fderiv, pb_apply, pb_apply]
        have := h2 (L.symm v) (L.symm w)
        simpa using this)
  have h2 : ContDiffAt ℝ ∞ (fun y => L.symm (L (D (L.symm (L y))))) y0 :=
    ContDiffAt.comp (g := fun z => L.symm z) y0 L.symm.contDiff.contDiffAt
      (ContDiffAt.comp (g := fun y => L (D (L.symm y))) (f := fun y => L y) y0 h1 L.contDiff.contDiffAt)
  simpa using h2

end

end OMA.P461467

end ModE12

section ModE13

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- local inverse of a smooth map with invertible derivative -/
lemma linv (hn : 0 < n) {f : Coordinates n → M} {z0 : Coordinates n} (hs : ∀ᶠ z in 𝓝 z0, Sm n f z)
    (hi : ∀ v, dm n f z0 v = 0 → v = 0) : ∃ θ : M → Coordinates n, θ (f z0) = z0 ∧
      Sm n θ (f z0) ∧ (∀ᶠ z in 𝓝 z0, θ (f z) = z) ∧ (∀ᶠ x in 𝓝 (f z0), f (θ x) = x) := by
  haveI := nontriv hn
  set q := f z0 with hq
  have hsrc : ∀ᶠ x in 𝓝 q, x ∈ (ct n q).source := (ct n q).open_source.mem_nhds (mem_ct q)
  have hfc : ContinuousAt f z0 := hs.self_of_nhds.continuousAt
  have h1 : ∀ᶠ z in 𝓝 z0, ContDiffAt ℝ ∞ (fun z => ct n q (f z)) z := by
    filter_upwards [hs, hfc.eventually hsrc] with z a1 a2
    exact sm_iff.1 (Sm.comp (sm_ct a2) a1)
  obtain ⟨A, hA⟩ := exists_cle (fderiv ℝ (fun z => ct n q (f z)) z0) (by
    intro v hv
    rw [← dm_eq, dm_comp (g := ct n q) (sm_ct (mem_ct q)).md hs.self_of_nhds.md] at hv
    apply hi
    have h2 := dm_cts_ct (mem_ct q) (dm n f z0 v)
    rw [ContinuousLinearMap.comp_apply] at hv
    rw [← h2, hv, map_zero])
  obtain ⟨Φ, k1, k2, k3, k4⟩ := inv_smooth h1 A hA
  refine ⟨fun x => Φ (ct n q x), k1, Sm.comp (g := Φ) (sm_iff.2 k2.self_of_nhds) (sm_ct (mem_ct q)),
    k4, ?_⟩
  have h3 : Tendsto (ct n q) (𝓝 q) (𝓝 (ct n q q)) := (ct n q).continuousAt (mem_ct q)
  have h4 : Tendsto (fun x => f (Φ (ct n q x))) (𝓝 q) (𝓝 q) := by
    have h5 : Tendsto Φ (𝓝 (ct n q q)) (𝓝 z0) := by
      have := k2.self_of_nhds.continuousAt.tendsto
      rwa [k1] at this
    exact hfc.tendsto.comp (h5.comp h3)
  filter_upwards [h3.eventually k3, h4.eventually hsrc, hsrc] with x a1 a2 a3
  exact (ct n q).injOn a2 a3 a1

lemma Cfm.linv {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y] {a : X → Bi (Coordinates n)}
    {b : Y → Bi (Coordinates n)} {f : X → Y} {θ : Y → X} {r : ℝ} {x : X} (h : Cfm a b f r x)
    (hr : 0 < r) (hf : Sm n f x) (hθ : Sm n θ (f x)) (h0 : θ (f x) = x)
    (h1 : ∀ᶠ y in 𝓝 (f x), f (θ y) = y) : Cfm b a θ r⁻¹ (f x) := by
  have h2 : ∀ v, dm n f x (dm n θ (f x) v) = v := by
    intro v
    have h3 := dm_comp (n := n) (f := θ) (g := f) (x := f x) (by rw [h0]; exact hf.md) hθ.md
    rw [dm_congr (n := n) h1, dm_id, h0] at h3
    exact (DFunLike.congr_fun h3 v).symm
  intro v w
  have h4 := h (dm n θ (f x) v) (dm n θ (f x) w)
  rw [h2, h2] at h4
  rw [h0, h4]
  field_simp

lemma sm_id {X : Type*} [TopologicalSpace X] [ChartedSpace (Coordinates n) X] (x : X) :
    Sm n (fun x : X => x) x := contMDiffAt_id

lemma cfm_id {X : Type*} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    (a : X → Bi (Coordinates n)) (x : X) : Cfm a a (fun x : X => x) 1 x := by
  intro v w
  rw [dm_id]
  simp

/-- the dilation away from the point p -/
lemma dt_loc (hn : 0 < n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {t : ℝ} (ht : 0 < t) (y : Coordinates n) : Sm n (Dt φ t) (φ y) ∧
      Cfm (gi g) (gi g) (Dt φ t) (t * r (t • y) / r y) (φ y) := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := linv hn (Eventually.of_forall P.sm) (z0 := y)
    (Cfm.inj (P.cf y) (P.pos y) eb_pos)
  have e1 : (fun x => φ ((0 : Coordinates n) + t • θ x)) =ᶠ[𝓝 (φ y)] Dt φ t := by
    filter_upwards [h4] with x hx
    rw [← hx, Dt_φ P.inj, hx, zero_add]
  obtain ⟨m1, m2⟩ := aff_pre (g := g) (φ := φ) (a := 0) (s := t) (z := y) (P.sm _) (P.cf _)
  have m3 : Sm n (fun z => φ ((0 : Coordinates n) + t • z)) (θ (φ y)) := by rw [h1]; exact m1
  have m4 : Cfm (fun _ => eb n) (gi g) (fun z => φ ((0 : Coordinates n) + t • z))
      (t * r (t • y)) (θ (φ y)) := by
    rw [h1]
    simpa only [zero_add] using m2
  have m5 := Cfm.linv (P.cf y) (P.pos y) (P.sm y) h2 h1 h4
  refine ⟨(Sm.comp m3 h2).congr_of_eventuallyEq e1.symm, ?_⟩
  exact (Cfm.comp m5 m4 h2 m3).congr e1

lemma dt_out (hn : 0 < n) {g : SmoothMetric n M} {φ : Coordinates n → M} {p : M} (C : Cl φ p) (t : ℝ)
    {x : M} (hx : x ∉ connectedComponent p) : Sm n (Dt φ t) x ∧ Cfm (gi g) (gi g) (Dt φ t) 1 x := by
  have e1 : (fun x => x) =ᶠ[𝓝 x] Dt φ t := by
    filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hx] with y hy
    rw [Dt_out t]
    rintro z rfl
    exact hy (C.mem z)
  exact ⟨(sm_id x).congr_of_eventuallyEq e1.symm, (cfm_id _ x).congr e1⟩

/-- off the point p -/
lemma dt_off (hn : 0 < n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) {x : M} (hx : x ≠ p) :
    Sm n (Dt φ t) x ∧ ∃ σ > 0, Cfm (gi g) (gi g) (Dt φ t) σ x := by
  by_cases h : x ∈ connectedComponent p
  · obtain ⟨y, rfl⟩ := C.surj x h hx
    obtain ⟨h1, h2⟩ := dt_loc hn P ht y
    exact ⟨h1, _, div_pos (mul_pos ht (P.pos _)) (P.pos _), h2⟩
  · obtain ⟨h1, h2⟩ := dt_out hn (g := g) C t h
    exact ⟨h1, 1, one_pos, h2⟩

/-- the dilation in the chart at p -/
lemma dt_ch (hn : 0 < n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun y => ct n p (Dt φ t ((ct n p).symm y))) (ct n p p) ∧
    ct n p (Dt φ t ((ct n p).symm (ct n p p))) = ct n p p ∧
    ∀ᶠ y in 𝓝[≠] (ct n p p), ContDiffAt ℝ ∞ (fun y => ct n p (Dt φ t ((ct n p).symm y))) y ∧
      ∃ σ > 0, Cfm (mc g p) (mc g p) (fun y => ct n p (Dt φ t ((ct n p).symm y))) σ y := by
  have hpt : ct n p p ∈ (ct n p).target := (ct n p).map_source (mem_ct p)
  have hsymm : Tendsto (ct n p).symm (𝓝 (ct n p p)) (𝓝 p) := by
    have := ((ct n p).continuousAt_symm hpt).tendsto
    rwa [(ct n p).left_inv (mem_ct p)] at this
  have hsrc : ∀ᶠ x in 𝓝 p, x ∈ (ct n p).source := (ct n p).open_source.mem_nhds (mem_ct p)
  have h0 : Dt φ t p = p := Dt_out t C.ne
  have h1 : ct n p (Dt φ t ((ct n p).symm (ct n p p))) = ct n p p := by
    rw [(ct n p).left_inv (mem_ct p), h0]
  have hD := (Dt_cont_p C P.cφ P.inj ht).comp hsymm
  refine ⟨?_, h1, ?_⟩
  · have h2 : Tendsto (ct n p) (𝓝 p) (𝓝 (ct n p p)) := (ct n p).continuousAt (mem_ct p)
    have := h2.comp hD
    rw [ContinuousAt, h1]
    exact this
  · filter_upwards [nhdsWithin_le_nhds (hD.eventually hsrc), self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((ct n p).open_target.mem_nhds hpt)] with y a1 a2 a3
    have hne : (ct n p).symm y ≠ p := by
      intro h
      apply a2
      rw [mem_singleton_iff, ← (ct n p).right_inv a3, h]
    obtain ⟨b1, σ, hσ, b2⟩ := dt_off hn P C ht hne
    have c1 : Sm n (fun y => Dt φ t ((ct n p).symm y)) y := Sm.comp b1 (sm_cts a3)
    have c2 := Cfm.comp (cfm_cts g p y) b2 (sm_cts a3) b1
    have a1' : Dt φ t ((ct n p).symm y) ∈ (ct n p).source := a1
    refine ⟨sm_iff.1 (Sm.comp (sm_ct a1') c1), 1 * (σ * 1), by simpa using hσ, ?_⟩
    exact Cfm.comp c2 (cfm_ct g a1') c1 (sm_ct a1')

/-- removable singularity in dimension two -/
lemma rs2 {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]
    {g : SmoothMetric 2 M} {φ : Coordinates 2 → M} {r : Coordinates 2 → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun y => ct 2 p (Dt φ t ((ct 2 p).symm y))) (ct 2 p p) := by
  obtain ⟨h1, h2, h3⟩ := dt_ch (by norm_num) P C ht
  have hpt : ct 2 p p ∈ (ct 2 p).target := (ct 2 p).map_source (mem_ct p)
  have htg : ∀ᶠ y in 𝓝 (ct 2 p p), y ∈ (ct 2 p).target := (ct 2 p).open_target.mem_nhds hpt
  refine rs2e (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm) (G := mc g p)
    (htg.mono fun y hy => mc_smooth g hy) (Eventually.of_forall fun y v w => mc_symm g p y v w)
    (mc_pos g hpt) h2 h1 ?_
  filter_upwards [h3] with y hy
  obtain ⟨a1, σ, hσ, a2⟩ := hy
  refine ⟨a1, σ ^ 2, by positivity, fun v w => ?_⟩
  have := a2 v w
  rw [dm_eq] at this
  exact this

lemma dt_p (hn : 2 ≤ n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) : Sm n (Dt φ t) p := by
  rcases Nat.lt_or_ge 2 n with h | h
  · exact rs3 h P C ht
  · obtain rfl : n = 2 := by omega
    have h1 := rs2 P C ht
    obtain ⟨c1, c2, -⟩ := dt_ch (by norm_num) P C ht
    have hpt : ct 2 p p ∈ (ct 2 p).target := (ct 2 p).map_source (mem_ct p)
    have hsrc : ∀ᶠ x in 𝓝 p, x ∈ (ct 2 p).source := (ct 2 p).open_source.mem_nhds (mem_ct p)
    have h2 : Sm 2 (fun x => (ct 2 p).symm (ct 2 p (Dt φ t ((ct 2 p).symm (ct 2 p x))))) p := by
      have h3 : Sm 2 (fun x => ct 2 p (Dt φ t ((ct 2 p).symm (ct 2 p x)))) p :=
        Sm.comp (g := fun y => ct 2 p (Dt φ t ((ct 2 p).symm y))) (sm_iff.2 h1) (sm_ct (mem_ct p))
      refine Sm.comp (g := (ct 2 p).symm) ?_ h3
      rw [c2]
      exact sm_cts hpt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hsrc, (Dt_cont_p C P.cφ P.inj ht).eventually hsrc] with x a1 a2
    rw [(ct 2 p).left_inv a1, (ct 2 p).left_inv a2]

end

end OMA.P461467

end ModE13

section ModE14

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- conformality passes to a point from a punctured neighbourhood -/
lemma cf_ext (hn : 0 < n) {m : Coordinates n → Bi (Coordinates n)} {H : Coordinates n → Coordinates n}
    {y0 : Coordinates n} (hm : ContinuousAt m y0) (hp : Pos (m y0)) (hH : ContDiffAt ℝ ∞ H y0)
    (h0 : H y0 = y0) (hi : ∀ v, fderiv ℝ H y0 v = 0 → v = 0)
    (hc : ∀ᶠ y in 𝓝[≠] y0, ∃ σ > 0, Cfm m m H σ y) : ∃ σ > 0, Cfm m m H σ y0 := by
  haveI := nontriv hn
  obtain ⟨e, he⟩ := exists_ne (0 : Coordinates n)
  have hd : Tendsto (fderiv ℝ H) (𝓝 y0) (𝓝 (fderiv ℝ H y0)) :=
    (hH.fderiv_right (m := ∞) (by simp)).continuousAt
  have hmH : Tendsto (fun y => m (H y)) (𝓝 y0) (𝓝 (m y0)) := by
    have : Tendsto H (𝓝 y0) (𝓝 y0) := by
      have := hH.continuousAt.tendsto
      rwa [h0] at this
    exact hm.tendsto.comp this
  have hB : ∀ v w, Tendsto (fun y => m (H y) (fderiv ℝ H y v) (fderiv ℝ H y w)) (𝓝 y0)
      (𝓝 (m y0 (fderiv ℝ H y0 v) (fderiv ℝ H y0 w))) := fun v w =>
    bi_tendsto hmH (clm_tendsto hd tendsto_const_nhds) (clm_tendsto hd tendsto_const_nhds)
  have hA : ∀ v w, Tendsto (fun y => m y v w) (𝓝 y0) (𝓝 (m y0 v w)) := fun v w =>
    bi_tendsto hm.tendsto tendsto_const_nhds tendsto_const_nhds
  have key : ∀ v w, m y0 (fderiv ℝ H y0 v) (fderiv ℝ H y0 w) * m y0 e e =
      m y0 (fderiv ℝ H y0 e) (fderiv ℝ H y0 e) * m y0 v w := by
    intro v w
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hB v w).mul (hA e e)).mono_left nhdsWithin_le_nhds)
      (((hB e e).mul (hA v w)).mono_left (nhdsWithin_le_nhds (s := {y0}ᶜ))) ?_
    filter_upwards [hc] with y hy
    obtain ⟨σ, -, h1⟩ := hy
    have h2 := h1 v w
    have h3 := h1 e e
    rw [dm_eq] at h2 h3
    rw [h2, h3]
    ring
  have h1 := hp e he
  have h2 := hp (fderiv ℝ H y0 e) (fun h => he (hi e h))
  refine ⟨√(m y0 (fderiv ℝ H y0 e) (fderiv ℝ H y0 e) / m y0 e e),
    Real.sqrt_pos.2 (div_pos h2 h1), fun v w => ?_⟩
  rw [dm_eq, h0, Real.sq_sqrt (div_pos h2 h1).le, div_mul_eq_mul_div, ← key v w]
  field_simp

lemma dt_all (hn : 2 ≤ n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) (x : M) :
    Sm n (Dt φ t) x ∧ ∃ σ > 0, Cfm (gi g) (gi g) (Dt φ t) σ x := by
  have hn0 : 0 < n := by omega
  by_cases hx : x = p
  swap
  · exact dt_off hn0 P C ht hx
  subst hx
  have hs := dt_p hn P C ht
  refine ⟨hs, ?_⟩
  have hsi := dt_p hn P C (inv_pos.2 ht)
  have h0 : Dt φ t x = x := Dt_out t C.ne
  have hinj : ∀ v, dm n (Dt φ t) x v = 0 → v = 0 := by
    intro v hv
    have h1 := dm_comp (n := n) (f := Dt φ t) (g := Dt φ t⁻¹) (x := x)
      (by rw [h0]; exact hsi.md) hs.md
    have h2 : (fun y => Dt φ t⁻¹ (Dt φ t y)) = fun y => y := by
      funext y
      rw [Dt_mul P.inj, inv_mul_cancel₀ ht.ne', Dt_one P.inj]
    rw [h2, dm_id] at h1
    have h3 := DFunLike.congr_fun h1 v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
    exact h3
  obtain ⟨c1, c2, c3⟩ := dt_ch hn0 P C ht
  set H := fun y => ct n x (Dt φ t ((ct n x).symm y))
  have hxt : ct n x x ∈ (ct n x).target := (ct n x).map_source (mem_ct x)
  have hxx : (ct n x).symm (ct n x x) = x := (ct n x).left_inv (mem_ct x)
  have hm1 : Sm n (fun y => Dt φ t ((ct n x).symm y)) (ct n x x) :=
    Sm.comp (by rw [hxx]; exact hs) (sm_cts hxt)
  have hm2 : Sm n (ct n x) (Dt φ t ((ct n x).symm (ct n x x))) := by
    rw [hxx, h0]; exact sm_ct (mem_ct x)
  have hH : Sm n H (ct n x x) := Sm.comp hm2 hm1
  obtain ⟨σ, hσ, h4⟩ := cf_ext hn0 (m := mc g x) (H := H) (mc_smooth g hxt).continuousAt
    (mc_pos g hxt) (sm_iff.1 hH) c2 (by
      intro v hv
      rw [← dm_eq, dm_comp (g := ct n x) (f := fun y => Dt φ t ((ct n x).symm y)) hm2.md hm1.md,
        dm_comp (g := Dt φ t) (f := (ct n x).symm) (by rw [hxx]; exact hs.md) (sm_cts hxt).md] at hv
      simp only [ContinuousLinearMap.comp_apply, hxx, h0] at hv
      have h5 := congrArg (dm n (ct n x).symm (ct n x x)) hv
      rw [dm_cts_ct (mem_ct x), map_zero] at h5
      have h6 := hinj _ h5
      have h7 := congrArg (dm n (ct n x) ((ct n x).symm (ct n x x))) h6
      rwa [dm_ct_cts hxt, map_zero] at h7) (c3.mono fun y hy => hy.2)
  refine ⟨1 * (σ * 1), by simpa using hσ, ?_⟩
  have e1 : (fun y => (ct n x).symm (H (ct n x y))) =ᶠ[𝓝 x] Dt φ t := by
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (ct n x).source := (ct n x).open_source.mem_nhds (mem_ct x)
    filter_upwards [hsrc, (Dt_cont_p C P.cφ P.inj ht).eventually hsrc] with y a1 a2
    simp only [H]
    rw [(ct n x).left_inv a1, (ct n x).left_inv a2]
  have h8 := Cfm.comp (cfm_ct g (mem_ct x)) h4 (sm_ct (mem_ct x)) hH
  have h9 : Sm n (fun y => H (ct n x y)) x := Sm.comp hH (sm_ct (mem_ct x))
  refine Cfm.congr ?_ e1
  refine Cfm.comp h8 (cfm_cts g x _) h9 ?_
  have : H (ct n x x) = ct n x x := c2
  rw [this]
  exact sm_cts hxt

lemma rM_cont (hn : 0 < n) {a b : SmoothMetric n M} {F : M → M} {ρ : M → ℝ} (hs : ∀ x, Sm n F x)
    (hc : ∀ x, Cfm (gi a) (gi b) F (ρ x) x) (h0 : ∀ x, 0 ≤ ρ x) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro x
  have hxt : ct n x x ∈ (ct n x).target := (ct n x).map_source (mem_ct x)
  have ht : ∀ᶠ y in 𝓝 (ct n x x), y ∈ (ct n x).target := (ct n x).open_target.mem_nhds hxt
  have h1 : ContinuousAt (fun z => ρ ((ct n x).symm z)) (ct n x x) := by
    refine r_cont hn (g := b) (h := mc a x) (f := fun z => F ((ct n x).symm z)) (mc_smooth a hxt)
      (mc_pos a hxt) (ht.mono fun y hy => Sm.comp (hs _) (sm_cts hy)) (ht.mono fun y hy => ?_)
      (Eventually.of_forall fun y => h0 _)
    have := Cfm.comp (cfm_cts a x y) (hc _) (sm_cts hy) (hs _)
    rwa [mul_one] at this
  have h2 : ContinuousAt (fun y => ρ ((ct n x).symm (ct n x y))) x :=
    ContinuousAt.comp (g := fun z => ρ ((ct n x).symm z)) h1 ((ct n x).continuousAt (mem_ct x))
  refine h2.congr ?_
  filter_upwards [ct_near (n := n) (mem_ct x)] with y hy
  exact congrArg ρ hy

/-- the dilation as a diffeomorphism -/
def DtD (hn : 2 ≤ n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) : SmoothDiffeomorphism n M where
  toFun := Dt φ t
  invFun := Dt φ t⁻¹
  left_inv x := by rw [Dt_mul P.inj, inv_mul_cancel₀ ht.ne', Dt_one P.inj]
  right_inv x := by rw [Dt_mul P.inj, mul_inv_cancel₀ ht.ne', Dt_one P.inj]
  contMDiff_toFun x := (dt_all hn P C ht x).1
  contMDiff_invFun x := (dt_all hn P C (inv_pos.2 ht) x).1

/-- the data of the dilation -/
theorem dt_data (hn : 2 ≤ n) {g : SmoothMetric n M} {φ : Coordinates n → M} {r : Coordinates n → ℝ}
    (P : Pl g φ r) {p : M} (C : Cl φ p) {t : ℝ} (ht : 0 < t) :
    ∃ (D : SmoothDiffeomorphism n M) (σ : M → ℝ), (∀ x, D x = Dt φ t x) ∧ (∀ x, 0 < σ x) ∧
      (∀ x, Sm n (Dt φ t) x ∧ Cfm (gi g) (gi g) (Dt φ t) (σ x) x) ∧ Continuous σ ∧
      (∀ y, σ (φ y) = t * r (t • y) / r y) ∧ ∀ x, x ∉ connectedComponent p → σ x = 1 := by
  have hn0 : 0 < n := by omega
  choose h1 σ hσ h2 using dt_all hn P C ht
  refine ⟨DtD hn P C ht, σ, fun x => rfl, hσ, fun x => ⟨h1 x, h2 x⟩,
    rM_cont hn0 h1 h2 fun x => (hσ x).le, fun y => ?_, fun x hx => ?_⟩
  · exact Cfm.unique hn0 (h2 (φ y)) (dt_loc hn0 P ht y).2 (hσ _).le
      (div_pos (mul_pos ht (P.pos _)) (P.pos _)).le (gi_pos g _)
  · exact Cfm.unique hn0 (h2 x) (dt_out hn0 C t hx).2 (hσ _).le zero_le_one (gi_pos g _)

end

end OMA.P461467

end ModE14

section ModE15

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- images of two families with a common limit point meet -/
lemma meet (hn : 0 < n) {V : Ultrafilter ℕ} {g : SmoothMetric n M}
    {h1 h2 : Coordinates n → Bi (Coordinates n)} {f1 f2 : ℕ → Coordinates n → M}
    {ρ1 ρ2 : ℕ → Coordinates n → ℝ} {φ1 φ2 : Coordinates n → M} {r1 r2 : Coordinates n → ℝ}
    {a b : Coordinates n} (N1 : ∀ᶠ z in 𝓝 a, Nd V g h1 f1 ρ1 φ1 r1 z)
    (J1 : ∀ᶠ z in 𝓝 a, JT V f1 φ1 z) (P1 : Pos (h1 a))
    (N2 : ∀ᶠ z in 𝓝 b, Nd V g h2 f2 ρ2 φ2 r2 z)
    (J2 : ∀ᶠ z in 𝓝 b, JT V f2 φ2 z) (P2 : Pos (h2 b)) (hab : φ1 a = φ2 b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (V : Filter ℕ), ∃ z1 ∈ ball a ε, ∃ z2 ∈ ball b ε, f1 i z1 = f2 i z2 := by
  have k1 := ev_pt (ol hn N1 J1 P1 hε)
  have k2 := ev_pt (ol hn N2 J2 P2 hε)
  filter_upwards [k1, k2] with i a1 a2
  obtain ⟨z1, b1, b2⟩ := a1
  obtain ⟨z2, c1, c2⟩ := a2
  exact ⟨z1, b1, z2, c1, b2.trans (hab.trans c2.symm)⟩

/-- the point of the blow up -/
def bp (q : M) (x : ℕ → M) (lam : ℕ → ℝ) (A : Coordinates n →L[ℝ] Coordinates n) (i : ℕ)
    (y : Coordinates n) : M := (ct n q).symm (ct n q (x i) + (lam i)⁻¹ • A y)

lemma bp_z {V : Ultrafilter ℕ} {q : M} {x : ℕ → M} (hq : Tendsto x V (𝓝 q)) :
    Tendsto (fun i => ct n q (x i)) V (𝓝 (ct n q q)) :=
  ((ct n q).continuousAt (mem_ct q)).tendsto.comp hq

lemma bp_s {V : Ultrafilter ℕ} {lam : ℕ → ℝ} (hlam : Tendsto lam V atTop) :
    Tendsto (fun i => (lam i)⁻¹) V (𝓝 0) := tendsto_inv_atTop_zero.comp hlam

lemma bp_tgt {V : Ultrafilter ℕ} {q : M} {x : ℕ → M} (hq : Tendsto x V (𝓝 q)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam V atTop) (A : Coordinates n →L[ℝ] Coordinates n) (R : ℝ) :
    ∀ᶠ i in (V : Filter ℕ), ∀ y ∈ closedBall (0 : Coordinates n) R,
      ct n q (x i) + (lam i)⁻¹ • A y ∈ (ct n q).target := by
  refine ev_compact (P := fun p : ℕ × Coordinates n =>
    ct n q (x p.1) + (lam p.1)⁻¹ • A p.2 ∈ (ct n q).target) (isCompact_closedBall _ _) ?_
  intro y _
  exact (aff_joint (bp_z hq) (bp_s hlam) A y 0).tendsto.eventually
    ((ct n q).open_target.mem_nhds ((ct n q).map_source (mem_ct q)))

lemma bp_lim {V : Ultrafilter ℕ} {q : M} {x : ℕ → M} (hq : Tendsto x V (𝓝 q)) {lam : ℕ → ℝ}
    (hlam : Tendsto lam V atTop) (A : Coordinates n →L[ℝ] Coordinates n) {y : ℕ → Coordinates n}
    {y0 : Coordinates n} (hy : Tendsto y V (𝓝 y0)) :
    Tendsto (fun i => bp q x lam A i (y i)) V (𝓝 q) := by
  have h1 := (aff_joint (bp_z hq) (bp_s hlam) A y0 0).tendsto.comp (tendsto_id.prodMk hy)
  have h2 := ((ct n q).continuousAt_symm ((ct n q).map_source (mem_ct q))).tendsto
  rw [(ct n q).left_inv (mem_ct q)] at h2
  exact h2.comp h1

lemma bp_zero {V : Ultrafilter ℕ} {q : M} {x : ℕ → M} (hq : Tendsto x V (𝓝 q)) (lam : ℕ → ℝ)
    (A : Coordinates n →L[ℝ] Coordinates n) : ∀ᶠ i in (V : Filter ℕ), bp q x lam A i 0 = x i := by
  filter_upwards [hq.eventually ((ct n q).open_source.mem_nhds (mem_ct q))] with i hi
  simp only [bp, map_zero, smul_zero, add_zero]
  exact (ct n q).left_inv hi

theorem blowup (hn : 2 ≤ n) {V : Ultrafilter ℕ} {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ) {N : Set M} (hN : IsClopen N)
    {x : ℕ → M} (hxN : ∀ᶠ i in (V : Filter ℕ), x i ∈ N) {lam : ℕ → ℝ} (hlam : Tendsto lam V atTop)
    (hle : ∀ᶠ i in (V : Filter ℕ), ∀ y ∈ N, ρ i y ≤ lam i) {c : ℝ} (hc : 0 < c)
    (hge : ∀ᶠ i in (V : Filter ℕ), c * lam i ≤ ρ i (x i)) {q : M} (hq : Tendsto x V (𝓝 q))
    (A : Coordinates n →L[ℝ] Coordinates n)
    (hA : ∀ v w, mc γ q (ct n q q) (A v) (A w) = inner ℝ v w) :
    ∃ (φ : Coordinates n → M) (r : Coordinates n → ℝ), Pl g φ r ∧
      (∀ y, JT V (fun i y => G i (bp q x lam A i y)) φ y) ∧
      ∀ y, Nd V g (fun _ => eb n) (fun i y => G i (bp q x lam A i y))
        (fun i y => (lam i)⁻¹ * ρ i (bp q x lam A i y)) φ r y := by
  have hn0 : 0 < n := by omega
  have hNq : N ∈ 𝓝 q := hN.isOpen.mem_nhds (hN.isClosed.mem_of_tendsto hq hxN)
  have hl0 : ∀ᶠ i in (V : Filter ℕ), 0 < lam i := hlam.eventually_gt_atTop 0
  have hF := S.blow q (bp_z hq) (bp_s hlam) (hl0.mono fun i hi => inv_pos.2 hi) hNq (Λ := 1) (by
    filter_upwards [hle, hl0] with i a1 a2 y hy
    rw [inv_mul_le_iff₀ a2, mul_one]
    exact a1 y hy) A hA
  obtain ⟨φ, hφ⟩ := pt_lim V (fun i y => G i (bp q x lam A i y))
  obtain ⟨hJ, h1⟩ := dich hn isOpen_univ isPreconnected_univ (fun y _ => hF y) (fun y _ => hφ y)
  have hN' : ∃ r, ∀ y, Nd V g (fun _ => eb n) (fun i y => G i (bp q x lam A i y))
        (fun i y => (lam i)⁻¹ * ρ i (bp q x lam A i y)) φ r y := by
    rcases h1 with ⟨h1, -⟩ | ⟨r, h1⟩
    · exfalso
      have h2 := (h1 0 (mem_univ _)).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : Coordinates n))))
      have h3 := h2.eventually (gt_mem_nhds hc)
      obtain ⟨i, a1, a2, a3, a4⟩ := (h3.and (hge.and (hl0.and (bp_zero hq lam A)))).exists
      have a5 : (lam i)⁻¹ * ρ i (bp q x lam A i 0) < c := a1
      rw [a4, inv_mul_lt_iff₀ a3] at a5
      linarith [mul_comm c (lam i)]
    · exact ⟨r, fun y => h1 y (mem_univ _)⟩
  obtain ⟨r, hNd⟩ := hN'
  refine ⟨φ, r, ⟨fun y => (hNd y).sm, fun y => (hNd y).cf, fun y => (hNd y).pos, fun y => ?_, ?_⟩,
    fun y => hJ y (mem_univ _), hNd⟩
  · refine le_of_tendsto (hNd y).lim ?_
    exact (hF y).hr.mono fun p hp => hp.2
  · intro a b hab
    by_contra hne
    have hd : 0 < dist a b / 2 := by have := dist_pos.2 hne; linarith
    have k1 := meet hn0 (Eventually.of_forall hNd) (Eventually.of_forall fun y => hJ y (mem_univ _))
      eb_pos (Eventually.of_forall hNd) (Eventually.of_forall fun y => hJ y (mem_univ _)) eb_pos hab hd
    obtain ⟨i, ⟨z1, b1, z2, b2, b3⟩, b4, b5⟩ := (k1.and ((bp_tgt hq hlam A
      (max (‖a‖ + dist a b / 2) (‖b‖ + dist a b / 2))).and hl0)).exists
    have b6 := S.inj i b3
    have b7 : ∀ {z a : Coordinates n}, z ∈ ball a (dist a b / 2) → True := fun _ => trivial
    have m1 : z1 ∈ closedBall (0 : Coordinates n)
        (max (‖a‖ + dist a b / 2) (‖b‖ + dist a b / 2)) := by
      rw [mem_closedBall_zero_iff]
      refine le_trans ?_ (le_max_left _ _)
      have := norm_sub_norm_le z1 a
      rw [mem_ball, dist_eq_norm] at b1
      linarith
    have m2 : z2 ∈ closedBall (0 : Coordinates n)
        (max (‖a‖ + dist a b / 2) (‖b‖ + dist a b / 2)) := by
      rw [mem_closedBall_zero_iff]
      refine le_trans ?_ (le_max_right _ _)
      have := norm_sub_norm_le z2 b
      rw [mem_ball, dist_eq_norm] at b2
      linarith
    have b8 := (ct n q).symm.injOn (b4 z1 m1) (b4 z2 m2) b6
    have b9 : A (z1 - z2) = 0 := by
      have := smul_right_injective (Coordinates n) (inv_pos.2 b5).ne' (add_left_cancel b8)
      rw [map_sub, sub_eq_zero]
      exact this
    have b10 : z1 - z2 = 0 := by
      have := hA (z1 - z2) (z1 - z2)
      rw [b9, map_zero] at this
      exact inner_self_eq_zero.1 (this.symm.trans (by simp))
    rw [sub_eq_zero.1 b10] at b1
    have := dist_triangle_left a b z2
    rw [mem_ball] at b1 b2
    linarith

end

end OMA.P461467

end ModE15

section ModE16

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

lemma exists_A (g : SmoothMetric n M) (q : M) : ∃ A : Coordinates n →L[ℝ] Coordinates n,
    ∀ v w, mc g q (ct n q q) (A v) (A w) = inner ℝ v w := by
  obtain ⟨A, hA⟩ := ortho (mc g q (ct n q q)) (fun v w => mc_symm g q _ v w)
    (mc_pos g ((ct n q).map_source (mem_ct q)))
  exact ⟨A, hA⟩

lemma ball_bd {a z : Coordinates n} (h : z ∈ ball a 1) : ‖z‖ ≤ ‖a‖ + 1 := by
  have := norm_sub_norm_le z a
  rw [mem_ball, dist_eq_norm] at h
  linarith

/-- the dilation decreases the maximum of the factor -/
theorem reduce (hn : 2 ≤ n) {V : Ultrafilter ℕ} {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ)
    (hG : ∀ i, ∃ Φ : SmoothDiffeomorphism n M, ∀ x, Φ x = G i x) (x0 : M)
    {x : ℕ → M} (hxN : ∀ i, x i ∈ connectedComponent x0)
    (hmax : ∀ i, ∀ y ∈ connectedComponent x0, ρ i y ≤ ρ i (x i))
    (hlam : Tendsto (fun i => ρ i (x i)) V atTop) :
    ∃ (D : SmoothDiffeomorphism n M) (σ : M → ℝ), (∀ x, 0 < σ x) ∧
      (∀ x, Cfm (gi g) (gi g) D (σ x) x) ∧
      ∀ᶠ i in (V : Filter ℕ), (∀ y ∈ connectedComponent x0, σ (G i y) * ρ i y ≤ ρ i (x i) / 3) ∧
        ∀ y, y ∉ connectedComponent x0 → σ (G i y) = 1 := by
  classical
  have hn0 : 0 < n := by omega
  haveI := nontriv hn0
  set N := connectedComponent x0
  have hNc : IsClopen N := ⟨isClosed_connectedComponent, comp_open n x0⟩
  choose A hA using exists_A (n := n) γ
  set lam : ℕ → ℝ := fun i => ρ i (x i) with hlamd
  have hl0 : ∀ᶠ i in (V : Filter ℕ), 0 < lam i := hlam.eventually_gt_atTop 0
  obtain ⟨q, hq⟩ : ∃ q, Tendsto x V (𝓝 q) := by
    obtain ⟨f0, h⟩ := pt_lim V (fun i (_ : Unit) => x i)
    exact ⟨f0 (), h ()⟩
  have hle : ∀ᶠ i in (V : Filter ℕ), ∀ y ∈ N, ρ i y ≤ lam i := Eventually.of_forall hmax
  obtain ⟨φ, r, P, hJ, hNd⟩ := blowup hn S hNc (Eventually.of_forall hxN) hlam hle one_pos
    (Eventually.of_forall fun i => by rw [one_mul]) hq (A q) (hA q)
  obtain ⟨p, c1, c2, c3, c4⟩ := P.cl hn
  have C : Cl φ p := ⟨c1, c2, c3, c4⟩
  have ht : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨D, σ, d1, d2, d3, d4, d5, d6⟩ := dt_data hn P C ht
  have hDD : (D : M → M) = Dt φ (1 / 4) := funext d1
  -- images of the component
  have hcomp : ∀ᶠ i in (V : Filter ℕ), ∀ y, y ∈ N ↔ G i y ∈ connectedComponent p := by
    have h1 : ∀ᶠ i in (V : Filter ℕ), G i (bp q x lam (A q) i 0) ∈ connectedComponent p :=
      ((hJ 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : Coordinates n))))).eventually
        ((comp_open n p).mem_nhds (C.mem 0))
    filter_upwards [h1, bp_zero hq lam (A q)] with i a1 a2 y
    rw [a2] at a1
    obtain ⟨Φ, hΦ⟩ := hG i
    rw [← hΦ] at a1 ⊢
    have e1 : connectedComponent (x i) = N := connectedComponent_eq (hxN i) |>.symm
    have e2 : connectedComponent (Φ (x i)) = connectedComponent p :=
      (connectedComponent_eq a1).symm
    constructor
    · intro hy
      have h3 : IsPreconnected (Φ '' N) :=
        isPreconnected_connectedComponent.image _ Φ.continuous.continuousOn
      exact h3.subset_connectedComponent (mem_image_of_mem _ (hxN i)) |>.trans e2.le
        (mem_image_of_mem _ hy)
    · intro hy
      have h3 : IsPreconnected (Φ.symm '' connectedComponent p) :=
        isPreconnected_connectedComponent.image _ Φ.symm.continuous.continuousOn
      have h4 : x i ∈ Φ.symm '' connectedComponent p := ⟨_, a1, Φ.symm_apply_apply _⟩
      exact (h3.subset_connectedComponent h4).trans e1.le ⟨_, hy, Φ.symm_apply_apply _⟩
  refine ⟨D, σ, d2, fun x => by rw [hDD]; exact (d3 x).2, ?_⟩
  suffices hmain : ∀ᶠ i in (V : Filter ℕ), ∀ y ∈ N, σ (G i y) * ρ i y ≤ lam i / 3 by
    filter_upwards [hmain, hcomp] with i a1 a2
    exact ⟨a1, fun y hy => d6 _ fun h => hy ((a2 y).2 h)⟩
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hcon2 : ∀ i, ∃ y, y ∈ N ∧ ((∃ y ∈ N, lam i / 3 < σ (G i y) * ρ i y) →
      lam i / 3 < σ (G i y) * ρ i y) := by
    intro i
    by_cases h : ∃ y ∈ N, lam i / 3 < σ (G i y) * ρ i y
    · obtain ⟨y, h1, h2⟩ := h
      exact ⟨y, h1, fun _ => h2⟩
    · exact ⟨x0, mem_connectedComponent, fun h1 => absurd h1 h⟩
  choose x' hx'N hx' using hcon2
  have hbig : ∀ᶠ i in (V : Filter ℕ), lam i / 3 < σ (G i (x' i)) * ρ i (x' i) := by
    filter_upwards [hcon] with i hi
    apply hx' i
    push Not at hi
    exact hi
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, σ x ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_range d4).bddAbove
    exact ⟨K, fun x => hK ⟨x, rfl⟩⟩
  have hK0 : 0 < K := (d2 x0).trans_le (hK x0)
  obtain ⟨q', hq'⟩ : ∃ q, Tendsto x' V (𝓝 q) := by
    obtain ⟨f0, h⟩ := pt_lim V (fun i (_ : Unit) => x' i)
    exact ⟨f0 (), h ()⟩
  obtain ⟨φ', r', P', hJ', hNd'⟩ := blowup hn S hNc (Eventually.of_forall hx'N) hlam hle
    (c := 1 / (3 * K)) (by positivity) (by
      filter_upwards [hbig] with i hi
      have h1 : σ (G i (x' i)) * ρ i (x' i) ≤ K * ρ i (x' i) :=
        mul_le_mul_of_nonneg_right (hK _) (S.pos _ _).le
      have h2 : lam i / 3 ≤ K * ρ i (x' i) := hi.le.trans h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith) hq' (A q') (hA q')
  -- the images intersect
  have hmem0 : φ' 0 ∈ connectedComponent p := by
    refine isClosed_connectedComponent.mem_of_tendsto
      ((hJ' 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : Coordinates n))))) ?_
    filter_upwards [hcomp, bp_zero hq' lam (A q')] with i a1 a2
    change G i (bp q' x' lam (A q') i 0) ∈ _
    rw [a2]
    exact (a1 _).1 (hx'N i)
  have hmem : ∀ y, φ' y ∈ connectedComponent p := by
    intro y
    have h1 : IsPreconnected (range φ') := isPreconnected_range P'.cφ
    rw [connectedComponent_eq hmem0]
    exact h1.subset_connectedComponent (mem_range_self 0) (mem_range_self y)
  obtain ⟨b, hb⟩ : ∃ b, φ' b ≠ p := by
    by_contra h
    push Not at h
    obtain ⟨e, he⟩ := exists_ne (0 : Coordinates n)
    exact he (P'.inj ((h e).trans (h 0).symm))
  obtain ⟨a, hab⟩ := C.surj _ (hmem b) hb
  have hmeet := meet hn0 (Eventually.of_forall hNd) (Eventually.of_forall hJ) eb_pos
    (Eventually.of_forall hNd') (Eventually.of_forall hJ') eb_pos hab one_pos
  have hmeet2 : ∀ i, ∃ z1 z2 : Coordinates n, ‖z1‖ ≤ ‖a‖ + 1 ∧ ‖z2‖ ≤ ‖b‖ + 1 ∧
      ((∃ z1 ∈ ball a 1, ∃ z2 ∈ ball b 1, G i (bp q x lam (A q) i z1) =
        G i (bp q' x' lam (A q') i z2)) → G i (bp q x lam (A q) i z1) =
        G i (bp q' x' lam (A q') i z2)) := by
    intro i
    by_cases h : ∃ z1 ∈ ball a 1, ∃ z2 ∈ ball b 1, G i (bp q x lam (A q) i z1) =
        G i (bp q' x' lam (A q') i z2)
    · obtain ⟨z1, h1, z2, h2, h3⟩ := h
      exact ⟨z1, z2, ball_bd h1, ball_bd h2, fun _ => h3⟩
    · exact ⟨0, 0, by rw [norm_zero]; positivity, by rw [norm_zero]; positivity, fun h1 => absurd h1 h⟩
  choose z1 z2 hz1 hz2 hz using hmeet2
  have heq : ∀ᶠ i in (V : Filter ℕ), bp q x lam (A q) i (z1 i) = bp q' x' lam (A q') i (z2 i) := by
    filter_upwards [hmeet] with i hi
    exact S.inj i (hz i hi)
  obtain ⟨w1, hw1⟩ := ultra_lim V (Eventually.of_forall hz1)
  obtain ⟨w2, hw2⟩ := ultra_lim V (Eventually.of_forall hz2)
  have hqq : q' = q := by
    refine tendsto_nhds_unique (bp_lim hq' hlam (A q') hw2) ?_
    exact (bp_lim hq hlam (A q) hw1).congr' heq
  subst hqq
  -- the points x' in the first scale
  have hη : Tendsto (fun i => z1 i - z2 i) V (𝓝 (w1 - w2)) := hw1.sub hw2
  have hx2 : ∀ᶠ i in (V : Filter ℕ), bp q' x lam (A q') i (z1 i - z2 i) = x' i := by
    filter_upwards [heq, bp_tgt hq hlam (A q') (‖a‖ + 1), bp_tgt hq' hlam (A q') (‖b‖ + 1),
      hq'.eventually ((ct n q').open_source.mem_nhds (mem_ct q'))] with i a1 a2 a3 a4
    have a5 := (ct n q').symm.injOn (a2 (z1 i) (mem_closedBall_zero_iff.2 (hz1 i)))
      (a3 (z2 i) (mem_closedBall_zero_iff.2 (hz2 i))) a1
    have a6 : ct n q' (x i) + (lam i)⁻¹ • A q' (z1 i - z2 i) = ct n q' (x' i) := by
      rw [map_sub, smul_sub, ← add_sub_assoc, a5, add_sub_cancel_right]
    simp only [bp]
    rw [a6]
    exact (ct n q').left_inv a4
  have l1 := (hJ (w1 - w2)).comp (tendsto_id.prodMk hη)
  have l2 := (hNd (w1 - w2)).lim.comp (tendsto_id.prodMk hη)
  have l3 := ((d4.tendsto _).comp l1).mul l2
  have l4 : σ (φ (w1 - w2)) * r (w1 - w2) < 1 / 3 := by
    rw [d5, div_mul_cancel₀ _ (P.pos _).ne']
    have := P.le1 ((1 / 4 : ℝ) • (w1 - w2))
    linarith
  obtain ⟨i, e1, e2, e3, e4⟩ := ((l3.eventually (gt_mem_nhds l4)).and
    (hx2.and (hbig.and hl0))).exists
  have e5 : σ (G i (bp q' x lam (A q') i (z1 i - z2 i))) *
      ((lam i)⁻¹ * ρ i (bp q' x lam (A q') i (z1 i - z2 i))) < 1 / 3 := e1
  rw [e2] at e5
  have e6 : σ (G i (x' i)) * ρ i (x' i) < lam i / 3 := by
    have := mul_lt_mul_of_pos_left e5 e4
    calc _ = lam i * (σ (G i (x' i)) * ((lam i)⁻¹ * ρ i (x' i))) := by field_simp
      _ < lam i * (1 / 3) := this
      _ = _ := by ring
  linarith

end

end OMA.P461467

end ModE16

section ModE17

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

/-- maximum of a function on a component -/
def mx {M : Type*} [TopologicalSpace M] (ρ : M → ℝ) (c : ConnectedComponents M) : ℝ :=
  sSup (ρ '' (ConnectedComponents.mk ⁻¹' {c}))

lemma mx_spec {M : Type*} [TopologicalSpace M] [CompactSpace M] {ρ : M → ℝ} (hρ : Continuous ρ)
    (x0 : M) : ∃ x ∈ connectedComponent x0, mx ρ (x0 : ConnectedComponents M) = ρ x ∧
      ∀ y ∈ connectedComponent x0, ρ y ≤ ρ x := by
  obtain ⟨x, h1, h2⟩ := (isClosed_connectedComponent (x := x0)).isCompact.exists_isMaxOn
    ⟨x0, mem_connectedComponent⟩ hρ.continuousOn
  refine ⟨x, h1, ?_, fun y hy => h2 hy⟩
  unfold mx
  rw [connectedComponents_preimage_singleton]
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ h1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact h2 hy

lemma mx_congr {M : Type*} [TopologicalSpace M] {ρ ρ' : M → ℝ} (x0 : M)
    (h : ∀ y ∈ connectedComponent x0, ρ y = ρ' y) :
    mx ρ (x0 : ConnectedComponents M) = mx ρ' (x0 : ConnectedComponents M) := by
  unfold mx
  rw [connectedComponents_preimage_singleton, image_congr h]

lemma fin_comp (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [CompactSpace M] : Finite (ConnectedComponents M) := by
  haveI := ChartedSpace.locallyConnectedSpace (Coordinates n) M
  exact finite_of_compact_of_discrete

/-- the choice of the conformal maps -/
theorem choose_C (hn : 2 ≤ n) {g γ : SmoothMetric n M} {γi : ℕ → SmoothMetric n M}
    (hγ : MetricsConvergeSmoothly γi γ) (F : ℕ → SmoothDiffeomorphism n M) (w : ℕ → M → ℝ)
    (hw : ∀ i x, 0 < w i x) (hF : ∀ i x, Cfm (gi (γi i)) (gi g) (F i) (w i x) x) :
    ∃ (C : ℕ → SmoothDiffeomorphism n M) (s : ℕ → M → ℝ), (∀ i x, 0 < s i x) ∧
      (∀ i x, Cfm (gi g) (gi g) (C i) (s i x) x) ∧
      ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop →
        ∃ Λ : ℝ, ∀ᶠ i in (V : Filter ℕ), ∀ x, s i (F i x) * w i x ≤ Λ := by
  classical
  have hn0 : 0 < n := by omega
  haveI := fin_comp n M
  letI := Fintype.ofFinite (ConnectedComponents M)
  -- admissible data
  let Ad : SmoothDiffeomorphism n M → (M → ℝ) → Prop := fun C s =>
    (∀ x, 0 < s x) ∧ ∀ x, Cfm (gi g) (gi g) C (s x) x
  have hsm : ∀ (Φ : SmoothDiffeomorphism n M) x, Sm n Φ x := fun Φ x => Φ.contMDiff x
  have hcf : ∀ C s, Ad C s → ∀ i x, Cfm (gi (γi i)) (gi g) (fun x => C (F i x))
      (s (F i x) * w i x) x := fun C s h i x =>
    Cfm.comp (hF i x) (h.2 (F i x)) (hsm _ _) (hsm _ _)
  have hsC : ∀ (C : SmoothDiffeomorphism n M) i x, Sm n (fun x => C (F i x)) x := fun C i x =>
    Sm.comp (hsm C _) (hsm (F i) x)
  have hcont : ∀ C s, Ad C s → ∀ i, Continuous (fun x => s (F i x) * w i x) := fun C s h i =>
    rM_cont hn0 (hsC C i) (hcf C s h i) fun x => (mul_pos (h.1 _) (hw i x)).le
  let T : ℕ → (M → ℝ) → ℝ := fun i s => ∑ c, mx (fun x => s (F i x) * w i x) c
  have hT0 : ∀ C s, Ad C s → ∀ i, 0 ≤ T i s := by
    intro C s h i
    refine Finset.sum_nonneg fun c _ => ?_
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, -, h1, -⟩ := mx_spec (hcont C s h i) x0
    rw [h1]
    exact (mul_pos (h.1 _) (hw i x)).le
  have hAd1 : Ad (Diffeomorph.refl (𝓡 n) M ∞) (fun _ => 1) :=
    ⟨fun _ => one_pos, fun x => cfm_id (gi g) x⟩
  have hch : ∀ i, ∃ C s, Ad C s ∧ ∀ C' s', Ad C' s' → T i s ≤ T i s' + 1 := by
    intro i
    let Z : Set ℝ := {a | ∃ C s, Ad C s ∧ T i s = a}
    have hZ : Z.Nonempty := ⟨_, _, _, hAd1, rfl⟩
    have hZb : BddBelow Z := ⟨0, by rintro _ ⟨C, s, h, rfl⟩; exact hT0 C s h i⟩
    obtain ⟨a, ⟨C, s, h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hZ (lt_add_one (sInf Z))
    refine ⟨C, s, h1, fun C' s' h' => ?_⟩
    have : sInf Z ≤ T i s' := csInf_le hZb ⟨C', s', h', rfl⟩
    linarith
  choose C s hAd hmin using hch
  refine ⟨C, s, fun i => (hAd i).1, fun i => (hAd i).2, fun V hV => ?_⟩
  let G : ℕ → M → M := fun i x => C i (F i x)
  let ρ : ℕ → M → ℝ := fun i x => s i (F i x) * w i x
  have S : Sq V g γ γi G ρ := ⟨hV, hγ, fun i x => hsC _ _ _, fun i x => mul_pos ((hAd i).1 _) (hw i x),
    fun i x => hcf _ _ (hAd i) i x, fun i => (C i).injective.comp (F i).injective⟩
  have hρc : ∀ i, Continuous (ρ i) := fun i => hcont _ _ (hAd i) i
  have hbd : ∀ c : ConnectedComponents M, ∃ Λ, ∀ᶠ i in (V : Filter ℕ), mx (ρ i) c ≤ Λ := by
    intro c
    by_contra hcon
    have hcon : ∀ Λ : ℝ, ∀ᶠ i in (V : Filter ℕ), Λ < mx (ρ i) c := by
      intro Λ
      have h1 : ¬ ∀ᶠ i in (V : Filter ℕ), mx (ρ i) c ≤ Λ := fun h => hcon ⟨Λ, h⟩
      rw [← Ultrafilter.eventually_not] at h1
      exact h1.mono fun i hi => not_le.1 hi
    have hlim : Tendsto (fun i => mx (ρ i) c) V atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      exact (hcon b).mono fun i hi => hi.le
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe c
    choose x hx1 hx2 hx3 using fun i => mx_spec (hρc i) x0
    have hlim2 : Tendsto (fun i => ρ i (x i)) V atTop := hlim.congr hx2
    obtain ⟨D, σ, d1, d2, d3⟩ := reduce hn S (fun i => ⟨(F i).trans (C i), fun x => rfl⟩) x0
      hx1 hx3 hlim2
    obtain ⟨i, ⟨e1, e2⟩, e3⟩ := (d3.and (hlim2.eventually_gt_atTop 2)).exists
    have hA' : Ad ((C i).trans D) (fun y => σ (C i y) * s i y) :=
      ⟨fun y => mul_pos (d1 _) ((hAd i).1 _), fun y =>
        Cfm.comp (f := C i) (g := D) ((hAd i).2 y) (d2 _) (hsm _ _) (hsm _ _)⟩
    have h2 := hmin i _ _ hA'
    have h3 : T i (fun y => σ (C i y) * s i y) ≤ ∑ c : ConnectedComponents M,
        (mx (ρ i) c - if c = (x0 : ConnectedComponents M) then 2 / 3 * ρ i (x i) else 0) := by
      refine Finset.sum_le_sum fun c _ => ?_
      obtain ⟨y0, rfl⟩ := ConnectedComponents.surjective_coe c
      by_cases hc : (y0 : ConnectedComponents M) = x0
      · rw [if_pos hc, hc]
        obtain ⟨y, k1, k2, -⟩ := mx_spec (hcont _ _ hA' i) x0
        rw [k2, hx2]
        have := e1 y k1
        have e : σ (C i (F i y)) * s i (F i y) * w i y = σ (G i y) * ρ i y := by
          simp only [G, ρ]; ring
        rw [e]
        linarith
      · rw [if_neg hc, sub_zero]
        refine le_of_eq (mx_congr y0 fun y hy => ?_)
        have h4 : y ∉ connectedComponent x0 := by
          intro h5
          apply hc
          rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq hy, connectedComponent_eq h5]
        have h5 : σ (C i (F i y)) = 1 := e2 y h4
        simp only [ρ, h5, one_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)] at h3
    have h4 : T i (s i) = ∑ c, mx (ρ i) c := rfl
    linarith
  choose Λ hΛ using hbd
  refine ⟨∑ c, |Λ c|, ?_⟩
  filter_upwards [eventually_all.2 hΛ] with i hi x
  obtain ⟨y, -, h1, h2⟩ := mx_spec (hρc i) x
  calc ρ i x ≤ mx (ρ i) (x : ConnectedComponents M) := by
        rw [h1]; exact h2 x mem_connectedComponent
    _ ≤ Λ x := hi _
    _ ≤ |Λ x| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun c => |Λ c|) (fun c _ => abs_nonneg _) (Finset.mem_univ _)

end

end OMA.P461467

end ModE17

section ModE18

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

lemma to_M {Y : Type*} {l' : Filter Y} {V : Filter ℕ} {φ : ℕ → M → Y} {p x : M}
    (hx : x ∈ (ct n p).source)
    (h : Tendsto (fun q : ℕ × Coordinates n => φ q.1 ((ct n p).symm q.2)) (V ×ˢ 𝓝 (ct n p x)) l') :
    Tendsto (fun q : ℕ × M => φ q.1 q.2) (V ×ˢ 𝓝 x) l' := by
  have h1 : Tendsto (fun q : ℕ × M => (q.1, ct n p q.2)) (V ×ˢ 𝓝 x) (V ×ˢ 𝓝 (ct n p x)) :=
    tendsto_id.prodMap ((ct n p).continuousAt hx)
  refine (h.comp h1).congr' ?_
  filter_upwards [tendsto_snd.eventually (ct_near (n := n) hx)] with q hq
  exact congrArg (φ q.1) hq

lemma to_E {Y : Type*} {l' : Filter Y} {V : Filter ℕ} {φ : ℕ → M → Y} {p : M} {z : Coordinates n}
    (hz : z ∈ (ct n p).target)
    (h : Tendsto (fun q : ℕ × M => φ q.1 q.2) (V ×ˢ 𝓝 ((ct n p).symm z)) l') :
    Tendsto (fun q : ℕ × Coordinates n => φ q.1 ((ct n p).symm q.2)) (V ×ˢ 𝓝 z) l' := by
  have h1 : Tendsto (fun q : ℕ × Coordinates n => (q.1, (ct n p).symm q.2)) (V ×ˢ 𝓝 z)
      (V ×ˢ 𝓝 ((ct n p).symm z)) := tendsto_id.prodMap ((ct n p).continuousAt_symm hz)
  exact h.comp h1

/-- no component is a point -/
lemma comp_ne (hn : 0 < n) (a : M) : ∃ b ∈ connectedComponent a, b ≠ a := by
  haveI := nontriv hn
  by_contra h
  push Not at h
  have h1 : connectedComponent a = {a} := by
    ext x
    exact ⟨fun hx => h x hx, fun hx => by rw [mem_singleton_iff.1 hx]; exact mem_connectedComponent⟩
  have h2 := comp_open n a
  rw [h1] at h2
  have h3 := (ct n a).isOpen_image_of_subset_source h2 (by
    rintro x rfl; exact mem_ct x)
  rw [image_singleton] at h3
  haveI := Module.punctured_nhds_neBot ℝ (Coordinates n) (ct n a a)
  exact not_isOpen_singleton _ h3

/-- the limit of maps with bounded factors is a diffeomorphism -/
theorem lim_diffeo (hn : 2 ≤ n) {V : Ultrafilter ℕ} {g γ : SmoothMetric n M}
    {γi : ℕ → SmoothMetric n M} {G : ℕ → M → M} {ρ : ℕ → M → ℝ} (S : Sq V g γ γi G ρ)
    (hG : ∀ i, ∃ Φ : SmoothDiffeomorphism n M, ∀ x, Φ x = G i x) {Λ : ℝ}
    (hΛ : ∀ᶠ i in (V : Filter ℕ), ∀ x, ρ i x ≤ Λ) :
    ∃ L : SmoothDiffeomorphism n M,
      (∀ x, Tendsto (fun q : ℕ × M => G q.1 q.2) ((V : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (L x))) ∧
      ∀ p q z, z ∈ (ct n p).target → L ((ct n p).symm z) ∈ (ct n q).source → ∀ k,
        JC (V : Filter ℕ) k (fun i z => ct n q (G i ((ct n p).symm z)))
          (fun z => ct n q (L ((ct n p).symm z))) z := by
  classical
  have hn0 : 0 < n := by omega
  choose Φ hΦ using hG
  obtain ⟨L, hL⟩ := pt_lim V G
  let P : M → Prop := fun x => Tendsto (fun q : ℕ × M => ρ q.1 q.2) ((V : Filter ℕ) ×ˢ 𝓝 x) (𝓝 0)
  -- the local alternative
  have loc : ∀ p z, z ∈ (ct n p).target → ∃ δ > 0, ball z δ ⊆ (ct n p).target ∧
      (∀ y ∈ ball z δ, JT V (fun i z => G i ((ct n p).symm z)) (fun z => L ((ct n p).symm z)) y) ∧
      (((∀ y ∈ ball z δ, P ((ct n p).symm y)) ∧
        ∀ y ∈ ball z δ, L ((ct n p).symm y) = L ((ct n p).symm z)) ∨
      ∃ ρ0, ∀ y ∈ ball z δ, Nd V g (mc γ p) (fun i z => G i ((ct n p).symm z))
        (fun i z => ρ i ((ct n p).symm z)) (fun z => L ((ct n p).symm z)) ρ0 y) := by
    intro p z hz
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (ct n p).open_target z hz
    obtain ⟨h2, h3⟩ := dich hn (isOpen_ball (x := z) (ε := δ)) (convex_ball z δ).isPreconnected
      (fun y hy => S.fam p (h1 hy) hΛ) (f := fun i z => G i ((ct n p).symm z)) (f0 := fun z => L ((ct n p).symm z)) (fun y hy => hL _)
    refine ⟨δ, hδ, h1, h2, h3.imp (fun h => ⟨fun y hy => ?_, fun y hy => h.2 y hy z (mem_ball_self hδ)⟩)
      id⟩
    have h4 := h.1 y hy
    refine to_M (p := p) ((ct n p).map_target (h1 hy)) ?_
    rw [(ct n p).right_inv (h1 hy)]
    exact h4
  have hJ : ∀ x, Tendsto (fun q : ℕ × M => G q.1 q.2) ((V : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (L x)) := by
    intro x
    obtain ⟨δ, hδ, h1, h2, -⟩ := loc x (ct n x x) ((ct n x).map_source (mem_ct x))
    have h3 := h2 _ (mem_ball_self hδ)
    have e : (ct n x).symm (ct n x x) = x := (ct n x).left_inv (mem_ct x)
    simp only [JT, e] at h3
    exact to_M (mem_ct x) h3
  have ndP : ∀ p z, z ∈ (ct n p).target → ∀ {f f0 ρ0}, Nd V g (mc γ p) f
      (fun i z => ρ i ((ct n p).symm z)) f0 ρ0 z → ¬ P ((ct n p).symm z) := by
    intro p z hz f f0 ρ0 h1 h2
    exact h1.pos.ne' (tendsto_nhds_unique h1.lim (to_E hz h2))
  -- pull back of neighbourhoods
  have pull : ∀ (x : M) (δ : ℝ), 0 < δ → ∀ᶠ y in 𝓝 x, ct n x y ∈ ball (ct n x x) δ ∧
      (ct n x).symm (ct n x y) = y := fun x δ hδ =>
    (((ct n x).continuousAt (mem_ct x)).eventually (ball_mem_nhds _ hδ)).and (ct_near (n := n) (mem_ct x))
  have alt : ∀ x, ((∀ᶠ y in 𝓝 x, P y) ∧ ∀ᶠ y in 𝓝 x, L y = L x) ∨ ∀ᶠ y in 𝓝 x, ¬ P y := by
    intro x
    obtain ⟨δ, hδ, h1, h2, h3⟩ := loc x (ct n x x) ((ct n x).map_source (mem_ct x))
    rcases h3 with ⟨h3, h4⟩ | ⟨ρ0, h3⟩
    · left
      constructor
      · filter_upwards [pull x δ hδ] with y hy
        have := h3 _ hy.1
        rwa [hy.2] at this
      · filter_upwards [pull x δ hδ] with y hy
        have := h4 _ hy.1
        rwa [hy.2, (ct n x).left_inv (mem_ct x)] at this
    · right
      filter_upwards [pull x δ hδ] with y hy
      have := ndP _ _ (h1 hy.1) (h3 _ hy.1)
      rwa [hy.2] at this
  -- the inverse images converge
  have inv_seq : ∀ b, ∃ x, Tendsto (fun i => (Φ i).symm b) V (𝓝 x) ∧ L x = b := by
    intro b
    obtain ⟨f0, h⟩ := pt_lim V (fun i (_ : Unit) => (Φ i).symm b)
    refine ⟨f0 (), h (), ?_⟩
    have h1 := (hJ (f0 ())).comp (tendsto_id.prodMk (h ()))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun i => ?_)
    change b = G i ((Φ i).symm b)
    rw [← hΦ, (Φ i).apply_symm_apply]
  have noP : ∀ x, ¬ P x := by
    intro x0 hx0
    have h1 : ∀ x ∈ connectedComponent x0, P x := by
      rcases all_or (P := P) (isPreconnected_connectedComponent (x := x0))
        (fun x _ => (alt x).imp And.left id) with h | h
      · exact h
      · exact absurd hx0 (h x0 mem_connectedComponent)
    have h2 : ∀ x ∈ connectedComponent x0, L x = L x0 := by
      have h5 : ∀ x ∈ connectedComponent x0, (∀ᶠ y in 𝓝 x, L y = L x0) ∨
          ∀ᶠ y in 𝓝 x, ¬ L y = L x0 := by
        intro x hx
        rcases alt x with ⟨-, h3⟩ | h3
        · by_cases h4 : L x = L x0
          · left; exact h3.mono fun y hy => hy.trans h4
          · right; exact h3.mono fun y hy h5 => h4 (hy.symm.trans h5)
        · exact absurd (h1 x hx) h3.self_of_nhds
      rcases all_or (P := fun x => L x = L x0) (isPreconnected_connectedComponent (x := x0)) h5
        with h | h
      · exact h
      · exact absurd rfl (h x0 mem_connectedComponent)
    obtain ⟨b, hb, hbne⟩ := comp_ne hn0 (L x0)
    obtain ⟨x, hx, hxb⟩ := inv_seq b
    apply hbne
    rw [← hxb]
    apply h2
    refine isClosed_connectedComponent.mem_of_tendsto hx ?_
    filter_upwards [(hL x0).eventually ((comp_open n _).mem_nhds mem_connectedComponent)] with i hi
    have h3 : IsPreconnected ((Φ i).symm '' connectedComponent (L x0)) :=
      isPreconnected_connectedComponent.image _ (Φ i).symm.continuous.continuousOn
    have h4 : x0 ∈ (Φ i).symm '' connectedComponent (L x0) :=
      ⟨G i x0, hi, by rw [← hΦ]; exact (Φ i).symm_apply_apply x0⟩
    exact h3.subset_connectedComponent h4 (mem_image_of_mem _ hb)
  have nd : ∀ p z, z ∈ (ct n p).target → ∃ δ > 0, ball z δ ⊆ (ct n p).target ∧
      (∀ y ∈ ball z δ, JT V (fun i z => G i ((ct n p).symm z)) (fun z => L ((ct n p).symm z)) y) ∧
      ∃ ρ0, ∀ y ∈ ball z δ, Nd V g (mc γ p) (fun i z => G i ((ct n p).symm z))
        (fun i z => ρ i ((ct n p).symm z)) (fun z => L ((ct n p).symm z)) ρ0 y := by
    intro p z hz
    obtain ⟨δ, hδ, h1, h2, h3⟩ := loc p z hz
    refine ⟨δ, hδ, h1, h2, h3.resolve_left fun h => noP _ (h.1 z (mem_ball_self hδ))⟩
  have hinj : Function.Injective L := by
    intro x y hxy
    by_contra hne
    obtain ⟨U1, U2, o1, o2, m1, m2, hd⟩ := t2_separation hne
    have near : ∀ (x : M) (U : Set M), IsOpen U → x ∈ U → ∃ ε > 0, ∀ z ∈ ball (ct n x x) ε,
        (ct n x).symm z ∈ U := by
      intro x U hU hx
      have h1 := (ct n x).continuousAt_symm ((ct n x).map_source (mem_ct x))
      have h2 := h1.eventually (hU.mem_nhds (by rw [(ct n x).left_inv (mem_ct x)]; exact hx))
      exact Metric.eventually_nhds_iff_ball.1 h2
    obtain ⟨ε1, he1, k1⟩ := near x U1 o1 m1
    obtain ⟨ε2, he2, k2⟩ := near y U2 o2 m2
    have hx' := (ct n x).map_source (mem_ct x)
    have hy' := (ct n y).map_source (mem_ct y)
    obtain ⟨δ1, d1, -, J1, r1, N1⟩ := nd x (ct n x x) hx'
    obtain ⟨δ2, d2, -, J2, r2, N2⟩ := nd y (ct n y y) hy'
    have k3 := meet hn0 (Filter.mem_of_superset (ball_mem_nhds _ d1) N1)
      (Filter.mem_of_superset (ball_mem_nhds _ d1) J1) (mc_pos γ hx')
      (Filter.mem_of_superset (ball_mem_nhds _ d2) N2)
      (Filter.mem_of_superset (ball_mem_nhds _ d2) J2) (mc_pos γ hy') (by
        rw [(ct n x).left_inv (mem_ct x), (ct n y).left_inv (mem_ct y)]; exact hxy)
      (lt_min he1 he2)
    obtain ⟨i, z1, b1, z2, b2, b3⟩ := k3.exists
    have b4 := S.inj i b3
    have c1 := k1 z1 (ball_subset_ball (min_le_left _ _) b1)
    have c2 := k2 z2 (ball_subset_ball (min_le_right _ _) b2)
    rw [b4] at c1
    exact Set.disjoint_left.1 hd c1 c2
  have hsurj : Function.Surjective L := fun b => by
    obtain ⟨x, -, h⟩ := inv_seq b
    exact ⟨x, h⟩
  have hsmE : ∀ p z, z ∈ (ct n p).target → Sm n (fun z => L ((ct n p).symm z)) z := by
    intro p z hz
    obtain ⟨δ, hδ, -, -, ρ0, h1⟩ := nd p z hz
    exact (h1 z (mem_ball_self hδ)).sm
  have hsmL : ∀ x, Sm n L x := by
    intro x
    have h1 : Sm n (fun y => L ((ct n x).symm (ct n x y))) x :=
      Sm.comp (g := fun z => L ((ct n x).symm z)) (hsmE x _ ((ct n x).map_source (mem_ct x)))
        (sm_ct (mem_ct x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ct_near (n := n) (mem_ct x)] with y hy
    exact congrArg L hy.symm
  let Le : M ≃ M := Equiv.ofBijective L ⟨hinj, hsurj⟩
  have hLe : ∀ x, Le x = L x := fun x => rfl
  have hsmI : ∀ b, Sm n Le.symm b := by
    intro b
    obtain ⟨x, rfl⟩ := hsurj b
    have hx' := (ct n x).map_source (mem_ct x)
    obtain ⟨δ, hδ, h0, -, ρ0, h1⟩ := nd x (ct n x x) hx'
    have h2 := h1 _ (mem_ball_self hδ)
    obtain ⟨θ, t1, t2, t3, t4⟩ := linv hn0 (f := fun z => L ((ct n x).symm z)) (z0 := ct n x x)
      (Filter.mem_of_superset (ball_mem_nhds _ hδ) fun y hy => hsmE x y (h0 hy))
      (Cfm.inj h2.cf h2.pos (mc_pos γ hx'))
    have e : (ct n x).symm (ct n x x) = x := (ct n x).left_inv (mem_ct x)
    simp only [e] at t1 t2 t4
    have h3 : Sm n (fun y => (ct n x).symm (θ y)) (L x) :=
      Sm.comp (g := (ct n x).symm) (by rw [t1]; exact sm_cts hx') t2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [t4] with y hy
    rw [Equiv.symm_apply_eq]
    exact hy.symm
  let LD : SmoothDiffeomorphism n M := ⟨Le, fun x => hsmL x, fun x => hsmI x⟩
  refine ⟨LD, hJ, ?_⟩
  intro p q z hz hq k
  obtain ⟨δ, hδ, -, -, ρ0, h1⟩ := nd p z hz
  exact (h1 z (mem_ball_self hδ)).jc q hq k
end

end OMA.P461467

end ModE18

section ModE19

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

lemma unif_of_joint {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {F0 : X → Y}
    {F : ℕ → X → Y} {K : Set X} (hK : IsCompact K)
    (h : ∀ z ∈ K, Tendsto (fun p : ℕ × X => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F0 z)))
    (hc : ∀ z ∈ K, ContinuousAt F0 z) : TendstoUniformlyOn F F0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine ev_compact (P := fun p : ℕ × X => dist (F0 p.2) (F p.1 p.2) < ε) hK fun z hz => ?_
  have h1 := ((hc z hz).tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)))).dist (h z hz)
  rw [dist_self] at h1
  exact h1.eventually (gt_mem_nhds hε)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

theorem maps_conv {f : ℕ → M → M} {L : SmoothDiffeomorphism n M}
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      (∀ x, Tendsto (fun q : ℕ × M => f q.1 q.2) ((U : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (L x))) ∧
      ∀ p q z, z ∈ (ct n p).target → L ((ct n p).symm z) ∈ (ct n q).source → ∀ k,
        JC (U : Filter ℕ) k (fun i z => ct n q (f i ((ct n p).symm z)))
          (fun z => ct n q (L ((ct n p).symm z))) z) : MapsConvergeSmoothly (n := n) f L := by
  intro p q K χ ψ hK hKt hm
  constructor
  · refine ev_compact (P := fun r : ℕ × Coordinates n => f r.1 ((ct n p).symm r.2) ∈ (ct n q).source)
      hK fun z hz => ?_
    have h1 : Tendsto (fun q : ℕ × M => f q.1 q.2) (atTop ×ˢ 𝓝 ((ct n p).symm z))
        (𝓝 (L ((ct n p).symm z))) := tendsto_joint_of_ultra fun V hV => (h V hV).1 _
    exact (to_E (hKt hz) h1).eventually ((ct n q).open_source.mem_nhds (hm hz))
  · intro k
    refine unif_of_joint hK (fun z hz => ?_) (fun z hz => ?_)
    · refine tendsto_joint_of_ultra (φ := fun r : ℕ × Coordinates n =>
        iteratedFDeriv ℝ k (fun z => ct n q (f r.1 ((ct n p).symm z))) r.2) fun V hV => ?_
      exact JC.iter ((h V hV).2 p q z (hKt hz) (hm hz) k) k le_rfl
    · have h1 : ContDiffAt ℝ ∞ (fun z => ct n q (L ((ct n p).symm z))) z := by
        have h2 : Sm n (fun z => L ((ct n p).symm z)) z :=
          Sm.comp (g := L) (L.contMDiff _) (sm_cts (hKt hz))
        exact sm_iff.1 (Sm.comp (g := ct n q) (sm_ct (hm hz)) h2)
      exact (h1.iteratedFDeriv_right (m := 0) (i := k) (by rw [zero_add]; exact le_inf k)).continuousAt

/-- the case of dimension at least two -/
theorem main_ge2 (hn : 2 ≤ n) (g γ : SmoothMetric n M) (γi : ℕ → SmoothMetric n M)
    (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ) (hu : ∀ i x, 0 < u i x)
    (hF : ∀ i, IsRescaledPullback g (γi i) (F i) (u i)) (hγ : MetricsConvergeSmoothly γi γ) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M) (limitMap : SmoothDiffeomorphism n M),
      StrictMono subseq ∧ (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
  have hw : ∀ i x, 0 < (u i x)⁻¹ := fun i x => inv_pos.2 (hu i x)
  have hc : ∀ i x, Cfm (gi (γi i)) (gi g) (F i) (u i x)⁻¹ x := by
    intro i x v w
    have h1 : gi (γi i) x v w = u i x ^ 2 * gi g (F i x) (dm n (F i) x v) (dm n (F i) x w) :=
      hF i x v w
    rw [h1]
    have := (hu i x).ne'
    field_simp
  obtain ⟨C, s, hs, hC, hB⟩ := choose_C hn hγ F (fun i x => (u i x)⁻¹) hw hc
  let G : ℕ → M → M := fun i x => C i (F i x)
  have hsm : ∀ (Φ : SmoothDiffeomorphism n M) x, Sm n Φ x := fun Φ x => Φ.contMDiff x
  have hS : ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop →
      Sq V g γ γi G (fun i x => s i (F i x) * (u i x)⁻¹) := fun V hV =>
    ⟨hV, hγ, fun i x => Sm.comp (hsm (C i) _) (hsm (F i) x), fun i x => mul_pos (hs _ _) (hw i x),
      fun i x => Cfm.comp (f := F i) (g := C i) (hc i x) (hC i (F i x)) (hsm _ _) (hsm _ _),
      fun i => (C i).injective.comp (F i).injective⟩
  have hL : ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop → ∃ L : SmoothDiffeomorphism n M,
      (∀ x, Tendsto (fun q : ℕ × M => G q.1 q.2) ((V : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (L x))) ∧
      ∀ p q z, z ∈ (ct n p).target → L ((ct n p).symm z) ∈ (ct n q).source → ∀ k,
        JC (V : Filter ℕ) k (fun i z => ct n q (G i ((ct n p).symm z)))
          (fun z => ct n q (L ((ct n p).symm z))) z := by
    intro V hV
    obtain ⟨Λ, hΛ⟩ := hB V hV
    exact lim_diffeo hn (hS V hV) (fun i => ⟨(F i).trans (C i), fun x => rfl⟩) hΛ
  obtain ⟨L, hL1, hL2⟩ := hL (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  -- the subsequence
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Coordinates n) M
  haveI : LocallyCompactSpace M := inferInstance
  let Gc : ℕ → C(M, M) := fun i => ⟨G i, (C i).continuous.comp (F i).continuous⟩
  let Lc : C(M, M) := ⟨L, L.continuous⟩
  have h1 : Tendsto Gc (hyperfilter ℕ) (𝓝 Lc) := by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hm
    exact ev_compact (P := fun p : ℕ × M => G p.1 p.2 ∈ U) hK fun x hx =>
      (hL1 x).eventually (hU.mem_nhds (hm hx))
  have h2 : MapClusterPt Lc atTop Gc := by
    have h3 : MapClusterPt Lc (hyperfilter ℕ : Filter ℕ) Gc := h1.mapClusterPt
    exact h3.mono (map_mono Nat.hyperfilter_le_atTop)
  obtain ⟨σ, hσ, h3⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq h2
  refine ⟨σ, fun i => C (σ i), L, hσ, fun i => ?_, maps_conv fun U hU => ?_⟩
  · refine ⟨fun x => (s (σ i) x)⁻¹, fun x => inv_pos.2 (hs _ x), fun x v w => ?_⟩
    have h4 := hC (σ i) x v w
    have h5 := (hs (σ i) x).ne'
    change gi g x v w = (s (σ i) x)⁻¹ ^ 2 * gi g (C (σ i) x) (dm n (C (σ i)) x v) (dm n (C (σ i)) x w)
    rw [h4]
    field_simp
  · have hV : ((U.map σ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
      (map_mono hU).trans hσ.tendsto_atTop
    have hσU : Tendsto σ U (U.map σ : Ultrafilter ℕ) := tendsto_map
    obtain ⟨L', k1, k2⟩ := hL _ hV
    have e : L' = L := by
      apply Diffeomorph.ext
      intro x
      have a1 : Tendsto (fun i => G (σ i) x) U (𝓝 (L' x)) :=
        (k1 x).comp (hσU.prodMk tendsto_const_nhds)
      have a2 : Tendsto (fun i => G (σ i) x) U (𝓝 (L x)) :=
        (((continuous_eval_const (F := C(M, M)) x).tendsto Lc).comp h3).mono_left hU
      exact tendsto_nhds_unique a1 a2
    subst e
    exact ⟨fun x => (k1 x).comp (hσU.prodMap tendsto_id), fun p q z hz hq k =>
      (k2 p q z hz hq k).reindex hσU⟩

end

end OMA.P461467

end ModE19

section ModE20

open Filter Topology Set Manifold ContDiff Metric Bundle

namespace OMA.P461467

open OMA.S_mo_461467

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

lemma dm_diffeo (Φ : SmoothDiffeomorphism n M) (x : M) (v : Coordinates n)
    (hv : dm n Φ x v = 0) : v = 0 := by
  have h1 := dm_comp (n := n) (f := Φ) (g := Φ.symm) (x := x)
    (Sm.md (n := n) (Φ.symm.contMDiff _)) (Sm.md (n := n) (Φ.contMDiff x))
  have h2 : (fun y => Φ.symm (Φ y)) = fun y => y := funext fun y => Φ.symm_apply_apply y
  rw [h2, dm_id] at h1
  have h3 := DFunLike.congr_fun h1 v
  rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
  exact h3

/-- in dimension at most one every diffeomorphism is conformal -/
lemma conf_le1 (hn : n ≤ 1) (g : SmoothMetric n M) (Φ : SmoothDiffeomorphism n M) :
    IsConformalSelfMap g Φ := by
  have key : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v w : Coordinates n,
      gi g x v w = c ^ 2 * gi g (Φ x) (dm n Φ x v) (dm n Φ x w) := by
    intro x
    rcases Nat.lt_or_ge 0 n with h | h
    · obtain rfl : n = 1 := by omega
      set e : Coordinates 1 := EuclideanSpace.single 0 1 with he
      have he0 : e ≠ 0 := by
        intro h1
        have := congrArg (fun v : Coordinates 1 => v 0) h1
        simp [he] at this
      have hv : ∀ v : Coordinates 1, v = v 0 • e := by
        intro v
        ext i
        fin_cases i
        simp [he]
      have h1 := gi_pos g x e he0
      have h2 := gi_pos g (Φ x) (dm 1 Φ x e) fun h => he0 (dm_diffeo Φ x e h)
      refine ⟨√(gi g x e e / gi g (Φ x) (dm 1 Φ x e) (dm 1 Φ x e)), Real.sqrt_pos.2 (div_pos h1 h2),
        fun v w => ?_⟩
      rw [Real.sq_sqrt (div_pos h1 h2).le, hv v, hv w]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      field_simp
    · obtain rfl : n = 0 := by omega
      refine ⟨1, one_pos, fun v w => ?_⟩
      have : v = 0 := Subsingleton.elim _ _
      rw [this]
      simp
  choose c h1 h2 using key
  exact ⟨c, h1, fun x v w => h2 x v w⟩

theorem main_le1 (hn : n ≤ 1) (g : SmoothMetric n M) (F : ℕ → SmoothDiffeomorphism n M) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M) (limitMap : SmoothDiffeomorphism n M),
      StrictMono subseq ∧ (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
  refine ⟨id, fun i => (F i).symm, Diffeomorph.refl (𝓡 n) M ∞, strictMono_id,
    fun i => conf_le1 hn g _, maps_conv fun U hU => ?_⟩
  have e : ∀ i x, (F i).symm (F (id i) x) = x := fun i x => (F i).symm_apply_apply x
  simp only [e]
  refine ⟨fun x => tendsto_snd, fun p q z hz hq k => ?_⟩
  have h1 : ContDiffAt ℝ ∞ (fun z => ct n q ((ct n p).symm z)) z :=
    sm_iff.1 (Sm.comp (g := ct n q) (sm_ct hq) (sm_cts hz))
  exact JC.const_fun (h1.of_le (le_inf k))

end

end OMA.P461467

end ModE20

theorem OMA.solution : type_of% @OMA.S_mo_461467.main := by
  intro n M _ _ _ _ _ g γ γSeq F u hu hF hγ
  rcases Nat.lt_or_ge n 2 with h | h
  · exact OMA.P461467.main_le1 (by omega) g F
  · exact OMA.P461467.main_ge2 h g γ γSeq F u hu hF hγ
