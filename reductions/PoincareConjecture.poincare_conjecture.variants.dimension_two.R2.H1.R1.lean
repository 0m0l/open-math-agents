import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2
import Mathlib

/-!
# Two open cells and recognition of the sphere

Reduction PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H1.R1 of step PoincareConjecture.poincare_conjecture.variants.dimension_two.R2.H1
Credit: @cngilliland

A dense open face rules out a disjoint separating circle. This leaves a cover by
two open cells. We prove the two-cell recognition step by shrinking (compare
M. Brown, A proof of the generalized Schoenflies theorem, 1960). Conjugating
one supported radial compression by another localizes it to an arbitrary
neighborhood of the remainder. We stabilize the parametrizations on a compact
exhaustion, then use uniqueness of one-point compactification.
-/

open Set Function Topology Filter

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2_H1_R1

private abbrev E := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M]

private lemma sequence_of_step {α : Type} (P : ℕ → α → Prop) (R : α → α → Prop)
    (a : α) (ha : P 0 a)
    (step : ∀ n b, P n b → ∃ c, P (n+1) c ∧ R b c) :
    ∃ u : ℕ → α, (∀ n, P n (u n)) ∧ ∀ n, R (u n) (u (n+1)) := by
  choose g hg using step
  let u : (n : ℕ) → {b // P n b} := Nat.rec ⟨a, ha⟩
    (fun n b => ⟨g n b.1 b.2, (hg n b.1 b.2).1⟩)
  exact ⟨fun n => (u n).1, fun n => (u n).2, fun n => (hg n (u n).1 (u n).2).2⟩

/-- Radial compression, supported in the ball of radius R + 1 independently
of how small the target ball is. Surjectivity follows on each ray. -/
private lemma radial (t : E) (R δ : ℝ) (hR : 0 < R) (hd : 0 < δ) :
    ∃ f : E → E, Continuous f ∧ Bijective f ∧ f t = t ∧
      MapsTo f (Metric.closedBall t R) (Metric.ball t δ) ∧
      ∀ z, z ∉ Metric.closedBall t (R+1) → f z = z := by
  let q := δ / (R + δ)
  have hq : 0 < q := by unfold q; positivity
  have h1 : q ≤ 1 := (div_le_one (by positivity : 0 < R + δ)).mpr (by linarith)
  let s := fun r : ℝ => min 1 (q + max 0 (r - R))
  have cs : Continuous s := by unfold s; fun_prop
  have low (r) : q ≤ s r := le_min h1 (le_add_of_nonneg_right (le_max_left _ _))
  have pos (r) := hq.trans_le (low r)
  have ms : Monotone s := by
    intro r u hru
    exact min_le_min le_rfl (add_le_add le_rfl (max_le_max le_rfl (sub_le_sub_right hru _)))
  let f := fun z : E => s (dist z t) • (z - t) + t
  have df (z : E) : dist (f z) t = s (dist z t) * dist z t := by
    rw [dist_eq_norm]
    simp only [f, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (pos _),
      ← dist_eq_norm]
  have inc : StrictMonoOn (fun r => s r * r) (Ici 0) := by
    intro u hu v _ huv
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ms huv.le) hu)
      (mul_lt_mul_of_pos_left huv (pos v))
  refine ⟨f, by unfold f; fun_prop, ⟨?_, ?_⟩, by simp [f], ?_, ?_⟩
  · intro z w he
    have h : dist z t = dist w t :=
      inc.injOn (mem_Ici.mpr dist_nonneg) (mem_Ici.mpr dist_nonneg)
        ((df z).symm.trans (by rw [he, df w]))
    unfold f at he
    rw [h] at he
    exact sub_left_inj.mp (smul_right_injective E (pos _).ne' (add_right_cancel he))
  · intro y
    let p := fun k : ℝ => k • (y - t) + t
    let g := fun k : ℝ => s (dist (p k) t) * k
    have cg : Continuous g := by unfold g p; fun_prop
    have hg : 1 ∈ Icc (g 0) (g q⁻¹) := by
      constructor
      · simp [g]
      · exact (mul_inv_cancel₀ hq.ne').symm.le.trans
          (mul_le_mul_of_nonneg_right (low _) (inv_pos.mpr hq).le)
    obtain ⟨k, -, hk⟩ := intermediate_value_Icc (inv_pos.mpr hq).le cg.continuousOn hg
    refine ⟨p k, ?_⟩
    change s (dist (p k) t) * k = 1 at hk
    change s (dist (p k) t) • (k • (y - t) + t - t) + t = y
    rw [add_sub_cancel_right, smul_smul, hk, one_smul, sub_add_cancel]
  · intro z hz
    have h := Metric.mem_closedBall.mp hz
    have e : s (dist z t) = q := by simp [s, max_eq_left (sub_nonpos.mpr h), min_eq_right h1]
    rw [Metric.mem_ball, df, e]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hq.le)
    unfold q
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro z hz
    have h : R + 1 < dist z t := lt_of_not_ge (fun h => hz (Metric.mem_closedBall.mpr h))
    have e : s (dist z t) = 1 := min_eq_left (by linarith [le_max_right 0 (dist z t - R)])
    simp [f, e]

/-- Extend a supported compression by the identity. Compactness of the
ambient space upgrades the continuous bijection to a homeomorphism. -/
private lemma squeeze [T2Space M] [CompactSpace M] (e : E → M) (he : IsOpenEmbedding e)
    (C : Set M) (hc : IsCompact C) (sub : C ⊆ range e) (t : M) (ht : t ∈ range e) :
    ∃ D : Set M, IsCompact D ∧ D ⊆ range e ∧ ∀ U : Set M, IsOpen U → t ∈ U →
      ∃ h : M ≃ₜ M, h t = t ∧ MapsTo h C U ∧ ∀ z, z ∉ D → h z = z := by
  obtain ⟨x,rfl⟩ := ht
  have hpre : IsCompact (e ⁻¹' C) :=
    he.toIsEmbedding.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset sub]; exact hc)
  obtain ⟨r,hr⟩ := hpre.isBounded.subset_closedBall x
  let R := max r 1
  let D := e '' Metric.closedBall x (R+1)
  have hd : IsCompact D := (isCompact_closedBall x (R+1)).image he.continuous
  refine ⟨D,hd,image_subset_range _ _, ?_⟩
  intro U hu hx
  obtain ⟨δ, hd', inc⟩ := Metric.isOpen_iff.mp (hu.preimage he.continuous) x hx
  obtain ⟨f,cf,bf,fx,small,away⟩ := radial x R δ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hd'
  let g := Function.extend e (e ∘ f) id
  have inside (z : E) : g (e z) = e (f z) := he.injective.extend_apply _ _ z
  have outside (y : M) (hy : y ∉ range e) : g y = y := Function.extend_apply' _ _ _ hy
  have fixed (y : M) (hy : y ∉ D) : g y = y := by
    by_cases h : y ∈ range e
    · obtain ⟨z,rfl⟩ := h
      rw [inside, away z (fun hz => hy ⟨z,hz,rfl⟩)]
    exact outside _ h
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y ∈ range e
    · obtain ⟨z,rfl⟩ := h
      apply he.continuousAt_iff.mp
      rw [show g ∘ e = e ∘ f from funext inside]
      exact (he.continuous.comp cf).continuousAt
    · apply continuousAt_id.congr_of_eventuallyEq
      have hn : y ∈ Dᶜ := fun hy => h (image_subset_range _ _ hy)
      filter_upwards [hd.isClosed.isOpen_compl.mem_nhds hn] with w hw
      exact fixed w hw
  have bg : Bijective g := by
    constructor
    · intro y z h
      by_cases hy : y ∈ range e <;> by_cases hz : z ∈ range e
      · obtain ⟨u,rfl⟩ := hy
        obtain ⟨v,rfl⟩ := hz
        rw [inside, inside] at h
        exact congrArg e (bf.1 (he.injective h))
      · obtain ⟨u,rfl⟩ := hy
        rw [inside, outside z hz] at h
        exact (hz ⟨_,h⟩).elim
      · obtain ⟨v,rfl⟩ := hz
        rw [inside, outside y hy] at h
        exact (hy ⟨_,h.symm⟩).elim
      · rwa [outside y hy, outside z hz] at h
    · intro y
      by_cases hy : y ∈ range e
      · obtain ⟨u,rfl⟩ := hy
        obtain ⟨v,rfl⟩ := bf.2 u
        exact ⟨e v,inside _⟩
      exact ⟨y,outside y hy⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bg) cg,
    (inside x).trans (congrArg e fx), ?_, fixed⟩
  intro y hy
  obtain ⟨z,rfl⟩ := sub hy
  change g (e z) ∈ U
  rw [inside]
  exact inc (small (Metric.closedBall_subset_closedBall (le_max_left r 1) (hr hy)))

/-- Charts are unchanged wherever their values leave the current exceptional set. -/
private lemma stabilize (x : M)
    (a : ℕ → E → M) (V : ℕ → Set M)
    (ha : ∀ n, IsOpenEmbedding (a n)) (hx : ∀ n, x ∉ range (a n))
    (hc : ∀ n, (range (a n))ᶜ ⊆ V n)
    (hv : ∀ n, V (n+1) ⊆ V n)
    (hsep : ∀ y, y ≠ x → ∃ n, y ∉ V n)
    (hex : ∀ z, ∃ n, ∀ᶠ w in 𝓝 z, a n w ∉ V n)
    (heq : ∀ n z, a n z ∉ V n → a (n+1) z = a n z) :
    ∃ f : E → M, IsOpenEmbedding f ∧ range f = {x}ᶜ := by
  have down : Antitone V := antitone_nat_of_succ_le hv
  have same (n : ℕ) (z : E) (hz : a n z ∉ V n) (m : ℕ) (hn : n ≤ m) :
      a m z = a n z := by
    induction m, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [heq k z (by rw [ih]; exact fun h => hz (down hk h)), ih]
  choose j hj using hex
  let f := fun z => a (j z) z
  have fix (n : ℕ) (z : E) (hz : a n z ∉ V n) : f z = a n z :=
    (same _ z (hj z).self_of_nhds (max (j z) n) (le_max_left _ _)).symm.trans
      (same _ z hz _ (le_max_right _ _))
  have localEq (z : E) : map f (𝓝 z) = 𝓝 (f z) := by
    have h : f =ᶠ[𝓝 z] a (j z) := (hj z).mono fun w hw => fix _ w hw
    exact (map_congr h).trans ((ha (j z)).map_nhds_eq z)
  refine ⟨f, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z => (localEq z).le) ?_
    (isOpenMap_iff_nhds_le.mpr fun z => (localEq z).ge), ?_⟩
  · intro z w h
    let m := max (j z) (j w)
    apply (ha m).injective
    exact (same _ z (hj z).self_of_nhds m (le_max_left _ _)).trans
      (h.trans (same _ w (hj w).self_of_nhds m (le_max_right _ _)).symm)
  · ext y
    constructor
    · rintro ⟨z, rfl⟩ e
      exact hx (j z) ⟨z, e⟩
    · intro hy
      obtain ⟨n, hn⟩ := hsep y hy
      have h : y ∈ range (a n) := by by_contra h; exact hn (hc n h)
      obtain ⟨z, rfl⟩ := h
      exact ⟨z, fix n z hn⟩

private lemma missing [CompactSpace M] {a : E → M} (ha : IsOpenEmbedding a) :
    ∃ x, x ∉ range a := by
  apply nonempty_compl.mpr
  intro h
  have hc : IsCompact (univ : Set E) :=
    ha.toIsEmbedding.isCompact_iff.mpr (by rw [image_univ, h]; exact isCompact_univ)
  exact hc.ne_univ rfl

variable [T2Space M]

/-- Conjugating a compression on the second chart makes it supported in W.
The first compression moves the compact complement of W off the support. -/
private lemma shrink [CompactSpace M]
    (squeeze : ∀ (e : E → M), IsOpenEmbedding e → ∀ C : Set M, IsCompact C →
      C ⊆ range e → ∀ t ∈ range e, ∃ D : Set M, IsCompact D ∧ D ⊆ range e ∧
        ∀ U : Set M, IsOpen U → t ∈ U → ∃ h : M ≃ₜ M, h t = t ∧
          MapsTo h C U ∧ ∀ z, z ∉ D → h z = z)
    {a b : E → M} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (cov : (range a)ᶜ ⊆ range b) (x : M) (hx : x ∉ range a)
    (W U : Set M) (hw : IsOpen W) (hk : (range a)ᶜ ⊆ W)
    (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ g : M ≃ₜ M, g x = x ∧ MapsTo g (range a)ᶜ U ∧ ∀ z, z ∉ W → g z = z := by
  obtain ⟨D, hd, hdb, move⟩ := squeeze b hb _ ha.isOpen_range.isClosed_compl.isCompact cov x
    (cov hx)
  obtain ⟨y, hy⟩ := missing hb
  have hya : y ∈ range a := by by_contra h; exact hy (cov h)
  obtain ⟨_, _, hsub, shift⟩ := squeeze a ha _ hw.isClosed_compl.isCompact
    (compl_subset_comm.mp hk) y hya
  obtain ⟨s, _, hs, fs⟩ := shift Dᶜ hd.isClosed.isOpen_compl (fun h => hy (hdb h))
  have sid : ∀ z, z ∉ range a → s z = z := by
    intro z hz
    apply fs
    exact fun h => hz (hsub h)
  obtain ⟨t, tx, ht, ft⟩ := move (s '' U) (s.isOpenMap U hu) ⟨x, hxu, sid x hx⟩
  refine ⟨(s.trans t).trans s.symm, ?_, ?_, ?_⟩
  · change s.symm (t (s x)) = x
    rw [sid x hx, tx]
    exact s.symm_apply_eq.mpr (sid x hx).symm
  · intro z hz
    change s.symm (t (s z)) ∈ U
    rw [sid z hz]
    obtain ⟨v, hv, hv'⟩ := ht hz
    rwa [← hv', s.symm_apply_apply]
  · intro z hz
    change s.symm (t (s z)) = z
    rw [ft _ (hs hz), s.symm_apply_apply]

/-- Two open planes covering a compact Hausdorff space suffice. Each stage
protects the next compact set in the source while exhausting the punctured
target from the outside in. -/
private lemma recognize [CompactSpace M] [FirstCountableTopology M]
    (squeeze : ∀ (e : E → M), IsOpenEmbedding e → ∀ C : Set M, IsCompact C →
      C ⊆ range e → ∀ t ∈ range e, ∃ D : Set M, IsCompact D ∧ D ⊆ range e ∧
        ∀ U : Set M, IsOpen U → t ∈ U → ∃ h : M ≃ₜ M, h t = t ∧
          MapsTo h C U ∧ ∀ z, z ∉ D → h z = z)
    {a b : E → M} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (cov : (range a)ᶜ ⊆ range b) : Nonempty (OnePoint E ≃ₜ M) := by
  obtain ⟨x, hx⟩ := missing ha
  obtain ⟨U, hu, base⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  let C := CompactExhaustion.choice E
  let P := fun (n : ℕ) (s : (E → M) × Set M) =>
    IsOpenEmbedding s.1 ∧ x ∉ range s.1 ∧ (∃ d : E → M, IsOpenEmbedding d ∧
      (range s.1)ᶜ ⊆ range d) ∧ IsOpen s.2 ∧ (range s.1)ᶜ ⊆ s.2 ∧
      (n ≠ 0 → s.2 ⊆ U n ∧ ∀ z ∈ C n, s.1 z ∉ s.2)
  let R := fun (s t : (E → M) × Set M) =>
    t.2 ⊆ s.2 ∧ ∀ z, s.1 z ∉ s.2 → t.1 z = s.1 z
  have start : P 0 (a,univ) :=
    ⟨ha,hx,⟨b,hb,cov⟩,isOpen_univ,subset_univ _,fun h => (h rfl).elim⟩
  have step : ∀ n s, P n s → ∃ t, P (n+1) t ∧ R s t := by
    rintro n ⟨c,W⟩ ⟨hc, hxc, ⟨d,hd,hcd⟩, hw, hk, -⟩
    obtain ⟨g, gx, hg, gf⟩ := shrink squeeze hc hd hcd x hxc W (W ∩ U (n+1))
      hw hk (hw.inter (hu _).2) ⟨hk hxc, (hu _).1⟩
    let e := g ∘ c
    have he : IsOpenEmbedding e := g.isOpenEmbedding.comp hc
    let V := (W ∩ U (n+1)) \ (e '' C (n+1))
    have inv (y : M) (hy : y ∉ range e) : g.symm y ∉ range c := by
      rintro ⟨z,hz⟩
      exact hy ⟨z,by simp [e, hz]⟩
    refine ⟨(e,V), ⟨he, ?_, ⟨g ∘ d,g.isOpenEmbedding.comp hd,?_⟩,
      (hw.inter (hu _).2).sdiff ((C.isCompact _).image he.continuous).isClosed, ?_,
      fun _ => ⟨fun _ h => h.1.2, fun z hz h => h.2 ⟨z,hz,rfl⟩⟩⟩,
      fun _ h => h.1.1, fun z hz => gf (c z) hz⟩
    · rintro ⟨z,hz⟩
      exact hxc ⟨z, g.injective (hz.trans gx.symm)⟩
    · intro y hy
      obtain ⟨z,hz⟩ := hcd (inv y hy)
      exact ⟨z,by simp [hz]⟩
    · intro y hy
      refine ⟨?_, fun h => hy (image_subset_range _ _ h)⟩
      simpa only [Homeomorph.apply_symm_apply] using hg (inv y hy)
  obtain ⟨s, hs, hr⟩ := sequence_of_step P R _ start step
  have bound (n : ℕ) := (hs (n+1)).2.2.2.2.2 (Nat.succ_ne_zero n)
  have hsep (y : M) (hy : y ≠ x) : ∃ n, y ∉ (s n).2 := by
    obtain ⟨n, hn⟩ := base.mem_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set M)ᶜ from Ne.symm hy))
    exact ⟨n+1, fun h => hn (base.antitone (Nat.le_succ n) ((bound n).1 h)) rfl⟩
  have hex (z : E) : ∃ n, ∀ᶠ w in 𝓝 z, (s n).1 w ∉ (s n).2 := by
    obtain ⟨n,hn⟩ := C.exists_mem z
    refine ⟨n+1, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp (C.subset_interior_succ n hn)] with w hw
    exact (bound n).2 w hw
  obtain ⟨f, hf, eq⟩ := stabilize x (fun n => (s n).1) (fun n => (s n).2)
    (fun n => (hs n).1) (fun n => (hs n).2.1) (fun n => (hs n).2.2.2.2.1)
    (fun n => (hr n).1) hsep hex (fun n => (hr n).2)
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq x f hf.toIsEmbedding eq⟩

/-- Weak cut graph lemma. Keep a dense open face, with either a circuit in
the spine or the whole spine in a disk (a regular neighborhood of a tree). -/
def H1 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ConnectedSpace M] [CompactSpace M],
    ∃ a : EuclideanSpace ℝ (Fin 2) → M, IsOpenEmbedding a ∧ DenseRange a ∧
      ((∃ c : Circle → M, IsEmbedding c ∧ range c ⊆ (range a)ᶜ) ∨
        ∃ b : EuclideanSpace ℝ (Fin 2) → M, IsOpenEmbedding b ∧ (range a)ᶜ ⊆ range b)

/-- Jordan separation on a simply connected surface. -/
def H2 : Prop := ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [SimplyConnectedSpace M]
    (c : Circle → M), IsEmbedding c → ¬ IsPreconnected (range c)ᶜ

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2.H1 := by
  intro cut jordan M _ _ _ _ _
  let _ := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨a, ha, da, h⟩ := cut M
  rcases h with ⟨c,hc,sub⟩ | ⟨b,hb,cov⟩
  · exact (jordan M c hc ((isPreconnected_range ha.continuous).subset_closure
      (fun _ hz h => sub h hz) (by rw [da.closure_range]; exact subset_univ _))).elim
  · obtain ⟨e⟩ := recognize squeeze ha hb cov
    let s : OnePoint E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      onePointEquivSphereOfFinrankEq (by simp [E])
    exact ⟨_, (s.symm.trans e).isLocalHomeomorph⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R2_H1_R1

