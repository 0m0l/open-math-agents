import OMAStatements.S_mo_392011

open scoped Manifold ContDiff Topology Bundle
open Set Filter Bundle Manifold
open OMA.S_mo_392011

theorem lts392011_dimension {m n : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    [TopologicalSpace N] [ChartedSpace (BoundaryModelSpace n) N]
    {j : M → N} (hj : SmoothEmbedding (boundaryModel m) (boundaryModel n) j)
    (x : M) : m ≤ n := by
  let L : Euclidean m →L[ℝ] Euclidean n := mfderiv (boundaryModel m) (boundaryModel n) j x
  have hd := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) (hj.2.2 x)
  have he (k : ℕ) : Module.finrank ℝ (Euclidean k) = k := by
    rw [(EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  simpa only [he] using hd

noncomputable def lts392011_pad (a b : ℕ) : Euclidean a →ₗ[ℝ] Euclidean b where
  toFun v := (EuclideanSpace.equiv (Fin b) ℝ).symm
    (fun q => if hq : q.val < a then v ⟨q.val, hq⟩ else 0)
  map_add' u v := by
    apply (EuclideanSpace.equiv (Fin b) ℝ).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    funext q
    by_cases hq : q.val < a <;> simp [hq]
  map_smul' c v := by
    apply (EuclideanSpace.equiv (Fin b) ℝ).injective
    simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    funext q
    by_cases hq : q.val < a <;> simp [hq]

theorem lts392011_pad_spec {a b : ℕ} (h : a ≤ b) (v : Euclidean a) :
    IsZeroExtension v (lts392011_pad a b v) := by
  refine ⟨h, ?_, ?_⟩
  · intro q
    change (if hq : q.val < a then v ⟨q.val, hq⟩ else 0) = v q
    rw [dif_pos q.isLt]
  · intro q hq
    change (if hp : q.val < a then v ⟨q.val, hp⟩ else 0) = 0
    rw [dif_neg (Nat.not_lt.mpr hq)]

theorem lts392011_pad_injective {a b : ℕ} (h : a ≤ b) :
    Function.Injective (lts392011_pad a b) := by
  intro v w hvw
  obtain ⟨hv, hv', _⟩ := lts392011_pad_spec h v
  obtain ⟨hw, hw', _⟩ := lts392011_pad_spec h w
  ext q
  rw [← hv' q, ← hw' q, hvw]

theorem lts392011_pad_embedding {a b m : ℕ} (hab : a ≤ b) {H X : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (Euclidean m) H}
    [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X]
    {f : X → Euclidean a} (hf : SmoothEmbedding I (𝓘(ℝ, Euclidean a)) f) :
    SmoothEmbedding I (𝓘(ℝ, Euclidean b)) (lts392011_pad a b ∘ f) := by
  let p := (lts392011_pad a b).toContinuousLinearMap
  have hp : Function.Injective p := lts392011_pad_injective hab
  change SmoothEmbedding I (𝓘(ℝ, Euclidean b)) (p ∘ f)
  have hs : ContMDiff I (𝓘(ℝ, Euclidean b)) ∞ (p ∘ f) := p.contMDiff.comp hf.1
  refine ⟨hs, ?_, fun x => ?_⟩
  · exact (hs.continuous.isClosedEmbedding (hp.comp hf.2.1.injective)).isEmbedding
  · rw [mfderiv_comp x (p.contMDiff.mdifferentiable (n := ∞) (by simp) (f x))
      (hf.1.mdifferentiable (by simp) x)]
    have he : mfderiv (𝓘(ℝ, Euclidean a)) (𝓘(ℝ, Euclidean b)) p (f x) = p :=
      p.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [he]
    exact hp.comp (hf.2.2 x)

theorem lts392011_glue_local
    {n : ℕ} {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (BoundaryModelSpace n) N]
    (U : N → Set N) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (F : N → N → (ℝ × Euclidean n))
    (hF : ∀ x, ContMDiff (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) ∞ (F x))
    (hsep : ∀ x y z, y ∈ U x → F x y = F x z → y = z)
    (hder : ∀ x y, y ∈ U x →
      Function.Injective (mfderiv (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) (F x) y)) :
    ∃ k, ∃ f : N → Euclidean k,
      SmoothEmbedding (boundaryModel n) (𝓘(ℝ, Euclidean k)) f := by
  classical
  have hc : Set.univ ⊆ ⋃ x, U x := fun y _ => Set.mem_iUnion.mpr ⟨y, hxU y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hc
  have hs' (y : N) : ∃ x : s, y ∈ U x := by
    have hy := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨x, hxs, hxy⟩ := hy
    exact ⟨⟨x, hxs⟩, hxy⟩
  let V := s → ℝ × Euclidean n
  let Q : N → V := fun y x => F x y
  have hQ : ContMDiff (boundaryModel n) (𝓘(ℝ, V)) ∞ Q :=
    contMDiff_pi_space.mpr fun x => hF x
  have hQi : Function.Injective Q := by
    intro y z hyz
    obtain ⟨x, hx⟩ := hs' y
    exact hsep x y z hx (congrFun hyz x)
  let k := Module.finrank ℝ V
  have hk : Module.finrank ℝ V = Module.finrank ℝ (Euclidean k) := by
    rw [(EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  let A : V ≃L[ℝ] Euclidean k := ContinuousLinearEquiv.ofFinrankEq hk
  let f := A ∘ Q
  have hf : ContMDiff (boundaryModel n) (𝓘(ℝ, Euclidean k)) ∞ f :=
    A.toContinuousLinearMap.contMDiff.comp hQ
  refine ⟨k, f, hf, (hf.continuous.isClosedEmbedding (A.injective.comp hQi)).isEmbedding, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hs' y
  let R : Euclidean k →L[ℝ] ℝ × Euclidean n :=
    (ContinuousLinearMap.proj x).comp A.symm.toContinuousLinearMap
  have he : (R : Euclidean k → ℝ × Euclidean n) ∘ f = F x := by
    funext z
    change (A.symm (A (Q z))) x = F x z
    rw [A.symm_apply_apply]
  have hd := hder x y hx
  rw [← he, mfderiv_comp y (R.contMDiff.mdifferentiable (n := ∞) (by simp) (f y))
    (hf.mdifferentiable (by simp) y)] at hd
  intro u v huv
  exact hd (congrArg (mfderiv (𝓘(ℝ, Euclidean k)) (𝓘(ℝ, ℝ × Euclidean n)) R (f y)) huv)

theorem lts392011_local_chart {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (BoundaryModelSpace n) N]
    [IsManifold (boundaryModel n) ∞ N]
    (x : N) (ρ : N → ℝ)
    (hρ : ContMDiff (boundaryModel n) (𝓘(ℝ, ℝ)) ∞ ρ)
    (ht : tsupport ρ ⊆ (extChartAt (boundaryModel n) x).source)
    (h1 : ρ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ (U : Set N) (F : N → ℝ × Euclidean n),
      IsOpen U ∧ x ∈ U ∧
      ContMDiff (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) ∞ F ∧
      (∀ y z, y ∈ U → F y = F z → y = z) ∧
      (∀ y, y ∈ U →
        Function.Injective (mfderiv (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) F y)) := by
  let c := extChartAt (boundaryModel n) x
  let U := interior {y | ρ y = 1}
  let F : N → ℝ × Euclidean n := fun y => (ρ y, ρ y • c y)
  have ho : IsOpen U := isOpen_interior
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr h1
  have hs : IsOpen c.source := isOpen_extChartAt_source x
  have hsrc {y : N} (hy : ρ y ≠ 0) : y ∈ c.source := ht (subset_closure hy)
  have hF : ContMDiff (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) ∞ F := by
    intro y
    by_cases hy : y ∈ c.source
    · have hns : (chartAt (BoundaryModelSpace n) x).source ∈ 𝓝 y := by
        simpa only [c, extChartAt_source] using hs.mem_nhds hy
      have hcy : ContMDiffAt (boundaryModel n) (𝓘(ℝ, Euclidean n)) ∞ c y :=
        contMDiffOn_extChartAt.contMDiffAt hns
      exact hρ.contMDiffAt.prodMk_space (hρ.contMDiffAt.smul hcy)
    · have hz : y ∉ tsupport ρ := fun h => hy (ht h)
      have hclosed : IsClosed (tsupport ρ) := isClosed_closure
      have hnhds : (tsupport ρ)ᶜ ∈ 𝓝 y := hclosed.isOpen_compl.mem_nhds hz
      have hev : F =ᶠ[𝓝 y] fun _ => (0 : ℝ × Euclidean n) := by
        filter_upwards [hnhds] with z hz'
        have hnz : z ∉ tsupport ρ := hz'
        have hzero : ρ z = 0 := by
          by_contra h
          exact hnz (subset_closure (show z ∈ Function.support ρ from h))
        simp [F, hzero]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨U, F, ho, hx, hF, ?_, ?_⟩
  · intro y z hy he
    have hy1 : ρ y = 1 :=
      show y ∈ {w : N | ρ w = 1} from interior_subset hy
    have hz1 : ρ z = 1 := (congrArg Prod.fst he).symm.trans hy1
    have hcy : y ∈ c.source := hsrc (hy1.symm ▸ one_ne_zero)
    have hcz : z ∈ c.source := hsrc (hz1.symm ▸ one_ne_zero)
    apply c.injOn hcy hcz
    simpa [F, hy1, hz1] using congrArg Prod.snd he
  · intro y hy
    have hy1 : ρ y = 1 :=
      show y ∈ {w : N | ρ w = 1} from interior_subset hy
    have hcy : y ∈ c.source := hsrc (hy1.symm ▸ one_ne_zero)
    let R : (ℝ × Euclidean n) →L[ℝ] Euclidean n := ContinuousLinearMap.snd ℝ ℝ (Euclidean n)
    have hev : (R : ℝ × Euclidean n → Euclidean n) ∘ F =ᶠ[𝓝 y] c := by
      filter_upwards [ho.mem_nhds hy] with z hz
      have hz1 : ρ z = 1 :=
        show z ∈ {w : N | ρ w = 1} from interior_subset hz
      change ρ z • c z = c z
      rw [hz1, one_smul]
    have hd : Function.Injective (mfderiv (boundaryModel n) (𝓘(ℝ, Euclidean n)) c y) :=
      (isInvertible_mfderiv_extChartAt hcy).injective
    have he := hev.mfderiv_eq (I := boundaryModel n) (I' := 𝓘(ℝ, Euclidean n))
    rw [← he, mfderiv_comp y (R.contMDiff.mdifferentiable (n := ∞) (by simp) (F y))
      (hF.mdifferentiable (by simp) y)] at hd
    intro u v huv
    exact hd (congrArg (mfderiv (𝓘(ℝ, ℝ × Euclidean n)) (𝓘(ℝ, Euclidean n)) R (F y)) huv)

theorem lts392011_weak_embedding {n : ℕ} {N : Type*}
    [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (BoundaryModelSpace n) N]
    [IsManifold (boundaryModel n) ∞ N] :
    ∃ k, ∃ f : N → Euclidean k,
      SmoothEmbedding (boundaryModel n) (𝓘(ℝ, Euclidean k)) f := by
  classical
  have h (x : N) : ∃ (U : Set N) (F : N → ℝ × Euclidean n),
      IsOpen U ∧ x ∈ U ∧
      ContMDiff (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) ∞ F ∧
      (∀ y z, y ∈ U → F y = F z → y = z) ∧
      (∀ y, y ∈ U →
        Function.Injective (mfderiv (boundaryModel n) (𝓘(ℝ, ℝ × Euclidean n)) F y)) := by
    let B : SmoothBumpFunction (boundaryModel n) x := Classical.choice inferInstance
    exact lts392011_local_chart x B B.contMDiff B.tsupport_subset_extChartAt_source
      B.eventuallyEq_one
  choose U F hU hxU hF hsep hder using h
  exact lts392011_glue_local U hU hxU F hF hsep hder

theorem lts392011_finrank (k : ℕ) : Module.finrank ℝ (Euclidean k) = k := by
  rw [(EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem lts392011_drop_direction {d : ℕ} (v : Euclidean (d + 1)) (hv : v ≠ 0) :
    ∃ P : Euclidean (d + 1) →L[ℝ] Euclidean d, Function.Surjective P ∧
      ∀ x, P x = 0 → ∃ a : ℝ, a • v = x := by
  let L : Submodule ℝ (Euclidean (d + 1)) := ℝ ∙ v
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl L
  have hdim := Submodule.finrank_add_eq_of_isCompl hK.symm
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hv
  rw [hL, lts392011_finrank] at hdim
  have hdim' : Module.finrank ℝ K = Module.finrank ℝ (Euclidean d) := by
    rw [lts392011_finrank]
    omega
  let A : (K × L) ≃L[ℝ] Euclidean (d + 1) :=
    (K.prodEquivOfIsCompl L hK.symm).toContinuousLinearEquiv
  let T : K ≃L[ℝ] Euclidean d := ContinuousLinearEquiv.ofFinrankEq hdim'
  let P : Euclidean (d + 1) →L[ℝ] Euclidean d :=
    T.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ K L).comp A.symm.toContinuousLinearMap)
  refine ⟨P, ?_, ?_⟩
  · intro y
    refine ⟨A (T.symm y, 0), ?_⟩
    change T (A.symm (A (T.symm y, 0))).1 = y
    rw [A.symm_apply_apply, T.apply_symm_apply]
  · intro x hx
    let w := A.symm x
    have hTw : T w.1 = 0 := hx
    have hw : w.1 = 0 := T.injective (hTw.trans (map_zero T).symm)
    have hAw : A w = x := A.apply_symm_apply x
    change (w.1 : Euclidean (d + 1)) + (w.2 : Euclidean (d + 1)) = x at hAw
    rw [hw, Submodule.coe_zero, zero_add] at hAw
    have hmem : x ∈ L := hAw ▸ w.2.property
    exact Submodule.mem_span_singleton.mp hmem

theorem lts392011_project_embedding {m k d : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    {f : M → Euclidean d}
    (hf : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean d)) f)
    (P : Euclidean d →L[ℝ] Euclidean k)
    (hsec : ∀ x y, x ≠ y → P (f x - f y) ≠ 0)
    (htan : ∀ x (v : TangentSpace (boundaryModel m) x), v ≠ 0 →
      P (mfderiv (boundaryModel m) (𝓘(ℝ, Euclidean d)) f x v) ≠ 0) :
    SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean k)) (P ∘ f) := by
  have hs : ContMDiff (boundaryModel m) (𝓘(ℝ, Euclidean k)) ∞ (P ∘ f) :=
    P.contMDiff.comp hf.1
  refine ⟨hs, ?_, ?_⟩
  · have hinj : Function.Injective (P ∘ f) := by
      intro x y heq
      by_contra hne
      apply hsec x y hne
      change P (f x) = P (f y) at heq
      rw [map_sub, heq, sub_self]
    exact (hs.continuous.isClosedEmbedding hinj).isEmbedding
  · intro x
    rw [mfderiv_comp x (P.contMDiff.mdifferentiable (n := ∞) (by simp) (f x))
      (hf.1.mdifferentiable (by simp) x)]
    have hP : mfderiv (𝓘(ℝ, Euclidean d)) (𝓘(ℝ, Euclidean k)) P (f x) = P :=
      P.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hP]
    intro u v huv
    by_contra hne
    apply htan x (u - v) (sub_ne_zero.mpr hne)
    let L : TangentSpace (𝓘(ℝ, Euclidean d)) (f x) →L[ℝ] Euclidean k := P
    let B : TangentSpace (boundaryModel m) x →L[ℝ] Euclidean k :=
      L.comp (mfderiv (boundaryModel m) (𝓘(ℝ, Euclidean d)) f x)
    change B (u - v) = 0
    change B u = B v at huv
    rw [map_sub B, huv, sub_self]

def lts392011_secants {M : Type*} {d : ℕ} (f : M → Euclidean d)
    (p : M × M × ℝ) : Euclidean d :=
  p.2.2 • (f p.1 - f p.2.1)

noncomputable def lts392011_tangents {m d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    (f : M → Euclidean d) (p : TangentBundle (boundaryModel m) M) : Euclidean d :=
  mfderiv (boundaryModel m) (𝓘(ℝ, Euclidean d)) f p.1 p.2

theorem lts392011_drop_from_dim_bound {m d q : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    {f : M → Euclidean (d + 1)}
    (hf : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean (d + 1))) f)
    (hq : q < d + 1)
    (hs : dimH (Set.range (lts392011_secants f)) ≤ (q : ENNReal))
    (ht : dimH (Set.range (lts392011_tangents (m := m) f)) ≤ (q : ENNReal)) :
    ∃ P : Euclidean (d + 1) →L[ℝ] Euclidean d, Function.Surjective P ∧
      SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean d)) (P ∘ f) := by
  let B : Set (Euclidean (d + 1)) :=
    (Set.range (lts392011_secants f) ∪ Set.range (lts392011_tangents (m := m) f)) ∪ {0}
  have hB : dimH B ≤ (q : ENNReal) := by
    dsimp [B]
    rw [dimH_union, dimH_union, dimH_singleton]
    exact sup_le (sup_le hs ht) (by positivity)
  have hUniv : dimH (Set.univ : Set (Euclidean (d + 1))) = ((d + 1 : ℕ) : ENNReal) := by
    rw [Real.dimH_univ_eq_finrank, lts392011_finrank]
  have hq' : (q : ENNReal) < ((d + 1 : ℕ) : ENNReal) := by exact_mod_cast hq
  have hex : ∃ v, v ∉ B := by
    by_contra! h
    have heq : B = Set.univ := Set.eq_univ_of_forall h
    rw [heq, hUniv] at hB
    exact hq'.not_ge hB
  obtain ⟨v, hv⟩ := hex
  have hvne : v ≠ 0 := fun h => hv (Or.inr (Set.mem_singleton_iff.mpr h))
  obtain ⟨P, hP, hker⟩ := lts392011_drop_direction v hvne
  refine ⟨P, hP, lts392011_project_embedding hf P ?_ ?_⟩
  · intro x y hxy hzero
    obtain ⟨a, ha⟩ := hker _ hzero
    have hsub : f x - f y ≠ 0 :=
      sub_ne_zero.mpr (fun h => hxy (hf.2.1.injective h))
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, zero_smul] at ha
      exact hsub ha.symm
    apply hv
    refine Or.inl (Or.inl ⟨(x, y, a⁻¹), ?_⟩)
    change a⁻¹ • (f x - f y) = v
    rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  · intro x u hu hzero
    let D : TangentSpace (boundaryModel m) x →L[ℝ] Euclidean (d + 1) :=
      mfderiv (boundaryModel m) (𝓘(ℝ, Euclidean (d + 1))) f x
    have hDi : Function.Injective D := hf.2.2 x
    change P (D u) = 0 at hzero
    obtain ⟨a, ha⟩ := hker _ hzero
    have hDu : D u ≠ 0 := fun h => hu (hDi (h.trans D.map_zero.symm))
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, zero_smul] at ha
      exact hDu ha.symm
    apply hv
    refine Or.inl (Or.inr ⟨⟨x, a⁻¹ • u⟩, ?_⟩)
    change D (a⁻¹ • u) = v
    rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

theorem lts392011_dimH_manifold_range
    {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [LindelofSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : M → V} (hF : ContMDiff I (𝓘(ℝ, V)) 1 F) :
    dimH (Set.range F) ≤ (Module.finrank ℝ E : ENNReal) := by
  classical
  have hlocal (x : M) : ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ dimH (F '' U) ≤ (Module.finrank ℝ E : ENNReal) := by
    let e := extChartAt I x
    obtain ⟨ε, hε, hmem⟩ :=
      Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
    let B : Set E := Metric.ball (e x) ε ∩ Set.range I
    have hB : B ⊆ e.target := hmem
    let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) ε
    have he : ContMDiffOn I (𝓘(ℝ, E)) 1 e e.source := by
      change ContMDiffOn I (𝓘(ℝ, E)) 1 (extChartAt I x) (extChartAt I x).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have hU : IsOpen U :=
      he.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source x) Metric.isOpen_ball
    have hx : x ∈ U := ⟨mem_extChartAt_source (I := I) x, Metric.mem_ball_self hε⟩
    have hc : Convex ℝ B := (convex_ball _ _).inter I.convex_range
    have hOn : ContMDiffOn I (𝓘(ℝ, V)) 1 F Set.univ := hF.contMDiffOn
    have hFun : ContDiffOn ℝ 1 (F ∘ e.symm) B :=
      contMDiffOn_iff_contDiffOn.mp (hOn.comp
        ((contMDiffOn_extChartAt_symm (I := I) x).mono hB) (fun _ _ => Set.mem_univ _))
    have hi : F '' U ⊆ (F ∘ e.symm) '' B := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨e y, ⟨hy.2, extChartAt_target_subset_range x (e.map_source hy.1)⟩,
        congrArg F (e.left_inv hy.1)⟩
    refine ⟨U, hU, hx, ?_⟩
    calc
      dimH (F '' U) ≤ dimH ((F ∘ e.symm) '' B) := dimH_mono hi
      _ ≤ dimH B := hFun.dimH_image_le hc Subset.rfl
      _ ≤ dimH (Set.univ : Set E) := dimH_mono (subset_univ B)
      _ = _ := Real.dimH_univ_eq_finrank E
  choose U hU hmem hdim using hlocal
  have hcover : Set.univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨S, hS, hsub⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  have : Countable S := hS.to_subtype
  have hrange : Set.range F ⊆ ⋃ x : S, F '' U x := by
    rintro _ ⟨y, rfl⟩
    have hy := hsub (Set.mem_univ y)
    simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨i, hi, hiy⟩ := hy
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨y, hiy, rfl⟩⟩
  exact (dimH_mono hrange).trans ((dimH_iUnion _).le.trans (iSup_le fun x => hdim x))

theorem lts392011_secants_dim {m d : ℕ} {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M]
    {f : M → Euclidean d}
    (hf : ContMDiff (boundaryModel m) (𝓘(ℝ, Euclidean d)) ∞ f) :
    dimH (Set.range (lts392011_secants f)) ≤ ((2 * m + 1 : ℕ) : ENNReal) := by
  let I := boundaryModel m
  let R := 𝓘(ℝ, ℝ)
  let K := I.prod (I.prod R)
  have hf' : ContMDiff I (𝓘(ℝ, Euclidean d)) 1 f := hf.of_le (by simp)
  have h₁ : ContMDiff K I 1 (fun p : M × M × ℝ => p.1) := contMDiff_fst
  have hp : ContMDiff K (I.prod R) 1 (fun p : M × M × ℝ => p.2) := contMDiff_snd
  have h₂ : ContMDiff K I 1 (fun p : M × M × ℝ => p.2.1) :=
    (contMDiff_fst (I := I) (J := R)).comp hp
  have h₃ : ContMDiff K R 1 (fun p : M × M × ℝ => p.2.2) :=
    (contMDiff_snd (I := I) (J := R)).comp hp
  have hs : ContMDiff K (𝓘(ℝ, Euclidean d)) 1 (lts392011_secants f) :=
    h₃.smul ((hf'.comp h₁).sub (hf'.comp h₂))
  have hd := lts392011_dimH_manifold_range hs
  change _ ≤ (Module.finrank ℝ (Euclidean m × Euclidean m × ℝ) : ENNReal) at hd
  rwa [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, lts392011_finrank,
    ← add_assoc, ← two_mul] at hd

theorem lts392011_tangent_lindelof {m : ℕ} {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M] :
    LindelofSpace (TangentBundle (boundaryModel m) M) := by
  classical
  let I := boundaryModel m
  let T (x : M) := trivializationAt (Euclidean m) (TangentSpace I) x
  have hx (x : M) : x ∈ (T x).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hc : Set.univ ⊆ ⋃ x, (T x).baseSet := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨S, hSc, hS⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (T x).baseSet) (fun x => (T x).open_baseSet) hc
  have : Countable S := hSc.to_subtype
  have hcT : ⋃ x : S, (T x).source = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    have h := hS (Set.mem_univ p.1)
    simp only [mem_iUnion, exists_prop] at h
    obtain ⟨x, hxs, hxp⟩ := h
    exact mem_iUnion.mpr ⟨⟨x, hxs⟩, (T x).mem_source.mpr hxp⟩
  have hL (x : M) : IsLindelof (T x).source := by
    let e := (T x).toOpenPartialHomeomorph
    have ht : IsLindelof e.target := isLindelof_iff_lindelofSpace.mpr inferInstance
    have he : e.symm '' e.target = e.source := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact e.map_target hq
      · intro hp
        exact ⟨e p, e.map_source hp, e.left_inv hp⟩
    exact he ▸ ht.image_of_continuousOn e.continuousOn_symm
  exact ⟨hcT ▸ isLindelof_iUnion (fun x : S => hL x)⟩

theorem lts392011_tangents_dim {m d : ℕ} {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M]
    {f : M → Euclidean d}
    (hf : ContMDiff (boundaryModel m) (𝓘(ℝ, Euclidean d)) ∞ f) :
    dimH (Set.range (lts392011_tangents (m := m) f)) ≤ ((2 * m + 1 : ℕ) : ENNReal) := by
  let I := boundaryModel m
  let J := 𝓘(ℝ, Euclidean d)
  have ht : ContMDiff I.tangent J.tangent 1 (tangentMap I J f) :=
    hf.contMDiff_tangentMap (by decide)
  have hS : ContMDiff J.tangent J 1 (fun p : TangentBundle J (Euclidean d) => p.2) :=
    contMDiff_snd_tangentBundle_modelSpace _ J
  have hs : ContMDiff I.tangent J 1 (lts392011_tangents (m := m) f) := hS.comp ht
  have : LindelofSpace (TangentBundle (boundaryModel m) M) :=
    lts392011_tangent_lindelof (m := m)
  have hd := lts392011_dimH_manifold_range hs
  change _ ≤ (Module.finrank ℝ (Euclidean m × Euclidean m) : ENNReal) at hd
  rw [Module.finrank_prod, lts392011_finrank, ← two_mul] at hd
  exact hd.trans (by exact_mod_cast Nat.le_succ (2 * m))

theorem lts392011_splitting {d k b : ℕ} (hdk : d = k + b)
    (P : Euclidean d →L[ℝ] Euclidean k) (hP : Function.Surjective P) :
    ∃ A : (Euclidean k × Euclidean b) ≃L[ℝ] Euclidean d,
      ∀ z, P z = (A.symm z).1 := by
  let K := LinearMap.ker P.toLinearMap
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl K
  let B : (L × K) ≃L[ℝ] Euclidean d :=
    (L.prodEquivOfIsCompl K hL.symm).toContinuousLinearEquiv
  let R₀ : L →ₗ[ℝ] Euclidean k := P.toLinearMap.comp L.subtype
  have hR : Function.Bijective R₀ := by
    constructor
    · intro u v huv
      have hu : (u : Euclidean d) - (v : Euclidean d) ∈ K := by
        change P ((u : Euclidean d) - (v : Euclidean d)) = 0
        change P (u : Euclidean d) = P (v : Euclidean d) at huv
        rw [map_sub, huv, sub_self]
      have hzero : (u : Euclidean d) - (v : Euclidean d) ∈ K ⊓ L :=
        ⟨hu, L.sub_mem u.property v.property⟩
      rw [hL.disjoint.eq_bot, Submodule.mem_bot] at hzero
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · intro y
      obtain ⟨z, rfl⟩ := hP y
      let a := B.symm z
      have hz : (a.1 : Euclidean d) + (a.2 : Euclidean d) = z := B.apply_symm_apply z
      have hk : P (a.2 : Euclidean d) = 0 := a.2.property
      refine ⟨a.1, ?_⟩
      change P (a.1 : Euclidean d) = P z
      rw [← hz, map_add, hk, add_zero]
  let R : L ≃L[ℝ] Euclidean k := (LinearEquiv.ofBijective R₀ hR).toContinuousLinearEquiv
  have hLdim := R.toLinearEquiv.finrank_eq
  have hsum := Submodule.finrank_add_eq_of_isCompl hL.symm
  rw [lts392011_finrank] at hLdim hsum
  have hQdim : Module.finrank ℝ (Euclidean b) = Module.finrank ℝ K := by
    rw [lts392011_finrank]
    omega
  let Q : Euclidean b ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq hQdim
  let A : (Euclidean k × Euclidean b) ≃L[ℝ] Euclidean d :=
    (R.symm.prodCongr Q).trans B
  have hA (w : Euclidean k × Euclidean b) : P (A w) = w.1 := by
    change P ((R.symm w.1 : Euclidean d) + (Q w.2 : Euclidean d)) = w.1
    have hzero : P (Q w.2 : Euclidean d) = 0 := (Q w.2).property
    have hleft : P (R.symm w.1 : Euclidean d) = w.1 := R.apply_symm_apply w.1
    rw [map_add, hleft, hzero, add_zero]
  refine ⟨A, fun z => ?_⟩
  simpa only [A.apply_symm_apply z] using hA (A.symm z)

theorem lts392011_compress_aux {m k : ℕ} {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M]
    (hk : 2 * m < k) (b : ℕ) :
    ∀ f : M → Euclidean (k + b),
      SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean (k + b))) f →
      ∃ P : Euclidean (k + b) →L[ℝ] Euclidean k, Function.Surjective P ∧
        SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean k)) (P ∘ f) := by
  induction b with
  | zero =>
    intro f hf
    exact ⟨ContinuousLinearMap.id ℝ _, Function.surjective_id, hf⟩
  | succ b ih =>
    intro f hf
    obtain ⟨P, hP, hPf⟩ := lts392011_drop_from_dim_bound
      (d := k + b) (q := 2 * m + 1) hf (by omega)
      (lts392011_secants_dim hf.1) (lts392011_tangents_dim hf.1)
    obtain ⟨Q, hQ, hQf⟩ := ih (P ∘ f) hPf
    exact ⟨Q.comp P, hQ.comp hP, hQf⟩

theorem lts392011_compress {m k b d : ℕ} {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (BoundaryModelSpace m) M] [IsManifold (boundaryModel m) ∞ M]
    (hdk : d = k + b) (hk : 2 * m < k) {f : M → Euclidean d}
    (hf : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean d)) f) :
    ∃ A : (Euclidean k × Euclidean b) ≃L[ℝ] Euclidean d,
      SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean k)) (fun x => (A.symm (f x)).1) := by
  subst d
  obtain ⟨P, hP, hPf⟩ := lts392011_compress_aux hk b f hf
  obtain ⟨A, hA⟩ := lts392011_splitting rfl P hP
  refine ⟨A, ?_⟩
  have hcomp : P ∘ f = fun x => (A.symm (f x)).1 := funext fun x => hA (f x)
  exact hcomp ▸ hPf

theorem lts392011_graph
    {m n k b d : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    [TopologicalSpace N] [ChartedSpace (BoundaryModelSpace n) N] [CompactSpace N]
    (j : M → N) (i : M → Euclidean d)
    (A : (Euclidean k × Euclidean b) ≃L[ℝ] Euclidean d)
    (g : N → Euclidean b)
    (hg : SmoothEmbedding (boundaryModel n) (𝓘(ℝ, Euclidean b)) g)
    (f : N → Euclidean k) (hf : ContMDiff (boundaryModel n) (𝓘(ℝ, Euclidean k)) ∞ f)
    (h : Euclidean k → Euclidean b) (hh : ContDiff ℝ ∞ h)
    (hfirst : ∀ x, f (j x) = (A.symm (i x)).1)
    (hsecond : ∀ x, h (f (j x)) = (A.symm (i x)).2 - g (j x)) :
    ∃ e : N → Euclidean d, SmoothEmbedding (boundaryModel n) (𝓘(ℝ, Euclidean d)) e ∧
      ∀ x, e (j x) = i x := by
  let e : N → Euclidean d := fun y => A (f y, g y + h (f y))
  have hs : ContMDiff (boundaryModel n) (𝓘(ℝ, Euclidean d)) ∞ e :=
    A.toContinuousLinearMap.contMDiff.comp
      (hf.prodMk_space (hg.1.add (hh.contMDiff.comp hf)))
  let R : Euclidean d → Euclidean b := fun z => (A.symm z).2 - h (A.symm z).1
  have hR : ContDiff ℝ ∞ R :=
    A.symm.toContinuousLinearMap.contDiff.snd.sub
      (hh.comp A.symm.toContinuousLinearMap.contDiff.fst)
  have he : R ∘ e = g := by
    funext y
    change (A.symm (A (f y, g y + h (f y)))).2 -
      h (A.symm (A (f y, g y + h (f y)))).1 = g y
    rw [A.symm_apply_apply]
    exact add_sub_cancel_right _ _
  have hei : Function.Injective e := by
    intro y z hyz
    apply hg.2.1.injective
    rw [← he]
    exact congrArg R hyz
  refine ⟨e, ⟨hs, (hs.continuous.isClosedEmbedding hei).isEmbedding, ?_⟩, ?_⟩
  · intro y
    have hg' := hg.2.2 y
    rw [← he, mfderiv_comp y (hR.contMDiff.mdifferentiable (by simp) (e y))
      (hs.mdifferentiable (by simp) y)] at hg'
    intro u v huv
    exact hg' (congrArg (mfderiv (𝓘(ℝ, Euclidean d)) (𝓘(ℝ, Euclidean b)) R (e y)) huv)
  · intro x
    change A (f (j x), g (j x) + h (f (j x))) = i x
    rw [hsecond, hfirst]
    have hc : g (j x) + ((A.symm (i x)).2 - g (j x)) = (A.symm (i x)).2 := by abel
    rw [hc]
    exact A.apply_symm_apply (i x)

theorem lts392011_extend_along_of_local
    {E H N M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N] [SigmaCompactSpace N]
    [IsManifold I ∞ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [CompactSpace M] {j : M → N}
    (hj : Continuous j) (f : M → V)
    (hLocal : ∀ a : M, ∃ U : Set N, ∃ g : N → V,
      IsOpen U ∧ j a ∈ U ∧ ContMDiffOn I (𝓘(ℝ, V)) ∞ g U ∧
        ∀ x : M, j x ∈ U → g (j x) = f x) :
    ∃ G : N → V, ContMDiff I (𝓘(ℝ, V)) ∞ G ∧ ∀ x, G (j x) = f x := by
  classical
  choose U g hU hmem hg heq using hLocal
  have hc : Set.range j ⊆ ⋃ x : M, U x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isCompact_range hj).isClosed U hU hc
  refine ⟨fun x => ∑ᶠ i, ρ i x • g i x, ?_, ?_⟩
  · apply contMDiff_finsum
    · intro i
      exact ρ.contMDiff_smul
        (fun x hx => (hg i).contMDiffAt ((hU i).mem_nhds (hρ i hx)))
    · refine ρ.locallyFinite.subset (fun i x hx hz => ?_)
      exact hx (by simp [hz])
  · intro x
    change (∑ᶠ i, ρ i (j x) • g i (j x)) = f x
    rw [← ρ.sum_finsupport_smul_eq_finsum (j x) g]
    calc
      (∑ i ∈ ρ.finsupport (j x), ρ i (j x) • g i (j x)) =
          ∑ i ∈ ρ.finsupport (j x), ρ i (j x) • f x := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : ρ i (j x) = 0
        · simp [h]
        · have hs : j x ∈ tsupport (ρ i) :=
            subset_closure (show j x ∈ Function.support (ρ i) from h)
          rw [heq i x (hρ i hs)]
      _ = (∑ i ∈ ρ.finsupport (j x), ρ i (j x)) • f x := by rw [Finset.sum_smul]
      _ = f x := by rw [ρ.sum_finsupport (j x) (Set.mem_range_self x), one_smul]

noncomputable def lts392011_coeffB : ℕ → ℝ
  | 0 => 1
  | k + 1 => -4 * lts392011_coeffB k / (4 ^ (k + 1) - 1)

noncomputable def lts392011_coeffA (k : ℕ) : ℝ :=
  lts392011_coeffB k / (4 ^ k + 1)

theorem lts392011_four (k : ℕ) : (1 : ℝ) ≤ 4 ^ k :=
  one_le_pow₀ (by norm_num)

theorem lts392011_four_succ (k : ℕ) : (4 : ℝ) ≤ 4 ^ (k + 1) := by
  rw [pow_succ]
  linarith [lts392011_four k]

theorem lts392011_coeff_rec (k : ℕ) :
    (4 ^ (k + 1) - 1) * lts392011_coeffB (k + 1) = -4 * lts392011_coeffB k := by
  rw [lts392011_coeffB]
  field_simp [show (4 : ℝ) ^ (k + 1) - 1 ≠ 0 by linarith [lts392011_four_succ k]]

theorem lts392011_coeff_bound (k : ℕ) :
    ‖lts392011_coeffB (k + 1)‖ =
      4 * ‖lts392011_coeffB k‖ / (4 ^ (k + 1) - 1) := by
  rw [lts392011_coeffB, norm_div, norm_mul, Real.norm_of_nonneg
    (by linarith [lts392011_four_succ k] : 0 ≤ (4 : ℝ) ^ (k + 1) - 1)]
  norm_num

theorem lts392011_pow_lower (k : ℕ) : (k : ℝ) + 1 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ k by positivity]

theorem lts392011_coeff_summable (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k => ‖lts392011_coeffB k‖ * C ^ k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * C)
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [Real.norm_of_nonneg (show 0 ≤ ‖lts392011_coeffB (k + 1)‖ * C ^ (k + 1) by positivity),
    Real.norm_of_nonneg (show 0 ≤ ‖lts392011_coeffB k‖ * C ^ k by positivity),
    lts392011_coeff_bound, pow_succ]
  have hpos : (0 : ℝ) < 4 ^ (k + 1) - 1 := by linarith [lts392011_four_succ k]
  have hlarge : 8 * C ≤ 4 ^ (k + 1) - 1 := by
    have hc : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hl := lts392011_pow_lower (k + 1)
    rw [Nat.cast_succ] at hl
    linarith
  calc
    _ = (4 * C / (4 ^ (k + 1) - 1)) * (‖lts392011_coeffB k‖ * C ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).2 (by linarith)) (by positivity)

theorem lts392011_coeff_summable_real (C : ℝ) :
    Summable (fun k => lts392011_coeffB k * C ^ k) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_pow]
  exact lts392011_coeff_summable ‖C‖ (norm_nonneg _)

theorem lts392011_coeffA_bound (k : ℕ) : ‖lts392011_coeffA k‖ ≤ ‖lts392011_coeffB k‖ := by
  unfold lts392011_coeffA
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ k + 1)]
  exact div_le_self (norm_nonneg _) (by linarith [lts392011_four k])

theorem lts392011_coeffA_summable (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k => ‖lts392011_coeffA k‖ * C ^ k) :=
  (lts392011_coeff_summable C hC).of_nonneg_of_le (fun _ => by positivity)
    (fun k => mul_le_mul_of_nonneg_right (lts392011_coeffA_bound k) (by positivity))

theorem lts392011_coeffA_summable_real (C : ℝ) :
    Summable (fun k => lts392011_coeffA k * C ^ k) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_pow]
  exact lts392011_coeffA_summable ‖C‖ (norm_nonneg _)

noncomputable def lts392011_coeffSumB (C : ℝ) :=
  ∑' k, lts392011_coeffB k * C ^ k

theorem lts392011_coeffB_scale (C : ℝ) :
    lts392011_coeffSumB (4 * C) = (1 - 4 * C) * lts392011_coeffSumB C := by
  let f : ℕ → ℝ := fun k => lts392011_coeffB k * C ^ k
  let g : ℕ → ℝ := fun k => lts392011_coeffB k * (4 * C) ^ k
  have hf : Summable f := lts392011_coeff_summable_real C
  have hg : Summable g := lts392011_coeff_summable_real (4 * C)
  have he : ∀ k, g k - f k = (if k = 0 then 0 else (-4 * C) * f (k - 1)) := by
    intro k
    cases k with
    | zero => simp [f, g]
    | succ k =>
      simp only [f, g, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [mul_pow, pow_succ C]
      calc
        _ = ((4 ^ (k + 1) - 1) * lts392011_coeffB (k + 1)) * (C ^ k * C) := by ring
        _ = _ := by rw [lts392011_coeff_rec]; ring
  have hzero : (g 0 - f 0) = 0 := by simp [f, g]
  have hs : ∑' k, (g k - f k) = (-4 * C) * ∑' k, f k := by
    rw [(hg.sub hf).tsum_eq_zero_add, hzero, zero_add]
    simp only [he, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, tsum_mul_left]
  rw [hg.tsum_sub hf] at hs
  change (∑' k, g k) = (1 - 4 * C) * ∑' k, f k
  linear_combination hs

theorem lts392011_coeffB_moment (n : ℕ) :
    lts392011_coeffSumB (4 ^ n) = 0 := by
  induction n with
  | zero =>
    have h := lts392011_coeffB_scale (1 / 4)
    norm_num at h ⊢
    exact h
  | succ n ih =>
    rw [pow_succ', lts392011_coeffB_scale, ih, mul_zero]

noncomputable def lts392011_coeffSumA (C : ℝ) :=
  ∑' k, lts392011_coeffA k * C ^ k

theorem lts392011_coeffA_scale (n : ℕ) :
    lts392011_coeffSumA (4 ^ (n + 1)) = -lts392011_coeffSumA (4 ^ n) := by
  let f : ℕ → ℝ := fun k => lts392011_coeffA k * (4 ^ n : ℝ) ^ k
  let g : ℕ → ℝ := fun k => lts392011_coeffA k * (4 ^ (n + 1) : ℝ) ^ k
  have hf : Summable f := lts392011_coeffA_summable_real _
  have hg : Summable g := lts392011_coeffA_summable_real _
  have he : ∀ k, g k + f k = lts392011_coeffB k * (4 ^ n : ℝ) ^ k := by
    intro k
    dsimp [g, f, lts392011_coeffA]
    rw [pow_succ, mul_pow]
    have hn : (4 : ℝ) ^ k + 1 ≠ 0 := by positivity
    field_simp [hn]
  have hm := lts392011_coeffB_moment n
  unfold lts392011_coeffSumB at hm
  simp_rw [← he] at hm
  rw [hg.tsum_add hf] at hm
  exact eq_neg_of_add_eq_zero_left hm

theorem lts392011_coeffA_moment (n : ℕ) :
    lts392011_coeffSumA (4 ^ n) = (-1 : ℝ) ^ n * lts392011_coeffSumA 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [lts392011_coeffA_scale, ih, pow_succ]; ring

theorem lts392011_coeffB_tail (k : ℕ) :
    ‖lts392011_coeffB (k + 1)‖ ≤ (4 / 3) * (4 / 15 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [lts392011_coeffB, Real.norm_eq_abs]
  | succ k ih =>
    rw [lts392011_coeff_bound, pow_succ]
    have hpos : (0 : ℝ) < 4 ^ (k + 1 + 1) - 1 := by
      linarith [lts392011_four_succ (k + 1)]
    have hge : (15 : ℝ) ≤ 4 ^ (k + 1 + 1) - 1 := by
      rw [pow_succ]
      linarith [lts392011_four_succ k]
    calc
      _ = (4 / (4 ^ (k + 1 + 1) - 1)) * ‖lts392011_coeffB (k + 1)‖ := by ring
      _ ≤ (4 / 15) * ((4 / 3) * (4 / 15 : ℝ) ^ k) := by
        exact mul_le_mul ((div_le_div_iff_of_pos_left (by norm_num) hpos (by norm_num)).2 hge)
          ih (norm_nonneg _) (by norm_num)
      _ = _ := by ring

theorem lts392011_coeffA_tail (k : ℕ) :
    ‖lts392011_coeffA (k + 1)‖ ≤ (4 / 15) * (4 / 15 : ℝ) ^ k := by
  unfold lts392011_coeffA
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ (k + 1) + 1)]
  have hp : (0 : ℝ) < 4 ^ (k + 1) + 1 := by positivity
  calc
    _ ≤ ‖lts392011_coeffB (k + 1)‖ / 5 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith [lts392011_four_succ k])
    _ ≤ ((4 / 3) * (4 / 15 : ℝ) ^ k) / 5 :=
      div_le_div_of_nonneg_right (lts392011_coeffB_tail k) (by norm_num)
    _ = _ := by ring

theorem lts392011_coeffA_tail_norm_summable :
    Summable (fun k => ‖lts392011_coeffA (k + 1)‖) := by
  apply (summable_nat_add_iff (f := fun k => ‖lts392011_coeffA k‖) 1).2
  simpa only [one_pow, mul_one] using lts392011_coeffA_summable 1 zero_le_one

theorem lts392011_coeffA_tail_sum_bound :
    (∑' k, ‖lts392011_coeffA (k + 1)‖) ≤ 4 / 11 := by
  have hr : ‖(4 / 15 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hgeo := summable_geometric_of_norm_lt_one hr
  have ht := lts392011_coeffA_tail_norm_summable.tsum_le_tsum
    lts392011_coeffA_tail (hgeo.mul_left (4 / 15))
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr] at ht
  have hr' : (4 / 15 : ℝ) * (1 - 4 / 15)⁻¹ = 4 / 11 := by norm_num
  rw [hr'] at ht
  exact ht

theorem lts392011_coeffA_positive : 0 < lts392011_coeffSumA 1 := by
  unfold lts392011_coeffSumA
  simp only [one_pow, mul_one]
  have hs : Summable lts392011_coeffA := by
    simpa only [one_pow, mul_one] using lts392011_coeffA_summable_real 1
  rw [hs.tsum_eq_zero_add]
  have hnorm := (norm_tsum_le_tsum_norm lts392011_coeffA_tail_norm_summable).trans
    lts392011_coeffA_tail_sum_bound
  have hlow : -(4 / 11 : ℝ) ≤ ∑' k, lts392011_coeffA (k + 1) := by
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hnorm)).1
  have hzero : lts392011_coeffA 0 = 1 / 2 := by norm_num [lts392011_coeffA, lts392011_coeffB]
  rw [hzero]
  linarith

noncomputable def lts392011_coeff (k : ℕ) : ℝ :=
  lts392011_coeffA k / lts392011_coeffSumA 1

theorem lts392011_coeff_summable_norm (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k => ‖lts392011_coeff k‖ * C ^ k) := by
  simp only [lts392011_coeff, norm_div]
  simp only [div_eq_mul_inv]
  simpa only [mul_right_comm] using
    (lts392011_coeffA_summable C hC).mul_right ‖lts392011_coeffSumA 1‖⁻¹

theorem lts392011_coeff_moment (n : ℕ) :
    (∑' k, lts392011_coeff k * (-(4 : ℝ) ^ k) ^ n) = 1 := by
  have hTerm (k : ℕ) :
      lts392011_coeff k * (-(4 : ℝ) ^ k) ^ n =
        ((-1 : ℝ) ^ n / lts392011_coeffSumA 1) *
          (lts392011_coeffA k * ((4 : ℝ) ^ n) ^ k) := by
    unfold lts392011_coeff
    rw [show -(4 : ℝ) ^ k = (-1) * 4 ^ k by ring, mul_pow, ← pow_mul, mul_comm k n, pow_mul]
    ring
  simp_rw [hTerm, tsum_mul_left]
  change (-1 : ℝ) ^ n / lts392011_coeffSumA 1 * lts392011_coeffSumA (4 ^ n) = 1
  rw [lts392011_coeffA_moment]
  have h := ne_of_gt lts392011_coeffA_positive
  field_simp [h]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem lts392011_deriv_tsum_within
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {s : Set E} (hs : Convex ℝ s) {g : ℕ → E → V} {D : ℕ → E → E →L[ℝ] V}
    {A B : ℕ → ℝ} (hA : Summable A) (hB : Summable B)
    (hg : ∀ i y, y ∈ s → ‖g i y‖ ≤ A i)
    (hD : ∀ i y, y ∈ s → ‖D i y‖ ≤ B i)
    (hDer : ∀ i y, y ∈ s → HasFDerivWithinAt (g i) (D i y) s y)
    {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' i, g i y) (∑' i, D i x) s x := by
  let r (i : ℕ) (y : E) := g i y - g i x - D i x (y - x)
  have hgS (y : E) (hy : y ∈ s) : Summable (fun i => g i y) :=
    hA.of_norm_bounded fun i => hg i y hy
  have hDS : Summable (fun i => D i x) := hB.of_norm_bounded fun i => hD i x hx
  have hEval (y : E) : Summable (fun i => D i x (y - x)) :=
    hDS.map (ContinuousLinearMap.apply ℝ V (y - x)) (ContinuousLinearMap.apply ℝ V _).continuous
  have hrS (y : E) (hy : y ∈ s) : Summable (fun i => r i y) :=
    ((hgS y hy).sub (hgS x hx)).sub (hEval y)
  have hBound (i : ℕ) (y : E) (hy : y ∈ s) :
      ‖r i y‖ ≤ (2 * B i) * ‖y - x‖ := by
    have hh := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hDer i) (hD i) hx hy
    calc
      _ ≤ ‖g i y - g i x‖ + ‖D i x (y - x)‖ := norm_sub_le _ _
      _ ≤ B i * ‖y - x‖ + B i * ‖y - x‖ := add_le_add hh
        ((D i x).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hD i x hx) (norm_nonneg _)))
      _ = _ := by ring
  have hTotal (y : E) (hy : y ∈ s) :
      (∑' i, r i y) = (∑' i, g i y) - (∑' i, g i x) - (∑' i, D i x) (y - x) := by
    unfold r
    rw [((hgS y hy).sub (hgS x hx)).tsum_sub (hEval y), (hgS y hy).tsum_sub (hgS x hx)]
    congr 1
    exact ((ContinuousLinearMap.apply ℝ V (y - x)).map_tsum hDS).symm
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hTail : Tendsto (fun n : ℕ => ∑' i, B (i + n)) atTop (𝓝 0) := by
    have hh := hB.hasSum.tendsto_sum_nat
    have hId (n : ℕ) : (∑' i, B (i + n)) = (∑' i, B i) - ∑ i ∈ Finset.range n, B i := by
      have hh := hB.sum_add_tsum_nat_add n
      linarith
    simpa only [hId, sub_self] using (tendsto_const_nhds.sub hh :
      Tendsto (fun n => (∑' i, B i) - ∑ i ∈ Finset.range n, B i) atTop
        (𝓝 ((∑' i, B i) - (∑' i, B i))))
  obtain ⟨N, hN⟩ := (hTail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  have hFinDer :
      HasFDerivWithinAt (fun y => ∑ i ∈ Finset.range N, g i y)
        (∑ i ∈ Finset.range N, D i x) s x :=
    HasFDerivWithinAt.fun_sum fun i _ => hDer i x hx
  have hFinEq (y : E) :
      (∑ i ∈ Finset.range N, r i y) =
        (∑ i ∈ Finset.range N, g i y) - (∑ i ∈ Finset.range N, g i x) -
          (∑ i ∈ Finset.range N, D i x) (y - x) := by
    unfold r
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_apply]
  have hFin := (Asymptotics.isLittleO_iff.mp hFinDer.isLittleO) (show 0 < ε / 2 by positivity)
  filter_upwards [hFin, self_mem_nhdsWithin] with y hy hyS
  have hTailS : Summable (fun i => (2 * B (i + N)) * ‖y - x‖) :=
    (((summable_nat_add_iff N).2 hB).mul_left 2).mul_right _
  have hTailNorm : Summable (fun i => ‖r (i + N) y‖) :=
    hTailS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hBound (i + N) y hyS)
  have hTailbound :
      ‖∑' i, r (i + N) y‖ ≤ (ε / 2) * ‖y - x‖ := by
    refine (norm_tsum_le_tsum_norm hTailNorm).trans ?_
    have h := hTailNorm.tsum_le_tsum (fun i => hBound (i + N) y hyS) hTailS
    rw [tsum_mul_right, tsum_mul_left] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [← hTotal y hyS, ← (hrS y hyS).sum_add_tsum_nat_add N]
  calc
    _ ≤ ‖∑ i ∈ Finset.range N, r i y‖ + ‖∑' i, r (i + N) y‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖y - x‖ + (ε / 2) * ‖y - x‖ :=
      add_le_add (by simpa only [hFinEq] using hy) hTailbound
    _ = _ := by ring

theorem lts392011_taylor_glue
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t) (hst : s ∪ t = univ)
    {f g : E → V} {p q : E → FormalMultilinearSeries ℝ E V}
    (hp : HasFTaylorSeriesUpToOn ∞ f p s) (hq : HasFTaylorSeriesUpToOn ∞ g q t)
    (he : ∀ x ∈ s ∩ t, p x = q x) :
    ∃ G, ContDiff ℝ ∞ G ∧ Set.EqOn G f s := by
  classical
  let R : E → FormalMultilinearSeries ℝ E V := s.piecewise p q
  let G : E → V := fun x => (R x 0).curry0
  have hps : EqOn R p s := fun x hx => Set.piecewise_eq_of_mem s p q hx
  have hqt : EqOn R q t := by
    intro x hx
    by_cases h : x ∈ s
    · exact (hps h).trans (he x ⟨h, hx⟩)
    · exact Set.piecewise_eq_of_notMem s p q h
  have hT : HasFTaylorSeriesUpToOn ∞ G R univ := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro m hm x _
      have hds (hx : x ∈ s) :
          HasFDerivWithinAt (fun x => R x m) (R x (m + 1)).curryLeft s x := by
        rw [hps hx]
        exact (hp.fderivWithin m hm x hx).congr
          (fun y hy => congrFun (hps hy) m) (congrFun (hps hx) m)
      have hdt (hx : x ∈ t) :
          HasFDerivWithinAt (fun x => R x m) (R x (m + 1)).curryLeft t x := by
        rw [hqt hx]
        exact (hq.fderivWithin m hm x hx).congr
          (fun y hy => congrFun (hqt hy) m) (congrFun (hqt hx) m)
      have hcov (y : E) : y ∈ s ∪ t := hst.symm ▸ mem_univ y
      by_cases hxs : x ∈ s
      · by_cases hxt : x ∈ t
        · rw [← hst]
          exact (hds hxs).union (hdt hxt)
        · have hn := ht.isOpen_compl.mem_nhds hxt
          have hsn : s ∈ 𝓝 x := mem_of_superset hn fun y hy =>
            (hcov y).resolve_right hy
          exact ((hds hxs).hasFDerivAt hsn).hasFDerivWithinAt
      · have hxt := (hcov x).resolve_left hxs
        have hn := hs.isOpen_compl.mem_nhds hxs
        have htn : t ∈ 𝓝 x := mem_of_superset hn fun y hy =>
          (hcov y).resolve_left hy
        exact ((hdt hxt).hasFDerivAt htn).hasFDerivWithinAt
    · intro m hm
      rw [← hst]
      exact ((hp.cont m hm).congr (fun _ hx => congrFun (hps hx) m)).union_of_isClosed
        ((hq.cont m hm).congr (fun _ hx => congrFun (hqt hx) m)) hs ht
  exact ⟨G, contDiffOn_univ.mp hT.contDiffOn, fun x hx => by
    change (R x 0).curry0 = f x
    rw [hps hx, hp.zero_eq x hx]⟩

noncomputable def lts392011_multilinear_precomp
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : E →L[ℝ] E) (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun T => T.compContinuousLinearMap (fun _ => D)
      map_add' := by intro f g; ext u; rfl
      map_smul' := by intro c f; ext u; rfl }
    (‖D‖ ^ n)
    (fun T => by
      change ‖T.compContinuousLinearMap (fun _ => D)‖ ≤ _
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using
        T.norm_compContinuousLinearMap_le (fun _ => D))

noncomputable def lts392011_multilinear_eval
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (u : Fin n → E) : (E [×n]→L[ℝ] V) →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun f => f u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖u i‖)
    (fun f => by
      change ‖f u‖ ≤ _
      simpa only [mul_comm] using f.le_opNorm u)

theorem lts392011_curry_norm
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (T : E [×(n + 1)]→L[ℝ] V) : ‖T.curryLeft‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro u
  change ‖T (Fin.cons v u)‖ ≤ (‖T‖ * ‖v‖) * ∏ i, ‖u i‖
  have h := T.le_opNorm (Fin.cons v u)
  rw [Fin.prod_univ_succ] at h
  simpa only [Fin.cons_zero, Fin.cons_succ, mul_assoc] using h

theorem lts392011_precomp_eq
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (D : E →L[ℝ] E) (T : E [×n]→L[ℝ] V) (u : Fin n → E) :
    lts392011_multilinear_precomp D n T u = T (fun i => D (u i)) := rfl

theorem lts392011_precomp_norm
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (D : E →L[ℝ] E) (T : E [×n]→L[ℝ] V) :
    ‖lts392011_multilinear_precomp D n T‖ ≤ ‖T‖ * ‖D‖ ^ n := by
  change ‖T.compContinuousLinearMap (fun _ => D)‖ ≤ _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using
    T.norm_compContinuousLinearMap_le (fun _ => D)

noncomputable def lts392011_reflect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E →L[ℝ] E) (k : ℕ) : E →L[ℝ] E :=
  P + (-(4 : ℝ) ^ k) • Q

theorem lts392011_reflect_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : E →L[ℝ] E) (k : ℕ) :
    ‖lts392011_reflect P Q k‖ ≤ (‖P‖ + ‖Q‖) * (4 : ℝ) ^ k := by
  unfold lts392011_reflect
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left (lts392011_four k) (norm_nonneg P)
  linarith

theorem lts392011_reflect_bound
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : E →L[ℝ] E} {T : E → FormalMultilinearSeries ℝ E V}
    {s t : Set E} (hmap : ∀ k, MapsTo (lts392011_reflect P Q k) t s)
    (C : ℕ → ℝ) (hC : ∀ n x, x ∈ s → ‖T x n‖ ≤ C n)
    (n k : ℕ) (x : E) (hx : x ∈ t) :
    ‖lts392011_coeff k •
      lts392011_multilinear_precomp (lts392011_reflect P Q k) n
        (T (lts392011_reflect P Q k x) n)‖ ≤
      (C n * (‖P‖ + ‖Q‖) ^ n) * (‖lts392011_coeff k‖ * (4 ^ n : ℝ) ^ k) := by
  let R := lts392011_reflect P Q k
  have hc : 0 ≤ C n := (norm_nonneg (T (R x) n)).trans (hC n (R x) (hmap k hx))
  rw [norm_smul]
  calc
    _ ≤ ‖lts392011_coeff k‖ * (‖T (R x) n‖ * ‖R‖ ^ n) :=
      mul_le_mul_of_nonneg_left (lts392011_precomp_norm R (T (R x) n)) (norm_nonneg _)
    _ ≤ ‖lts392011_coeff k‖ * (C n * (((‖P‖ + ‖Q‖) * 4 ^ k) ^ n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hC n (R x) (hmap k hx))
          (pow_le_pow_left₀ (norm_nonneg _) (lts392011_reflect_norm P Q k) n)
          (by positivity) hc) (norm_nonneg _)
    _ = _ := by
      rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul]
      ring

theorem lts392011_reflect_maps_match
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {P Q : E →L[ℝ] E} (hPQ : P + Q = ContinuousLinearMap.id ℝ E)
    {n : ℕ} (T : E [×n]→L[ℝ] V)
    (hSummable : Summable (fun k => lts392011_coeff k •
      lts392011_multilinear_precomp (lts392011_reflect P Q k) n T)) :
    (∑' k, lts392011_coeff k •
      lts392011_multilinear_precomp (lts392011_reflect P Q k) n T) = T := by
  ext u
  change lts392011_multilinear_eval u (∑' k, lts392011_coeff k •
      lts392011_multilinear_precomp (lts392011_reflect P Q k) n T) =
    lts392011_multilinear_eval u T
  rw [(lts392011_multilinear_eval u).map_tsum hSummable]
  change (∑' k, lts392011_coeff k • T (fun i => P (u i) + (-(4 : ℝ) ^ k) • Q (u i))) = T u
  have hu : (fun i => P (u i) + Q (u i)) = u := by
    funext i
    exact congrArg (fun L : E →L[ℝ] E => L (u i)) hPQ
  classical
  let c (k : ℕ) : ℝ := -(4 : ℝ) ^ k
  let a : Fin n → E := fun i => Q (u i)
  let b : Fin n → E := fun i => P (u i)
  let v (s : Finset (Fin n)) := T (s.piecewise a b)
  have he (k : ℕ) (s : Finset (Fin n)) :
      T (s.piecewise (fun i => c k • a i) b) = c k ^ s.card • v s := by
    let d (i : Fin n) : ℝ := if i ∈ s then c k else 1
    have hd : s.piecewise (fun i => c k • a i) b =
        fun i => d i • s.piecewise a b i := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, d, hi]
    have hprod : (∏ i, d i) = c k ^ s.card := by
      unfold d
      rw [← Finset.prod_filter]
      simp
    rw [hd, T.map_smul_univ, hprod]
  have hExp (k : ℕ) :
      lts392011_coeff k • T (fun i => P (u i) + (-(4 : ℝ) ^ k) • Q (u i)) =
        ∑ s : Finset (Fin n), (lts392011_coeff k * c k ^ s.card) • v s := by
    rw [show (fun i => P (u i) + (-(4 : ℝ) ^ k) • Q (u i)) =
      (fun i => c k • a i) + b by funext i; exact add_comm _ _]
    rw [T.map_add_univ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [he, smul_smul]
  have hsum (d : ℕ) : Summable (fun k => lts392011_coeff k * c k ^ d) := by
    apply Summable.of_norm
    have h (k : ℕ) : ‖lts392011_coeff k * c k ^ d‖ =
        ‖lts392011_coeff k‖ * (4 ^ d : ℝ) ^ k := by
      simp only [c, norm_mul, norm_pow, norm_neg, show ‖(4 : ℝ)‖ = 4 by norm_num]
      rw [← pow_mul, mul_comm k d, pow_mul]
    simpa only [h] using lts392011_coeff_summable_norm (4 ^ d) (by positivity)
  have hv (s : Finset (Fin n)) :
      HasSum (fun k => (lts392011_coeff k * c k ^ s.card) • v s) (v s) := by
    have hh := (hsum s.card).hasSum.smul_const (v s)
    simpa only [c, lts392011_coeff_moment, one_smul] using hh
  have hFin (w : Finset (Finset (Fin n))) :
      HasSum (fun k => ∑ s ∈ w, (lts392011_coeff k * c k ^ s.card) • v s)
        (∑ s ∈ w, v s) := by
    induction w using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : V)) 0)
    | insert s w hsw ih =>
      simpa only [Finset.sum_insert hsw] using (hv s).add ih
  simp_rw [hExp]
  calc
    _ = ∑ s : Finset (Fin n), v s := (hFin Finset.univ).tsum_eq
    _ = T (a + b) := (T.map_add_univ a b).symm
    _ = T u := by
      congr 1
      funext i
      exact (add_comm _ _).trans (congrFun hu i)

theorem lts392011_reflect_taylor
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {s t : Set E} (hs : IsClosed s) (ht : IsClosed t) (hcov : s ∪ t = univ)
    (htc : Convex ℝ t) (P Q : E →L[ℝ] E)
    (hPQ : P + Q = ContinuousLinearMap.id ℝ E)
    (hRmap : ∀ k, MapsTo (lts392011_reflect P Q k) t s)
    (hRfix : ∀ k x, x ∈ s ∩ t → lts392011_reflect P Q k x = x)
    {f : E → V} {p : E → FormalMultilinearSeries ℝ E V}
    (hp : HasFTaylorSeriesUpToOn ∞ f p s)
    (C : ℕ → ℝ) (hC : ∀ n x, x ∈ s → ‖p x n‖ ≤ C n) :
    ∃ G, ContDiff ℝ ∞ G ∧ Set.EqOn G f s := by
  let R := lts392011_reflect P Q
  let S (n k : ℕ) (x : E) := lts392011_coeff k •
    lts392011_multilinear_precomp (R k) n (p (R k x) n)
  let B (n k : ℕ) : ℝ :=
    (C n * (‖P‖ + ‖Q‖) ^ n) * (‖lts392011_coeff k‖ * (4 ^ n : ℝ) ^ k)
  let q (x : E) : FormalMultilinearSeries ℝ E V := fun n => ∑' k, S n k x
  have hBs (n : ℕ) : Summable (B n) :=
    (lts392011_coeff_summable_norm (4 ^ n) (by positivity)).mul_left _
  have hSb (n k : ℕ) (x : E) (hx : x ∈ t) : ‖S n k x‖ ≤ B n k :=
    lts392011_reflect_bound hRmap C hC n k x hx
  have hSd (n k : ℕ) (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt (S n k) (S (n + 1) k x).curryLeft t x := by
    let L := lts392011_multilinear_precomp (R k) n (V := V)
    let D := (p (R k x) (n + 1)).curryLeft
    have h₁ : HasFDerivWithinAt (fun y => p y n) D s (R k x) :=
      hp.fderivWithin n (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n))
        _ (hRmap k hx)
    have h₂ := h₁.comp x (R k).hasFDerivAt.hasFDerivWithinAt (hRmap k)
    have h₃ := (L.hasFDerivAt.comp_hasFDerivWithinAt x h₂).const_smul (lts392011_coeff k)
    have he : lts392011_coeff k • L.comp (D.comp (R k)) = (S (n + 1) k x).curryLeft := by
      ext v u
      change lts392011_coeff k • p (R k x) (n + 1) (Fin.cons (R k v) (fun i => R k (u i))) =
        lts392011_coeff k • p (R k x) (n + 1) (fun i => R k ((Fin.cons v u : Fin (n + 1) → E) i))
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← he]
    exact h₃
  have hqc (n : ℕ) : ContinuousOn (fun x => q x n) t := by
    apply (tendstoUniformlyOn_tsum_nat (hBs n) (hSb n)).continuousOn
    have hcont (w : Finset ℕ) : ContinuousOn (fun x => ∑ k ∈ w, S n k x) t := by
      induction w using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousOn_const : ContinuousOn (fun _ : E => (0 : E [×n]→L[ℝ] V)) t)
      | insert k w hkw ih =>
        have hc : ContinuousOn (fun x => S n k x + ∑ j ∈ w, S n j x) t :=
          fun x hx => (hSd n k x hx).continuousWithinAt.add (ih x hx)
        simpa only [Finset.sum_insert hkw] using hc
    exact (show ∀ᶠ N : ℕ in atTop, ContinuousOn (fun x => ∑ k ∈ Finset.range N, S n k x) t
      from Eventually.of_forall (fun N => hcont (Finset.range N))).frequently
  have hqd (n : ℕ) (x : E) (hx : x ∈ t) :
      HasFDerivWithinAt (fun y => q y n) (q x (n + 1)).curryLeft t x := by
    have hbound (k : ℕ) (y : E) (hy : y ∈ t) :
        ‖(S (n + 1) k y).curryLeft‖ ≤ B (n + 1) k :=
      (lts392011_curry_norm (S (n + 1) k y)).trans (hSb (n + 1) k y hy)
    have hsum : Summable (fun k => S (n + 1) k x) :=
      (hBs (n + 1)).of_norm_bounded fun k => hSb (n + 1) k x hx
    let A := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) V
    let L := A.toLinearEquiv.toLinearMap
    have hLc : Continuous L := A.continuous
    have hsD : Summable (fun k => (S (n + 1) k x).curryLeft) := by
      have hL (k : ℕ) : L (S (n + 1) k x) = (S (n + 1) k x).curryLeft := by
        ext v u
        exact continuousMultilinearCurryLeftEquiv_apply (S (n + 1) k x) v u
      simpa only [Function.comp_def, hL] using hsum.map L hLc
    have he : (q x (n + 1)).curryLeft = ∑' k, (S (n + 1) k x).curryLeft := by
      ext v u
      let F := lts392011_multilinear_eval (V := V) (Fin.cons v u : Fin (n + 1) → E)
      let H := (lts392011_multilinear_eval (V := V) u).comp
        (ContinuousLinearMap.apply ℝ (E [×n]→L[ℝ] V) v)
      change F (∑' k, S (n + 1) k x) = H (∑' k, (S (n + 1) k x).curryLeft)
      rw [F.map_tsum hsum, H.map_tsum hsD]
      rfl
    rw [he]
    exact lts392011_deriv_tsum_within htc (hBs n) (hBs (n + 1)) (hSb n) hbound (hSd n) hx
  have hq : HasFTaylorSeriesUpToOn ∞ (fun x => (q x 0).curry0) q t :=
    ⟨fun _ _ => rfl, fun n _ => hqd n, fun n _ => hqc n⟩
  apply lts392011_taylor_glue hs ht hcov hp hq
  intro x hx
  funext n
  have hss : Summable (fun k => S n k x) :=
    (hBs n).of_norm_bounded (fun k => hSb n k x hx.2)
  have he (k : ℕ) : S n k x = lts392011_coeff k •
      lts392011_multilinear_precomp (R k) n (p x n) := by
    dsimp only [S, R]
    rw [hRfix k x hx]
  simp_rw [he] at hss
  symm
  change (∑' k, S n k x) = p x n
  simp_rw [he]
  exact lts392011_reflect_maps_match hPQ (p x n) hss


theorem lts392011_cutoff_taylor
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s u : Set E} (hs : IsClosed s) (huniq : UniqueDiffOn ℝ s) {x : E} (_hx : x ∈ s)
    (hu : u ∈ 𝓝[s] x) {f : E → V} (hf : ContDiffOn ℝ ∞ f u) :
    ∃ (F : E → V) (p : E → FormalMultilinearSeries ℝ E V) (C : ℕ → ℝ),
      HasFTaylorSeriesUpToOn ∞ F p s ∧ F =ᶠ[𝓝[s] x] f ∧
        ∀ n y, y ∈ s → ‖p y n‖ ≤ C n := by
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhdsWithin_iff.mp hu
  let ρ : ContDiffBump x :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let F : E → V := fun y => ρ y • f y
  let K := Metric.closedBall x (ε / 2)
  have hK : IsClosed K := Metric.isClosed_closedBall
  have hρ : tsupport ρ = K := ρ.tsupport_eq
  have hF0 (y : E) (hy : y ∉ K) : F =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
    have hzK : z ∉ K := hz
    have hz' : z ∉ tsupport ρ := hρ.symm ▸ hzK
    have hz0 : ρ z = 0 := by
      by_contra hh
      exact hz' (subset_closure (show z ∈ Function.support (ρ : E → ℝ) from hh))
    simp only [F, hz0, zero_smul]
  have hball : ContDiffOn ℝ ∞ F (Metric.ball x ε ∩ s) :=
    ρ.contDiff.contDiffOn.smul (hf.mono hεu)
  have hF : ContDiffOn ℝ ∞ F s := by
    intro y hy
    by_cases h : y ∈ Metric.ball x ε
    · have hset : Metric.ball x ε ∩ s ∈ 𝓝[s] y :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds h)) self_mem_nhdsWithin
      exact (hball y ⟨h, hy⟩).mono_of_mem_nhdsWithin hset
    · have hy' : y ∉ K := fun hh =>
        h (Metric.closedBall_subset_ball (by linarith) hh)
      exact contDiffWithinAt_const.congr_of_eventuallyEq
        ((hF0 y hy').filter_mono nhdsWithin_le_nhds) ((hF0 y hy').eq_of_nhds)
  let p := ftaylorSeriesWithin ℝ F s
  have hp := hF.ftaylorSeriesWithin huniq
  have hpc (n : ℕ) : ContinuousOn (fun y => p y n) s := hp.cont n (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
  have hF_eq : F =ᶠ[𝓝[s] x] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x (show (0 : ℝ) < ε / 4 by positivity))] with y hy
    have h1 : ρ y = 1 := ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [F, h1, one_smul]
  have hpc0 (n : ℕ) (y : E) (hy : y ∈ s) (hy' : y ∉ K) : p y n = 0 := by
    change iteratedFDerivWithin ℝ n F s y = 0
    rw [((hF0 y hy').filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      ((hF0 y hy').eq_of_nhds)]
    simp
  have hBounds (n : ℕ) : ∃ C : ℝ, ∀ y, y ∈ s → ‖p y n‖ ≤ C := by
    have hc : IsCompact (K ∩ s) := (isCompact_closedBall x _).inter_right hs
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ((hpc n).mono inter_subset_right)
    refine ⟨max B 0, fun y hy => ?_⟩
    by_cases hy' : y ∈ K
    · exact (hB y ⟨hy', hy⟩).trans (le_max_left _ _)
    · rw [hpc0 n y hy hy', norm_zero]
      exact le_max_right _ _
  choose C hC using hBounds
  exact ⟨F, p, C, hp, hF_eq, hC⟩

theorem lts392011_extend_model
    (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f : Euclidean m → V) (u : Set (Euclidean m))
    (p : Euclidean m) (hp : p ∈ Set.range (boundaryModel m))
    (hu : u ∈ 𝓝[Set.range (boundaryModel m)] p) (hf : ContDiffOn ℝ ∞ f u) :
    ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[Set.range (boundaryModel m)] p] f := by
  cases m with
  | zero =>
    have h : Set.range (boundaryModel 0) = univ := by
      change Set.range (id : Euclidean 0 → Euclidean 0) = univ
      exact Set.range_id
    rw [h] at hp hu ⊢
    obtain ⟨F, q, C, hF, hFq, _⟩ := lts392011_cutoff_taylor isClosed_univ
      uniqueDiffOn_univ hp hu hf
    exact ⟨F, contDiffOn_univ.mp hF.contDiffOn, hFq⟩
  | succ m =>
    let e := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let l : Euclidean (m + 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin (m + 1))).comp e.toContinuousLinearMap
    let v : Euclidean (m + 1) := e.symm (fun _ => 1)
    have hv : l v = 1 := congrFun (e.apply_symm_apply (fun _ => 1)) 0
    let s : Set (Euclidean (m + 1)) := {x | 0 ≤ l x}
    let t : Set (Euclidean (m + 1)) := {x | l x ≤ 0}
    have hr : Set.range (boundaryModel (m + 1)) = s := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hr] at hp hu ⊢
    have huniq : UniqueDiffOn ℝ s := hr ▸ (boundaryModel (m + 1)).uniqueDiffOn
    have hs : IsClosed s := isClosed_le continuous_const l.continuous
    have ht : IsClosed t := isClosed_le l.continuous continuous_const
    have hcov : s ∪ t = univ :=
      Set.eq_univ_of_forall (fun x => (le_total 0 (l x)))
    have htc : Convex ℝ t := convex_halfSpace_le l.toLinearMap.isLinear 0
    let Q := l.smulRight v
    let P := ContinuousLinearMap.id ℝ _ - Q
    have hPQ : P + Q = ContinuousLinearMap.id ℝ _ := sub_add_cancel _ _
    have hR (k : ℕ) (x : Euclidean (m + 1)) :
        lts392011_reflect P Q k x = x - l x • v + (-(4 : ℝ) ^ k) • (l x • v) := rfl
    have hRmap (k : ℕ) : MapsTo (lts392011_reflect P Q k) t s := by
      intro x hx
      change l x ≤ 0 at hx
      change 0 ≤ l (lts392011_reflect P Q k x)
      rw [hR, map_add, map_sub, map_smul, map_smul, map_smul, hv]
      simp only [smul_eq_mul, mul_one, sub_self, zero_add]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hx
    have hRfix (k : ℕ) (x : Euclidean (m + 1)) (hx : x ∈ s ∩ t) :
        lts392011_reflect P Q k x = x := by
      have hzero : l x = 0 := le_antisymm hx.2 hx.1
      simp only [hR, hzero, zero_smul, sub_zero, smul_zero, add_zero]
    obtain ⟨F, q, C, hF, hFq, hC⟩ := lts392011_cutoff_taylor hs huniq hp hu hf
    obtain ⟨G, hG, hGq⟩ := lts392011_reflect_taylor hs ht hcov htc P Q hPQ hRmap hRfix hF C hC
    refine ⟨G, hG, ?_⟩
    have he : G =ᶠ[𝓝[s] p] F := Filter.mem_of_superset self_mem_nhdsWithin (fun y hy => hGq hy)
    exact he.trans hFq

theorem lts392011_extend_euclidean_local
    {m k b : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BoundaryModelSpace m) M]
    [IsManifold (boundaryModel m) ∞ M]
    (hExt : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      [CompleteSpace V] (f : Euclidean m → V) (s : Set (Euclidean m))
      (p : Euclidean m), p ∈ Set.range (boundaryModel m) →
      s ∈ 𝓝[Set.range (boundaryModel m)] p →
      ContDiffOn ℝ ∞ f s →
      ∃ g, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[Set.range (boundaryModel m)] p] f)
    {j : M → Euclidean k}
    (hj : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean k)) j)
    (a : M → Euclidean b) (ha : ContMDiff (boundaryModel m) (𝓘(ℝ, Euclidean b)) ∞ a)
    (x : M) :
    ∃ (U : Set (Euclidean k)) (g : Euclidean k → Euclidean b),
      IsOpen U ∧ j x ∈ U ∧ ContMDiffOn (𝓘(ℝ, Euclidean k)) (𝓘(ℝ, Euclidean b)) ∞ g U ∧
        ∀ y, j y ∈ U → g (j y) = a y := by
  let I := boundaryModel m
  let J := 𝓘(ℝ, Euclidean k)
  let e := extChartAt I x
  let p := e x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hp : p ∈ Set.range I := extChartAt_target_subset_range x (e.map_source hx)
  have he : e.symm p = x := e.left_inv hx
  have ht : e.target ∈ 𝓝[Set.range I] p := extChartAt_target_mem_nhdsWithin x
  have heSmooth : ContMDiffOn (𝓘(ℝ, Euclidean m)) I ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm x
  have hCoord {q : ℕ} {f : M → Euclidean q}
      (hf : ContMDiff I (𝓘(ℝ, Euclidean q)) ∞ f) :
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
    have hh : ContMDiffOn (𝓘(ℝ, Euclidean m)) (𝓘(ℝ, Euclidean q)) ∞
        (f ∘ e.symm) e.target := (hf.comp_contMDiffOn heSmooth)
    exact contMDiffOn_iff_contDiffOn.mp hh
  obtain ⟨A, hA, hAe⟩ := hExt (Euclidean b) (a ∘ e.symm) e.target p hp ht (hCoord ha)
  let D : Euclidean m →L[ℝ] Euclidean k := mfderiv I J j x
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.mpr (hj.2.2 x))
  let P : Euclidean k →L[ℝ] Euclidean m := L.toContinuousLinearMap
  have hP : P.comp D = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun hL v
  obtain ⟨G, hG, hGe⟩ := hExt (Euclidean m) (P ∘ j ∘ e.symm) e.target p hp ht
    (P.contDiff.contDiffOn.comp (hCoord hj.1) (fun _ _ => mem_univ _))
  have hD : HasFDerivWithinAt (j ∘ e.symm) D (Set.range I) p := by
    exact (hj.1.mdifferentiable (by simp) x).hasMFDerivAt.2
  have hGD : HasFDerivWithinAt G (ContinuousLinearMap.id ℝ _) (Set.range I) p := by
    have hh := P.hasFDerivAt.comp_hasFDerivWithinAt p hD
    rw [hP] at hh
    exact hh.congr_of_eventuallyEq hGe (hGe.eq_of_nhdsWithin hp)
  have hG' : HasFDerivAt G (ContinuousLinearMap.id ℝ _) p := by
    have heq := hGD.fderivWithin (I.uniqueDiffOn p hp)
    rw [← heq, fderivWithin_eq_fderiv (I.uniqueDiffOn p hp) (hG.differentiable (by simp) p)]
    exact (hG.differentiable (by simp) p).hasFDerivAt
  have hh : HasStrictFDerivAt G
      (ContinuousLinearEquiv.refl ℝ (Euclidean m)).toContinuousLinearMap p := by
    have hstrict : HasStrictFDerivAt G (fderiv ℝ G p) p :=
      hG.contDiffAt.hasStrictFDerivAt (by simp)
    rw [hG'.fderiv] at hstrict
    exact hstrict
  let F := hh.toOpenPartialHomeomorph (f' := ContinuousLinearEquiv.refl ℝ (Euclidean m)) G
  let R : Euclidean k → Euclidean b := A ∘ F.symm ∘ P
  have hFsource : p ∈ F.source := hh.mem_toOpenPartialHomeomorph_source
  have hFtarget : G p ∈ F.target := F.map_source hFsource
  let W : Set (Euclidean m) :=
    {z | ‖fderiv ℝ G z - ContinuousLinearMap.id ℝ (Euclidean m)‖ < 1}
  have hWopen : IsOpen W :=
    isOpen_lt ((hG.continuous_fderiv (by simp)).sub continuous_const).norm continuous_const
  have hpW : p ∈ W := by
    change ‖fderiv ℝ G p - ContinuousLinearMap.id ℝ (Euclidean m)‖ < 1
    rw [hG'.fderiv, sub_self, norm_zero]
    norm_num
  let T := F.target ∩ F.symm ⁻¹' W
  have hTo : IsOpen T := F.continuousOn_symm.isOpen_inter_preimage F.open_target hWopen
  have hTm : G p ∈ T := by
    refine ⟨hFtarget, ?_⟩
    change F.symm (F p) ∈ W
    rwa [F.left_inv hFsource]
  have hFsmooth : ContDiffOn ℝ ∞ F.symm T := by
    intro y hy
    let z := F.symm y
    let L := fderiv ℝ G z
    have hl : ‖L - ContinuousLinearMap.id ℝ (Euclidean m)‖ < 1 := hy.2
    have hker (v : Euclidean m) (hv : L v = 0) : v = 0 := by
      have hh := (L - ContinuousLinearMap.id ℝ (Euclidean m)).le_opNorm v
      change ‖L v - v‖ ≤ _ at hh
      rw [hv, zero_sub, norm_neg] at hh
      by_contra hn
      have hnv := norm_pos_iff.mpr hn
      have hlt := mul_lt_mul_of_pos_right hl hnv
      rw [one_mul] at hlt
      exact (not_lt_of_ge hh) hlt
    have hLi : Function.Injective L := by
      intro v w hvw
      apply sub_eq_zero.mp
      apply hker
      rw [map_sub, hvw, sub_self]
    have hLs : Function.Surjective L.toLinearMap :=
      LinearMap.injective_iff_surjective.mp hLi
    let B : Euclidean m ≃L[ℝ] Euclidean m :=
      (LinearEquiv.ofBijective L.toLinearMap ⟨hLi, hLs⟩).toContinuousLinearEquiv
    have hd : HasFDerivAt F B.toContinuousLinearMap z :=
      (hG.differentiable (by simp) z).hasFDerivAt
    exact (F.contDiffAt_symm hy.1 hd hG.contDiffAt).contDiffWithinAt
  have hR : ContDiffOn ℝ ∞ R (P ⁻¹' T) :=
    hA.contDiffOn.comp (hFsmooth.comp P.contDiff.contDiffOn (fun _ h => h))
      (fun _ _ => mem_univ _)
  have hG0 : G p = P (j x) := by
    simpa only [Function.comp_apply, he] using hGe.eq_of_nhdsWithin hp
  have hj0 : j x ∈ P ⁻¹' T := by
    change P (j x) ∈ T
    rwa [← hG0]
  have heOn : ContMDiffOn I (𝓘(ℝ, Euclidean m)) ∞ e e.source := by
    change ContMDiffOn I (𝓘(ℝ, Euclidean m)) ∞ (extChartAt I x) (extChartAt I x).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have heCont : ContinuousAt e x :=
    heOn.continuousOn.continuousAt ((isOpen_extChartAt_source x).mem_nhds hx)
  have heTend : Tendsto e (𝓝 x) (𝓝[Set.range I] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨heCont.tendsto, ?_⟩
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx] with y hy
    exact extChartAt_target_subset_range x (e.map_source hy)
  have hav := hAe.comp_tendsto heTend
  have hgv := hGe.comp_tendsto heTend
  have hev : ∀ᶠ y in 𝓝 x, R (j y) = a y := by
    have hsrc := heCont.eventually (F.open_source.mem_nhds hFsource)
    filter_upwards [hav, hgv, hsrc, (isOpen_extChartAt_source x).mem_nhds hx]
      with y hAy hGy hFy hy
    change A (e y) = a (e.symm (e y)) at hAy
    change G (e y) = P (j (e.symm (e y))) at hGy
    rw [e.left_inv hy] at hAy hGy
    change A (F.symm (P (j y))) = a y
    rw [← hGy]
    exact (congrArg A (F.left_inv hFy)).trans hAy
  rw [hj.2.1.isInducing.nhds_eq_comap x] at hev
  obtain ⟨W, hW, hsub⟩ := Filter.mem_comap.mp hev
  obtain ⟨O, hOW, hO, hOx⟩ := mem_nhds_iff.mp hW
  refine ⟨O ∩ P ⁻¹' T, R, hO.inter (hTo.preimage P.continuous),
    ⟨hOx, hj0⟩, (hR.mono inter_subset_right).contMDiffOn, ?_⟩
  exact fun y hy => hsub (hOW hy.1)

theorem OMA.solution : type_of% @OMA.S_mo_392011.main := by
  intro m n M N tM hM cM kM chM smM tN hN cN kN chN smN j hj hn
  have hExt := lts392011_extend_model m
  obtain ⟨b, g, hg⟩ := lts392011_weak_embedding (n := n) (N := N)
  have hgj : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean b)) (g ∘ j) := by
    refine ⟨hg.1.comp hj.1, hg.2.1.comp hj.2.1, fun x => ?_⟩
    rw [mfderiv_comp x (hg.1.mdifferentiable (by simp) (j x))
      (hj.1.mdifferentiable (by simp) x)]
    exact (hg.2.2 (j x)).comp (hj.2.2 x)
  refine ⟨b + 2 * m + 1, ?_⟩
  intro r hr i hi
  by_cases hm : Nonempty M
  · have hmn : m ≤ n := lts392011_dimension hj (Classical.choice hm)
    have hrmn : r + m ≤ r + n := Nat.add_le_add_left hmn r
    let u := lts392011_pad (r + m) (r + n) ∘ i
    have hu : SmoothEmbedding (boundaryModel m) (𝓘(ℝ, Euclidean (r + n))) u :=
      lts392011_pad_embedding hrmn hi
    let k := r + n - b
    have hk : r + n = k + b := by dsimp [k]; omega
    have hk' : 2 * m < k := by dsimp [k]; omega
    obtain ⟨A, hA⟩ := lts392011_compress hk hk' hu
    obtain ⟨f, hf, heqf⟩ := lts392011_extend_along_of_local
      hj.1.continuous _ (fun x => by
        obtain ⟨U, f, hU, hmem, hf, heq⟩ :=
          lts392011_extend_euclidean_local hExt hgj _ hA.1 x
        exact ⟨g ⁻¹' U, f ∘ g, hU.preimage hg.1.continuous, hmem,
          hf.comp hg.1.contMDiffOn (fun _ hy => hy), heq⟩)
    have ht : ContMDiff (boundaryModel m) (𝓘(ℝ, Euclidean b)) ∞
        (fun x => (A.symm (u x)).2 - g (j x)) := by
      exact ((ContinuousLinearMap.snd ℝ _ _).contMDiff.comp
        (A.symm.toContinuousLinearMap.contMDiff.comp hu.1)).sub (hg.1.comp hj.1)
    obtain ⟨h, hh, heqh⟩ := lts392011_extend_along_of_local
      hA.1.continuous _ (lts392011_extend_euclidean_local hExt hA _ ht)
    have hh' : ContDiff ℝ ∞ h := hh.contDiff
    obtain ⟨e, he, hj'⟩ := lts392011_graph (m := m) j u A g hg f hf h hh' heqf
      (fun x => by rw [heqf x]; exact heqh x)
    exact ⟨e, he, fun x => hj' x ▸ lts392011_pad_spec hrmn (i x)⟩
  · have : IsEmpty M := not_nonempty_iff.mp hm
    exact ⟨_, lts392011_pad_embedding (by omega : b ≤ r + n) hg, isEmptyElim⟩
