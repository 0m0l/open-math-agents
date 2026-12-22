import OMAStatements.S_mo_427117

open OMA.S_mo_427117
open scoped Manifold ContDiff Topology
open Set Filter Function

namespace OMA.P_mo_427117

variable {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma chord_raw (f : X → V) (x y : X) :
    chordSq (fun x y => inner ℝ (f x) (f y)) x y = dist (f x) (f y) ^ 2 := by
  rw [chordSq, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

lemma chord_center (b : X) (f : X → V) (x y : X) :
    chordSq (centeredGram b f) x y = dist (f x) (f y) ^ 2 := by
  change chordSq (fun x y => inner ℝ (f x - f b) (f y - f b)) x y = _
  rw [chord_raw (fun z => f z - f b), dist_eq_norm, dist_eq_norm]
  congr 2
  abel

lemma topology_iff [TopologicalSpace X] (f : X → V) (K : X → X → ℝ)
    (hc : ∀ x y, chordSq K x y = dist (f x) (f y) ^ 2)
    (hf : Continuous f) : HasKernelTopology K ↔ Topology.IsEmbedding f := by
  constructor
  · rintro ⟨hi, ho⟩
    apply Topology.IsEmbedding.mk'
    · intro x y h
      apply hi x y
      simp [hc, h]
    · intro x
      apply le_antisymm
      · intro U hU
        obtain ⟨W, hWU, hW, hx⟩ := mem_nhds_iff.mp hU
        obtain ⟨r, hr, hs⟩ := ho x W hW hx
        refine Filter.mem_comap.mpr ⟨Metric.ball (f x) r, Metric.ball_mem_nhds _ hr, ?_⟩
        intro y hy
        apply hWU
        apply hs
        rw [hc]
        have hd : dist (f y) (f x) < r := hy
        rw [dist_comm] at hd
        nlinarith [dist_nonneg (x := f x) (y := f y)]
      · exact Filter.tendsto_iff_comap.mp hf.continuousAt
  · intro he
    constructor
    · intro x y h
      apply he.injective
      rw [hc, pow_eq_zero_iff (by decide : 2 ≠ 0), dist_eq_zero] at h
      exact h
    · intro x U hU hx
      obtain ⟨W, hW, rfl⟩ := he.isInducing.isOpen_iff.mp hU
      obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hW (f x) hx
      refine ⟨r, hr, fun y hy => hs ?_⟩
      rw [hc] at hy
      change dist (f y) (f x) < r
      rw [dist_comm]
      nlinarith [dist_nonneg (x := f x) (y := f y)]

lemma sections_reconstruct [FiniteDimensional ℝ V] (f : X → V) :
    ∃ (m : ℕ) (a : Fin m → X) (A : V →L[ℝ] (Fin m → ℝ))
      (L : (Fin m → ℝ) →L[ℝ] V), m ≤ Module.finrank ℝ V ∧
      (∀ z i, A z i = inner ℝ (f (a i)) z) ∧
      ∀ x, L (A (f x)) = f x := by
  classical
  obtain ⟨κ, a', ha', hs', hi'⟩ := exists_linearIndependent' ℝ f
  letI : Finite κ := hi'.finite
  letI : Fintype κ := Fintype.ofFinite κ
  let m := Fintype.card κ
  let e := Fintype.equivFin κ
  let a : Fin m → X := a' ∘ e.symm
  have hi : LinearIndependent ℝ (f ∘ a) := hi'.comp _ e.symm.injective
  have hs : Submodule.span ℝ (range (f ∘ a)) = Submodule.span ℝ (range f) := by
    rw [← hs']
    congr 1
    exact e.symm.surjective.range_comp (f ∘ a')
  let S := Submodule.span ℝ (range (f ∘ a))
  let A : V →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi (fun i => innerSL ℝ (f (a i)))
  let B : S →ₗ[ℝ] (Fin m → ℝ) := A.toLinearMap.comp S.subtype
  have hB : LinearMap.ker B = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    change (z : V) = 0
    have hh : ∀ i, inner ℝ (f (a i)) (z : V) = 0 := by
      intro i
      exact congrFun hz i
    have hzero : ∀ v ∈ S, inner ℝ v (z : V) = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        exact hh i
      · simp
      · intro u v _ _ hu hv
        simp [inner_add_left, hu, hv]
      · intro c u _ hu
        simp [real_inner_smul_left, hu]
    exact inner_self_eq_zero.mp (hzero z z.property)
  obtain ⟨C, hC⟩ := B.exists_leftInverse_of_injective hB
  let L := (S.subtype.comp C).toContinuousLinearMap
  refine ⟨m, a, A, L, ?_, fun z i => rfl, ?_⟩
  · simpa [m] using hi.fintype_card_le_finrank
  · intro x
    have hx : f x ∈ S := by
      change f x ∈ Submodule.span ℝ (range (f ∘ a))
      rw [hs]
      exact Submodule.subset_span (mem_range_self x)
    have he := LinearMap.congr_fun hC ⟨f x, hx⟩
    exact congrArg Subtype.val he

lemma gram_motion [FiniteDimensional ℝ V] (f g : X → V)
    (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (g x) (g y)) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ x, g x = Q (f x) := by
  classical
  let p := Finsupp.linearCombination ℝ f
  let q := Finsupp.linearCombination ℝ g
  have hn : ∀ c, ‖p c‖ = ‖q c‖ := by
    intro c
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← real_inner_self_eq_norm_sq]
    simp only [p, q, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, real_inner_smul_left, inner_smul_right, h]
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hh := hn c
    rw [hc, norm_zero, eq_comm, norm_eq_zero] at hh
    exact hh
  let T := ((LinearMap.ker p).liftQ q hk).comp p.quotKerEquivRange.symm.toLinearMap
  have hT (c : X →₀ ℝ) (hc : p c ∈ LinearMap.range p) : T ⟨p c, hc⟩ = q c := by
    simp [T]
  let J : LinearMap.range p →ₗᵢ[ℝ] V :=
    { toLinearMap := T
      norm_map' := by
        rintro ⟨z, ⟨c, rfl⟩⟩
        exact (congrArg norm (hT c _)).trans (hn c).symm }
  let Q := LinearIsometryEquiv.ofSurjective J.extend
    (LinearMap.surjective_of_injective (f := J.extend.toLinearMap) J.extend.injective)
  refine ⟨Q, ?_⟩
  intro x
  have hc : p (Finsupp.single x 1) = f x := by simp [p]
  have hd : q (Finsupp.single x 1) = g x := by simp [q]
  rw [← hc, ← hd]
  change q (Finsupp.single x 1) = J.extend (p (Finsupp.single x 1))
  rw [J.extend_apply ⟨p (Finsupp.single x 1), LinearMap.mem_range_self _ _⟩]
  exact (hT _ _).symm

end OMA.P_mo_427117

open OMA.P_mo_427117

theorem OMA.solution : type_of% @OMA.S_mo_427117.main := by
  intro E H M _ _ _ I _ _ _ g n b
  constructor
  · intro K
    constructor
    · rintro ⟨hb, ht, m, a, L, hm, hK, hs, hg⟩
      let F := L ∘ sections K a
      have hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ F := L.contMDiff.comp hs
      have hFb : F b = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        exact (hK b b).symm.trans (hb b)
      have hc x y : chordSq K x y = dist (F x) (F y) ^ 2 := by
        simp only [chordSq, hK]
        exact chord_raw F x y
      have hd x : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x =
          L.comp (mfderiv I 𝓘(ℝ, Fin m → ℝ) (sections K a) x) := by
        rw [mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
        rfl
      refine ⟨F, ⟨hF, (topology_iff F K hc hF.continuous).mp ht, ?_⟩, ?_⟩
      · intro x u v
        rw [hd]
        exact hg x u v
      · funext x y
        change inner ℝ (F x - F b) (F y - F b) = K x y
        rw [hFb, sub_zero, sub_zero, hK]
        rfl
    · rintro ⟨F, ⟨hf, he, hg⟩, rfl⟩
      let f := fun x => F x - F b
      obtain ⟨m, a, A, L, hm, hA, hL⟩ := sections_reconstruct f
      have hsec : sections (centeredGram b F) a = A ∘ f := by
        funext x i
        exact (hA (f x) i).symm
      have hfs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f := hf.sub contMDiff_const
      have hs : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ (sections (centeredGram b F) a) :=
        hsec ▸ A.contMDiff.comp hfs
      have hh : L ∘ sections (centeredGram b F) a = f := by
        rw [hsec]
        funext x
        exact hL x
      refine ⟨fun x => by simp [centeredGram], (topology_iff F _ (chord_center b F)
        hf.continuous).mpr he, m, a, L, hm, ?_, hs, ?_⟩
      · intro x y
        rw [hsec]
        exact congrArg₂ (inner ℝ) (hL x).symm (hL y).symm
      · intro x u v
        have hd : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (L ∘ sections (centeredGram b F) a) x =
            mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x := by rw [hh]
        rw [mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiableAt (by simp))
          (hs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv] at hd
        have hf' : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x =
            mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x := by
          have h := mfderiv_sub (hf.mdifferentiableAt (by simp) (x := x))
            (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (c := F b))
          exact h.trans (by simp only [mfderiv_const]; exact sub_zero _)
        rw [hf'] at hd
        have hu := congrArg (fun k : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n) => k u) hd
        have hv := congrArg (fun k : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin n) => k v) hd
        exact (congrArg₂ (inner ℝ) hu hv).trans (hg x u v)
  · intro F G
    constructor
    · intro h
      obtain ⟨Q, hQ⟩ := gram_motion (fun x => F x - F b) (fun x => G x - G b)
        (fun x y => congrFun (congrFun h x) y)
      refine ⟨Q, G b - Q (F b), fun x => ?_⟩
      have hx := hQ x
      rw [map_sub] at hx
      calc
        G x = (G x - G b) + G b := by abel
        _ = _ := by rw [hx]; abel
    · rintro ⟨Q, t, ht⟩
      funext x y
      simp only [centeredGram, ht, add_sub_add_right_eq_sub, ← map_sub]
      exact (Q.inner_map_map _ _).symm
