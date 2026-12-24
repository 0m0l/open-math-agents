import OMAStatements.S_mo_300802
import Mathlib

namespace OMA_mo_300802

open scoped BigOperators Topology ContDiff Manifold Classical
open MeasureTheory Set Filter Function OMA.S_mo_300802

/-!
### Section 1: Lower-dimensional Sard lemma and column-linear-map helpers
-/

lemma measure_image_eq_zero_of_lt {d D : ℕ} (hdD : d < D)
    {s : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin D → ℝ)}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    volume (f '' s) = 0 := by
  let projL : (Fin D → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v i => v ⟨i.1, Nat.lt_trans i.2 hdD⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ) := projL.toContinuousLinearMap
  let F : (Fin D → ℝ) → (Fin D → ℝ) := fun v => f (proj v)
  let S : Set (Fin D → ℝ) := proj ⁻¹' s
  have hImg : f '' s = F '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let v : Fin D → ℝ := fun k => if hk : k.1 < d then x ⟨k.1, hk⟩ else 0
      have hpv : proj v = x := by
        ext i
        change (if hk : i.1 < d then x ⟨i.1, hk⟩ else 0) = x i
        simp [i.2]
      exact ⟨v, by simpa [S, hpv] using hx, by simp [F, hpv]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨proj v, hv, rfl⟩
  rw [hImg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun v => (fderiv ℝ f (proj v)).comp proj)
    (fun v hv => ((hf (proj v) hv).hasFDerivAt.comp v proj.hasFDerivAt).hasFDerivWithinAt)
    (fun v _ => ?_)
  let e : Fin D → ℝ := Pi.single (M := fun _ : Fin D => ℝ) ⟨d, hdD⟩ (1 : ℝ)
  have hpe : proj e = 0 := by
    ext i
    change Pi.single (M := fun _ : Fin D => ℝ) (⟨d, hdD⟩ : Fin D) (1 : ℝ) ⟨i.1, Nat.lt_trans i.2 hdD⟩ = 0
    have hne : (⟨i.1, Nat.lt_trans i.2 hdD⟩ : Fin D) ≠ ⟨d, hdD⟩ := by
      intro h
      have := congrArg Fin.val h
      exact Nat.ne_of_lt i.2 this
    simp [Pi.single_eq_of_ne hne]
  have hker : ((fderiv ℝ f (proj v)).comp proj) e = 0 := by
    simp [hpe]
  change LinearMap.det (((fderiv ℝ f (proj v)).comp proj).toLinearMap) = 0
  rw [← LinearMap.det_toMatrix' (((fderiv ℝ f (proj v)).comp proj).toLinearMap)]
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨d, hdD⟩ fun i => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hker i

/-- Continuous linear map applying `R` columns `L : Fin R → Euclidean r` to `w : Fin R → ℝ`. -/
noncomputable def applyLin {R r : ℕ} (L : Fin R → Euclidean r) : (Fin R → ℝ) →L[ℝ] Euclidean r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ k : Fin R, w k • L k
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }

lemma applyLin_apply {R r : ℕ} (L : Fin R → Euclidean r) (w : Fin R → ℝ) :
    applyLin L w = ∑ k : Fin R, w k • L k := rfl

/-- Linear equivalence flattening `Fin R → Euclidean r` to `Fin (R * r) → ℝ`. -/
noncomputable def flattenLin (R r : ℕ) : (Fin R → Euclidean r) ≃L[ℝ] (Fin (R * r) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun L idx => (L (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2
      invFun := fun v k => (EuclideanSpace.equiv (Fin r) ℝ).symm (fun a => v (finProdFinEquiv (k, a)))
      left_inv := fun L => by ext k a; simp
      right_inv := fun v => by
        ext idx
        change v (finProdFinEquiv (finProdFinEquiv.symm idx)) = v idx
        rw [finProdFinEquiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Equivalence concatenating two `Fin` tuples of reals. -/
noncomputable def appendEquiv (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃L[ℝ] (Fin (a + b) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p idx =>
        match finSumFinEquiv.symm idx with
        | Sum.inl i => p.1 i
        | Sum.inr j => p.2 j
      invFun := fun v => (fun i => v (finSumFinEquiv (Sum.inl i)),
        fun j => v (finSumFinEquiv (Sum.inr j)))
      left_inv := fun ⟨u, w⟩ => by ext <;> simp
      right_inv := fun v => by
        ext idx
        cases h : finSumFinEquiv.symm idx with
        | inl i =>
          have : idx = finSumFinEquiv (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
          simp [this]
        | inr j =>
          have : idx = finSumFinEquiv (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
          simp [this]
      map_add' := fun p q => by
        ext idx
        change (match finSumFinEquiv.symm idx with | Sum.inl i => (p + q).1 i | Sum.inr j => (p + q).2 j) =
          (match finSumFinEquiv.symm idx with | Sum.inl i => p.1 i | Sum.inr j => p.2 j) +
          (match finSumFinEquiv.symm idx with | Sum.inl i => q.1 i | Sum.inr j => q.2 j)
        cases finSumFinEquiv.symm idx <;> rfl
      map_smul' := fun c p => by
        ext idx
        change (match finSumFinEquiv.symm idx with | Sum.inl i => (c • p).1 i | Sum.inr j => (c • p).2 j) =
          c • (match finSumFinEquiv.symm idx with | Sum.inl i => p.1 i | Sum.inr j => p.2 j)
        cases finSumFinEquiv.symm idx <;> rfl }

lemma measure_image_prod_eq_zero_of_lt {d D : ℕ} (hdD : d < D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin d → ℝ))
    {s : Set E} {f : E → (Fin D → ℝ)}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    volume (f '' s) = 0 := by
  have hImg : f '' s = (f ∘ e.symm) '' (e '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  rw [hImg]
  refine measure_image_eq_zero_of_lt hdD fun u hu => ?_
  rcases hu with ⟨x, hx, rfl⟩
  have h1 : DifferentiableAt ℝ f (e.symm (e x)) := by simpa using hf x hx
  exact h1.comp (e x) e.symm.differentiableAt

/-- Solving `∑ k, w k • L k = v` for column `i` when `w i ≠ 0`. -/
lemma solve_column {R' r : ℕ} (i : Fin (R' + 1)) (L : Fin (R' + 1) → Euclidean r)
    (w : Fin (R' + 1) → ℝ) (v : Euclidean r) (hwi : w i ≠ 0)
    (heq : applyLin L w = v) :
    L = Fin.insertNth i
      ((w i)⁻¹ • (v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k))
      (Fin.removeNth i L) := by
  have hsum : applyLin L w = w i • L i + ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k := by
    rw [applyLin_apply, Fin.sum_univ_succAbove _ i]
    rfl
  have hLi : L i = (w i)⁻¹ • (v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k) := by
    have h1 : w i • L i = v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k := by
      rw [← heq, hsum, add_sub_cancel_right]
    rw [← h1, inv_smul_smul₀ hwi]
  rw [← hLi]
  exact (Fin.insertNth_self_removeNth i L).symm

lemma differentiableAt_insertNth {R' r : ℕ} (i : Fin (R' + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Euclidean r} {h : E → (Fin R' → Euclidean r)} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (fun p => Fin.insertNth (α := fun _ => Euclidean r) i (g p) (h p)) x := by
  refine differentiableAt_pi.2 fun k => ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using hg
  · intro j
    simpa using (differentiableAt_pi.1 hh j)

/-!
### Section 2: Chart-derivative and initial smooth embedding `Φ : M → (Fin R → ℝ)`
-/

lemma mfderiv_chartAt_bijective {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    (p x : M) (hx : x ∈ (chartAt (Euclidean n) p).source) :
    Bijective (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euclidean n) p) x) := by
  let φ := chartAt (Euclidean n) p
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
    ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm (φ x) :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hleft : ∀ u : TangentSpace (𝓡 n) x,
      mfderiv (𝓡 n) (𝓡 n) φ.symm (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x u) = u := by
    intro u
    have h1 := mfderiv_comp_apply x hφs hφ u
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact φ.left_inv hy
    rw [← h1, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hright : ∀ v : TangentSpace (𝓡 n) (φ x),
      mfderiv (𝓡 n) (𝓡 n) φ x (mfderiv (𝓡 n) (𝓡 n) φ.symm (φ x) v) = v := by
    intro v
    have h1 := mfderiv_comp_apply_of_eq (φ x) hφ hφs (φ.left_inv hx) v
    have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
      exact φ.right_inv hy
    rw [← h1, hev.mfderiv_eq, mfderiv_id]
    rfl
  exact ⟨fun u v huv => by rw [← hleft u, ← hleft v, huv],
    fun v => ⟨mfderiv (𝓡 n) (𝓡 n) φ.symm (φ x) v, hright v⟩⟩

lemma mfderiv_eq_fderiv_comp_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f)
    (p x : M) (hx : x ∈ (chartAt (Euclidean n) p).source) :
    mfderiv (𝓡 n) 𝓘(ℝ, F) f x =
      (fderiv ℝ (f ∘ (chartAt (Euclidean n) p).symm) (chartAt (Euclidean n) p x)).comp
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euclidean n) p) x) := by
  let φ := chartAt (Euclidean n) p
  have hφ : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
    ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm (φ x) :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hf_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) f (φ.symm (φ x)) := by
    rw [φ.left_inv hx]; exact (hf x).mdifferentiableAt (by simp)
  have hcomp_diff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) (f ∘ φ.symm) (φ x) :=
    hf_diff.comp (φ x) hφs
  have hev : f =ᶠ[𝓝 x] (f ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  rw [hev.mfderiv_eq, mfderiv_comp x hcomp_diff hφ, mfderiv_eq_fderiv]
  rfl

lemma contDiffOn_comp_chart_symm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (Euclidean n) p).symm) (chartAt (Euclidean n) p).target := by
  let φ := chartAt (Euclidean n) p
  have hmd : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ (f ∘ φ.symm) φ.target :=
    hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))
  exact (contMDiffOn_iff_contDiffOn.1 hmd)

lemma contDiffAt_comp_chart_symm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f) (p : M)
    {y : Euclidean n} (hy : y ∈ (chartAt (Euclidean n) p).target) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt (Euclidean n) p).symm) y :=
  (contDiffOn_comp_chart_symm hf p).contDiffAt ((chartAt (Euclidean n) p).open_target.mem_nhds hy)

lemma differentiableAt_fderiv_apply_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {y v : E} (hg : ContDiffAt ℝ ∞ g y) :
    DifferentiableAt ℝ (fun p : E × E => fderiv ℝ g p.1 p.2) (y, v) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)).differentiableAt (by simp)
  exact (hfd.comp (y, v) differentiableAt_fst).clm_apply differentiableAt_snd

lemma isSmoothEmbedding_of_injective_immersion {n r : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → Euclidean r}
    (hf : ContMDiff (𝓡 n) (𝓡 r) ∞ f)
    (hinj : Injective f)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 r) f x)) :
    IsSmoothEmbedding (n := n) f :=
  ⟨hf, (hf.continuous.isClosedEmbedding hinj).isEmbedding, himm⟩

/-- Every compact connected smooth `n`-manifold smoothly embeds into `Fin (R' + 1) → ℝ`
together with a finite chart cover. -/
lemma exists_ambient_embedding {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ (N R' : ℕ) (c : Fin N → M) (Φ : M → (Fin (R' + 1) → ℝ)),
      (∀ x : M, ∃ p : Fin N, x ∈ (chartAt (Euclidean n) (c p)).source) ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin (R' + 1) → ℝ) ∞ Φ ∧
      Injective Φ ∧
      (∀ x : M, Injective (mfderiv (𝓡 n) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x)) := by
  have hU : ∀ x ∈ (Set.univ : Set M), (chartAt (Euclidean n) x).source ∈ 𝓝 x := fun x _ =>
    (chartAt (Euclidean n) x).open_source.mem_nhds (mem_chart_source _ x)
  obtain ⟨ι, fs, hsub⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) isClosed_univ hU
  let _ : Fintype ι := fs.fintype
  let N : ℕ := Fintype.card ι
  let eι : ι ≃ Fin N := Fintype.equivFin ι
  have hMne : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨x₀⟩ := hMne
  have hNpos : 0 < N := by
    have : Nonempty ι := ⟨fs.ind x₀ trivial⟩
    exact Fintype.card_pos
  let c : Fin N → M := fun k => fs.c (eι.symm k)
  let ρ : Fin N → M → ℝ := fun k x => fs (eι.symm k) x
  have hρ_smooth : ∀ k : Fin N, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ρ k) := fun k => (fs (eι.symm k)).contMDiff
  have htsupp : ∀ k : Fin N, tsupport (ρ k) ⊆ (chartAt (Euclidean n) (c k)).source := fun k =>
    hsub (eι.symm k)
  have hev1 : ∀ x : M, ∃ k : Fin N, ρ k =ᶠ[𝓝 x] 1 := fun x => by
    refine ⟨eι (fs.ind x trivial), ?_⟩
    have h := fs.eventuallyEq_one x trivial
    change (fun y => (fs (eι.symm (eι (fs.ind x trivial)))) y) =ᶠ[𝓝 x] 1
    rw [Equiv.symm_apply_apply]
    exact h
  let ψ : Fin N → M → Euclidean n := fun k x => ρ k x • chartAt (Euclidean n) (c k) x
  have hψ_smooth : ∀ k : Fin N, ContMDiff (𝓡 n) (𝓡 n) ∞ (ψ k) := by
    intro k x
    by_cases hx : x ∈ (chartAt (Euclidean n) (c k)).source
    · exact (hρ_smooth k x).smul
        ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := c k)).contMDiffAt
          ((chartAt (Euclidean n) (c k)).open_source.mem_nhds hx))
    · have hx_out : x ∈ (tsupport (ρ k))ᶜ := fun h => hx (htsupp k h)
      have hev : ψ k =ᶠ[𝓝 x] fun _ => (0 : Euclidean n) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_out] with y hy
        have hy0 : ρ k y = 0 := notMem_support.1 (fun h => hy (subset_closure h))
        simp [ψ, hy0]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let R : ℕ := N * (n + 1)
  have hRpos : 0 < R := Nat.mul_pos hNpos (Nat.succ_pos n)
  obtain ⟨R', hR'⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  let eIdx : (Fin N × (Fin n ⊕ Fin 1)) ≃ Fin (R' + 1) :=
    ((Equiv.prodCongr (Equiv.refl (Fin N)) finSumFinEquiv).trans finProdFinEquiv).trans
      (finCongr hR')
  let Φ0 : M → (Fin N × (Fin n ⊕ Fin 1) → ℝ) := fun x p =>
    match p.2 with
    | Sum.inl a => (ψ p.1 x).ofLp a
    | Sum.inr _ => ρ p.1 x
  let Φ : M → (Fin (R' + 1) → ℝ) := fun x j => Φ0 x (eIdx.symm j)
  have hΦ_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, Fin (R' + 1) → ℝ) ∞ Φ := by
    rw [contMDiff_pi_space]
    intro j
    rcases hp : eIdx.symm j with ⟨k, a | u⟩
    · have hfun : (fun x => Φ x j) = fun x => (EuclideanSpace.proj a) (ψ k x) := by
        ext x; simp [Φ, Φ0, hp]
      rw [hfun]
      exact (EuclideanSpace.proj a).contMDiff.comp (hψ_smooth k)
    · have hfun : (fun x => Φ x j) = fun x => ρ k x := by
        ext x; simp [Φ, Φ0, hp]
      rw [hfun]
      exact hρ_smooth k
  have hΦ_inj : Injective Φ := by
    intro x y hxy
    obtain ⟨k, hk⟩ := hev1 x
    have hρx : ρ k x = 1 := hk.eq_of_nhds
    have hρy : ρ k y = 1 := by
      have h := congrFun hxy (eIdx (k, Sum.inr 0))
      have h' : 1 = ρ k y := by simpa [Φ, Φ0, hρx] using h
      exact h'.symm
    have hx_src : x ∈ (chartAt (Euclidean n) (c k)).source :=
      htsupp k (subset_closure (by simp [hρx]))
    have hy_src : y ∈ (chartAt (Euclidean n) (c k)).source :=
      htsupp k (subset_closure (by simp [hρy]))
    have hψxy : ψ k x = ψ k y := by
      ext a
      have h := congrFun hxy (eIdx (k, Sum.inl a))
      simpa [Φ, Φ0] using h
    have hφxy : chartAt (Euclidean n) (c k) x = chartAt (Euclidean n) (c k) y := by
      simpa [ψ, hρx, hρy] using hψxy
    exact (chartAt (Euclidean n) (c k)).injOn hx_src hy_src hφxy
  have hΦ_imm : ∀ x : M, Injective (mfderiv (𝓡 n) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x) := by
    intro x
    obtain ⟨k, hk⟩ := hev1 x
    have hρx : ρ k x = 1 := hk.eq_of_nhds
    have hx_src : x ∈ (chartAt (Euclidean n) (c k)).source :=
      htsupp k (subset_closure (by simp [hρx]))
    let πL : (Fin (R' + 1) → ℝ) →ₗ[ℝ] Euclidean n :=
      { toFun := fun v => (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a => v (eIdx (k, Sum.inl a)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let π : (Fin (R' + 1) → ℝ) →L[ℝ] Euclidean n := πL.toContinuousLinearMap
    have hcomp : π ∘ Φ = ψ k := by
      ext y a
      change Φ y (eIdx (k, Sum.inl a)) = (ψ k y).ofLp a
      simp [Φ, Φ0]
    have hev : ψ k =ᶠ[𝓝 x] chartAt (Euclidean n) (c k) := by
      filter_upwards [hk] with y hy
      simp [ψ, hy]
    have hmf : ∀ u : TangentSpace (𝓡 n) x,
        π (mfderiv (𝓡 n) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x u) =
          mfderiv (𝓡 n) (𝓡 n) (chartAt (Euclidean n) (c k)) x u := by
      intro u
      have h1 := mfderiv_comp_apply x ((π.contMDiff (n := ∞) (Φ x)).mdifferentiableAt (by simp))
        ((hΦ_smooth x).mdifferentiableAt (by simp)) u
      have hπd : mfderiv 𝓘(ℝ, Fin (R' + 1) → ℝ) (𝓡 n) π (Φ x) = π := by
        rw [mfderiv_eq_fderiv, π.fderiv]
      rw [hπd] at h1
      exact h1.symm.trans (by rw [hcomp, hev.mfderiv_eq]; rfl)
    have hbij := (mfderiv_chartAt_bijective (c k) x hx_src).1
    intro u v huv
    apply hbij
    rw [← hmf u, ← hmf v, huv]
  refine ⟨N, R', c, Φ, fun x => ?_, hΦ_smooth, hΦ_inj, hΦ_imm⟩
  obtain ⟨k, hk⟩ := hev1 x
  exact ⟨k, htsupp k (subset_closure (by simp [hk.eq_of_nhds]))⟩

/-!
### Section 3: Linear projection of `Φ` into `Euclidean r` (`r ≥ 2n + 1`)
-/

lemma exists_smoothEmbedding_of_ge {n r : ℕ} (hr : 2 * n + 1 ≤ r)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ f : M → Euclidean r, IsSmoothEmbedding (n := n) f := by
  obtain ⟨N, R', c, Φ, hcov, hΦ_smooth, hΦ_inj, hΦ_imm⟩ := exists_ambient_embedding (n := n) (M := M)
  let eFlat := flattenLin (R' + 1) r
  -- Injectivity bad set: for p, q : Fin N and i : Fin (R' + 1)
  let eDomInj : ((Fin R' → Euclidean r) × (Euclidean n × Euclidean n)) ≃L[ℝ]
      (Fin (R' * r + (n + n)) → ℝ) :=
    ((flattenLin R' r).prodCongr
      (((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
        (appendEquiv n n))).trans (appendEquiv (R' * r) (n + n))
  let ΩInj (p q : Fin N) (i : Fin (R' + 1)) :
      Set ((Fin R' → Euclidean r) × (Euclidean n × Euclidean n)) :=
    {z | z.2.1 ∈ (chartAt (Euclidean n) (c p)).target ∧
      z.2.2 ∈ (chartAt (Euclidean n) (c q)).target ∧
      (Φ ((chartAt (Euclidean n) (c p)).symm z.2.1) -
        Φ ((chartAt (Euclidean n) (c q)).symm z.2.2)) i ≠ 0}
  let hInj (p q : Fin N) (i : Fin (R' + 1))
      (z : (Fin R' → Euclidean r) × (Euclidean n × Euclidean n)) : Fin ((R' + 1) * r) → ℝ :=
    let w := Φ ((chartAt (Euclidean n) (c p)).symm z.2.1) -
      Φ ((chartAt (Euclidean n) (c q)).symm z.2.2)
    let col := (w i)⁻¹ • (-(∑ k : Fin R', w (i.succAbove k) • z.1 k))
    eFlat (Fin.insertNth i col z.1)
  have hBadInj_null : ∀ p q : Fin N, ∀ i : Fin (R' + 1), volume (hInj p q i '' ΩInj p q i) = 0 := by
    intro p q i
    have hdim : R' * r + (n + n) < (R' + 1) * r := by
      rw [Nat.add_mul, one_mul]; omega
    refine measure_image_prod_eq_zero_of_lt hdim eDomInj fun z hz => ?_
    have h1 : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean n × Euclidean n) =>
        (Φ ∘ (chartAt (Euclidean n) (c p)).symm) u.2.1) z :=
      DifferentiableAt.comp (g := Φ ∘ (chartAt (Euclidean n) (c p)).symm) z
        ((contDiffAt_comp_chart_symm hΦ_smooth (c p) hz.1).differentiableAt (by simp))
        (differentiableAt_fst.comp z differentiableAt_snd)
    have h2 : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean n × Euclidean n) =>
        (Φ ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2) z :=
      DifferentiableAt.comp (g := Φ ∘ (chartAt (Euclidean n) (c q)).symm) z
        ((contDiffAt_comp_chart_symm hΦ_smooth (c q) hz.2.1).differentiableAt (by simp))
        (differentiableAt_snd.comp z differentiableAt_snd)
    have hw : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean n × Euclidean n) =>
        Φ ((chartAt (Euclidean n) (c p)).symm u.2.1) -
          Φ ((chartAt (Euclidean n) (c q)).symm u.2.2)) z := h1.sub h2
    have hwi : DifferentiableAt ℝ (fun u =>
        ((Φ ((chartAt (Euclidean n) (c p)).symm u.2.1) -
          Φ ((chartAt (Euclidean n) (c q)).symm u.2.2)) i)⁻¹) z :=
      (differentiableAt_pi.1 hw i).inv hz.2.2
    have hsum : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean n × Euclidean n) =>
        -(∑ k : Fin R', (Φ ((chartAt (Euclidean n) (c p)).symm u.2.1) -
          Φ ((chartAt (Euclidean n) (c q)).symm u.2.2)) (i.succAbove k) • u.1 k)) z := by
      refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun k _ => ?_)
      exact (differentiableAt_pi.1 hw (i.succAbove k)).smul
        (differentiableAt_pi.1 differentiableAt_fst k)
    exact eFlat.differentiableAt.comp z (differentiableAt_insertNth i (hwi.smul hsum) differentiableAt_fst)
  -- Immersion bad set (empty when n = 0; when n = n' + 1, parametrize v with v ℓ = 1)
  let BadImm : Set (Fin ((R' + 1) * r) → ℝ) :=
    {A | ∃ x : M, ¬ Injective (mfderiv (𝓡 n) (𝓡 r) (applyLin (eFlat.symm A) ∘ Φ) x)}
  have hBadImm_null : volume BadImm = 0 := by
    cases n with
    | zero =>
      have hEmpty : BadImm = ∅ := by
        ext A
        simp only [BadImm, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_not]
        intro x u v _
        exact Subsingleton.elim (α := Euclidean 0) u v
      rw [hEmpty, measure_empty]
    | succ n' =>
      let eDomImm : ((Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ))) ≃L[ℝ]
          (Fin (R' * r + ((n' + 1) + n')) → ℝ) :=
        ((flattenLin R' r).prodCongr
          (((EuclideanSpace.equiv (Fin (n' + 1)) ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
            (appendEquiv (n' + 1) n'))).trans (appendEquiv (R' * r) ((n' + 1) + n'))
      let mkVec (ℓ : Fin (n' + 1)) (v' : Fin n' → ℝ) : Euclidean (n' + 1) :=
        (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (Fin.insertNth ℓ (1 : ℝ) v')
      let ΩImm (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1)) :
          Set ((Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ))) :=
        {z | z.2.1 ∈ (chartAt (Euclidean (n' + 1)) (c p)).target ∧
          (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) z.2.1 (mkVec ℓ z.2.2)) i ≠ 0}
      let gImm (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1))
          (z : (Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ))) :
          Fin ((R' + 1) * r) → ℝ :=
        let w := fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) z.2.1 (mkVec ℓ z.2.2)
        let col := (w i)⁻¹ • (-(∑ k : Fin R', w (i.succAbove k) • z.1 k))
        eFlat (Fin.insertNth i col z.1)
      have hsubImm : BadImm ⊆ ⋃ (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1)),
          gImm p ℓ i '' ΩImm p ℓ i := by
        intro A hA
        rcases hA with ⟨x, hnotinj⟩
        obtain ⟨p, hx_src⟩ := hcov x
        let L := eFlat.symm A
        have hcomp_smooth : ContMDiff (𝓡 (n' + 1)) (𝓡 r) ∞ (applyLin L ∘ Φ) :=
          (applyLin L).contMDiff.comp hΦ_smooth
        have hnotinj_fd : ¬ Injective (fderiv ℝ ((applyLin L ∘ Φ) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm)
            (chartAt (Euclidean (n' + 1)) (c p) x)) := by
          intro hinj
          apply hnotinj
          rw [mfderiv_eq_fderiv_comp_chart hcomp_smooth (c p) x hx_src]
          exact hinj.comp (mfderiv_chartAt_bijective (c p) x hx_src).1
        rw [injective_iff_map_eq_zero] at hnotinj_fd
        push Not at hnotinj_fd
        obtain ⟨v, hv0, hvne⟩ := hnotinj_fd
        have hex_coord : ∃ ℓ : Fin (n' + 1), v.ofLp ℓ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hvne (by ext ℓ; exact hall ℓ)
        obtain ⟨ℓ, hℓ⟩ := hex_coord
        let vt : Euclidean (n' + 1) := (v.ofLp ℓ)⁻¹ • v
        let v' : Fin n' → ℝ := Fin.removeNth ℓ vt.ofLp
        have hvt_eq : vt = mkVec ℓ v' := by
          ext k
          have h1 : vt.ofLp ℓ = 1 := by simp [vt, inv_mul_cancel₀ hℓ]
          change vt.ofLp k = Fin.insertNth ℓ (1 : ℝ) (Fin.removeNth ℓ vt.ofLp) k
          rw [← h1]
          exact (congrFun (Fin.insertNth_self_removeNth ℓ vt.ofLp) k).symm
        let y := chartAt (Euclidean (n' + 1)) (c p) x
        have hy_tgt : y ∈ (chartAt (Euclidean (n' + 1)) (c p)).target :=
          (chartAt (Euclidean (n' + 1)) (c p)).map_source hx_src
        have hΦ_fd : fderiv ℝ ((applyLin L ∘ Φ) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y =
            (applyLin L).comp (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y) := by
          have hdiff : DifferentiableAt ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y :=
            (contDiffAt_comp_chart_symm hΦ_smooth (c p) hy_tgt).differentiableAt (by simp)
          exact ((applyLin L).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
        let w := fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hΦ_inj_fd : Injective (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y) := by
            have hbi := mfderiv_chartAt_bijective (c p) x hx_src
            have hmf := mfderiv_eq_fderiv_comp_chart hΦ_smooth (c p) x hx_src
            intro u₁ u₂ hu
            obtain ⟨t₁, rfl⟩ := hbi.2 u₁
            obtain ⟨t₂, rfl⟩ := hbi.2 u₂
            have : mfderiv (𝓡 (n' + 1)) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x t₁ =
                mfderiv (𝓡 (n' + 1)) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x t₂ := by
              rw [hmf]; exact hu
            rw [hΦ_imm x this]
          have hmk0 : mkVec ℓ v' = 0 := hΦ_inj_fd (by simpa [w] using hw0)
          have hmk1 : (mkVec ℓ v').ofLp ℓ = 1 := by simp [mkVec]
          rw [hmk0] at hmk1
          norm_num at hmk1
        have hex_i : ∃ i : Fin (R' + 1), w i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨i, hi⟩ := hex_i
        have hLw0 : applyLin L w = 0 := by
          have h1 : fderiv ℝ ((applyLin L ∘ Φ) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v') = 0 := by
            rw [← hvt_eq]; dsimp [vt]; rw [map_smul, hv0, smul_zero]
          rw [hΦ_fd, ContinuousLinearMap.comp_apply] at h1
          exact h1
        have hL_eq := solve_column i L w 0 hi hLw0
        simp only [zero_sub] at hL_eq
        refine mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨i, ?_⟩⟩⟩
        refine ⟨(Fin.removeNth i L, (y, v')), ⟨hy_tgt, hi⟩, ?_⟩
        dsimp [gImm, w] at *
        rw [← hL_eq]
        exact eFlat.apply_symm_apply A
      refine measure_mono_null hsubImm ?_
      refine measure_iUnion_null fun p => measure_iUnion_null fun ℓ => measure_iUnion_null fun i => ?_
      have hdim : R' * r + ((n' + 1) + n') < (R' + 1) * r := by
        rw [Nat.add_mul, one_mul]; omega
      refine measure_image_prod_eq_zero_of_lt hdim eDomImm fun z hz => ?_
      have hmk_diff : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ)) =>
          mkVec ℓ u.2.2) z := by
        have hins : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ)) =>
            Fin.insertNth (α := fun _ => ℝ) ℓ (1 : ℝ) u.2.2) z := by
          refine differentiableAt_pi.2 fun k => ?_
          refine Fin.succAboveCases ℓ ?_ ?_ k
          · simp [differentiableAt_const]
          · intro j; simpa using (differentiableAt_pi.1 (differentiableAt_snd.comp z differentiableAt_snd) j)
        exact (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm.differentiableAt.comp z hins
      have hw : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ)) =>
          fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.1 (mkVec ℓ u.2.2)) z := by
        have hpair := differentiableAt_fderiv_apply_of_contDiffAt
          (contDiffAt_comp_chart_symm hΦ_smooth (c p) hz.1) (v := mkVec ℓ z.2.2)
        exact hpair.comp z ((differentiableAt_fst.comp z differentiableAt_snd).prodMk hmk_diff)
      have hwi : DifferentiableAt ℝ (fun u =>
          ((fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.1 (mkVec ℓ u.2.2)) i)⁻¹) z :=
        (differentiableAt_pi.1 hw i).inv hz.2
      have hsum : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (n' + 1) × (Fin n' → ℝ)) =>
          -(∑ k : Fin R', (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm)
            u.2.1 (mkVec ℓ u.2.2)) (i.succAbove k) • u.1 k)) z := by
        refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun k _ => ?_)
        exact (differentiableAt_pi.1 hw (i.succAbove k)).smul
          (differentiableAt_pi.1 differentiableAt_fst k)
      exact eFlat.differentiableAt.comp z (differentiableAt_insertNth i (hwi.smul hsum) differentiableAt_fst)
  -- Union of injectivity and immersion bad sets has measure 0
  let Bad : Set (Fin ((R' + 1) * r) → ℝ) :=
    (⋃ (p : Fin N) (q : Fin N) (i : Fin (R' + 1)), hInj p q i '' ΩInj p q i) ∪ BadImm
  have hBad_null : volume Bad = 0 :=
    measure_union_null
      (measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun i =>
        hBadInj_null p q i)
      hBadImm_null
  have huniv_ne : volume (Set.univ : Set (Fin ((R' + 1) * r) → ℝ)) ≠ 0 :=
    isOpen_univ.measure_ne_zero volume univ_nonempty
  have hcompl_ne : Badᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hBad_null
    exact huniv_ne hBad_null
  obtain ⟨A, hA⟩ := hcompl_ne
  let L := eFlat.symm A
  refine ⟨applyLin L ∘ Φ, isSmoothEmbedding_of_injective_immersion
    ((applyLin L).contMDiff.comp hΦ_smooth) ?_ ?_⟩
  · intro x y hxy
    by_contra hne
    obtain ⟨p, hx_src⟩ := hcov x
    obtain ⟨q, hy_src⟩ := hcov y
    let w := Φ x - Φ y
    have hw_ne : w ≠ 0 := sub_ne_zero.2 (fun h => hne (hΦ_inj h))
    have hex_i : ∃ i : Fin (R' + 1), w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    have hLw0 : applyLin L w = 0 := by
      dsimp [w]
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hL_eq := solve_column i L w 0 hi hLw0
    simp only [zero_sub] at hL_eq
    apply hA
    left
    refine mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨i, ?_⟩⟩⟩
    refine ⟨(Fin.removeNth i L, (chartAt (Euclidean n) (c p) x, chartAt (Euclidean n) (c q) y)),
      ⟨(chartAt (Euclidean n) (c p)).map_source hx_src,
       (chartAt (Euclidean n) (c q)).map_source hy_src, ?_⟩, ?_⟩
    · simpa [w, (chartAt (Euclidean n) (c p)).left_inv hx_src,
        (chartAt (Euclidean n) (c q)).left_inv hy_src] using hi
    · dsimp [hInj]
      rw [(chartAt (Euclidean n) (c p)).left_inv hx_src,
        (chartAt (Euclidean n) (c q)).left_inv hy_src]
      change eFlat (Fin.insertNth i
        ((w i)⁻¹ • -(∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k))
        (Fin.removeNth i L)) = A
      rw [← hL_eq]
      exact eFlat.apply_symm_apply A
  · intro x
    by_contra hnot
    exact hA (Or.inr ⟨x, hnot⟩)

/-!
### Section 4: Locally finite smooth interior extension of a continuous smooth family on `S^j`
-/

lemma exists_smooth_ball_extension {n r j : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    (F : ParameterSphere j → M → Euclidean r)
    (hF_fam : IsContinuousSmoothFamily (n := n) F)
    (hF_smooth : ∀ a : ParameterSphere j, ContMDiff (𝓡 n) (𝓡 r) ∞ (F a)) :
    ∃ (ι : Type) (D : Set (Euclidean (j + 1))) (_ : D.Countable)
      (W : Euclidean (j + 1) → Set (Euclidean (j + 1)))
      (S : Euclidean (j + 1) → Finset ι)
      (θExt : ι → Euclidean (j + 1) → ℝ)
      (aPt : ι → ParameterSphere j)
      (Ft : ParameterBall j → M → Euclidean r),
      (∀ a : ParameterSphere j, Ft (sphereInBall a) = F a) ∧
      IsContinuousSmoothFamily (n := n) Ft ∧
      (∀ b : ParameterBall j, ContMDiff (𝓡 n) (𝓡 r) ∞ (Ft b)) ∧
      (∀ d ∈ D, IsOpen (W d) ∧ W d ⊆ Metric.ball (0 : Euclidean (j + 1)) 1) ∧
      (∀ b : Euclidean (j + 1), b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 → ∃ d ∈ D, b ∈ W d) ∧
      (∀ i : ι, ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1, DifferentiableAt ℝ (θExt i) b) ∧
      (∀ d ∈ D, ∀ b : ParameterBall j, b.1 ∈ W d → ∀ x : M,
        Ft b x = ∑ k ∈ S d, θExt k b.1 • F (aPt k) x) := by
  let B : TopologicalSpace.Opens (Euclidean (j + 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hBne : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  have : SigmaCompactSpace B := by
    refine ⟨⟨fun k => Subtype.val ⁻¹' Metric.closedBall (0 : Euclidean (j + 1)) (1 - 1 / ((k : ℝ) + 2)),
      fun k => ?_, ?_⟩⟩
    · have hsubB : Metric.closedBall (0 : Euclidean (j + 1)) (1 - 1 / ((k : ℝ) + 2)) ⊆ B.1 := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        change x ∈ Metric.ball (0 : Euclidean (j + 1)) 1
        rw [Metric.mem_ball, dist_zero_right]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      exact Topology.IsInducing.subtypeVal.isCompact_preimage'
        (isCompact_closedBall (0 : Euclidean (j + 1)) (1 - 1 / ((k : ℝ) + 2)))
        (by simpa [Subtype.range_coe] using hsubB)
    · ext ⟨x, hx⟩
      simp only [mem_iUnion, mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
      have hx1 : ‖x‖ < 1 := by rw [← dist_zero_right, ← Metric.mem_ball]; exact hx
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ‖x‖))
      refine ⟨k, ?_⟩
      have h1x : 0 < 1 - ‖x‖ := by linarith
      have hk2 : 1 / (1 - ‖x‖) < (k : ℝ) + 2 := by linarith
      have hdiv : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ h1x).1 hk2
        linarith
      linarith
  have hU : ∀ b ∈ (Set.univ : Set B),
      {b' : B | ‖b'.1 - b.1‖ < (1 - ‖b.1‖) / 4} ∈ 𝓝 b := by
    intro b _
    have hopen : IsOpen {b' : B | ‖b'.1 - b.1‖ < (1 - ‖b.1‖) / 4} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    refine hopen.mem_nhds ?_
    have hb1 : ‖b.1‖ < 1 := by rw [← dist_zero_right, ← Metric.mem_ball]; exact b.2
    simp only [mem_ofPred_eq, sub_self, norm_zero]
    linarith
  obtain ⟨ι, fb, hsub⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 (j + 1)) isClosed_univ hU
  let θ := fb.toSmoothPartitionOfUnity
  have hθ_supp : ∀ (k : ι) (p : B), θ k p ≠ 0 → ‖p.1 - (fb.c k).1‖ < (1 - ‖(fb.c k).1‖) / 4 :=
    fun k p hp => ((fb.support_toSmoothPartitionOfUnity_subset k).trans (hsub.support_subset k)) (mem_support.2 hp)
  let e₀ : ParameterSphere j := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let aPt : ι → ParameterSphere j := fun i =>
    if hc : (fb.c i).1 = 0 then e₀
    else ⟨‖(fb.c i).1‖⁻¹ • (fb.c i).1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]⟩
  let θExt : ι → Euclidean (j + 1) → ℝ := fun i b =>
    if hb : b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 then θ i ⟨b, hb⟩ else 0
  have hθExt_eq : ∀ i (b : Euclidean (j + 1)) (hb : b ∈ Metric.ball (0 : Euclidean (j + 1)) 1),
      θExt i b = θ i ⟨b, hb⟩ := fun i b hb => dif_pos hb
  have hθExt_diff : ∀ i : ι, ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1,
      DifferentiableAt ℝ (θExt i) b := by
    intro i b hb
    let bB : B := ⟨b, hb⟩
    have hb_tgt : b ∈ (chartAt (Euclidean (j + 1)) bB).target :=
      (chartAt (Euclidean (j + 1)) bB).map_source (mem_chart_source _ bB)
    have hcd := contDiffAt_comp_chart_symm (θ i).contMDiff bB hb_tgt
    have hev : θExt i =ᶠ[𝓝 b] ((θ i) ∘ (chartAt (Euclidean (j + 1)) bB).symm) := by
      filter_upwards [(chartAt (Euclidean (j + 1)) bB).open_target.mem_nhds hb_tgt,
        Metric.isOpen_ball.mem_nhds hb] with y hy_tgt hy
      rw [hθExt_eq i y hy, comp_apply]
      congr 1
      apply Subtype.ext
      exact ((chartAt (Euclidean (j + 1)) bB).right_inv hy_tgt).symm
    exact (hcd.differentiableAt (by simp)).congr_of_eventuallyEq hev
  let Ft : ParameterBall j → M → Euclidean r := fun b x =>
    if hb : b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1 then
      ∑ᶠ i : ι, θ i ⟨b.1, hb⟩ • F (aPt i) x
    else
      F ⟨b.1, by
        have hle : ‖b.1‖ ≤ 1 := by rw [← dist_zero_right, ← Metric.mem_closedBall]; exact b.2
        have hnot : ¬ ‖b.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
        exact Metric.mem_sphere.2 (by rw [dist_zero_right]; linarith)⟩ x
  have hFt_sphere : ∀ a : ParameterSphere j, Ft (sphereInBall a) = F a := by
    intro a
    ext x
    have hnot : (sphereInBall a).1 ∉ Metric.ball (0 : Euclidean (j + 1)) 1 := by
      have ha1 : ‖a.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact a.2
      simp [sphereInBall, Metric.mem_ball, dist_zero_right, ha1]
    simp only [Ft, dif_neg hnot]
    rfl
  -- Locally finite open cover of B° in Euclidean (j + 1)
  have hloc : ∀ b : Euclidean (j + 1), b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 →
      ∃ V : Set (Euclidean (j + 1)), IsOpen V ∧ b ∈ V ∧ V ⊆ Metric.ball (0 : Euclidean (j + 1)) 1 ∧
        {i : ι | ∃ y ∈ V, θExt i y ≠ 0}.Finite := by
    intro b hb
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := θ.locallyFinite ⟨b, hb⟩
    obtain ⟨V₀, hV₀_sub, hV₀_open, hbV₀⟩ := mem_nhds_iff.1 hU₀_nhds
    let V : Set (Euclidean (j + 1)) := Subtype.val '' V₀
    have hV_open : IsOpen V := B.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V₀ hV₀_open
    have hbV : b ∈ V := ⟨⟨b, hb⟩, hbV₀, rfl⟩
    have hV_sub : V ⊆ Metric.ball (0 : Euclidean (j + 1)) 1 := by
      rintro y ⟨⟨y', hy'⟩, _, rfl⟩; exact hy'
    refine ⟨V, hV_open, hbV, hV_sub, hU₀_fin.subset ?_⟩
    rintro i ⟨y, ⟨yB, hyV₀, rfl⟩, hyne⟩
    have hyθ : θ i yB ≠ 0 := by rwa [← hθExt_eq i yB.1 yB.2]
    exact ⟨yB, hyθ, hV₀_sub hyV₀⟩
  let W : Euclidean (j + 1) → Set (Euclidean (j + 1)) := fun b =>
    if hb : b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 then Classical.choose (hloc b hb) else ∅
  have hW_open : ∀ b, IsOpen (W b) := by
    intro b
    by_cases hb : b ∈ Metric.ball (0 : Euclidean (j + 1)) 1
    · simp only [W, dif_pos hb]; exact (Classical.choose_spec (hloc b hb)).1
    · simp only [W, dif_neg hb]; exact isOpen_empty
  have hW_mem : ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1, b ∈ W b := by
    intro b hb; simp only [W, dif_pos hb]; exact (Classical.choose_spec (hloc b hb)).2.1
  have hW_sub : ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1, W b ⊆ Metric.ball (0 : Euclidean (j + 1)) 1 := by
    intro b hb; simp only [W, dif_pos hb]; exact (Classical.choose_spec (hloc b hb)).2.2.1
  have hW_fin : ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1, {i : ι | ∃ y ∈ W b, θExt i y ≠ 0}.Finite := by
    intro b hb; simp only [W, dif_pos hb]; exact (Classical.choose_spec (hloc b hb)).2.2.2
  let S : Euclidean (j + 1) → Finset ι := fun b =>
    if hb : b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 then (hW_fin b hb).toFinset else ∅
  have hFt_eq_sum : ∀ d ∈ Metric.ball (0 : Euclidean (j + 1)) 1,
      ∀ b : ParameterBall j, b.1 ∈ W d → ∀ x : M,
        Ft b x = ∑ k ∈ S d, θExt k b.1 • F (aPt k) x := by
    intro d hd b hbW x
    have hbB : b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1 := hW_sub d hd hbW
    simp only [Ft, dif_pos hbB]
    rw [finsum_eq_sum_of_support_subset _ (s := S d)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hθExt_eq k b.1 hbB]
    · intro i hi
      simp only [mem_support, ne_eq] at hi
      have hθne : θExt i b.1 ≠ 0 := by
        intro h0
        have hθ0 : θ i ⟨b.1, hbB⟩ = 0 := by rwa [← hθExt_eq i b.1 hbB]
        exact hi (by simp [hθ0])
      simp only [S, dif_pos hd, Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨b.1, hbW, hθne⟩
  have hFt_smooth : ∀ b : ParameterBall j, ContMDiff (𝓡 n) (𝓡 r) ∞ (Ft b) := by
    intro b
    by_cases hb : b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1
    · have hfun : Ft b = fun x => ∑ k ∈ S b.1, θExt k b.1 • F (aPt k) x :=
        funext fun x => hFt_eq_sum b.1 hb b (hW_mem b.1 hb) x
      rw [hfun]
      refine ContMDiff.sum fun k _ => ?_
      exact ((θExt k b.1 • ContinuousLinearMap.id ℝ (Euclidean r)).contMDiff (n := ∞)).comp (hF_smooth (aPt k))
    · simp only [Ft, dif_neg hb]
      exact hF_smooth _
  -- Countable subcover D ⊆ B°
  obtain ⟨D, hD_cnt, hD_cov⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  let D' : Set (Euclidean (j + 1)) := D ∩ Metric.ball (0 : Euclidean (j + 1)) 1
  have hD'_cnt : D'.Countable := hD_cnt.mono inter_subset_left
  have hD'_cov : ∀ b ∈ Metric.ball (0 : Euclidean (j + 1)) 1, ∃ d ∈ D', b ∈ W d := by
    intro b hb
    have hmem : b ∈ ⋃ d : Euclidean (j + 1), W d := mem_iUnion.2 ⟨b, hW_mem b hb⟩
    rw [← hD_cov] at hmem
    obtain ⟨d, hdD, hbd⟩ := mem_iUnion₂.1 hmem
    have hdB : d ∈ Metric.ball (0 : Euclidean (j + 1)) 1 := by
      by_contra hnot
      have hWd : W d = ∅ := dif_neg hnot
      rw [hWd] at hbd
      exact hbd
    exact ⟨d, ⟨hdD, hdB⟩, hbd⟩
  -- Verify IsContinuousSmoothFamily Ft
  have hFt_fam : IsContinuousSmoothFamily (n := n) Ft := by
    intro x m
    let φ := chartAt (Euclidean n) x
    let H_F : ParameterSphere j → Euclidean n → ContinuousMultilinearMap ℝ (fun _ : Fin m => Euclidean n) (Euclidean r) :=
      fun a y => iteratedFDeriv ℝ m (fun y' => F a (φ.symm y')) y
    let H_Ft : ParameterBall j → Euclidean n → ContinuousMultilinearMap ℝ (fun _ : Fin m => Euclidean n) (Euclidean r) :=
      fun b y => iteratedFDeriv ℝ m (fun y' => Ft b (φ.symm y')) y
    have hHFt_sum : ∀ d ∈ Metric.ball (0 : Euclidean (j + 1)) 1,
        ∀ b : ParameterBall j, b.1 ∈ W d → ∀ y ∈ φ.target,
          H_Ft b y = ∑ k ∈ S d, θExt k b.1 • H_F (aPt k) y := by
      intro d hd b hbW y hy
      dsimp only [H_Ft, H_F]
      have hfun : (fun y' => Ft b (φ.symm y')) =
          ∑ k ∈ S d, (fun y' => θExt k b.1 • F (aPt k) (φ.symm y')) := by
        ext y'
        rw [hFt_eq_sum d hd b hbW (φ.symm y'), Finset.sum_apply]
      rw [hfun, iteratedFDeriv_sum_apply]
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact iteratedFDeriv_const_smul_apply (a := θExt k b.1)
          ((contDiffAt_comp_chart_symm (hF_smooth (aPt k)) x hy).of_le (WithTop.coe_le_coe.2 le_top))
      · intro k _
        exact ((contDiffAt_comp_chart_symm (hF_smooth (aPt k)) x hy).of_le (WithTop.coe_le_coe.2 le_top)).const_smul (θExt k b.1)
    intro z hz
    rcases z with ⟨b, y⟩
    have hy : y ∈ φ.target := hz.2
    by_cases hb : b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1
    · -- Interior point: finite sum of continuous functions on W b.1 × φ.target
      let g : ParameterBall j × Euclidean n →
          ContinuousMultilinearMap ℝ (fun _ : Fin m => Euclidean n) (Euclidean r) :=
        fun z' => ∑ k ∈ S b.1, θExt k z'.1.1 • H_F (aPt k) z'.2
      have hg_cont : ContinuousWithinAt g (Set.univ ×ˢ φ.target) (b, y) := by
        have hterm_cont : ∀ k : ι, ContinuousWithinAt
            (fun z' : ParameterBall j × Euclidean n => θExt k z'.1.1 • H_F (aPt k) z'.2)
            (Set.univ ×ˢ φ.target) (b, y) := fun k => by
          have hθc : ContinuousAt (fun z' : ParameterBall j × Euclidean n => θExt k z'.1.1) (b, y) :=
            ContinuousAt.comp (g := θExt k) (hθExt_diff k b.1 hb).continuousAt
              ((continuous_subtype_val.comp continuous_fst).continuousAt)
          have hHc : ContinuousWithinAt (fun y' : Euclidean n => H_F (aPt k) y') φ.target y := by
            have h1 := (hF_fam x m (aPt k, y) ⟨trivial, hy⟩)
            exact h1.comp (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun y' hy' => ⟨trivial, hy'⟩)
          have hHc2 : ContinuousWithinAt
              (fun z' : ParameterBall j × Euclidean n => H_F (aPt k) z'.2) (Set.univ ×ˢ φ.target) (b, y) :=
            hHc.comp (continuous_snd.continuousWithinAt (s := Set.univ ×ˢ φ.target))
              (fun p hp => hp.2)
          exact hθc.continuousWithinAt.smul hHc2
        dsimp only [g]
        induction (S b.1) using Finset.induction_on with
        | empty => simpa using continuousWithinAt_const
        | insert k s hk ih =>
          have hfun_eq : (fun z' : ParameterBall j × Euclidean n =>
              ∑ a ∈ insert k s, θExt a z'.1.1 • H_F (aPt a) z'.2) =
              fun z' => θExt k z'.1.1 • H_F (aPt k) z'.2 + ∑ a ∈ s, θExt a z'.1.1 • H_F (aPt a) z'.2 :=
            funext fun z' => Finset.sum_insert hk
          rw [hfun_eq]
          exact (hterm_cont k).add ih
      have hev : (fun z' : ParameterBall j × Euclidean n => H_Ft z'.1 z'.2) =ᶠ[𝓝[Set.univ ×ˢ φ.target] (b, y)] g := by
        have hW_nhds : {z' : ParameterBall j × Euclidean n | z'.1.1 ∈ W b.1} ∈ 𝓝 (b, y) :=
          ((hW_open b.1).preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds (hW_mem b.1 hb)
        filter_upwards [nhdsWithin_le_nhds hW_nhds, self_mem_nhdsWithin] with z' hzW hzT
        exact hHFt_sum b.1 hb z'.1 hzW z'.2 hzT.2
      exact hg_cont.congr_of_eventuallyEq hev (hHFt_sum b.1 hb b (hW_mem b.1 hb) y hy)
    · -- Boundary point ‖b.1‖ = 1: ε-δ estimate using uniform continuity of H_F at (b, y)
      have hb_sph : b.1 ∈ Metric.sphere (0 : Euclidean (j + 1)) 1 := by
        have hle : ‖b.1‖ ≤ 1 := by rw [← dist_zero_right, ← Metric.mem_closedBall]; exact b.2
        have hnot : ¬ ‖b.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
        exact Metric.mem_sphere.2 (by rw [dist_zero_right]; linarith)
      let a₀ : ParameterSphere j := ⟨b.1, hb_sph⟩
      have hHb_eq : H_Ft b y = H_F a₀ y := by
        dsimp only [H_Ft, H_F]
        have hfun : (fun y' => Ft b (φ.symm y')) = fun y' => F a₀ (φ.symm y') := by
          ext y'; simp only [Ft, dif_neg hb]; rfl
        rw [hfun]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.1 (hF_fam x m (a₀, y) ⟨trivial, hy⟩) ε hε
      let δ' : ℝ := min (min (δ / 3) (1 / 4)) δ
      have hδ'0 : 0 < δ' := lt_min (lt_min (by positivity) (by norm_num)) hδ0
      refine ⟨δ', hδ'0, fun z' hz' hdist => ?_⟩
      rcases z' with ⟨b', y'⟩
      have hy' : y' ∈ φ.target := hz'.2
      have hdb : ‖b'.1 - a₀.1‖ < δ' := by
        have h1 : dist b' b < δ' := lt_of_le_of_lt (le_max_left _ _) hdist
        simpa [Subtype.dist_eq, dist_eq_norm, a₀] using h1
      have hdy : dist y' y < δ' := lt_of_le_of_lt (le_max_right _ _) hdist
      have hdyδ : dist y' y < δ := lt_of_lt_of_le hdy (min_le_right _ _)
      by_cases hb' : b'.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1
      · -- b' ∈ B°: convex combination of H_F (aPt k) y' with dist (aPt k) a₀ < δ
        have hHFt_b' : H_Ft b' y' = ∑ k ∈ S b'.1, θExt k b'.1 • H_F (aPt k) y' :=
          hHFt_sum b'.1 hb' b' (hW_mem b'.1 hb') y' hy'
        have hsum1 : ∑ k ∈ S b'.1, θExt k b'.1 = 1 := by
          have h1 := θ.sum_eq_one (x := (⟨b'.1, hb'⟩ : B)) trivial
          rw [finsum_eq_sum_of_support_subset _ (s := S b'.1)] at h1
          · rw [← h1]
            exact Finset.sum_congr rfl fun k _ => hθExt_eq k b'.1 hb'
          · intro k hk
            simp only [mem_support, ne_eq] at hk
            have hk' : θExt k b'.1 ≠ 0 := by rw [hθExt_eq k b'.1 hb']; exact hk
            simp only [S, dif_pos hb', Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
            exact ⟨b'.1, hW_mem b'.1 hb', hk'⟩
        have hdiff_eq : H_Ft b' y' - H_Ft b y =
            ∑ k ∈ S b'.1, θExt k b'.1 • (H_F (aPt k) y' - H_F a₀ y) := by
          rw [hHFt_b', hHb_eq]
          have hsub' : ∑ k ∈ S b'.1, θExt k b'.1 • (H_F (aPt k) y' - H_F a₀ y) =
              (∑ k ∈ S b'.1, θExt k b'.1 • H_F (aPt k) y') -
                (∑ k ∈ S b'.1, θExt k b'.1) • H_F a₀ y := by
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          rw [hsub', hsum1, one_smul]
        change dist (H_Ft b' y') (H_Ft b y) < ε
        rw [dist_eq_norm, hdiff_eq]
        have hterm : ∀ k ∈ S b'.1, θExt k b'.1 ≠ 0 → ‖H_F (aPt k) y' - H_F a₀ y‖ < ε := by
          intro k _ hkne
          have hθne : θ k ⟨b'.1, hb'⟩ ≠ 0 := by rwa [← hθExt_eq k b'.1 hb']
          have hbc : ‖b'.1 - (fb.c k).1‖ < (1 - ‖(fb.c k).1‖) / 4 := hθ_supp k ⟨b'.1, hb'⟩ hθne
          have ha₀1 : ‖a₀.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact a₀.2
          have h1b' : 1 - ‖b'.1‖ ≤ ‖b'.1 - a₀.1‖ := by
            have := norm_sub_norm_le a₀.1 b'.1
            rw [ha₀1, norm_sub_rev] at this
            linarith
          have h1c_le : 1 - ‖(fb.c k).1‖ < (4 / 3 : ℝ) * (1 - ‖b'.1‖) := by
            have := norm_sub_norm_le b'.1 (fb.c k).1
            linarith
          have hbc_le : ‖b'.1 - (fb.c k).1‖ < (1 / 3 : ℝ) * (1 - ‖b'.1‖) := by linarith
          have hdb_q : ‖b'.1 - a₀.1‖ < 1 / 4 := lt_of_lt_of_le hdb ((min_le_left _ _).trans (min_le_right _ _))
          have hdb_d3 : ‖b'.1 - a₀.1‖ < δ / 3 := lt_of_lt_of_le hdb ((min_le_left _ _).trans (min_le_left _ _))
          have hc_pos : 0 < ‖(fb.c k).1‖ := by linarith
          have hc_ne : (fb.c k).1 ≠ 0 := norm_ne_zero_iff.1 hc_pos.ne'
          have hdist_ak : dist (aPt k) a₀ < δ := by
            rw [Subtype.dist_eq, dist_eq_norm]
            simp only [aPt, dif_neg hc_ne]
            have hnorm_unit : ‖‖(fb.c k).1‖⁻¹ • (fb.c k).1 - (fb.c k).1‖ = 1 - ‖(fb.c k).1‖ := by
              have hrew : ‖(fb.c k).1‖⁻¹ • (fb.c k).1 - (fb.c k).1 =
                  (‖(fb.c k).1‖⁻¹ - 1) • (fb.c k).1 := by rw [sub_smul, one_smul]
              rw [hrew, norm_smul, Real.norm_eq_abs]
              have hc_lt1 : ‖(fb.c k).1‖ < 1 := by
                rw [← dist_zero_right, ← Metric.mem_ball]; exact (fb.c k).2
              have hpos_coef : 0 < ‖(fb.c k).1‖⁻¹ - 1 := by
                rw [sub_pos, one_lt_inv₀ hc_pos]; exact hc_lt1
              rw [abs_of_pos hpos_coef, sub_mul, inv_mul_cancel₀ hc_pos.ne', one_mul]
            have htri : ‖‖(fb.c k).1‖⁻¹ • (fb.c k).1 - a₀.1‖ ≤
                ‖‖(fb.c k).1‖⁻¹ • (fb.c k).1 - (fb.c k).1‖ +
                ‖(fb.c k).1 - b'.1‖ + ‖b'.1 - a₀.1‖ := by
              have h1 := norm_sub_le_norm_sub_add_norm_sub (‖(fb.c k).1‖⁻¹ • (fb.c k).1) (fb.c k).1 a₀.1
              have h2 := norm_sub_le_norm_sub_add_norm_sub (fb.c k).1 b'.1 a₀.1
              linarith
            rw [hnorm_unit, norm_sub_rev (fb.c k).1 b'.1] at htri
            linarith
          have hpair : dist (aPt k, y') (a₀, y) < δ := max_lt hdist_ak hdyδ
          simpa [dist_eq_norm, H_F] using hδ (show (aPt k, y') ∈ Set.univ ×ˢ φ.target from ⟨trivial, hy'⟩) hpair
        have hnonneg : ∀ k ∈ S b'.1, 0 ≤ θExt k b'.1 := fun k _ => by
          rw [hθExt_eq k b'.1 hb']; exact θ.nonneg k ⟨b'.1, hb'⟩
        have hpos_ex : ∃ k ∈ S b'.1, 0 < θExt k b'.1 := by
          by_contra hall
          push Not at hall
          have h0 : ∑ k ∈ S b'.1, θExt k b'.1 = 0 :=
            Finset.sum_eq_zero fun k hk => le_antisymm (hall k hk) (hnonneg k hk)
          linarith
        have hle_sum : ‖∑ k ∈ S b'.1, θExt k b'.1 • (H_F (aPt k) y' - H_F a₀ y)‖ ≤
            ∑ k ∈ S b'.1, θExt k b'.1 * ‖H_F (aPt k) y' - H_F a₀ y‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg k hk)]
        have hlt_eps : ∑ k ∈ S b'.1, θExt k b'.1 * ‖H_F (aPt k) y' - H_F a₀ y‖ <
            ∑ k ∈ S b'.1, θExt k b'.1 * ε := by
          refine Finset.sum_lt_sum (fun k hk => ?_) ?_
          · by_cases hkne : θExt k b'.1 = 0
            · simp [hkne]
            · exact mul_le_mul_of_nonneg_left (hterm k hk hkne).le (hnonneg k hk)
          · obtain ⟨k₀, hk₀S, hk₀pos⟩ := hpos_ex
            exact ⟨k₀, hk₀S, mul_lt_mul_of_pos_left (hterm k₀ hk₀S hk₀pos.ne') hk₀pos⟩
        rw [← Finset.sum_mul, hsum1, one_mul] at hlt_eps
        exact lt_of_le_of_lt hle_sum hlt_eps
      · -- b' ∈ S^j directly
        have hb'_sph : b'.1 ∈ Metric.sphere (0 : Euclidean (j + 1)) 1 := by
          have hle : ‖b'.1‖ ≤ 1 := by rw [← dist_zero_right, ← Metric.mem_closedBall]; exact b'.2
          have hnot : ¬ ‖b'.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb'
          exact Metric.mem_sphere.2 (by rw [dist_zero_right]; linarith)
        let a' : ParameterSphere j := ⟨b'.1, hb'_sph⟩
        have hHb'_eq : H_Ft b' y' = H_F a' y' := by
          dsimp only [H_Ft, H_F]
          have hfun : (fun y'' => Ft b' (φ.symm y'')) = fun y'' => F a' (φ.symm y'') := by
            ext y''; simp only [Ft, dif_neg hb']; rfl
          rw [hfun]
        change dist (H_Ft b' y') (H_Ft b y) < ε
        rw [hHb'_eq, hHb_eq]
        have hda' : dist a' a₀ < δ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          exact lt_of_lt_of_le hdb (min_le_right _ _)
        have hres := hδ (show (a', y') ∈ Set.prod Set.univ (chartAt (Euclidean n) x).target from ⟨trivial, hy'⟩)
          (max_lt hda' hdyδ)
        exact hres
  exact ⟨ι, D', hD'_cnt, W, S, θExt, aPt, Ft, hFt_sphere, hFt_fam, hFt_smooth,
    fun d hd => ⟨hW_open d, hW_sub d hd.2⟩, hD'_cov, hθExt_diff,
    fun d hd b hbW x => hFt_eq_sum d hd.2 b hbW x⟩

/-!
### Section 5: Sphere extension for `r > 2n + j + 1` and final theorem `OMA.solution`
-/

lemma embeddingSphereExtends_of_ge {n r j : ℕ} (hr : 2 * n + j + 1 < r)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M] :
    EmbeddingSphereExtends n r j M := by
  intro F hF_fam hF_emb
  have hF_smooth : ∀ a : ParameterSphere j, ContMDiff (𝓡 n) (𝓡 r) ∞ (F a) := fun a => (hF_emb a).1
  obtain ⟨N, R', c, Φ, hcov, hΦ_smooth, hΦ_inj, hΦ_imm⟩ := exists_ambient_embedding (n := n) (M := M)
  obtain ⟨ι, D, hD_cnt, W, S, θExt, aPt, Ft, hFt_sphere, hFt_fam, hFt_smooth,
    hW_prop, hD_cov, hθExt_diff, hFt_sum⟩ := exists_smooth_ball_extension F hF_fam hF_smooth
  have : Countable D := hD_cnt.to_subtype
  let eFlat := flattenLin (R' + 1) r
  let G : (Fin (R' + 1) → Euclidean r) → ParameterBall j → M → Euclidean r := fun L b x =>
    Ft b x + (1 - ‖b.1‖ ^ 2) • applyLin L (Φ x)
  have h1norm_diff : ∀ b : Euclidean (j + 1), b ∈ Metric.ball (0 : Euclidean (j + 1)) 1 →
      DifferentiableAt ℝ (fun u : Euclidean (j + 1) => (1 - ‖u‖ ^ 2)⁻¹) b := by
    intro b hb
    have hnorm_sq : DifferentiableAt ℝ (fun u : Euclidean (j + 1) => ‖u‖ ^ 2) b :=
      (contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) b
    have hne : 1 - ‖b‖ ^ 2 ≠ 0 := by
      have hb1 : ‖b‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
      have hsq : ‖b‖ ^ 2 < 1 := by nlinarith [norm_nonneg b]
      linarith
    exact ((differentiableAt_const (1 : ℝ)).sub hnorm_sq).inv hne
  -- Injectivity bad set on B°
  let eDomInj : ((Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n))) ≃L[ℝ]
      (Fin (R' * r + ((j + 1) + (n + n))) → ℝ) :=
    ((flattenLin R' r).prodCongr
      (((EuclideanSpace.equiv (Fin (j + 1)) ℝ).prodCongr
        (((EuclideanSpace.equiv (Fin n) ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans
          (appendEquiv n n))).trans (appendEquiv (j + 1) (n + n)))).trans
      (appendEquiv (R' * r) ((j + 1) + (n + n)))
  let ΩInj (d : D) (p q : Fin N) (i : Fin (R' + 1)) :
      Set ((Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n))) :=
    {z | z.2.1 ∈ W d.1 ∧
      z.2.2.1 ∈ (chartAt (Euclidean n) (c p)).target ∧
      z.2.2.2 ∈ (chartAt (Euclidean n) (c q)).target ∧
      (Φ ((chartAt (Euclidean n) (c p)).symm z.2.2.1) -
        Φ ((chartAt (Euclidean n) (c q)).symm z.2.2.2)) i ≠ 0}
  let hInj (d : D) (p q : Fin N) (i : Fin (R' + 1))
      (z : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n))) :
      Fin ((R' + 1) * r) → ℝ :=
    let w := Φ ((chartAt (Euclidean n) (c p)).symm z.2.2.1) -
      Φ ((chartAt (Euclidean n) (c q)).symm z.2.2.2)
    let rhs := -((1 - ‖z.2.1‖ ^ 2)⁻¹ • ∑ k ∈ S d.1, θExt k z.2.1 •
      (F (aPt k) ((chartAt (Euclidean n) (c p)).symm z.2.2.1) -
        F (aPt k) ((chartAt (Euclidean n) (c q)).symm z.2.2.2)))
    let col := (w i)⁻¹ • (rhs - ∑ k : Fin R', w (i.succAbove k) • z.1 k)
    eFlat (Fin.insertNth (α := fun _ => Euclidean r) i col z.1)
  have hBadInj_null : ∀ (d : D) (p q : Fin N) (i : Fin (R' + 1)),
      volume (hInj d p q i '' ΩInj d p q i) = 0 := by
    intro d p q i
    have hdim : R' * r + ((j + 1) + (n + n)) < (R' + 1) * r := by
      rw [Nat.add_mul, one_mul]; omega
    refine measure_image_prod_eq_zero_of_lt hdim eDomInj fun z hz => ?_
    have hzB : z.2.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1 := (hW_prop d.1 d.2).2 hz.1
    have hdb : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) => u.2.1) z :=
      differentiableAt_fst.comp z differentiableAt_snd
    have hdy1 : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) => u.2.2.1) z :=
      differentiableAt_fst.comp z (differentiableAt_snd.comp z differentiableAt_snd)
    have hdy2 : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) => u.2.2.2) z :=
      differentiableAt_snd.comp z (differentiableAt_snd.comp z differentiableAt_snd)
    have hw : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) =>
        (Φ ∘ (chartAt (Euclidean n) (c p)).symm) u.2.2.1 -
          (Φ ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2.2) z :=
      (DifferentiableAt.comp (g := Φ ∘ (chartAt (Euclidean n) (c p)).symm) z
        ((contDiffAt_comp_chart_symm hΦ_smooth (c p) hz.2.1).differentiableAt (by simp)) hdy1).sub
      (DifferentiableAt.comp (g := Φ ∘ (chartAt (Euclidean n) (c q)).symm) z
        ((contDiffAt_comp_chart_symm hΦ_smooth (c q) hz.2.2.1).differentiableAt (by simp)) hdy2)
    have hrhs : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) =>
        -((1 - ‖u.2.1‖ ^ 2)⁻¹ • ∑ k ∈ S d.1, θExt k u.2.1 •
          ((F (aPt k) ∘ (chartAt (Euclidean n) (c p)).symm) u.2.2.1 -
            (F (aPt k) ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2.2))) z := by
      refine DifferentiableAt.neg (((h1norm_diff z.2.1 hzB).comp z hdb).smul ?_)
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hdiff_sub : DifferentiableAt ℝ
          (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) =>
            (F (aPt k) ∘ (chartAt (Euclidean n) (c p)).symm) u.2.2.1 -
              (F (aPt k) ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2.2) z :=
        (DifferentiableAt.comp (g := F (aPt k) ∘ (chartAt (Euclidean n) (c p)).symm) z
          ((contDiffAt_comp_chart_symm (hF_smooth (aPt k)) (c p) hz.2.1).differentiableAt (by simp)) hdy1).sub
        (DifferentiableAt.comp (g := F (aPt k) ∘ (chartAt (Euclidean n) (c q)).symm) z
          ((contDiffAt_comp_chart_symm (hF_smooth (aPt k)) (c q) hz.2.2.1).differentiableAt (by simp)) hdy2)
      exact ((hθExt_diff k z.2.1 hzB).comp z hdb).smul hdiff_sub
    have hwi : DifferentiableAt ℝ (fun u =>
        (((Φ ∘ (chartAt (Euclidean n) (c p)).symm) u.2.2.1 -
          (Φ ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2.2) i)⁻¹) z :=
      (differentiableAt_pi.1 hw i).inv hz.2.2.2
    have hsum : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean n × Euclidean n)) =>
        ∑ k : Fin R', ((Φ ∘ (chartAt (Euclidean n) (c p)).symm) u.2.2.1 -
          (Φ ∘ (chartAt (Euclidean n) (c q)).symm) u.2.2.2) (i.succAbove k) • u.1 k) z :=
      DifferentiableAt.fun_sum fun k _ =>
        (differentiableAt_pi.1 hw (i.succAbove k)).smul (differentiableAt_pi.1 differentiableAt_fst k)
    exact eFlat.differentiableAt.comp z
      (differentiableAt_insertNth i (hwi.smul (hrhs.sub hsum)) differentiableAt_fst)
  -- Immersion bad set on B°
  let BadImm : Set (Fin ((R' + 1) * r) → ℝ) :=
    {A | ∃ b : ParameterBall j, b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1 ∧
      ∃ x : M, ¬ Injective (mfderiv (𝓡 n) (𝓡 r) (G (eFlat.symm A) b) x)}
  have hBadImm_null : volume BadImm = 0 := by
    cases n with
    | zero =>
      have hEmpty : BadImm = ∅ := by
        ext A
        simp only [BadImm, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
        intro b _ x u v _
        exact Subsingleton.elim (α := Euclidean 0) u v
      rw [hEmpty, measure_empty]
    | succ n' =>
      let eDomImm : ((Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ)))) ≃L[ℝ]
          (Fin (R' * r + ((j + 1) + ((n' + 1) + n'))) → ℝ) :=
        ((flattenLin R' r).prodCongr
          (((EuclideanSpace.equiv (Fin (j + 1)) ℝ).prodCongr
            (((EuclideanSpace.equiv (Fin (n' + 1)) ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
              (appendEquiv (n' + 1) n'))).trans (appendEquiv (j + 1) ((n' + 1) + n')))).trans
          (appendEquiv (R' * r) ((j + 1) + ((n' + 1) + n')))
      let mkVec (ℓ : Fin (n' + 1)) (v' : Fin n' → ℝ) : Euclidean (n' + 1) :=
        (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm (Fin.insertNth (α := fun _ => ℝ) ℓ (1 : ℝ) v')
      let ΩImm (d : D) (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1)) :
          Set ((Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ)))) :=
        {z | z.2.1 ∈ W d.1 ∧
          z.2.2.1 ∈ (chartAt (Euclidean (n' + 1)) (c p)).target ∧
          (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) z.2.2.1 (mkVec ℓ z.2.2.2)) i ≠ 0}
      let gImm (d : D) (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1))
          (z : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ)))) :
          Fin ((R' + 1) * r) → ℝ :=
        let w := fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) z.2.2.1 (mkVec ℓ z.2.2.2)
        let rhs := -((1 - ‖z.2.1‖ ^ 2)⁻¹ • ∑ k ∈ S d.1, θExt k z.2.1 •
          fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) z.2.2.1 (mkVec ℓ z.2.2.2))
        let col := (w i)⁻¹ • (rhs - ∑ k : Fin R', w (i.succAbove k) • z.1 k)
        eFlat (Fin.insertNth (α := fun _ => Euclidean r) i col z.1)
      have hsubImm : BadImm ⊆ ⋃ (d : D) (p : Fin N) (ℓ : Fin (n' + 1)) (i : Fin (R' + 1)),
          gImm d p ℓ i '' ΩImm d p ℓ i := by
        intro A hA
        rcases hA with ⟨b, hbB, x, hnotinj⟩
        obtain ⟨d, hdD, hbW⟩ := hD_cov b.1 hbB
        obtain ⟨p, hx_src⟩ := hcov x
        let L := eFlat.symm A
        have hGb_smooth : ContMDiff (𝓡 (n' + 1)) (𝓡 r) ∞ (G L b) := by
          have h2 : ContMDiff (𝓡 (n' + 1)) (𝓡 r) ∞ (fun x => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ x)) := by
            have heq : (fun x => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ x)) =
                ⇑((1 - ‖b.1‖ ^ 2) • applyLin L) ∘ Φ := by ext x; simp
            rw [heq]
            exact (((1 - ‖b.1‖ ^ 2) • applyLin L).contMDiff (n := ∞)).comp hΦ_smooth
          exact (hFt_smooth b).add h2
        let y := chartAt (Euclidean (n' + 1)) (c p) x
        have hy_tgt : y ∈ (chartAt (Euclidean (n' + 1)) (c p)).target :=
          (chartAt (Euclidean (n' + 1)) (c p)).map_source hx_src
        have hnotinj_fd : ¬ Injective (fderiv ℝ (G L b ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y) := by
          intro hinj
          apply hnotinj
          rw [mfderiv_eq_fderiv_comp_chart hGb_smooth (c p) x hx_src]
          exact hinj.comp (mfderiv_chartAt_bijective (c p) x hx_src).1
        rw [injective_iff_map_eq_zero] at hnotinj_fd
        push Not at hnotinj_fd
        obtain ⟨v, hv0, hvne⟩ := hnotinj_fd
        have hex_coord : ∃ ℓ : Fin (n' + 1), v.ofLp ℓ ≠ 0 := by
          by_contra hall; push Not at hall; exact hvne (by ext ℓ; exact hall ℓ)
        obtain ⟨ℓ, hℓ⟩ := hex_coord
        let vt : Euclidean (n' + 1) := (v.ofLp ℓ)⁻¹ • v
        let v' : Fin n' → ℝ := Fin.removeNth ℓ vt.ofLp
        have hvt_eq : vt = mkVec ℓ v' := by
          ext k
          have h1 : vt.ofLp ℓ = 1 := by simp [vt, inv_mul_cancel₀ hℓ]
          change vt.ofLp k = Fin.insertNth (α := fun _ => ℝ) ℓ (1 : ℝ) (Fin.removeNth ℓ vt.ofLp) k
          rw [← h1]
          exact (congrFun (Fin.insertNth_self_removeNth ℓ vt.ofLp) k).symm
        let w := fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hΦ_inj_fd : Injective (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y) := by
            have hbi := mfderiv_chartAt_bijective (c p) x hx_src
            have hmf := mfderiv_eq_fderiv_comp_chart hΦ_smooth (c p) x hx_src
            intro u₁ u₂ hu
            obtain ⟨t₁, rfl⟩ := hbi.2 u₁
            obtain ⟨t₂, rfl⟩ := hbi.2 u₂
            have : mfderiv (𝓡 (n' + 1)) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x t₁ =
                mfderiv (𝓡 (n' + 1)) 𝓘(ℝ, Fin (R' + 1) → ℝ) Φ x t₂ := by
              rw [hmf]; exact hu
            rw [hΦ_imm x this]
          have hmk0 : mkVec ℓ v' = 0 := hΦ_inj_fd (by simpa [w] using hw0)
          have hmk1 : (mkVec ℓ v').ofLp ℓ = 1 := by simp [mkVec]
          rw [hmk0] at hmk1
          norm_num at hmk1
        have hex_i : ∃ i : Fin (R' + 1), w i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨i, hi⟩ := hex_i
        have hG_fd : fderiv ℝ (G L b ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v') =
            (∑ k ∈ S d, θExt k b.1 • fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')) +
              (1 - ‖b.1‖ ^ 2) • applyLin L w := by
          have hfun : G L b ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm =
              fun y' => (∑ k ∈ S d, θExt k b.1 • (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y') +
                (1 - ‖b.1‖ ^ 2) • ((applyLin L ∘ Φ) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y' := by
            ext y'; simp only [G, comp_apply, hFt_sum d hdD b hbW]
          rw [hfun]
          have hhd1 : HasFDerivAt
              (fun y' => ∑ k ∈ S d, θExt k b.1 • (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y')
              (∑ k ∈ S d, θExt k b.1 • fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y) y :=
            HasFDerivAt.fun_sum fun k _ =>
              ((contDiffAt_comp_chart_symm (hF_smooth (aPt k)) (c p) hy_tgt).differentiableAt (by simp)).hasFDerivAt.const_smul (θExt k b.1)
          have hhd2 : HasFDerivAt
              (fun y' => (1 - ‖b.1‖ ^ 2) • ((applyLin L ∘ Φ) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y')
              ((1 - ‖b.1‖ ^ 2) • ((applyLin L).comp (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y))) y :=
            ((applyLin L).hasFDerivAt.comp y
              ((contDiffAt_comp_chart_symm hΦ_smooth (c p) hy_tgt).differentiableAt (by simp)).hasFDerivAt).const_smul (1 - ‖b.1‖ ^ 2)
          rw [(hhd1.fun_add hhd2).fderiv]
          simp [w]
        have hG0 : fderiv ℝ (G L b ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v') = 0 := by
          rw [← hvt_eq]; dsimp [vt]; rw [map_smul, hv0, smul_zero]
        have h1ne : 1 - ‖b.1‖ ^ 2 ≠ 0 := by
          have hb1 : ‖b.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hbB
          have hsq : ‖b.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg b.1]
          linarith
        have hLw : applyLin L w = -((1 - ‖b.1‖ ^ 2)⁻¹ • ∑ k ∈ S d, θExt k b.1 •
            fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')) := by
          have h1 : (1 - ‖b.1‖ ^ 2) • applyLin L w = -(∑ k ∈ S d, θExt k b.1 •
              fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')) := by
            rw [hG_fd] at hG0
            exact eq_neg_of_add_eq_zero_right hG0
          calc applyLin L w
              = (1 - ‖b.1‖ ^ 2)⁻¹ • ((1 - ‖b.1‖ ^ 2) • applyLin L w) := (inv_smul_smul₀ h1ne _).symm
            _ = (1 - ‖b.1‖ ^ 2)⁻¹ • -(∑ k ∈ S d, θExt k b.1 •
                  fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) y (mkVec ℓ v')) := by rw [h1]
            _ = _ := by rw [smul_neg]
        have hL_eq := solve_column i L w _ hi hLw
        refine mem_iUnion.2 ⟨⟨d, hdD⟩, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨i, ?_⟩⟩⟩⟩
        refine ⟨(Fin.removeNth i L, (b.1, (y, v'))), ⟨hbW, hy_tgt, hi⟩, ?_⟩
        dsimp [gImm, w] at *
        rw [← hL_eq]
        exact eFlat.apply_symm_apply A
      refine measure_mono_null hsubImm ?_
      refine measure_iUnion_null fun d => measure_iUnion_null fun p =>
        measure_iUnion_null fun ℓ => measure_iUnion_null fun i => ?_
      have hdim : R' * r + ((j + 1) + ((n' + 1) + n')) < (R' + 1) * r := by
        rw [Nat.add_mul, one_mul]; omega
      refine measure_image_prod_eq_zero_of_lt hdim eDomImm fun z hz => ?_
      have hzB : z.2.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1 := (hW_prop d.1 d.2).2 hz.1
      have hdb : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) => u.2.1) z :=
        differentiableAt_fst.comp z differentiableAt_snd
      have hdy : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) => u.2.2.1) z :=
        differentiableAt_fst.comp z (differentiableAt_snd.comp z differentiableAt_snd)
      have hdv' : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) => u.2.2.2) z :=
        differentiableAt_snd.comp z (differentiableAt_snd.comp z differentiableAt_snd)
      have hmk_diff : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
          mkVec ℓ u.2.2.2) z := by
        have hins : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
            Fin.insertNth (α := fun _ => ℝ) ℓ (1 : ℝ) u.2.2.2) z := by
          refine differentiableAt_pi.2 fun k => ?_
          refine Fin.succAboveCases ℓ ?_ ?_ k
          · simp [differentiableAt_const]
          · intro a; simpa using (differentiableAt_pi.1 hdv' a)
        exact (EuclideanSpace.equiv (Fin (n' + 1)) ℝ).symm.differentiableAt.comp z hins
      have hw : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
          fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.2.1 (mkVec ℓ u.2.2.2)) z :=
        DifferentiableAt.comp
          (g := fun q : Euclidean (n' + 1) × Euclidean (n' + 1) =>
            fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) q.1 q.2) z
          (differentiableAt_fderiv_apply_of_contDiffAt
            (contDiffAt_comp_chart_symm hΦ_smooth (c p) hz.2.1) (v := mkVec ℓ z.2.2.2))
          (hdy.prodMk hmk_diff)
      have hrhs : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
          -((1 - ‖u.2.1‖ ^ 2)⁻¹ • ∑ k ∈ S d.1, θExt k u.2.1 •
            fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.2.1 (mkVec ℓ u.2.2.2))) z := by
        refine DifferentiableAt.neg (((h1norm_diff z.2.1 hzB).comp z hdb).smul ?_)
        refine DifferentiableAt.fun_sum fun k _ => ?_
        have hfk : DifferentiableAt ℝ
            (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
              fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.2.1 (mkVec ℓ u.2.2.2)) z :=
          DifferentiableAt.comp
            (g := fun q : Euclidean (n' + 1) × Euclidean (n' + 1) =>
              fderiv ℝ (F (aPt k) ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) q.1 q.2) z
            (differentiableAt_fderiv_apply_of_contDiffAt
              (contDiffAt_comp_chart_symm (hF_smooth (aPt k)) (c p) hz.2.1) (v := mkVec ℓ z.2.2.2))
            (hdy.prodMk hmk_diff)
        exact ((hθExt_diff k z.2.1 hzB).comp z hdb).smul hfk
      have hwi : DifferentiableAt ℝ (fun u =>
          ((fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm) u.2.2.1 (mkVec ℓ u.2.2.2)) i)⁻¹) z :=
        (differentiableAt_pi.1 hw i).inv hz.2.2
      have hsum : DifferentiableAt ℝ (fun u : (Fin R' → Euclidean r) × (Euclidean (j + 1) × (Euclidean (n' + 1) × (Fin n' → ℝ))) =>
          ∑ k : Fin R', (fderiv ℝ (Φ ∘ (chartAt (Euclidean (n' + 1)) (c p)).symm)
            u.2.2.1 (mkVec ℓ u.2.2.2)) (i.succAbove k) • u.1 k) z :=
        DifferentiableAt.fun_sum fun k _ =>
          (differentiableAt_pi.1 hw (i.succAbove k)).smul (differentiableAt_pi.1 differentiableAt_fst k)
      exact eFlat.differentiableAt.comp z
        (differentiableAt_insertNth i (hwi.smul (hrhs.sub hsum)) differentiableAt_fst)
  -- Pick L outside BadInj ∪ BadImm
  let Bad : Set (Fin ((R' + 1) * r) → ℝ) :=
    (⋃ (d : D) (p : Fin N) (q : Fin N) (i : Fin (R' + 1)), hInj d p q i '' ΩInj d p q i) ∪ BadImm
  have hBad_null : volume Bad = 0 :=
    measure_union_null
      (measure_iUnion_null fun d => measure_iUnion_null fun p =>
        measure_iUnion_null fun q => measure_iUnion_null fun i => hBadInj_null d p q i)
      hBadImm_null
  have huniv_ne : volume (Set.univ : Set (Fin ((R' + 1) * r) → ℝ)) ≠ 0 :=
    isOpen_univ.measure_ne_zero volume univ_nonempty
  have hcompl_ne : Badᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hBad_null
    exact huniv_ne hBad_null
  obtain ⟨A, hA⟩ := hcompl_ne
  let L := eFlat.symm A
  refine ⟨G L, ?_, ?_, ?_⟩
  · -- IsContinuousSmoothFamily (G L)
    intro x m
    let φ := chartAt (Euclidean n) x
    have h1 := hFt_fam x m
    have h2 : ContinuousOn (fun z : ParameterBall j × Euclidean n =>
        (1 - ‖z.1.1‖ ^ 2) • iteratedFDeriv ℝ m (fun y' => applyLin L (Φ (φ.symm y'))) z.2)
        (Set.univ ×ˢ φ.target) := by
      have hsc : ContinuousOn (fun z : ParameterBall j × Euclidean n => (1 - ‖z.1.1‖ ^ 2 : ℝ))
          (Set.univ ×ˢ φ.target) :=
        (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).norm.pow 2)).continuousOn
      have hΦL_cd : ContDiffOn ℝ ∞ (fun y' => applyLin L (Φ (φ.symm y'))) φ.target :=
        contDiffOn_comp_chart_symm ((applyLin L).contMDiff.comp hΦ_smooth) x
      have hid : ContinuousOn (fun z : ParameterBall j × Euclidean n =>
          iteratedFDeriv ℝ m (fun y' => applyLin L (Φ (φ.symm y'))) z.2) (Set.univ ×ˢ φ.target) := by
        have hcd_m := hΦL_cd.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top) φ.open_target.uniqueDiffOn
        refine (hcd_m.congr fun y hy => ?_).comp continuousOn_snd (fun z hz => hz.2)
        exact (iteratedFDerivWithin_of_isOpen m φ.open_target hy).symm
      exact hsc.smul hid
    refine (h1.add h2).congr fun z hz => ?_
    rcases z with ⟨b, y⟩
    have hy : y ∈ φ.target := hz.2
    have hFtb_cd : ContDiffAt ℝ (m : ℕ∞) (fun y' => Ft b (φ.symm y')) y :=
      (contDiffAt_comp_chart_symm (hFt_smooth b) x hy).of_le (WithTop.coe_le_coe.2 le_top)
    have hΦL_cd : ContDiffAt ℝ (m : ℕ∞) (fun y' => applyLin L (Φ (φ.symm y'))) y :=
      (contDiffAt_comp_chart_symm ((applyLin L).contMDiff.comp hΦ_smooth) x hy).of_le (WithTop.coe_le_coe.2 le_top)
    change iteratedFDeriv ℝ m ((fun y' => Ft b (φ.symm y')) +
      (fun y' => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ (φ.symm y')))) y = _
    have hadd := iteratedFDeriv_add_apply hFtb_cd (hΦL_cd.const_smul (1 - ‖b.1‖ ^ 2))
    have hsm : iteratedFDeriv ℝ m (fun y' => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ (φ.symm y'))) y =
        (1 - ‖b.1‖ ^ 2) • iteratedFDeriv ℝ m (fun y' => applyLin L (Φ (φ.symm y'))) y :=
      iteratedFDeriv_const_smul_apply (a := 1 - ‖b.1‖ ^ 2) hΦL_cd
    rw [hadd, hsm]
    rfl
  · -- ∀ b, IsSmoothEmbedding (G L b)
    intro b
    by_cases hb : b.1 ∈ Metric.ball (0 : Euclidean (j + 1)) 1
    · have h2 : ContMDiff (𝓡 n) (𝓡 r) ∞ (fun x => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ x)) := by
        have heq : (fun x => (1 - ‖b.1‖ ^ 2) • applyLin L (Φ x)) =
            ⇑((1 - ‖b.1‖ ^ 2) • applyLin L) ∘ Φ := by ext x; simp
        rw [heq]
        exact (((1 - ‖b.1‖ ^ 2) • applyLin L).contMDiff (n := ∞)).comp hΦ_smooth
      refine isSmoothEmbedding_of_injective_immersion ((hFt_smooth b).add h2) ?_ ?_
      · intro x y hxy
        by_contra hne
        obtain ⟨d, hdD, hbW⟩ := hD_cov b.1 hb
        obtain ⟨p, hx_src⟩ := hcov x
        obtain ⟨q, hy_src⟩ := hcov y
        let w := Φ x - Φ y
        have hw_ne : w ≠ 0 := sub_ne_zero.2 (fun h => hne (hΦ_inj h))
        have hex_i : ∃ i : Fin (R' + 1), w i ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨i, hi⟩ := hex_i
        have h1ne : 1 - ‖b.1‖ ^ 2 ≠ 0 := by
          have hb1 : ‖b.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
          have hsq : ‖b.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg b.1]
          linarith
        have hLw : applyLin L w = -((1 - ‖b.1‖ ^ 2)⁻¹ • ∑ k ∈ S d, θExt k b.1 •
            (F (aPt k) x - F (aPt k) y)) := by
          have hsub : (Ft b x - Ft b y) + (1 - ‖b.1‖ ^ 2) • applyLin L w = 0 := by
            dsimp [G, w] at hxy ⊢
            rw [map_sub, smul_sub]
            have := sub_eq_zero.2 hxy
            abel_nf at this ⊢
            exact this
          have hsum_diff : Ft b x - Ft b y = ∑ k ∈ S d, θExt k b.1 • (F (aPt k) x - F (aPt k) y) := by
            rw [hFt_sum d hdD b hbW x, hFt_sum d hdD b hbW y, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
          rw [hsum_diff] at hsub
          have h1 : (1 - ‖b.1‖ ^ 2) • applyLin L w =
              -(∑ k ∈ S d, θExt k b.1 • (F (aPt k) x - F (aPt k) y)) :=
            eq_neg_of_add_eq_zero_right hsub
          calc applyLin L w
              = (1 - ‖b.1‖ ^ 2)⁻¹ • ((1 - ‖b.1‖ ^ 2) • applyLin L w) := (inv_smul_smul₀ h1ne _).symm
            _ = (1 - ‖b.1‖ ^ 2)⁻¹ • -(∑ k ∈ S d, θExt k b.1 • (F (aPt k) x - F (aPt k) y)) := by rw [h1]
            _ = _ := by rw [smul_neg]
        have hL_eq := solve_column i L w _ hi hLw
        apply hA
        left
        refine mem_iUnion.2 ⟨⟨d, hdD⟩, mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨i, ?_⟩⟩⟩⟩
        refine ⟨(Fin.removeNth i L, (b.1, (chartAt (Euclidean n) (c p) x, chartAt (Euclidean n) (c q) y))),
          ⟨hbW, (chartAt (Euclidean n) (c p)).map_source hx_src,
           (chartAt (Euclidean n) (c q)).map_source hy_src, ?_⟩, ?_⟩
        · simpa [w, (chartAt (Euclidean n) (c p)).left_inv hx_src,
            (chartAt (Euclidean n) (c q)).left_inv hy_src] using hi
        · dsimp [hInj]
          rw [(chartAt (Euclidean n) (c p)).left_inv hx_src,
            (chartAt (Euclidean n) (c q)).left_inv hy_src]
          change eFlat (Fin.insertNth (α := fun _ => Euclidean r) i
            ((w i)⁻¹ • (-((1 - ‖b.1‖ ^ 2)⁻¹ • ∑ k ∈ S d, θExt k b.1 •
              (F (aPt k) x - F (aPt k) y)) - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k))
            (Fin.removeNth i L)) = A
          rw [← hL_eq]
          exact eFlat.apply_symm_apply A
      · intro x
        by_contra hnot
        exact hA (Or.inr ⟨b, hb, x, hnot⟩)
    · -- Boundary point b ∈ S^j: G L b = F a
      have hb_sph : b.1 ∈ Metric.sphere (0 : Euclidean (j + 1)) 1 := by
        have hle : ‖b.1‖ ≤ 1 := by rw [← dist_zero_right, ← Metric.mem_closedBall]; exact b.2
        have hnot : ¬ ‖b.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
        exact Metric.mem_sphere.2 (by rw [dist_zero_right]; linarith)
      let a : ParameterSphere j := ⟨b.1, hb_sph⟩
      have hG_eq : G L b = F a := by
        ext x
        have h1 : ‖b.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact hb_sph
        have hb_eq : b = sphereInBall a := Subtype.ext rfl
        rw [hb_eq]
        dsimp only [G]
        rw [hFt_sphere a]
        have h0 : 1 - ‖(sphereInBall a).1‖ ^ 2 = 0 := by simp [sphereInBall]
        rw [h0, zero_smul, add_zero]
      rw [hG_eq]
      exact hF_emb a
  · -- ∀ a, G L (sphereInBall a) = F a
    intro a
    ext x
    have h1 : ‖a.1‖ = 1 := by rw [← dist_zero_right, ← Metric.mem_sphere]; exact a.2
    dsimp only [G]
    rw [hFt_sphere a]
    have h0 : 1 - ‖(sphereInBall a).1‖ ^ 2 = 0 := by simp [sphereInBall, h1]
    rw [h0, zero_smul, add_zero]

theorem main_proof :
    ∃ A B C : ℕ, ∀ n K : ℕ, ∃ r ≤ A * n + B * K + C, DimensionWorks.{u} n r K := by
  refine ⟨2, 1, 1, fun n K => ⟨2 * n + K + 1, by omega, ?_⟩⟩
  intro M _ _ _ _ _ _ _
  refine ⟨exists_smoothEmbedding_of_ge (by omega), fun j hj => ?_⟩
  exact embeddingSphereExtends_of_ge (by omega)

end OMA_mo_300802

theorem OMA.solution : type_of% @OMA.S_mo_300802.main :=
  OMA_mo_300802.main_proof
