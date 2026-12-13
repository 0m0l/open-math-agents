import OMAStatements.S_mo_323552

/-
Crux chart_expansion:
For all real normed spaces H and F of finite dimension, all Hausdorff second-countable
H-charted spaces M with IsManifold 𝓘(ℝ, H) ∞ M, and all families V : M → Type*
with the fiber and total-space topologies, FiberBundle F V, fiberwise additive
commutative groups and real modules, VectorBundle ℝ F V and
ContMDiffVectorBundle ∞ F V 𝓘(ℝ, H), set
Monomial H F k = (Σ m : Fin (k + 1), Fin m.val → Option (Fin (finrank ℝ H))) ×
  Fin (finrank ℝ F). Then:
∀ {k : ℕ} {σ : JetCoordinates H F V k}, IsSmoothJetSection H F V σ → ∀ p : M,
  ∃ (f : Monomial H F k → M → ℝ) (s : Monomial H F k → ∀ x : M, V x),
    (∀ i, ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞ (f i) (jetDomain H F V p p)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F x (s i x)) (jetDomain H F V p p)) ∧
    ∀ (a b : M) (x : jetDomain H F V a b),
      x.val ∈ jetDomain H F V p p → ∀ m : Fin (k + 1),
        σ a b x m = ∑ i, f i x.val • jetProlongation H F V k (s i) a b x m.
-/

open Set Function Filter Module Bundle
open scoped Manifold BigOperators ContDiff ENNReal Topology

namespace OMA.JetProof

universe u
variable {H : Type*} {M : Type u}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
  [IsManifold 𝓘(ℝ, H) ∞ M]

private structure ColoredCover {M : Type u} [TopologicalSpace M]
    (C : Type) (U : M → Set M) (K : Set M) where
  ι : Type u
  opens : ι → Set M
  center : ι → M
  color : ι → C
  isOpen : ∀ i, IsOpen (opens i)
  subordinate : ∀ i, opens i ⊆ U (center i)
  covers : ∀ x ∈ K, ∃ i, x ∈ opens i
  disjoint : ∀ i j, i ≠ j → color i = color j → Disjoint (opens i) (opens j)

private theorem dimH_compact_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set M} (hK : IsCompact K) {g : M → E} (hg : CMDiff 1 g) :
    dimH (g '' K) ≤ finrank ℝ H := by
  classical
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun a : M ↦ (extChartAt 𝓘(ℝ, H) a).source)
    (fun a ↦ isOpen_extChartAt_source a)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  let D (a : M) := (extChartAt 𝓘(ℝ, H) a).target
  let G (a : M) : H → E := g ∘ (extChartAt 𝓘(ℝ, H) a).symm
  have hD : ∀ a, IsOpen (D a) := isOpen_extChartAt_target
  have hG (a : M) : ContDiffOn ℝ 1 (G a) (D a) :=
    (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  have hdim (a : M) : dimH (G a '' D a) ≤ finrank ℝ H := by
    refine (dimH_image_le_of_locally_lipschitzOn (fun z hz ↦ ?_)).trans ?_
    · obtain ⟨L, s, hs, hLs⟩ :=
        ((hG a).contDiffAt ((hD a).mem_nhds hz)).exists_lipschitzOnWith
      exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hLs⟩
    · exact (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank H)
  have hsub : g '' K ⊆ ⋃ a : ↥T, G a '' D a := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    let e := extChartAt 𝓘(ℝ, H) a
    exact mem_iUnion.2 ⟨⟨a, ha⟩, e x, e.map_source hxa,
      congrArg g (e.left_inv hxa)⟩
  exact (dimH_mono hsub).trans (by rw [dimH_iUnion]; exact iSup_le fun a ↦ hdim a)

private def weightDiff {ι : Type*} {q : ℕ} (e : Fin (q + 1) ↪ ι) :
    (ι → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun w j := w (e j.succ) - w (e 0)
  map_add' a b := by ext j; change (a _ + b _) - (a _ + b _) = (a _ - a _) + (b _ - b _); abel
  map_smul' r a := by ext j; change r * a _ - r * a _ = r * (a _ - a _); ring

private theorem weightDiff_surjective {ι : Type*} {q : ℕ} (e : Fin (q + 1) ↪ ι) :
    Surjective (weightDiff e) := by
  intro w
  let v : Fin (q + 1) → ℝ := Fin.cases 0 w
  refine ⟨Function.extend e v 0, ?_⟩
  funext j
  change Function.extend e v 0 (e j.succ) - Function.extend e v 0 (e 0) = w j
  rw [e.injective.extend_apply, e.injective.extend_apply]
  simp [v]

private theorem avoid_ties {ι : Type*} [Fintype ι]
    {K : Set M} (hK : IsCompact K) (φ : ι → M → ℝ) (hφ : ∀ i, CMDiff ∞ (φ i)) :
    ∃ w : ι → ℝ, (∀ i, w i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ (e : Fin (finrank ℝ H + 2) ↪ ι) (x : M), x ∈ K →
        ∃ j : Fin (finrank ℝ H + 1),
          φ (e j.succ) x + w (e j.succ) ≠ φ (e 0) x + w (e 0) := by
  classical
  let q := finrank ℝ H + 1
  let g (e : Fin (q + 1) ↪ ι) (x : M) (j : Fin q) := φ (e 0) x - φ (e j.succ) x
  let S (e : Fin (q + 1) ↪ ι) := (weightDiff e) ⁻¹' (g e '' K)ᶜ
  have hg (e : Fin (q + 1) ↪ ι) : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, Fin q → ℝ) 1 (g e) :=
    contMDiff_pi_space.2 (fun j ↦ ((hφ (e 0)).sub (hφ (e j.succ))).of_le (by simp))
  have hcont (e : Fin (q + 1) ↪ ι) : Continuous (weightDiff e) :=
    (weightDiff e).continuous_of_finiteDimensional
  have hopen (e : Fin (q + 1) ↪ ι) : IsOpen (S e) :=
    (hcont e).isOpen_preimage _ ((hK.image (hg e).continuous).isClosed.isOpen_compl)
  have hdense (e : Fin (q + 1) ↪ ι) : Dense (S e) := by
    have hs : Dense (g e '' K)ᶜ := by
      apply dense_compl_of_dimH_lt_finrank
      refine (dimH_compact_image hK (hg e)).trans_lt ?_
      have hq : finrank ℝ (Fin q → ℝ) = q := by simp [Module.finrank_pi]
      rw [hq]
      exact_mod_cast Nat.lt_succ_self (finrank ℝ H)
    have ho : IsOpenMap (weightDiff e) :=
      IsModuleTopology.isOpenMap_of_surjective (weightDiff_surjective e)
    exact hs.preimage ho
  let B : Set (ι → ℝ) := ⋂ i : ι, (fun w : ι → ℝ ↦ w i) ⁻¹' Ioo 0 1
  have hB : IsOpen B := isOpen_iInter_of_finite fun i ↦
    (continuous_apply i).isOpen_preimage _ isOpen_Ioo
  have hBn : B.Nonempty := ⟨fun _ ↦ 1 / 2, mem_iInter.2 fun _ ↦ by norm_num [mem_Ioo]⟩
  obtain ⟨w, hw⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty B hB hBn
  refine ⟨w, fun i ↦ mem_iInter.1 hw.1 i, fun e x hx ↦ ?_⟩
  by_contra! h
  have he := mem_iInter.1 hw.2 e
  apply he
  exact ⟨x, hx, funext fun j ↦ by
    change φ (e 0) x - φ (e j.succ) x = w (e j.succ) - w (e 0)
    linarith [h j]⟩

private theorem compact_colored_cover (U : M → Set M) {K : Set M} (hK : IsCompact K)
    (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    Nonempty (ColoredCover (Fin (finrank ℝ H + 2)) U K) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨ι, b, hb⟩ :=
    SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, H) hK.isClosed hU
  let A (i : ι) : Set M := interior {x | b i x = 1}
  have hA : K ⊆ ⋃ i, A i := fun x hx ↦ mem_iUnion.2
    ⟨b.ind x hx, mem_interior_iff_mem_nhds.2 (b.eventuallyEq_one x hx)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover A (fun _ ↦ isOpen_interior) hA
  let φ (i : ↥T) : M → ℝ := b i
  obtain ⟨w, hw, hwt⟩ := avoid_ties hK φ (fun i ↦ (b i).contMDiff)
  let v (i : ↥T) (x : M) : ℝ := φ i x + w i
  let J := {S : Finset ↥T // S.Nonempty ∧ S.card < finrank ℝ H + 2}
  let R (S : J) : Set M :=
    {x | ∀ i ∈ S.val, 1 < v i x ∧ ∀ j ∉ S.val, v j x < v i x}
  have hv (i : ↥T) : Continuous (v i) := (b i).continuous.add continuous_const
  refine ⟨⟨J, R, fun S ↦ b.c S.property.1.choose, fun S ↦ ⟨_, S.property.2⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro S
    have hR : R S = ⋂ i : ↥S.val, ({x | 1 < v i x} ∩
        ⋂ j : {j : ↥T // j ∉ S.val}, {x | v j x < v i x}) := by
      ext x
      simp [R]
    rw [hR]
    exact isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (hv i)).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt (hv j) (hv i))
  · intro S x hx
    have hgt := (hx S.property.1.choose S.property.1.choose_spec).1
    apply hb.support_subset
    change φ S.property.1.choose x ≠ 0
    intro hz
    have hw' := (hw S.property.1.choose).2
    dsimp [v] at hgt
    linarith
  · intro x hx
    obtain ⟨i₀, hi₀, hxi₀⟩ := mem_iUnion₂.1 (hT hx)
    have hlarge : 1 < v ⟨i₀, hi₀⟩ x := by
      have heq : b i₀ x = 1 := (interior_subset hxi₀ : x ∈ {y | b i₀ y = 1})
      have hw' := (hw ⟨i₀, hi₀⟩).1
      change 1 < b i₀ x + w ⟨i₀, hi₀⟩
      linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i : ↥T ↦ v i x)
      ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    have hmax (j : ↥T) : v j x ≤ v i x := hi j (Finset.mem_univ _)
    let S : Finset ↥T := Finset.univ.filter (fun j ↦ v j x = v i x)
    have hS (j : ↥T) : j ∈ S ↔ v j x = v i x := by simp [S]
    have hcard : S.card < finrank ℝ H + 2 := by
      by_contra! hc
      obtain ⟨e⟩ : Nonempty (Fin (finrank ℝ H + 2) ↪ ↥S) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hc)
      let e' : Fin (finrank ℝ H + 2) ↪ ↥T :=
        e.trans ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨j, hj⟩ := hwt e' x hx
      exact hj (((hS _).1 (e j.succ).property).trans ((hS _).1 (e 0).property).symm)
    refine ⟨⟨S, ⟨i, (hS i).2 rfl⟩, hcard⟩, ?_⟩
    intro j hj
    have hj' := (hS j).1 hj
    refine ⟨hj' ▸ hlarge.trans_le (hmax _), fun l hl ↦ ?_⟩
    rw [hj']
    exact lt_of_le_of_ne (hmax l) (mt (hS l).2 hl)
  · intro S T' hne heq
    have hcard : S.val.card = T'.val.card := congrArg Fin.val heq
    have hST : ¬ S.val ⊆ T'.val := fun h ↦
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.ge))
    have hTS : ¬ T'.val ⊆ S.val := fun h ↦
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.le).symm)
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hST
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.1 hTS
    exact Set.disjoint_left.2 fun {_} hx hy ↦
      (lt_asymm ((hx i hi).2 j hj') ((hy j hj).2 i hi'))

private theorem colored_cover (U : M → Set M) (ho : ∀ x, IsOpen (U x))
    (hx : ∀ x, x ∈ U x) :
    Nonempty (ColoredCover (Fin 3 × Fin (finrank ℝ H + 2)) U (univ : Set M)) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K' := CompactExhaustion.choice M
  let K := K'.shiftr.shiftr
  let A (n : ℕ) := K (n + 2) \ interior (K (n + 1))
  let B (n : ℕ) := interior (K (n + 3)) \ K n
  have hA (n : ℕ) : IsCompact (A n) := (K.isCompact _).diff isOpen_interior
  have hB (n : ℕ) : IsOpen (B n) := isOpen_interior.sdiff (K.isClosed n)
  have hAB (n : ℕ) : A n ⊆ B n := fun x hx ↦
    ⟨K.subset_interior_succ _ hx.1, fun hn ↦ hx.2 (K.subset_interior_succ _ hn)⟩
  let C (n : ℕ) := Classical.choice (compact_colored_cover (H := H)
    (fun x ↦ U x ∩ B n) (hA n)
    (fun x h ↦ ((ho x).inter (hB n)).mem_nhds ⟨hx x, hAB n h⟩))
  refine ⟨⟨Σ n, (C n).ι, fun i ↦ (C i.1).opens i.2, fun i ↦ (C i.1).center i.2,
    fun i ↦ (⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩, (C i.1).color i.2),
    fun i ↦ (C i.1).isOpen i.2, fun i x h ↦ ((C i.1).subordinate i.2 h).1, ?_, ?_⟩⟩
  · intro x _
    have hm : x ∈ A (K'.find x) := by
      have ht : x ∈ K (K'.find x + 2) \ K (K'.find x + 1) := by
        simpa only [K, CompactExhaustion.find_shiftr, Nat.add_assoc] using
          K'.shiftr.mem_sdiff_shiftr_find x
      exact ⟨ht.1, fun h ↦ ht.2 (interior_subset h)⟩
    obtain ⟨i, hi⟩ := (C (K'.find x)).covers x hm
    exact ⟨⟨_, i⟩, hi⟩
  · rintro ⟨n, i⟩ ⟨m, j⟩ hne heq
    have hm : n % 3 = m % 3 := congrArg (fun c ↦ c.1.val) heq
    rcases eq_or_ne n m with rfl | hnm
    · exact (C n).disjoint i j (fun h ↦ hne (by subst j; rfl)) (congrArg Prod.snd heq)
    · have hBdis {a b : ℕ} (hab : a + 3 ≤ b) : Disjoint (B a) (B b) :=
        Set.disjoint_left.2 fun {_} ha hb ↦ hb.2 (K.subset hab (interior_subset ha.1))
      refine Disjoint.mono (fun x h ↦ ((C n).subordinate i h).2)
        (fun x h ↦ ((C m).subordinate j h).2) ?_
      rcases lt_or_gt_of_ne hnm with h | h
      · exact hBdis (by omega)
      · exact (hBdis (by omega : m + 3 ≤ n)).symm

open OMA.S_mo_323552

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, H)]

section Calculus

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}

private theorem nat_lt_smooth (n : ℕ) : (n : ℕ∞ω) < (∞ : ℕ∞ω) :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)

private theorem iterated_swap_first {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {n : ℕ} (a b : E) (v : Fin n → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b v)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a v)) := by
  let g (y : E) := iteratedFDeriv ℝ n f y v
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ _ G v).contDiff.contDiffAt.comp x
      (h.self_of_nhds.iteratedFDeriv_right (by
        rw [show (2 : ℕ∞ω) = ↑(2 : ℕ) from rfl, ← Nat.cast_add]
        exact (nat_lt_smooth _).le))
  have e (c d : E) : iteratedFDeriv ℝ (n+2) f x (Fin.cons c (Fin.cons d v)) =
      fderiv ℝ (fderiv ℝ g) x c d := by
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
      (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
    simp only [Fin.tail_cons, Fin.cons_zero]
    have he : (fun y ↦ iteratedFDeriv ℝ (n+1) f y (Fin.cons d v)) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ g y d) := by
      filter_upwards [h] with y hy
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
        (hy.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
      simp [g]
    rw [he.fderiv_eq, fderiv_clm_apply]
    · simp
    · exact (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt_one
    · exact differentiableAt_const _
  rw [e, e]
  exact hg.isSymmSndFDerivAt (by simp [minSmoothness]) a b

private theorem iterated_swap_adjacent (n : ℕ) {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (i : Fin n) (v : Fin (n+1) → E) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hv : v = Fin.cons (v 0) (Fin.cons (Fin.tail v 0) (Fin.tail (Fin.tail v))) := by
        conv_lhs => rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail (Fin.tail v)]
      rw [hv]
      change iteratedFDeriv ℝ (n+2) f x
            (Matrix.vecCons (v 0) (Matrix.vecCons (Fin.tail v 0) (Fin.tail (Fin.tail v))) ∘
              Equiv.swap 0 1) = _
      rw [Matrix.cons_cons_comp_swap_zero_one]
      exact iterated_swap_first h _ _ _
    · let w := Fin.tail v
      have hv : v = Fin.cons (v 0) w := (Fin.cons_self_tail v).symm
      have he : v ∘ Equiv.swap j.succ.castSucc j.succ.succ =
          Fin.cons (v 0) (w ∘ Equiv.swap j.castSucc j.succ) := by
        rw [show j.succ.castSucc = j.castSucc.succ from rfl]
        exact (congrArg (fun t : Fin (n+2) → E ↦
          t ∘ Equiv.swap j.castSucc.succ j.succ.succ) hv).trans
          (Matrix.cons_swap _ _ _ _).symm
      rw [he]
      conv_rhs => rw [hv]
      rw [DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _)),
        DifferentiableAt.iteratedFDeriv_succ_apply_left'
          (h.self_of_nhds.differentiableAt_iteratedFDeriv (nat_lt_smooth _))]
      simp only [Fin.tail_cons, Fin.cons_zero]
      have heq : (fun y ↦ iteratedFDeriv ℝ (n+1) f y (w ∘ Equiv.swap j.castSucc j.succ))
          =ᶠ[𝓝 x] (fun y ↦ iteratedFDeriv ℝ (n+1) f y w) := by
        filter_upwards [h.eventually_nhds] with y hy
        exact ih hy j w
      rw [heq.fderiv_eq]

private theorem smooth_iterated_perm {x : E} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (n : ℕ) (e : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ e) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero => rw [Subsingleton.elim e 1]; rfl
  | succ n =>
    have hmem : e ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    revert v
    refine Submonoid.closure_induction (motive := fun (e : Equiv.Perm (Fin (n+1))) _ ↦ ∀ v : Fin (n+1) → E,
      iteratedFDeriv ℝ (n+1) f x (v ∘ e) = iteratedFDeriv ℝ (n+1) f x v)
        ?_ (fun _ ↦ rfl) ?_ hmem
    · rintro _ ⟨i, rfl⟩ v
      exact iterated_swap_adjacent n h i v
    · intro e₁ e₂ _ _ h₁ h₂ v
      exact (h₂ (v ∘ e₁)).trans (h₁ v)

-- The derivatives of the finite power series are sums over permutations.
-- Symmetry of the derivatives cancels the factorial normalization.
private theorem taylor_polynomial_jet [CompleteSpace G] {x : E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) {k n : ℕ} (hn : n ≤ k) :
    iteratedFDeriv ℝ n
        (fun y ↦ ∑ i ∈ Finset.range (k+1), ((i.factorial : ℝ)⁻¹) •
          iteratedFDeriv ℝ i f x (fun _ ↦ y - x)) x =
      iteratedFDeriv ℝ n f x := by
  classical
  let p : FormalMultilinearSeries ℝ E G := fun i ↦
    if i ≤ k then ((i.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ i f x else 0
  let P (y : E) := ∑ i ∈ Finset.range (k+1), ((i.factorial : ℝ)⁻¹) •
          iteratedFDeriv ℝ i f x (fun _ ↦ y - x)
  have hp : HasFiniteFPowerSeriesOnBall P p x (k+1) ⊤ := by
    refine HasFiniteFPowerSeriesOnBall.mk' (fun i hi ↦ ?_) (by simp) (fun y _ ↦ ?_)
    · exact if_neg (by omega)
    · apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      simp [p, hik, add_sub_cancel_left]
  ext v
  change iteratedFDeriv ℝ n P x v = _
  rw [hp.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [p, if_pos hn, ContinuousMultilinearMap.smul_apply]
  simp_rw [show ∀ e : Equiv.Perm (Fin n), (fun i ↦ v (e i)) = v ∘ e from fun _ ↦ rfl,
    smooth_iterated_perm h n]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀, one_smul]
  exact_mod_cast Nat.factorial_ne_zero n

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem comp_jet {f₁ f₂ : E → G} {g₁ g₂ : G → Q} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ (f₁ x)) (hg₂ : ContDiffAt ℝ ∞ g₂ (f₂ x))
    {k : ℕ}
    (hf : ∀ n ≤ k, iteratedFDeriv ℝ n f₁ x = iteratedFDeriv ℝ n f₂ x)
    (hg : ∀ n ≤ k, iteratedFDeriv ℝ n g₁ (f₁ x) = iteratedFDeriv ℝ n g₂ (f₂ x))
    (n : ℕ) (hn : n ≤ k) :
    iteratedFDeriv ℝ n (g₁ ∘ f₁) x = iteratedFDeriv ℝ n (g₂ ∘ f₂) x := by
  rw [iteratedFDeriv_comp hg₁ hf₁ (nat_lt_smooth _).le,
    iteratedFDeriv_comp hg₂ hf₂ (nat_lt_smooth _).le, FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  change c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g₁ (f₁ x))
      (fun i ↦ iteratedFDeriv ℝ (c.partSize i) f₁ x) =
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g₂ (f₂ x))
      (fun i ↦ iteratedFDeriv ℝ (c.partSize i) f₂ x)
  rw [hg _ (c.length_le.trans hn)]
  congr 1
  exact funext fun i ↦ hf _ ((c.partSize_le i).trans hn)

end Calculus

private abbrev Monomial (H F : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :=
  (Σ m : Fin (k + 1), Fin m.val → Option (Fin (finrank ℝ H))) × Fin (finrank ℝ F)

private theorem jetDomain_open (a b : M) : IsOpen (jetDomain H F V a b) :=
  (isOpen_extChartAt_source a).inter (trivializationAt F V b).open_baseSet

private theorem jet_germ {k : ℕ} {s t : ∀ x, V x} {a b : M}
    {x : jetDomain H F V a b} (h : ∀ᶠ y in 𝓝 x.val, s y = t y) (m : Fin (k+1)) :
    jetProlongation H F V k s a b x m = jetProlongation H F V k t a b x m := by
  let c := extChartAt 𝓘(ℝ, H) a
  let e := trivializationAt F V b
  have hc : ContinuousAt c.symm (c x.val) := continuousAt_extChartAt_symm' x.property.1
  have h' : ∀ᶠ z in 𝓝 (c x.val), s (c.symm z) = t (c.symm z) :=
    hc.tendsto.eventually (by rwa [c.left_inv x.property.1])
  have hg : (fun z ↦ (e (TotalSpace.mk' F (c.symm z) (s (c.symm z)))).2) =ᶠ[𝓝 (c x.val)]
      (fun z ↦ (e (TotalSpace.mk' F (c.symm z) (t (c.symm z)))).2) :=
    h'.mono fun z hz ↦ congrArg (fun v ↦ (e (TotalSpace.mk' F (c.symm z) v)).2) hz
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ hg m.val).eq_of_nhds

-- Each slot of y - z is the sum of the basis expansion of y and the constant -z.
private noncomputable def monoAlpha (o : Option (Fin (finrank ℝ H))) (y : H) : ℝ :=
  o.elim 1 fun i ↦ (Module.finBasis ℝ H).coord i y

private noncomputable def monoBeta (o : Option (Fin (finrank ℝ H))) (z : H) : H :=
  o.elim (-z) (Module.finBasis ℝ H)

private noncomputable def monoVector {k : ℕ} (i : Monomial H F k) (y : H) : F :=
  (∏ j, monoAlpha (i.1.2 j) y) • (Module.finBasis ℝ F) i.2

private noncomputable def monoCoeff {k : ℕ} (z : H)
    (J : (m : Fin (k+1)) → JetDerivative H F m.val) (i : Monomial H F k) : ℝ :=
  (i.1.1.val.factorial : ℝ)⁻¹ *
    (Module.finBasis ℝ F).repr (J i.1.1 (fun j ↦ monoBeta (i.1.2 j) z)) i.2

private theorem monoAlpha_smooth (o : Option (Fin (finrank ℝ H))) :
    ContDiff ℝ ∞ (monoAlpha o : H → ℝ) := by
  cases o with
  | none => exact contDiff_const
  | some i =>
    let l := (Module.finBasis ℝ H).coord i
    exact (show H →L[ℝ] ℝ from ⟨l, l.continuous_of_finiteDimensional⟩).contDiff

private theorem monoBeta_smooth (o : Option (Fin (finrank ℝ H))) :
    ContDiff ℝ ∞ (monoBeta o : H → H) := by
  cases o with
  | none => exact contDiff_id.neg
  | some i => exact contDiff_const

private theorem monoVector_smooth {k : ℕ} (i : Monomial H F k) :
    ContDiff ℝ ∞ (monoVector i) :=
  (contDiff_prod fun j _ ↦ monoAlpha_smooth (i.1.2 j)).smul contDiff_const

private theorem monoCoeff_smooth {k : ℕ} (i : Monomial H F k)
    {c : M → H} {J : (m : Fin (k+1)) → M → JetDerivative H F m.val} {D : Set M}
    (hc : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ c D)
    (hJ : ∀ m, ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, JetDerivative H F m.val) ∞ (J m) D) :
    ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞ (fun x ↦ monoCoeff (c x) (fun m ↦ J m x) i) D := by
  let m := i.1.1
  let E := JetDerivative H F m.val
  letI : NormedAddCommGroup E :=
    inferInstanceAs (NormedAddCommGroup (JetDerivative H F m.val))
  letI : NormedSpace ℝ E :=
    inferInstanceAs (NormedSpace ℝ (JetDerivative H F m.val))
  let L := ((ContinuousLinearMap.id ℝ E).flipMultilinear :
    ContinuousMultilinearMap ℝ (fun _ : Fin m.val ↦ H) (E →L[ℝ] F))
  let v (x : M) (j : Fin m.val) := monoBeta (i.1.2 j) (c x)
  have hv : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, Fin m.val → H) ∞ v D :=
    contMDiffOn_pi_space.2 fun j ↦ (monoBeta_smooth (i.1.2 j)).contMDiff.comp_contMDiffOn hc
  have hL' : ContDiff ℝ ∞ (L : (Fin m.val → H) → E →L[ℝ] F) :=
    ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin m.val)
      (E := fun _ ↦ H) (F := E →L[ℝ] F) L
  have hL : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E →L[ℝ] F) ∞ (L ∘ v) D :=
    hL'.contMDiff.comp_contMDiffOn hv
  let l := (Module.finBasis ℝ F).coord i.2
  let l' : F →L[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
  have h : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞
      (fun x ↦ l' ((L ∘ v) x (J m x))) D :=
    l'.contDiff.contMDiff.comp_contMDiffOn (hL.clm_apply (hJ m))
  exact contMDiffOn_const.mul h

private theorem mono_sum {k : ℕ} (z y : H)
    (J : (m : Fin (k+1)) → JetDerivative H F m.val) :
    (∑ i : Monomial H F k, monoCoeff z J i • monoVector i y) =
      ∑ m : Fin (k+1), ((m.val.factorial : ℝ)⁻¹) • J m (fun _ ↦ y - z) := by
  classical
  have hz : (∑ o : Option (Fin (finrank ℝ H)), monoAlpha o y • monoBeta o z) = y - z := by
    rw [Fintype.sum_option]
    change (1 : ℝ) • -z + ∑ i, (Module.finBasis ℝ H).repr y i • (Module.finBasis ℝ H) i = y - z
    rw [one_smul, (Module.finBasis ℝ H).sum_repr, sub_eq_add_neg, add_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [← hz, (J m).map_sum, (J m).map_smul_univ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let w := J m (fun j ↦ monoBeta (e j) z)
  have hw := (Module.finBasis ℝ F).sum_repr w
  change (∑ i, monoCoeff z J (⟨m,e⟩,i) • monoVector (⟨m,e⟩,i) y) =
    ((m.val.factorial : ℝ)⁻¹) • ((∏ j, monoAlpha (e j) y) • w)
  rw [← hw, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [monoCoeff, monoVector, smul_smul]
  change (((m.val.factorial : ℝ)⁻¹ * _ ) * (∏ j, monoAlpha (e j) y)) • _ =
    ((m.val.factorial : ℝ)⁻¹ * ((∏ j, monoAlpha (e j) y) * _)) • _
  congr 1
  ring

private noncomputable abbrev coord (s : ∀ y, V y) (a b : M) (z : H) : F :=
  let y := (extChartAt 𝓘(ℝ, H) a).symm z
  ((trivializationAt F V b) (TotalSpace.mk' F y (s y))).2

private theorem coord_smooth {s : ∀ y, V y} {a b x : M} (hx : x ∈ jetDomain H F V a b)
    (hs : ContMDiffAt 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    ContDiffAt ℝ ∞ (coord (F := F) s a b) (extChartAt 𝓘(ℝ, H) a x) := by
  let c := extChartAt 𝓘(ℝ, H) a
  have ht := c.map_source hx.1
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, H)) (n := ∞) a).contMDiffAt
    (isOpen_extChartAt_target a |>.mem_nhds ht)
  have hg := ((trivializationAt F V b).contMDiffAt_section_iff (n := ∞) (IB := 𝓘(ℝ, H)) hx.2).mp hs
  exact ((show ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, F) ∞ _ (c.symm (c x)) by
    simpa only [c.left_inv hx.1] using hg).comp (c x) hc).contDiffAt

private theorem transfer_jet {s t : ∀ y, V y} {p a b x : M}
    (hp : x ∈ jetDomain H F V p p) (hx : x ∈ jetDomain H F V a b)
    (hs : ContMDiffAt 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (s y)) x)
    (ht : ContMDiffAt 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (t y)) x)
    {k : ℕ} (he : ∀ n ≤ k, iteratedFDeriv ℝ n (coord (F := F) s p p) (extChartAt 𝓘(ℝ, H) p x) =
      iteratedFDeriv ℝ n (coord (F := F) t p p) (extChartAt 𝓘(ℝ, H) p x))
    (n : ℕ) (hn : n ≤ k) :
    iteratedFDeriv ℝ n (coord (F := F) s a b) (extChartAt 𝓘(ℝ, H) a x) =
      iteratedFDeriv ℝ n (coord (F := F) t a b) (extChartAt 𝓘(ℝ, H) a x) := by
  let ca := extChartAt 𝓘(ℝ, H) a
  let cp := extChartAt 𝓘(ℝ, H) p
  let ep := trivializationAt F V p
  let eb := trivializationAt F V b
  let z := ca x
  let B : H → H := cp ∘ ca.symm
  let T (w : H) : F →L[ℝ] F := ep.coordChangeL ℝ eb (ca.symm w)
  have hBz : B z = cp x := congrArg cp (ca.left_inv hx.1)
  have hca : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ ca.symm z :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt
      (isOpen_extChartAt_target a |>.mem_nhds (ca.map_source hx.1))
  have hB : ContDiffAt ℝ ∞ B z := by
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp z ?_ hca
    rw [ca.left_inv hx.1]
    exact contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp.1)
  have hT : ContDiffAt ℝ ∞ T z := by
    apply ContMDiffAt.contDiffAt
    change ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, F →L[ℝ] F) ∞
      ((fun y ↦ (ep.coordChangeL ℝ eb y : F →L[ℝ] F)) ∘ ca.symm) z
    refine ContMDiffAt.comp z ?_ hca
    rw [ca.left_inv hx.1]
    exact contMDiffAt_coordChangeL (e := ep) (e' := eb) hp.2 hx.2
  let S := coord (F := F) s p p ∘ B
  let R := coord (F := F) t p p ∘ B
  have hS₀ : ContDiffAt ℝ ∞ (coord (F := F) s p p) (B z) := hBz ▸ coord_smooth hp hs
  have hR₀ : ContDiffAt ℝ ∞ (coord (F := F) t p p) (B z) := hBz ▸ coord_smooth hp ht
  have hS : ContDiffAt ℝ ∞ S z := hS₀.comp z hB
  have hR : ContDiffAt ℝ ∞ R z := hR₀.comp z hB
  have he' (j : ℕ) (hj : j ≤ k) : iteratedFDeriv ℝ j S z = iteratedFDeriv ℝ j R z :=
    comp_jet hB hB hS₀ hR₀ (fun _ _ ↦ rfl)
      (fun m hm ↦ by rw [hBz]; exact he m hm) j hj
  have e (r : ∀ y, V y) : coord (F := F) r a b =ᶠ[𝓝 z]
      (fun w ↦ T w ((coord (F := F) r p p ∘ B) w)) := by
    have hm := (jetDomain_open (H := H) (F := F) (V := V) p p |>.inter eb.open_baseSet).mem_nhds
      (show x ∈ jetDomain H F V p p ∩ eb.baseSet from ⟨hp, hx.2⟩)
    have hm' : ∀ᶠ w in 𝓝 z, ca.symm w ∈ jetDomain H F V p p ∩ eb.baseSet :=
      hca.continuousAt.tendsto.eventually (by rwa [ca.left_inv hx.1])
    filter_upwards [hm'] with w hw
    change (eb (TotalSpace.mk' F (ca.symm w) (r (ca.symm w)))).2 =
      ep.coordChangeL ℝ eb (ca.symm w)
        (ep (TotalSpace.mk' F (cp.symm (cp (ca.symm w))) (r (cp.symm (cp (ca.symm w)))))).2
    rw [cp.left_inv hw.1.1, ep.coordChangeL_apply eb ⟨hw.1.2, hw.2⟩]
    rw [ep.symm_apply_apply_mk hw.1.2]
  rw [(e s).iteratedFDeriv ℝ n |>.eq_of_nhds, (e t).iteratedFDeriv ℝ n |>.eq_of_nhds]
  let eval (q : (F →L[ℝ] F) × F) := q.1 q.2
  have hEval : ContDiff ℝ ∞ eval := isBoundedBilinearMap_apply.contDiff
  change iteratedFDeriv ℝ n (eval ∘ fun w ↦ (T w, S w)) z =
    iteratedFDeriv ℝ n (eval ∘ fun w ↦ (T w, R w)) z
  apply comp_jet (hT.prodMk hS) (hT.prodMk hR) hEval.contDiffAt hEval.contDiffAt _ _ n hn
  · intro j hj
    rw [iteratedFDeriv_prodMk hT hS (nat_lt_smooth _).le,
      iteratedFDeriv_prodMk hT hR (nat_lt_smooth _).le, he' j hj]
  · have he₀ := congrArg (fun d : JetDerivative H F 0 ↦ d (fun i ↦ Fin.elim0 i))
      (he' 0 (Nat.zero_le _))
    have hval : S z = R z := by simpa only [iteratedFDeriv_zero_apply] using he₀
    intro j hj
    change iteratedFDeriv ℝ j eval (T z, S z) = iteratedFDeriv ℝ j eval (T z, R z)
    rw [hval]

private theorem chart_expansion {k : ℕ} {σ : JetCoordinates H F V k}
    (hσ : IsSmoothJetSection H F V σ) (p : M) :
    ∃ (f : Monomial H F k → M → ℝ) (s : Monomial H F k → ∀ x, V x),
      (∀ i, ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞ (f i) (jetDomain H F V p p)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
        (fun x ↦ TotalSpace.mk' F x (s i x)) (jetDomain H F V p p)) ∧
      ∀ (a b : M) (x : jetDomain H F V a b),
        x.val ∈ jetDomain H F V p p → ∀ m : Fin (k+1),
          σ a b x m = ∑ i, f i x.val • jetProlongation H F V k (s i) a b x m := by
  classical
  let D := jetDomain H F V p p
  let c := extChartAt 𝓘(ℝ, H) p
  let e := trivializationAt F V p
  let ι := Monomial H F k
  choose J hJ hJσ using hσ.2 p p
  let f (i : ι) (x : M) := monoCoeff (c x) (fun m ↦ J m x) i
  let s (i : ι) (x : M) : V x := e.symm x (monoVector i (c x))
  have hc : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ c D :=
    (contMDiffOn_extChartAt (x := p)).mono fun _ h ↦
      (extChartAt_source (I := 𝓘(ℝ, H)) p) ▸ h.1
  have hf (i : ι) : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞ (f i) D := monoCoeff_smooth i hc hJ
  have hvec (i : ι) (x : M) (hx : x ∈ D) :
      (e (TotalSpace.mk' F x (s i x))).2 = monoVector i (c x) := by
    change (e (TotalSpace.mk x (e.symm x (monoVector i (c x))))).2 = _
    rw [e.mk_symm hx.2, e.apply_symm_apply' hx.2]
  have hs (i : ι) : ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (s i y)) D :=
    (e.contMDiffOn_section_iff (jetDomain_open p p) inter_subset_right).2
      (((monoVector_smooth i).contMDiff.comp_contMDiffOn hc).congr fun y hy ↦ hvec i y hy)
  refine ⟨f, s, hf, hs, fun a b x hx m ↦ ?_⟩
  obtain ⟨U, r, hU, hxU, hr, hrep⟩ := hσ.1 x.val
  -- Freeze the coefficient values at the jet base point before differentiating.
  let t (y : M) : V y := ∑ i : ι, f i x.val • s i y
  have hsum (e' : Trivialization F (π F V)) [e'.IsLinear ℝ] {y : M}
      (hy : y ∈ e'.baseSet) :
      (e' (TotalSpace.mk' F y (t y))).2 = ∑ i : ι, f i x.val • (e' (TotalSpace.mk' F y (s i y))).2 := by
    simpa only [map_smul, e'.coe_linearMapAt_of_mem hy] using
      map_sum (e'.linearMapAt ℝ y) (fun i : ι ↦ f i x.val • s i y) Finset.univ
  have ht : ContMDiffAt 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (t y)) x.val := by
    apply (e.contMDiffAt_section_iff hx.2).2
    have hp (i : ι) : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, F) ∞
        (fun y ↦ f i x.val • monoVector i (c y)) x.val := by
      have hconst : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ) ∞ (fun _ : M ↦ f i x.val) x.val :=
        contMDiffAt_const
      exact hconst.smul (((monoVector_smooth i).contMDiff.comp_contMDiffOn hc).contMDiffAt
        ((jetDomain_open p p).mem_nhds hx))
    refine (contMDiffAt_finsetSum (t := Finset.univ) (fun i _ ↦ hp i)).congr_of_eventuallyEq ?_
    filter_upwards [(jetDomain_open p p).mem_nhds hx] with y hy
    rw [hsum e hy.2]
    simp only [hvec _ y hy]
  let z := c x.val
  have hc_inv : ContinuousAt c.symm z := continuousAt_extChartAt_symm' hx.1
  have hnear : ∀ᶠ w in 𝓝 z, c.symm w ∈ U ∩ D := by
    apply hc_inv.tendsto.eventually
    rw [c.left_inv hx.1]
    exact (hU.inter (jetDomain_open p p)).mem_nhds ⟨hxU, hx⟩
  have hr' : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (coord (F := F) r p p) w := by
    filter_upwards [hnear, (isOpen_extChartAt_target p).mem_nhds (c.map_source hx.1)] with w hw hwt
    have hh := coord_smooth hw.2 ((hr _ hw.1).contMDiffAt (hU.mem_nhds hw.1))
    rw [c.right_inv hwt] at hh
    exact hh
  have hpoly : coord (F := F) t p p =ᶠ[𝓝 z] (fun w ↦
      ∑ n ∈ Finset.range (k+1), ((n.factorial : ℝ)⁻¹) •
        iteratedFDeriv ℝ n (coord (F := F) r p p) z (fun _ ↦ w - z)) := by
    filter_upwards [hnear, (isOpen_extChartAt_target p).mem_nhds (c.map_source hx.1)] with w hw hwt
    change (e (TotalSpace.mk' F (c.symm w) (t (c.symm w)))).2 = _
    rw [hsum e hw.2.2]
    simp only [hvec _ (c.symm w) hw.2, c.right_inv hwt]
    change (∑ i : ι, monoCoeff z (fun m ↦ J m x.val) i • monoVector i w) = _
    rw [mono_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hJσ q ⟨x.val,hx⟩, hrep p p hx q]
    rfl
  have hlocal (n : ℕ) (hn : n ≤ k) :
      iteratedFDeriv ℝ n (coord (F := F) r p p) z =
      iteratedFDeriv ℝ n (coord (F := F) t p p) z := by
    rw [(hpoly.iteratedFDeriv ℝ n).eq_of_nhds, taylor_polynomial_jet hr' hn]
  rw [hrep a b x.property m]
  change iteratedFDeriv ℝ m.val (coord (F := F) r a b) (extChartAt 𝓘(ℝ, H) a x.val) = _
  rw [transfer_jet hx x.property ((hr _ hxU).contMDiffAt (hU.mem_nhds hxU)) ht hlocal m.val (Nat.le_of_lt_succ m.isLt)]
  let ca := extChartAt 𝓘(ℝ, H) a
  let eb := trivializationAt F V b
  have heq : coord (F := F) t a b =ᶠ[𝓝 (ca x.val)]
      (fun w ↦ ∑ i : ι, f i x.val • coord (F := F) (s i) a b w) := by
    have hcont := continuousAt_extChartAt_symm' (I := 𝓘(ℝ, H)) x.property.1
    have he : ∀ᶠ w in 𝓝 (ca x.val), ca.symm w ∈ eb.baseSet :=
      hcont.tendsto.eventually (by rw [ca.left_inv x.property.1]; exact eb.open_baseSet.mem_nhds x.property.2)
    exact he.mono fun _ hy ↦ hsum eb hy
  have hi (i : ι) : ContDiffAt ℝ m.val (coord (F := F) (s i) a b) (ca x.val) :=
    (coord_smooth x.property ((hs i x.val hx).contMDiffAt
      ((jetDomain_open p p).mem_nhds hx))).of_le (nat_lt_smooth _).le
  rw [(heq.iteratedFDeriv ℝ m.val).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (fun i _ ↦ (hi i).const_smul _)]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedFDeriv_const_smul_apply' (hi i)

private noncomputable def patch {A : M → Type*} {C : Type} {U : M → Set M} {K : Set M}
    (L : ColoredCover C U K) (f : L.ι → ∀ x, A x) (z : ∀ x, A x) (c : C) (x : M) : A x := by
  classical
  exact if h : ∃ j, L.color j = c ∧ x ∈ L.opens j then f h.choose x else z x

private theorem patch_eq {A : M → Type*} {C : Type} {U : M → Set M} {K : Set M}
    (L : ColoredCover C U K) (f : L.ι → ∀ x, A x) (z : ∀ x, A x)
    {c : C} {j : L.ι} (hj : L.color j = c) {x : M} (hx : x ∈ L.opens j) :
    patch L f z c x = f j x := by
  classical
  have h : ∃ i, L.color i = c ∧ x ∈ L.opens i := ⟨j, hj, hx⟩
  have he : h.choose = j := by
    by_contra hn
    exact (Set.disjoint_left.1 (L.disjoint _ _ hn (h.choose_spec.1.trans hj.symm)))
      h.choose_spec.2 hx
  rw [patch, dif_pos h, he]

private theorem assemble {k : ℕ} {σ : JetCoordinates H F V k}
    (hσ : IsSmoothJetSection H F V σ) :
    ∃ (N : ℕ) (f : Fin N → C^∞⟮𝓘(ℝ, H), M; 𝓘(ℝ), ℝ⟯)
      (s : Fin N → Cₛ^∞⟮𝓘(ℝ, H); F, V⟯),
      ∀ (a b : M) (x : jetDomain H F V a b) (m : Fin (k + 1)),
        σ a b x m = ∑ i : Fin N, f i x.val • jetProlongation H F V k (s i) a b x m := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let C := Fin 3 × Fin (finrank ℝ H + 2)
  let U (x : M) := jetDomain H F V x x
  obtain ⟨L⟩ : Nonempty (ColoredCover C U univ) := colored_cover (H := H) U
    (fun x ↦ jetDomain_open x x) (fun x ↦ ⟨mem_extChartAt_source x, mem_baseSet_trivializationAt F V x⟩)
  let D (c : C) := ⋃ j : {j : L.ι // L.color j = c}, L.opens j
  have hD (c : C) : IsOpen (D c) := isOpen_iUnion fun j ↦ L.isOpen j
  have hDc : (univ : Set M) ⊆ ⋃ c, D c := fun x hx ↦ by
    obtain ⟨j, hj⟩ := L.covers x hx
    exact mem_iUnion.2 ⟨L.color j, mem_iUnion.2 ⟨⟨j, rfl⟩, hj⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, H)) isClosed_univ D hD hDc
  have hex (c : C) := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) 𝓘(ℝ, H) (hD c).isClosed_compl (isClosed_tsupport (ρ c : M → ℝ))
    (Set.disjoint_left.2 fun {_} hx hy ↦ hx (hρ c hy))
  choose η hη₀ hη₁ _ using hex
  have hη (c : C) : tsupport (η c : M → ℝ) ⊆ D c := by
    intro x hx
    by_contra h
    have hz := (hη₀ c).filter_mono (nhds_le_nhdsSet (show x ∈ (D c)ᶜ from h))
    exact (mem_closure_iff_frequently.mp hx) (hz.mono fun _ hz ↦
      Function.notMem_support.2 hz)
  choose f s hf hs hsum using fun j : L.ι ↦ chart_expansion hσ (L.center j)
  let ι := Monomial H F k
  let fc (c : C) (i : ι) : M → ℝ := patch L (fun j ↦ f j i) 0 c
  let sc (c : C) (i : ι) : ∀ x, V x := patch L (fun j ↦ s j i) 0 c
  have hfc (c : C) (i : ι) : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ) ∞ (fc c i) (D c) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have he : fc c i =ᶠ[𝓝 x] f j i := by
      filter_upwards [(L.isOpen j).mem_nhds hj] with y hy
      exact patch_eq L _ _ j.property hy
    exact ((((hf j i) x (L.subordinate j hj)).contMDiffAt
      ((jetDomain_open _ _).mem_nhds (L.subordinate j hj))).congr_of_eventuallyEq
      he).contMDiffWithinAt
  have hsc (c : C) (i : ι) : ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F x (sc c i x)) (D c) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    have he : ∀ᶠ y in 𝓝 x, sc c i y = s j i y := by
      filter_upwards [(L.isOpen j).mem_nhds hj] with y hy
      exact patch_eq L _ _ j.property hy
    have he₂ : (fun y ↦ TotalSpace.mk' F y (sc c i y)) =ᶠ[𝓝 x]
        (fun y ↦ TotalSpace.mk' F y (s j i y)) :=
      he.mono fun y h ↦ congrArg (TotalSpace.mk' F y) h
    exact ((((hs j i) x (L.subordinate j hj)).contMDiffAt
      ((jetDomain_open _ _).mem_nhds (L.subordinate j hj))).congr_of_eventuallyEq
      he₂).contMDiffWithinAt
  let f' (ci : C × ι) : C^∞⟮𝓘(ℝ, H), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ ρ ci.1 x • fc ci.1 ci.2 x, ρ.contMDiff_smul fun x hx ↦
      hfc ci.1 ci.2 x (hρ ci.1 hx) |>.contMDiffAt ((hD ci.1).mem_nhds (hρ ci.1 hx))⟩
  let s' (ci : C × ι) : Cₛ^∞⟮𝓘(ℝ, H); F, V⟯ :=
    ⟨fun x ↦ η ci.1 x • sc ci.1 ci.2 x,
      (η ci.1).contMDiff.contMDiffOn.smul_section_of_tsupport
        (hD ci.1) (hη ci.1) (hsc ci.1 ci.2)⟩
  let e := Fintype.equivFin (C × ι)
  refine ⟨_, f' ∘ e.symm, s' ∘ e.symm, fun a b x m ↦ ?_⟩
  let G (ci : C × ι) := f' ci x.val • jetProlongation H F V k (s' ci) a b x m
  change σ a b x m = ∑ i, G (e.symm i)
  rw [Equiv.sum_comp e.symm G, Fintype.sum_prod_type]
  change σ a b x m = ∑ c : C, ∑ i : ι,
    f' (c, i) x.val • jetProlongation H F V k (s' (c, i)) a b x m
  have hlocal (c : C) :
      (∑ i : ι, f' (c, i) x.val • jetProlongation H F V k (s' (c, i)) a b x m) =
        ρ c x.val • σ a b x m := by
    by_cases h : ρ c x.val = 0
    · simp [f', h]
    · have hx : x.val ∈ tsupport (ρ c : M → ℝ) := subset_closure h
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hρ c hx)
      rw [hsum j a b x (L.subordinate j hj) m, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : fc c i x.val = f j i x.val := patch_eq L _ _ j.property hj
      have he' : ∀ᶠ y in 𝓝 x.val, s' (c, i) y = s j i y := by
        filter_upwards [(hη₁ c).filter_mono (nhds_le_nhdsSet hx), (L.isOpen j).mem_nhds hj] with y hy hjy
        change η c y • sc c i y = s j i y
        rw [hy, one_smul]
        exact patch_eq L _ _ j.property hjy
      rw [jet_germ he' m]
      change (ρ c x.val • fc c i x.val) • _ = ρ c x.val • (f j i x.val • _)
      rw [he, smul_assoc]
  simp_rw [hlocal]
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ _), one_smul]

end OMA.JetProof

theorem OMA.solution : type_of% @OMA.S_mo_323552.main := by
  intro H M F _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ k σ hσ
  exact OMA.JetProof.assemble hσ
