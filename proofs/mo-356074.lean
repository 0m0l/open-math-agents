import OMAStatements.S_mo_356074
open OMA.S_mo_356074
open Set Filter Function Topology Manifold TopologicalSpace
open scoped ContDiff
noncomputable section

open scoped Laplacian ContDiff

private theorem euclidOp (n : ℕ) : LocalOp n (Rn n) (fun u => Δ u) := by
  have twice : ∀ u : Rn n → ℝ, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u → ContDiff ℝ 2 u := by
    intro u hu
    simpa using (contDiff_infty.mp hu.contDiff 2)
  constructor
  · intro u hu
    apply ContDiff.contMDiff
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply ContDiff.sum
    intro i _
    simp only [iteratedFDeriv_two_apply]
    have h₁ := (contDiff_infty_iff_fderiv.mp hu.contDiff).2
    have h₂ := (contDiff_infty_iff_fderiv.mp h₁).2
    exact (h₂.clm_apply contDiff_const).clm_apply contDiff_const
  · intro u v hu hv
    funext x
    exact (twice u hu).contDiffAt.laplacian_add (twice v hv).contDiffAt
  · intro a u hu
    funext x
    exact InnerProductSpace.laplacian_smul a (twice u hu).contDiffAt
  · intro u v x h
    exact (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds

open scoped ContDiff Manifold
open TopologicalSpace

/-- A coordinate multiplied by each bump suffices: some bump is one near every point. -/
private theorem getFamily (n : ℕ) (hn : 0 < n) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Rn n) M] [IsManifold 𝓘(ℝ, Rn n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [SecondCountableTopology M] :
    ∃ (ι : Type) (_ : Countable ι) (g : ι → M → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (g i)) ∧
      (∀ i, HasCompactSupport (g i)) ∧ LocallyFinite (fun i => support (g i)) ∧
      ∀ U : Set M, IsOpen U → U.Nonempty →
        ∃ (x y : M) (i : ι), x ∈ U ∧ y ∈ U ∧ g i x ≠ g i y := by
  classical
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, Rn n)
    isClosed_univ (fun (x : M) _ => univ_mem)
  let := f.locallyFinite.encodable (fun i => (f i).nonempty_support)
  let j : Fin n := ⟨0, hn⟩
  let L : Rn n →L[ℝ] ℝ := EuclideanSpace.proj j
  have ho : IsOpenMap L := L.isOpenMap (by
    intro a
    refine ⟨EuclideanSpace.single j a, ?_⟩
    change (EuclideanSpace.single j a) j = a
    simp [EuclideanSpace.single])
  let g : ι → M → ℝ := fun i x => L (f i x • extChartAt 𝓘(ℝ, Rn n) (f.c i) x)
  have hs : ∀ i, support (g i) ⊆ support (f i) := by
    intro i x hx he
    apply hx
    change f i x = 0 at he
    simp only [g, he, zero_smul, map_zero]
  refine ⟨ι, inferInstance, g, ?_, fun i => (f i).hasCompactSupport.mono (hs i),
    f.locallyFinite.subset hs, ?_⟩
  · intro i
    exact L.contMDiff.comp ((f i).contMDiff_smul contMDiffOn_extChartAt)
  · rintro U hU ⟨x, hx⟩
    let i := f.ind x (mem_univ x)
    let e := chartAt (Rn n) (f.c i)
    have he : x ∈ e.source := f.mem_chartAt_ind_source x (mem_univ x)
    have hV : U ∩ {y | f i y = 1} ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds hx) (f.eventuallyEq_one x (mem_univ x))
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.image_mem_nhds (e.image_mem_nhds he hV))
    obtain ⟨c, hc, hcb⟩ := exists_between hab.2
    obtain ⟨_, ⟨y, ⟨hy, hfy⟩, rfl⟩, rfl⟩ := hsub ⟨hab.1.trans hc, hcb⟩
    refine ⟨x, y, i, hx, hy, ?_⟩
    have hfx : f i x = 1 := f.apply_ind x (mem_univ x)
    change f i y = 1 at hfy
    simp only [g, hfx, hfy, one_smul]
    exact hc.ne

open Polynomial TopologicalSpace in
private theorem genericParam {M ι : Type} [TopologicalSpace M] [SecondCountableTopology M]
    [Countable ι] (u : M → ℝ) (g : ι → M → ℝ) (e : ι → ℕ) (he : Injective e)
    (hf : ∀ x, {i | g i x ≠ 0}.Finite)
    (hs : ∀ U : Set M, IsOpen U → U.Nonempty →
      ∃ (x y : M) (i : ι), x ∈ U ∧ y ∈ U ∧ g i x ≠ g i y) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ U : Set M, IsOpen U → U.Nonempty →
      ∀ c : ℝ, ¬ ∀ x ∈ U, u x + (∑ᶠ i, t ^ (e i + 1) * g i x) = c := by
  classical
  let p : M → ℝ[X] := fun x =>
    C (u x) + ∑ i ∈ (hf x).toFinset, C (g i x) * X ^ (e i + 1)
  have coeff_p (x : M) (i : ι) : (p x).coeff (e i + 1) = g i x := by
    simp only [p, coeff_add, coeff_C, Nat.add_one_ne_zero, if_false, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact if_neg (fun h => hji (he (Nat.add_right_cancel h).symm))
    · intro hi
      have hzero : g i x = 0 := by simpa using hi
      simp [hzero]
  have eval_p (x : M) (t : ℝ) :
      (p x).eval t = u x + (∑ᶠ i, t ^ (e i + 1) * g i x) := by
    rw [finsum_eq_sum_of_support_subset _ (s := (hf x).toFinset)]
    · simp only [p, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
      exact congrArg (u x + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    · intro i hi
      change t ^ (e i + 1) * g i x ≠ 0 at hi
      exact (hf x).mem_toFinset.mpr (right_ne_zero_of_mul hi)
  obtain ⟨b, hb, hb₀, hbasis⟩ := TopologicalSpace.exists_countable_basis M
  let bad (V : Set M) : Set ℝ := {t | ∃ c : ℝ, ∀ x ∈ V, (p x).eval t = c}
  have hbad : (⋃ V ∈ b, bad V).Countable := by
    refine hb.biUnion fun V hV => ?_
    have hne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro hv
      exact hb₀ (hv ▸ hV))
    obtain ⟨x, y, i, hx, hy, hxy⟩ := hs V (hbasis.isOpen hV) hne
    have hp : p x - p y ≠ 0 := by
      intro h
      exact hxy (by rw [← coeff_p x i, ← coeff_p y i, sub_eq_zero.mp h])
    refine (p x - p y).roots.toFinset.finite_toSet.countable.mono ?_
    rintro t ⟨c, hc⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    rw [Polynomial.IsRoot.def, eval_sub, hc x hx, hc y hy, sub_self]
  have hn : ¬ Ioo (0 : ℝ) 1 ⊆ ⋃ V ∈ b, bad V := by
    intro h
    exact (not_le_of_gt zero_lt_one) (Cardinal.Real.Ioo_countable_iff.mp (hbad.mono h))
  obtain ⟨t, ht, ht'⟩ := Set.not_subset.mp hn
  refine ⟨t, ht, ?_⟩
  rintro U hU ⟨x, hx⟩ c hc
  obtain ⟨V, hV, _, hsub⟩ := hbasis.exists_subset_of_mem_open hx hU
  apply ht'
  refine Set.mem_biUnion hV ⟨c, ?_⟩
  intro y hy
  exact (eval_p y t).trans (hc y (hsub hy))


section
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Rn n) M]
  {L : (M → ℝ) → M → ℝ}

private theorem zeroOp (h : LocalOp n M L) : L 0 = 0 := by
  simpa using h.smul 0 (0 : M → ℝ) contMDiff_const

private theorem scaleOne (h : LocalOp n M L) (f u B g : M → ℝ)
    (hf : Continuous f) (hu : Continuous u) (hB : Continuous B)
    (hn : ∀ x, u x < 0) (hp : ∀ x, 0 < B x)
    (hg : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ g) (hk : HasCompactSupport g)
    (w : ℝ) (hw : 0 < w) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, (a • g) x ≤ w * (-u x) ∧
      -(w * B x) ≤ L (a • g) x + f x * (a • g) x := by
  let R := fun x => max (g x / (-u x)) (-(L g x + f x * g x) / B x)
  have hR : Continuous R :=
    (hg.continuous.div hu.neg (fun x => (neg_pos.mpr (hn x)).ne')).max
      ((((h.smooth g hg).continuous.add (hf.mul hg.continuous)).neg).div hB
        (fun x => (hp x).ne'))
  obtain ⟨b, hb⟩ := (show IsCompact (tsupport g) from hk).bddAbove_image hR.continuousOn
  let d := max b 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a := w / d
  have ha : 0 < a := div_pos hw hd
  have had : a * d = w := div_mul_cancel₀ w hd.ne'
  refine ⟨a, ha, fun x => ?_⟩
  have hx : R x ≤ d := by
    by_cases hx : x ∈ tsupport g
    · exact le_trans (hb (mem_image_of_mem R hx)) (le_max_left _ _)
    · have he : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      simpa [R, he.eq_of_nhds, h.germ _ _ _ he, zeroOp h] using hd.le
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hx
  have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (neg_pos.mpr (hn x))).mp h₁) ha.le
  have h₄ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp x)).mp h₂) ha.le
  rw [← mul_assoc, had] at h₃ h₄
  rw [h.smul a g hg]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨h₃, by linarith⟩

private theorem sumOp (h : LocalOp n M L) {ι : Type} (g : ι → M → ℝ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (g i)) (s : Finset ι) :
    L (∑ i ∈ s, g i) = ∑ i ∈ s, L (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeroOp h]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add _ _ (hg i)
      (contMDiff_finsetSum' fun j _ => hg j), ih]

private theorem weightBound {ι : Type} (e : ι → ℕ) (he : Injective e) (s : Finset ι) :
    (∑ i ∈ s, (1 / 2 : ℝ) ^ e i / 4) ≤ 1 / 2 := by
  classical
  have h := summable_geometric_two.sum_le_tsum (s.image e) (fun i _ => by positivity)
  rw [tsum_geometric_two, Finset.sum_image he.injOn] at h
  rw [← Finset.sum_div]
  linarith

private theorem localSum {ι : Type} (g : ι → M → ℝ)
    (hl : LocallyFinite (fun i => support (g i))) (x : M) :
    ∃ s : Finset ι, (fun y => ∑ᶠ i, g i y) =ᶠ[𝓝 x] ∑ i ∈ s, g i := by
  classical
  obtain ⟨V, hV, hv⟩ := hl x
  refine ⟨hv.toFinset, ?_⟩
  filter_upwards [hV] with y hy
  rw [Finset.sum_apply]
  exact finsum_eq_sum_of_support_subset _ fun i hi => hv.mem_toFinset.mpr ⟨y, hi, hy⟩

private theorem perturb {ι : Type} (h : LocalOp n M L) (f u B : M → ℝ)
    (hu : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ u)
    (hdata : ∀ x, u x < 0 ∧ 0 < B x ∧ -f x * u x + B x = L u x)
    (g : ι → M → ℝ) (hg : ∀ i, ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (g i))
    (hl : LocallyFinite (fun i => support (g i))) (e : ι → ℕ) (he : Injective e)
    (hb : ∀ i x, g i x ≤ (1 / 2 : ℝ) ^ e i / 4 * (-u x) ∧
      -((1 / 2 : ℝ) ^ e i / 4 * B x) ≤ L (g i) x + f x * g i x)
    (x : M) : let v := u + (fun y => ∑ᶠ i, g i y)
              v x < 0 ∧ 0 < L v x + f x * v x := by
  classical
  intro v
  obtain ⟨s, hs⟩ := localSum g hl x
  have hv : v =ᶠ[𝓝 x] u + ∑ i ∈ s, g i := EventuallyEq.rfl.add hs
  rw [h.germ _ _ _ hv, hv.eq_of_nhds, h.add _ _ hu (contMDiff_finsetSum' fun i _ => hg i),
    sumOp h g hg]
  simp only [Pi.add_apply, Finset.sum_apply]
  obtain ⟨hx, hB, heq⟩ := hdata x
  have A := Finset.sum_le_sum (s := s) (fun i _ => (hb i x).1)
  have D := Finset.sum_le_sum (s := s) (fun i _ => (hb i x).2)
  rw [← Finset.sum_mul] at A
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at D
  have A' := mul_le_mul_of_nonneg_right (weightBound e he s) (neg_pos.mpr hx).le
  have D' := mul_le_mul_of_nonneg_right (weightBound e he s) hB.le
  constructor
  · linarith only [A, A', hx]
  · linarith only [D, D', heq, hB]

private theorem solveAll (n : ℕ) (hn : 0 < n) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Rn n) M] [IsManifold 𝓘(ℝ, Rn n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (L : (M → ℝ) → M → ℝ) (h : LocalOp n M L) :
    NoForcing n M L := by
  classical
  rintro f u B hf ⟨z, _⟩ ⟨hu, hB, hd⟩
  refine ⟨⟨{z}, ⟨z, rfl⟩, u z, by simp⟩, ?_⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (Rn n) M
  obtain ⟨ι, hc, g, hg, hk, hl, hs⟩ := getFamily n hn M
  let := Encodable.ofCountable ι
  let e : ι → ℕ := Encodable.encode
  have he : Injective e := Encodable.encode_injective
  let w := fun i => (1 / 2 : ℝ) ^ e i / 4
  have hw (i) : 0 < w i := by unfold w; positivity
  choose a ha hbound using fun i => scaleOne h f u B (g i) hf.continuous hu.continuous
    hB.continuous (fun x => (hd x).1) (fun x => (hd x).2.1) (hg i) (hk i) (w i) (hw i)
  let k := fun i => a i • g i
  have hks (i) : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (k i) :=
    contMDiff_const.mul (hg i)
  have hkl : LocallyFinite (fun i => support (k i)) := by
    refine hl.subset fun i x hx hx' => hx ?_
    change g i x = 0 at hx'
    simp [k, hx']
  obtain ⟨t, ht, htgood⟩ := genericParam u k e he hkl.point_finite (by
    intro U ho hne
    obtain ⟨x, y, i, hx, hy, hxy⟩ := hs U ho hne
    exact ⟨x, y, i, hx, hy, fun heq => hxy (mul_left_cancel₀ (ha i).ne' heq)⟩)
  let b := fun i => t ^ (e i + 1)
  let r := fun i => b i • k i
  have hrs (i) : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ (r i) :=
    contMDiff_const.mul (hks i)
  have hrl : LocallyFinite (fun i => support (r i)) := by
    refine hkl.subset fun i x hx hx' => hx ?_
    change k i x = 0 at hx'
    simp [r, hx']
  have hr (i x) : r i x ≤ w i * (-u x) ∧
      -(w i * B x) ≤ L (r i) x + f x * r i x := by
    have h0 : 0 ≤ b i := pow_nonneg ht.1.le _
    have h1 : b i ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have hu' := mul_nonneg (hw i).le (neg_pos.mpr (hd x).1).le
    have hB' := mul_nonneg (hw i).le (hd x).2.1.le
    obtain ⟨h₁, h₂⟩ := hbound i x
    change k i x ≤ _ at h₁
    change _ ≤ L (k i) x + f x * k i x at h₂
    unfold r
    rw [h.smul _ _ (hks i)]
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · exact (mul_le_mul_of_nonneg_left h₁ h0).trans (mul_le_of_le_one_left hu' h1)
    · linarith only [mul_le_mul_of_nonneg_left h₂ h0, mul_le_of_le_one_left hB' h1]
  let v := u + (fun x => ∑ᶠ i, r i x)
  have hv : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ) ∞ v := hu.add (contMDiff_finsum hrs hrl)
  refine ⟨v, L v + f * v, ⟨hv, (h.smooth v hv).add (hf.mul hv), ?_⟩, htgood⟩
  intro x
  have H := perturb h f u B hu hd r hrs hrl e he hr x
  exact ⟨H.1, H.2, by simp only [Pi.add_apply, Pi.mul_apply]; ring⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_356074.main := by
  constructor
  · exact fun n hn => solveAll n hn (Rn n) _ (euclidOp n)
  · intro n hn M _ _ _ _ _ L h
    exact solveAll n hn M L h
