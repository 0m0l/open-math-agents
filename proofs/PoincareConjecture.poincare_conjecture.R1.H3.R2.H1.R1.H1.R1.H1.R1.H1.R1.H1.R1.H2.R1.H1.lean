import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! A locally finite cover by small piecewise affine tetrahedra.
The exhaustion argument adapts Mathlib's Topology/Compactness/Paracompact.lean,
copyright (c) 2021 Yury Kudryashov, authors Reid Barton and Yury Kudryashov, Apache 2.0. -/

open Set Filter Topology Metric

namespace ChartApprox

variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

private def Cell (s : Set A) := IsCompact s ∧
  ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), s = {y | ∀ j, l j y ≤ c j}

private def Pieces (f : A → B) (s : Set A) (x : A) :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, Cell (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

variable [FiniteDimensional ℝ A]

private theorem refineCell {s : Set A} {t : Set B} (hs : Cell s) (ht : Cell t)
    (F : A →ᵃ[ℝ] B) : Cell (s ∩ F ⁻¹' t) := by
  refine ⟨hs.1.inter_right (ht.1.isClosed.preimage F.continuous_of_finiteDimensional), ?_⟩
  obtain ⟨m, l, c, h⟩ := hs.2
  obtain ⟨n, k, d, h'⟩ := ht.2
  let e := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
  refine ⟨_, (Sum.elim l (fun j => (k j).comp F.linear)) ∘ e,
    (Sum.elim c (fun j => d j - k j (F 0))) ∘ e, ?_⟩
  ext y
  rw [h, h']
  have hF : F y = F.linear y + F 0 := congrFun F.decomp y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply, hF, map_add]
  constructor
  · rintro ⟨hl, hk⟩ i
    cases e i with
    | inl j => exact hl j
    | inr j => exact le_sub_iff_add_le.mpr (hk j)
  · intro hboth
    constructor
    · intro j
      simpa using hboth (e.symm (.inl j))
    · intro j
      apply le_sub_iff_add_le.mp
      simpa using hboth (e.symm (.inr j))

-- Refine each affine piece by pulling back the cells of the transition map.
private theorem compose {s : Set A} {t : Set B} {x : A} {f : A → B} {g : B → D}
    (hf : Pieces f s x) (hg : Pieces g t (f x)) (hc : ContinuousWithinAt f s x)
    (ht : t ∈ 𝓝 (f x)) : Pieces (g ∘ f) s x := by
  obtain ⟨m, C, F, hC, hU⟩ := hf
  obtain ⟨n, K, G, hK, hV⟩ := hg
  rw [nhdsWithin_eq_nhds.mpr ht] at hV
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_, fun i => C (e.symm i).1 ∩ F (e.symm i).1 ⁻¹' K (e.symm i).2,
    fun i => (G (e.symm i).2).comp (F (e.symm i).1), ?_, ?_⟩
  · intro i
    refine ⟨refineCell (hC _).1 (hK _).1 _, inter_subset_left.trans (hC _).2.1, ?_⟩
    intro y hy
    rw [Function.comp_apply, (hC _).2.2 hy.1]
    exact (hK _).2.2 hy.2
  · apply mem_of_superset (inter_mem hU (hc.preimage_mem_nhdsWithin hV))
    rintro y ⟨hy, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (show f y ∈ ⋃ j, K j from hz)
    refine mem_iUnion.mpr ⟨e (i, j), ?_⟩
    simpa only [e.symm_apply_apply, mem_inter_iff, mem_preimage, ← (hC i).2.2 hi] using
      And.intro hi hj

private abbrev V := Fin 4 → ℝ
private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Δ := stdSimplex ℝ (Fin 4)

private theorem simplexCell : Cell Δ := by
  let p : Fin 4 → V →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let L := ∑ i, p i
  have hL (x : V) : L x = ∑ i, x i := by simp [L, p, LinearMap.sum_apply]
  let e := (Fintype.equivFin (Fin 4 ⊕ Bool)).symm
  let l : Fin 4 ⊕ Bool → V →ₗ[ℝ] ℝ := Sum.elim (fun i => -p i) (fun b => if b then L else -L)
  let c : Fin 4 ⊕ Bool → ℝ := Sum.elim (fun _ => 0) (fun b => if b then 1 else -1)
  refine ⟨isCompact_stdSimplex _ _, _, l ∘ e, c ∘ e, ?_⟩
  ext x
  constructor
  · intro hx i
    simp only [Function.comp_apply]
    cases e i with
    | inl j => simpa [l, c, p] using hx.1 j
    | inr b => cases b <;> simp [l, c, hL, hx.2]
  · intro h
    refine ⟨fun i => ?_, le_antisymm ?_ ?_⟩
    · simpa [l, c, p] using h (e.symm (.inl i))
    · simpa [l, c, hL] using h (e.symm (.inr true))
    · simpa [l, c, hL] using h (e.symm (.inr false))

-- Drop the first barycentric coordinate and center the tetrahedron at zero.
private theorem model : ∃ F : V →ᵃ[ℝ] E, InjOn F Δ ∧ F '' Δ ∈ 𝓝 (0 : E) := by
  let u := EuclideanSpace.equiv (Fin 3) ℝ
  let p : V →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => LinearMap.proj i.succ
  let F := (u.symm.toLinearEquiv.toLinearMap.comp p).toAffineMap -
    AffineMap.const ℝ V (u.symm fun _ => (1 / 4 : ℝ))
  have hF (x : V) (i : Fin 3) : u (F x) i = x i.succ - 1 / 4 := by
    change u (u.symm (p x) - u.symm _) i = _
    rw [map_sub, u.apply_symm_apply, u.apply_symm_apply]
    rfl
  refine ⟨F, ?_, ?_⟩
  · intro x hx y hy h
    have hs (i : Fin 3) : x i.succ = y i.succ := by
      exact sub_left_inj.mp (by rw [← hF, ← hF, h])
    funext i
    refine Fin.cases ?_ hs i
    have hsum := hx.2.trans hy.2.symm
    rw [Fin.sum_univ_succ x, Fin.sum_univ_succ y, Finset.sum_congr rfl (fun j _ => hs j)] at hsum
    exact add_right_cancel hsum
  · refine mem_of_superset (ball_mem_nhds _ (show (0 : ℝ) < 1/16 by norm_num)) ?_
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    let z : Fin 3 → ℝ := fun i => u y i + 1/4
    have hz (i : Fin 3) : 0 ≤ z i ∧ z i ≤ 1/3 := by
      have h : |u y i| < 1/16 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le y i).trans_lt hy
      obtain ⟨h₁, h₂⟩ := abs_lt.mp h
      unfold z
      constructor <;> linarith
    let x : V := Fin.cons (1 - ∑ i, z i) z
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => by simpa [x] using (hz j).1) i
      simp only [x, Fin.cons_zero, sub_nonneg]
      exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hz j).2)).trans (by norm_num)
    · simp [x, Fin.sum_univ_succ]
    · apply u.injective
      funext i
      rw [hF]
      simp [x, z]

private theorem small (y : E) {U : Set E} (hU : U ∈ 𝓝 y) :
    ∃ F : V →ᵃ[ℝ] E, InjOn F Δ ∧ F '' Δ ∈ 𝓝 y ∧ F '' Δ ⊆ U := by
  obtain ⟨F, hi, hn⟩ := model
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨C, hC⟩ := (simplexCell.1.image F.continuous_of_finiteDimensional).isBounded.exists_norm_le
  let t := r / (|C| + 1)
  have ht : 0 < t := by unfold t; positivity
  let G := AffineMap.const ℝ V y + t • F
  have hG (x : V) : G x = y + t • F x := rfl
  refine ⟨G, fun x hx z hz he => hi hx hz (smul_right_injective E ht.ne' (add_left_cancel he)), ?_, ?_⟩
  · have hc : Continuous (fun z : E => t⁻¹ • (z - y)) := by fun_prop
    have hpre : (fun z : E => t⁻¹ • (z - y)) ⁻¹' (F '' Δ) ∈ 𝓝 y :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hn)
    apply mem_of_superset hpre
    rintro z ⟨x, hx, h⟩
    exact ⟨x, hx, by rw [hG, h, smul_inv_smul₀ ht.ne', add_sub_cancel]⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply hball
    rw [mem_ball, hG, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h : ‖F x‖ < |C| + 1 := (hC _ (mem_image_of_mem _ hx)).trans_lt (by linarith [le_abs_self C])
    exact (mul_lt_mul_of_pos_left h ht).trans_eq (div_mul_cancel₀ _ (by positivity))

-- Compact exhaustion argument adapted from Mathlib's
-- refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set (Apache 2.0).
private theorem cover {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (P : (V → M) → Prop)
    (h : ∀ x : M, ∀ U ∈ 𝓝 x, ∃ f, P f ∧ f '' Δ ∈ 𝓝 x ∧ f '' Δ ⊆ U) :
    ∃ (ι : Type) (γ : ι → V → M), (∀ i, P (γ i)) ∧ LocallyFinite (fun i => γ i '' Δ) ∧
      (⋃ i, interior (γ i '' Δ)) = univ := by
  classical
  let K' := CompactExhaustion.choice M
  let K := K'.shiftr.shiftr
  let L := fun n => K (n+2) \ interior (K (n+1))
  have hcov (x : M) : x ∈ L (K'.find x) := by
    simpa only [K'.find_shiftr] using
      sdiff_subset_sdiff_right interior_subset (K'.shiftr.mem_sdiff_shiftr_find x)
  have hn (n : ℕ) (x : L n) : (K n)ᶜ ∈ 𝓝 (x : M) :=
    (K.isClosed n).compl_mem_nhds fun hx => x.2.2 (K.subset_interior_succ _ hx)
  choose f hp hf hs using fun n (x : L n) => h x _ (hn n x)
  choose T hT using fun n => ((K.isCompact (n+2)).diff (isOpen_interior (s := K (n+1)))).elim_nhds_subcover'
    (fun x hx => interior (f n ⟨x,hx⟩ '' Δ)) (fun x hx => interior_mem_nhds.mpr (hf n ⟨x,hx⟩))
  let I := Σ n, ↥(T n)
  refine ⟨I, fun a => f a.1 a.2, fun a => hp _ _, ?_, ?_⟩
  · intro x
    refine ⟨interior (K (K'.find x + 3)), isOpen_interior.mem_nhds (K.subset_interior_succ _ (hcov x).1), ?_⟩
    have hfin : (⋃ k ≤ K'.find x + 2, range (Sigma.mk k) : Set I).Finite :=
      (finite_le_nat _).biUnion fun k _ => finite_range _
    apply hfin.subset
    rintro ⟨k, c⟩ ⟨z, hz, hz'⟩
    refine mem_iUnion₂.mpr ⟨k, ?_, c, rfl⟩
    by_contra! hlt
    exact hs k c hz (K.subset hlt (interior_subset hz'))
  · apply univ_subset_iff.mp
    intro x _
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hT _ (hcov x))
    exact mem_iUnion.mpr ⟨⟨_, c, hc⟩, hx⟩

end ChartApprox

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
  intro E V Δ PA pl FE M _ _ _ a ha N hN
  let _ : ChartedSpace E M := a
  let _ := ChartedSpace.locallyCompactSpace E M
  apply ChartApprox.cover (fun f => FE a f ∧ (∃ e ∈ a.atlas, f '' Δ ⊆ e.source) ∧ ∃ y, f '' Δ ⊆ N y)
  intro y U hU
  let e := chartAt E y
  have hy : y ∈ e.source := mem_chart_source E y
  have he : e ∈ a.atlas := chart_mem_atlas E y
  have hn := e.image_mem_nhds hy (inter_mem (e.open_source.mem_nhds hy) (inter_mem (hN y) hU))
  obtain ⟨F, hi, hF, hs⟩ := ChartApprox.small (e y) hn
  have hm : MapsTo F Δ e.target := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := hs (mem_image_of_mem _ hx)
    exact heq ▸ e.map_source hz.1
  have him : (e.symm ∘ F) '' Δ ⊆ e.source ∩ (N y ∩ U) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hs (mem_image_of_mem _ hx)
    rwa [Function.comp_apply, ← heq, e.left_inv hz.1]
  have hc := F.continuous_of_finiteDimensional.continuousOn (s := Δ)
  refine ⟨e.symm ∘ F, ⟨⟨e.continuousOn_symm.comp hc hm, e.symm.injOn.comp hi hm, ?_⟩,
    ⟨e, he, fun _ h => (him h).1⟩, y, fun _ h => (him h).2.1⟩, ?_, fun _ h => (him h).2.2⟩
  · intro x hx
    let b := chartAt E (e.symm (F x))
    have hsrc : F x ∈ (e.symm.trans b).source := ⟨hm hx, mem_chart_source E _⟩
    refine ChartApprox.compose (f := F) (g := e.symm.trans b) (s := Δ) (x := x) ?_
      (ha e he b (chart_mem_atlas E _) (F x) hsrc) (hc x hx) ((e.symm.trans b).open_source.mem_nhds hsrc)
    exact ⟨1, fun _ => Δ, fun _ => F, fun _ => ⟨ChartApprox.simplexCell, Subset.rfl, fun _ _ => rfl⟩,
      mem_of_superset self_mem_nhdsWithin (subset_iUnion (fun _ : Fin 1 => Δ) 0)⟩
  · rw [Set.image_comp]
    simpa only [e.left_inv hy] using e.symm.image_mem_nhds (e.map_source hy) hF
