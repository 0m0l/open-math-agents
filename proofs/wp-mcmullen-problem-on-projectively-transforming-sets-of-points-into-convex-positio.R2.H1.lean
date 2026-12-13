import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2


/-!
# Gale transform for the McMullen problem (Phase 2, first move)

Scratch development for `wp-mcmullen-problem-on-projectively-transforming-sets-of-points-into-convex-positio.R2.H1`.
Assembled from the scratch development into the submitted proof file, Dec 6, 2026.

Given `x : Fin n → (Fin d → ℝ)`, the affine-dependency space is the kernel of
`depMap x : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ`, `w ↦ (∑ i, w i • x i, ∑ i, w i)`.
When the points affinely span `ℝ^d`, this kernel has dimension `n - d - 1`, and a basis
of it gives the Gale diagram: `n` points in `ℝ^(n-d-1)`.

Basic duality proved here:
- affine dependencies of `x` are exactly the evaluations of linear functionals on the
  Gale diagram (the evaluation map has range `= ker (depMap x)` and trivial kernel);
- the Gale points sum to `0`;
- `0` lies in the convex hull of the Gale points.

The full face correspondence (faces of `conv X` ↔ positive combinations of
complementary Gale points) is proved below in this same file
(`GaleDiagram.face_iff`), together with the column-spanning companion
(`GaleDiagram.span_range_gale`); see `~/workspace/lefttosolve/mcmullen-faces.md`.
-/

namespace GaleMcMullen

/-- The dependency map: weights go to `(weighted sum of points, total weight)`.
Its kernel is the space of affine dependencies of `x`. -/
def depMap {d n : ℕ} (x : Fin n → (Fin d → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ where
  toFun w := (∑ i, w i • x i, ∑ i, w i)
  map_add' w₁ w₂ := by
    show (∑ i, (w₁ + w₂) i • x i, ∑ i, (w₁ + w₂) i) =
      (∑ i, w₁ i • x i, ∑ i, w₁ i) + (∑ i, w₂ i • x i, ∑ i, w₂ i)
    rw [Prod.mk_add_mk]
    congr 1
    · simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r w := by
    show (∑ i, (r • w) i • x i, ∑ i, (r • w) i) = r • (∑ i, w i • x i, ∑ i, w i)
    rw [Prod.smul_mk]
    congr 1
    · simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    · simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

@[simp]
lemma depMap_apply {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (w : Fin n → ℝ) :
    depMap x w = (∑ i, w i • x i, ∑ i, w i) := rfl

lemma depMap_single {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (k : Fin n) :
    depMap x ((Pi.single k (1 : ℝ)) : Fin n → ℝ) = (x k, 1) := by
  rw [depMap_apply]
  refine Prod.ext_iff.mpr ⟨?_, ?_⟩
  · show ∑ j, ((Pi.single k (1 : ℝ)) : Fin n → ℝ) j • x j = x k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · simp
  · show ∑ j, ((Pi.single k (1 : ℝ)) : Fin n → ℝ) j = 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · simp

/-- A sum of pairs is the pair of sums. -/
lemma sum_pair {d : ℕ} {ι : Type*} (f : ι → (Fin d → ℝ)) (g : ι → ℝ) (s : Finset ι) :
    (∑ i ∈ s, (f i, g i)) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, Prod.mk_add_mk]

/-- If `d + 1` of the points are affinely independent (and `1 ≤ d`), the dependency map is onto. -/
lemma range_depMap_eq_top {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    {s : Finset (Fin n)} (hs : s.card = d + 1) (hd : 1 ≤ d)
    (hindep : AffineIndependent ℝ (fun i : s => x i)) :
    LinearMap.range (depMap x) = ⊤ := by
  classical
  rw [LinearMap.range_eq_top]
  rintro ⟨v, t⟩
  have hpos : 0 < s.card := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  -- the difference vectors `x i - x i₀` are linearly independent and span
  have hli : LinearIndependent ℝ
      (fun i : {i : s // i ≠ ⟨i₀, hi₀⟩} => x (i : Fin n) - x i₀) := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ (fun i : s => x i)
      ⟨i₀, hi₀⟩).mp hindep
    simpa only [vsub_eq_sub] using h
  have hne : ∃ b : ↥s, b ≠ ⟨i₀, hi₀⟩ :=
    Fintype.exists_ne_of_one_lt_card (α := ↥s)
      (by rw [Fintype.card_coe, hs]; omega) ⟨i₀, hi₀⟩
  obtain ⟨b, hb⟩ := hne
  haveI : Nonempty {i : ↥s // i ≠ ⟨i₀, hi₀⟩} := ⟨⟨b, hb⟩⟩
  have hcard : Fintype.card {i : ↥s // i ≠ ⟨i₀, hi₀⟩} = d := by
    have h1 : Fintype.card {i : ↥s // i = ⟨i₀, hi₀⟩} = 1 := Fintype.card_unique
    have h2 : Fintype.card {i : ↥s // i ≠ ⟨i₀, hi₀⟩} =
        Fintype.card ↥s - Fintype.card {i : ↥s // i = ⟨i₀, hi₀⟩} :=
      Fintype.card_subtype_compl _
    rw [Fintype.card_coe, hs, h1] at h2
    omega
  have hspan : Submodule.span ℝ (Set.range
      (fun i : {i : s // i ≠ ⟨i₀, hi₀⟩} => x (i : Fin n) - x i₀)) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by
      rw [hcard, Module.finrank_pi, Fintype.card_fin])
  have hmem : v - t • x i₀ ∈ Submodule.span ℝ (Set.range
      (fun i : {i : s // i ≠ ⟨i₀, hi₀⟩} => x (i : Fin n) - x i₀)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨∑ i, c i • (Pi.single (i : Fin n) (1 : ℝ) - Pi.single i₀ (1 : ℝ)) +
    t • Pi.single i₀ (1 : ℝ), ?_⟩
  have hdep : ∀ i : {i : s // i ≠ ⟨i₀, hi₀⟩},
      depMap x (Pi.single (i : Fin n) (1 : ℝ) - Pi.single i₀ (1 : ℝ)) =
        (x (i : Fin n) - x i₀, 0) := by
    intro i
    rw [map_sub, depMap_single, depMap_single]
    apply Prod.ext <;> simp
  rw [map_add]
  simp only [map_sum, map_smul, depMap_single, hdep, Prod.smul_mk, sum_pair, smul_zero,
    Finset.sum_const_zero]
  rw [hc]
  simp [Prod.mk_add_mk]

/-- The dependency space has dimension `n - d - 1` when the map is onto. -/
lemma finrank_ker_depMap {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    (h : LinearMap.range (depMap x) = ⊤) :
    Module.finrank ℝ (LinearMap.ker (depMap x)) = n - d - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (depMap x)
  rw [h] at h1
  simp only [finrank_top, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin] at h1
  omega

/-- The Gale transform of a point configuration, packaged with its specification.
`G.g i` is the `i`-th Gale point in `ℝ^(n-d-1)`; the `j`-th row `fun i => G.g i j` is a
basis vector of the affine-dependency space. -/
structure GaleDiagram {d n : ℕ} (x : Fin n → (Fin d → ℝ)) where
  g : Fin n → (Fin (n - d - 1) → ℝ)
  row_mem : ∀ j, (∑ i, g i j • x i) = 0 ∧ ∑ i, g i j = 0
  row_span : Submodule.span ℝ (Set.range fun j => fun i => g i j) =
    LinearMap.ker (depMap x)
  row_indep : LinearIndependent ℝ (fun j => fun i => g i j)

/-- A Gale diagram exists whenever the points affinely span `ℝ^d`. -/
noncomputable def GaleDiagram.ofRangeTop {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    (h : LinearMap.range (depMap x) = ⊤) : GaleDiagram x := by
  classical
  let B := (Module.finBasis ℝ (LinearMap.ker (depMap x))).reindex
    (finCongr (finrank_ker_depMap x h))
  refine ⟨fun i j => (B j : Fin n → ℝ) i, ?_, ?_, ?_⟩
  · intro j
    have hj : depMap x (B j : Fin n → ℝ) = 0 := LinearMap.mem_ker.mp (B j).2
    rw [depMap_apply] at hj
    have h2 := Prod.ext_iff.mp hj
    exact ⟨by simpa using h2.1, by simpa using h2.2⟩
  · calc Submodule.span ℝ (Set.range fun j => fun i => (B j : Fin n → ℝ) i)
        = Submodule.map (LinearMap.ker (depMap x)).subtype
            (Submodule.span ℝ (Set.range B)) := by
          rw [Submodule.map_span]
          show Submodule.span ℝ
              (Set.range (⇑(LinearMap.ker (depMap x)).subtype ∘ B)) =
            Submodule.span ℝ (⇑(LinearMap.ker (depMap x)).subtype '' Set.range B)
          rw [← Set.range_comp]
      _ = Submodule.map (LinearMap.ker (depMap x)).subtype ⊤ := by rw [B.span_eq]
      _ = LinearMap.ker (depMap x) := by rw [Submodule.map_top, Submodule.range_subtype]
  · have hdisj : Disjoint (Submodule.span ℝ (Set.range B))
        (LinearMap.ker (LinearMap.ker (depMap x)).subtype) := by
      rw [Submodule.ker_subtype]
      exact disjoint_bot_right
    exact B.linearIndependent.map (f := (LinearMap.ker (depMap x)).subtype) hdisj

/-- Evaluation: a linear functional on the Gale space gives an affine dependency of `x`. -/
noncomputable def GaleDiagram.eval {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) : (Fin (n - d - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun ψ := ∑ j, ψ j • (fun i => G.g i j)
  map_add' ψ₁ ψ₂ := by
    show (∑ j, (ψ₁ + ψ₂) j • (fun i => G.g i j)) =
      (∑ j, ψ₁ j • (fun i => G.g i j)) + ∑ j, ψ₂ j • (fun i => G.g i j)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply, add_smul]
  map_smul' r ψ := by
    show (∑ j, (r • ψ) j • (fun i => G.g i j)) =
      r • ∑ j, ψ j • (fun i => G.g i j)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

lemma GaleDiagram.eval_apply {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (ψ : Fin (n - d - 1) → ℝ) :
    G.eval ψ = ∑ j, ψ j • (fun i => G.g i j) := rfl

/-- Each Gale row is an affine dependency of `x`. -/
lemma GaleDiagram.row_mem_ker {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x)
    (j : Fin (n - d - 1)) :
    (fun i => G.g i j) ∈ LinearMap.ker (depMap x) := by
  rw [LinearMap.mem_ker, depMap_apply]
  show (∑ i, G.g i j • x i, ∑ i, G.g i j) = 0
  exact Prod.ext_iff.mpr ⟨(G.row_mem j).1, (G.row_mem j).2⟩

/-- The dependency isomorphism, range half: every affine dependency of `x` is an
evaluation on the Gale diagram. -/
lemma GaleDiagram.range_eval {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x) :
    LinearMap.range G.eval = LinearMap.ker (depMap x) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨ψ, rfl⟩ := hy
    rw [G.eval_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (G.row_mem_ker j))
  · rw [← G.row_span]
    rw [Submodule.span_le]
    rintro w ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by
      rw [G.eval_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · simp⟩

/-- The dependency isomorphism, injectivity half: the evaluation map has trivial kernel. -/
lemma GaleDiagram.ker_eval {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x) :
    LinearMap.ker G.eval = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro ψ₁ ψ₂ h
  have h' : G.eval (ψ₁ - ψ₂) = 0 := by rw [map_sub, h, sub_self]
  rw [G.eval_apply] at h'
  have h2 := linearIndependent_iff'.mp G.row_indep Finset.univ (ψ₁ - ψ₂) h'
  funext j
  have hj := h2 j (Finset.mem_univ j)
  simpa [Pi.sub_apply, sub_eq_zero] using hj

/-- The Gale points sum to `0`. -/
lemma GaleDiagram.sum_gale_eq_zero {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x) :
    ∑ i, G.g i = 0 := by
  funext j
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact (G.row_mem j).2

/-- `0` lies in the convex hull of the Gale points. -/
lemma GaleDiagram.zero_mem_convexHull_range {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (hn : 0 < n) :
    (0 : Fin (n - d - 1) → ℝ) ∈ convexHull ℝ (Set.range G.g) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : (0 : Fin (n - d - 1) → ℝ) = ∑ i, (n : ℝ)⁻¹ • G.g i := by
    rw [← Finset.smul_sum, G.sum_gale_eq_zero, smul_zero]
  rw [h0]
  apply Convex.sum_mem (convex_convexHull ℝ _)
  · intro i _
    positivity
  · calc ∑ _i : Fin n, (n : ℝ)⁻¹ = (Finset.univ.card) • (n : ℝ)⁻¹ := Finset.sum_const _
    _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hn'
  · intro i _
    exact subset_convexHull ℝ _ ⟨i, rfl⟩

/-- The differences from any base point span the whole space when the dependency
map is onto: the affine span of the points is everything. -/
lemma span_vsub_eq_top_of_range {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n) :
    Submodule.span ℝ (Set.range fun i => x i - x i₀) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have hmem : (v, 0) ∈ LinearMap.range (depMap x) := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨w, hw⟩ := hmem
  rw [depMap_apply] at hw
  simp only [Prod.mk.injEq] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have hsum : (∑ i, w i • (x i - x i₀)) = v := by
    calc ∑ i, w i • (x i - x i₀)
        = ∑ i, (w i • x i - w i • x i₀) := Finset.sum_congr rfl (fun i _ => smul_sub _ _ _)
      _ = ∑ i, w i • x i - ∑ i, w i • x i₀ := Finset.sum_sub_distrib _ _
      _ = ∑ i, w i • x i - (∑ i, w i) • x i₀ := by rw [Finset.sum_smul]
      _ = v := by rw [hw1, hw2, zero_smul, sub_zero]
  rw [← hsum]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Dotting with a linear combination: `c ⬝ᵥ (∑ i, a i • f i) = ∑ i, a i * (c ⬝ᵥ f i)`. -/
lemma dotProduct_sum_smul {d : ℕ} {ι : Type*} [Fintype ι] (c : Fin d → ℝ)
    (f : ι → (Fin d → ℝ)) (a : ι → ℝ) :
    c ⬝ᵥ (∑ i, a i • f i) = ∑ i, a i * (c ⬝ᵥ f i) := by
  show (∑ k, c k * (∑ i, a i • f i) k) = ∑ i, a i * (∑ k, c k * f i k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Linear combinations of the Gale points. -/
noncomputable def GaleDiagram.comb {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - d - 1) → ℝ) where
  toFun w := ∑ i, w i • G.g i
  map_add' w₁ w₂ := by
    show (∑ i, (w₁ + w₂) i • G.g i) = (∑ i, w₁ i • G.g i) + ∑ i, w₂ i • G.g i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, add_smul]
  map_smul' r w := by
    show (∑ i, (r • w) i • G.g i) = r • ∑ i, w i • G.g i
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

lemma GaleDiagram.comb_apply {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (w : Fin n → ℝ) :
    G.comb w = ∑ i, w i • G.g i := rfl

/-- The `k`-th coordinate function of the points is in the kernel of the
combination map: this is the `j`-th row relation, read componentwise. -/
lemma GaleDiagram.comb_coord {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (k : Fin d) :
    G.comb (fun i => x i k) = 0 := by
  funext j
  rw [G.comb_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have h := (G.row_mem j).1
  have hk := congrFun h k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (x i k) (G.g i j))]
  exact hk

/-- Affine functions of the points lie in the kernel of the combination map. -/
lemma GaleDiagram.affine_mem_ker_comb {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (c : Fin d → ℝ) (δ : ℝ) :
    G.comb (fun i => c ⬝ᵥ x i + δ) = 0 := by
  have hdecomp : (fun i => c ⬝ᵥ x i + δ) =
      (∑ k, c k • (fun i => x i k)) + (fun _ => δ) := by
    funext i
    show (∑ k, c k * x i k) + δ = (∑ k, c k • (fun i => x i k)) i + (fun _ => δ) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hconst : G.comb (fun _ => δ) = 0 := by
    show ∑ i, δ • G.g i = 0
    rw [← Finset.smul_sum, G.sum_gale_eq_zero, smul_zero]
  rw [hdecomp, map_add, map_sum, hconst, add_zero]
  simp only [map_smul, G.comb_coord, smul_zero, Finset.sum_const_zero]

/-- The same, for an arbitrary linear functional in place of a dot product. -/
lemma GaleDiagram.affine_mem_ker_comb_lin {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) :
    G.comb (fun i => ℓ (x i) + δ) = 0 := by
  have hdecomp : (fun i => ℓ (x i) + δ) =
      (∑ k, ℓ (Pi.single k (1 : ℝ)) • (fun i => x i k)) + (fun _ => δ) := by
    funext i
    have hx : x i = ∑ k, x i k • Pi.single k (1 : ℝ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · simp
    rw [hx, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_comm]
  have hconst : G.comb (fun _ => δ) = 0 := by
    show ∑ i, δ • G.g i = 0
    rw [← Finset.smul_sum, G.sum_gale_eq_zero, smul_zero]
  rw [hdecomp, map_add, map_sum, hconst, add_zero]
  simp only [map_smul, G.comb_coord, smul_zero, Finset.sum_const_zero]

/-- The range of the combination map is exactly the span of the Gale points. -/
lemma GaleDiagram.range_comb {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x) :
    LinearMap.range G.comb = Submodule.span ℝ (Set.range G.g) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨w, rfl⟩ := hy
    rw [G.comb_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    refine ⟨(Pi.single i (1 : ℝ) : Fin n → ℝ), ?_⟩
    rw [G.comb_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp

/-- The column-spanning fact: the Gale points span the whole Gale space. -/
lemma GaleDiagram.span_range_gale {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x)
    (h : LinearMap.range (depMap x) = ⊤) :
    Submodule.span ℝ (Set.range G.g) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin]
  set M : Matrix (Fin n) (Fin (n - d - 1)) ℝ := Matrix.of fun i j => G.g i j with hM
  have hcol : Submodule.span ℝ (Set.range M.col) = LinearMap.ker (depMap x) := by
    have h1 : M.col = fun j => fun i => G.g i j := by
      funext j i
      rfl
    rw [h1, G.row_span]
  have hrow : Submodule.span ℝ (Set.range (Matrix.transpose M).col) =
      Submodule.span ℝ (Set.range G.g) := by
    have h1 : (Matrix.transpose M).col = G.g := by
      funext i j
      rfl
    rw [h1]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range G.g))
      = Module.finrank ℝ (Submodule.span ℝ (Set.range (Matrix.transpose M).col)) := by
        rw [hrow]
    _ = (Matrix.transpose M).rank :=
        (Matrix.rank_eq_finrank_span_cols (Matrix.transpose M)).symm
    _ = M.rank := Matrix.rank_transpose M
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range M.col)) :=
        Matrix.rank_eq_finrank_span_cols M
    _ = Module.finrank ℝ (LinearMap.ker (depMap x)) := by rw [hcol]
    _ = n - d - 1 := finrank_ker_depMap x h

/-- The affine functions of the points, as a linear map from `(c, δ)` to weights. -/
noncomputable def GaleDiagram.affineFun {d n : ℕ} (x : Fin n → (Fin d → ℝ)) :
    (Fin d → ℝ) × ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun p := fun i => p.1 ⬝ᵥ x i + p.2
  map_add' p q := by
    funext i
    show (p.1 + q.1) ⬝ᵥ x i + (p.2 + q.2) = (p.1 ⬝ᵥ x i + p.2) + (q.1 ⬝ᵥ x i + q.2)
    rw [add_dotProduct]
    ring
  map_smul' r p := by
    funext i
    show (r • p.1) ⬝ᵥ x i + r • p.2 = r • (p.1 ⬝ᵥ x i + p.2)
    rw [smul_dotProduct]
    simp only [smul_eq_mul]
    ring

lemma GaleDiagram.affineFun_apply {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (c : Fin d → ℝ) (δ : ℝ) (i : Fin n) :
    GaleDiagram.affineFun x (c, δ) i = c ⬝ᵥ x i + δ := rfl

/-- The affine-function map is injective when the dependency map is onto. -/
lemma GaleDiagram.ker_affineFun_eq_bot {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n) :
    LinearMap.ker (GaleDiagram.affineFun x) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  rintro ⟨c, δ⟩ hcd
  have h0 : ∀ i, c ⬝ᵥ x i + δ = 0 := by
    intro i
    have hi := congrFun hcd i
    rw [GaleDiagram.affineFun_apply] at hi
    simpa using hi
  have hdiff : ∀ i, c ⬝ᵥ (x i - x i₀) = 0 := by
    intro i
    rw [dotProduct_sub]
    linear_combination h0 i - h0 i₀
  have hc : c = 0 := by
    funext k
    have hmem : (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈
        Submodule.span ℝ (Set.range fun i => x i - x i₀) := by
      rw [span_vsub_eq_top_of_range x h i₀]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have hck : c ⬝ᵥ (Pi.single k (1 : ℝ) : Fin d → ℝ) = 0 := by
      rw [← ha, dotProduct_sum_smul]
      apply Finset.sum_eq_zero
      intro i _
      rw [hdiff i, mul_zero]
    have hck2 : c k = c ⬝ᵥ (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
      show c k = ∑ j, c j * (Pi.single k (1 : ℝ) : Fin d → ℝ) j
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · simp
    simp only [hck2, hck, Pi.zero_apply]
  have hδ : δ = 0 := by
    have hi0 := h0 i₀
    rw [hc] at hi0
    simpa using hi0
  exact Prod.ext_iff.mpr ⟨hc, hδ⟩

/-- The kernel of the combination map is exactly the range of the affine-function
map: the affine functions of the points are precisely the Gale dependencies. -/
lemma GaleDiagram.ker_comb_eq_range_affineFun {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n) :
    LinearMap.range (GaleDiagram.affineFun x) = LinearMap.ker G.comb := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨⟨c, δ⟩, rfl⟩
    rw [LinearMap.mem_ker]
    exact G.affine_mem_ker_comb c δ
  · have hle : d + 1 ≤ n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (depMap x)
      rw [h] at h1
      simp only [finrank_top, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
        Fintype.card_fin] at h1
      omega
    have hker : Module.finrank ℝ (LinearMap.ker G.comb) = d + 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker G.comb
      have hrange : Module.finrank ℝ (LinearMap.range G.comb) = n - d - 1 := by
        rw [G.range_comb, G.span_range_gale h, finrank_top, Module.finrank_pi,
          Fintype.card_fin]
      rw [hrange] at h1
      simp only [Module.finrank_pi, Fintype.card_fin] at h1
      omega
    have hrangeB : Module.finrank ℝ (LinearMap.range (GaleDiagram.affineFun x)) = d + 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (GaleDiagram.affineFun x)
      rw [GaleDiagram.ker_affineFun_eq_bot h i₀] at h1
      simp only [finrank_bot, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
        Fintype.card_fin] at h1
      omega
    rw [hker, hrangeB]

/-- The linear functional `y ↦ c ⬝ᵥ y`, as a bundled linear map. -/
noncomputable def dotProductLin {d : ℕ} (c : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun y := c ⬝ᵥ y
  map_add' _y₁ _y₂ := dotProduct_add _ _ _
  map_smul' _r _y := dotProduct_smul _ _ _

lemma dotProductLin_apply {d : ℕ} (c : Fin d → ℝ) (y : Fin d → ℝ) :
    dotProductLin c y = c ⬝ᵥ y := rfl

/-- A subset `I` of the indices is the vertex set of a face of `conv X`: there is a
supporting affine functional vanishing exactly on the points of `I`. -/
def IsFace {d n : ℕ} (x : Fin n → (Fin d → ℝ)) (I : Finset (Fin n)) : Prop :=
  ∃ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ),
    (∀ i ∈ I, ℓ (x i) + δ = 0) ∧ (∀ j ∈ Finset.univ \ I, 0 < ℓ (x j) + δ)

/-- The full face correspondence for the Gale transform: for a proper subset `I`,
`I` is the vertex set of a face of `conv X` if and only if there is a strictly
positive combination of the complementary Gale points summing to `0` with total
weight `1` (a positive combination is exactly `0` in the relative interior of the
convex hull of the complementary Gale points). The plain `0 ∈ conv` version is
FALSE (square pyramid counterexample), so the strict positivity is essential. -/
lemma GaleDiagram.face_iff {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x)
    (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n)
    {I : Finset (Fin n)} (hI : I ≠ Finset.univ) :
    IsFace x I ↔ ∃ w : Fin n → ℝ, (∀ j, j ∉ I → 0 < w j) ∧ (∀ i, i ∈ I → w i = 0) ∧
      (∑ i, w i • G.g i = 0) ∧ (∑ i, w i = 1) := by
  constructor
  · rintro ⟨ℓ, δ, h0, hpos⟩
    have hS : 0 < ∑ i, (ℓ (x i) + δ) := by
      apply Finset.sum_pos'
      · intro i _
        by_cases hi : i ∈ I
        · rw [h0 i hi]
        · exact le_of_lt (hpos i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩))
      · obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          exact hI (Finset.eq_univ_iff_forall.mpr hcon)
        exact ⟨j, Finset.mem_univ j,
          hpos j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)⟩
    have hμ : ∑ i, (ℓ (x i) + δ) • G.g i = 0 := by
      have hcomb := G.affine_mem_ker_comb_lin ℓ δ
      rw [G.comb_apply] at hcomb
      exact hcomb
    refine ⟨(∑ i, (ℓ (x i) + δ))⁻¹ • (fun i => ℓ (x i) + δ), ?_, ?_, ?_, ?_⟩
    · intro j hj
      show (∑ i, (ℓ (x i) + δ))⁻¹ * (ℓ (x j) + δ) > 0
      exact mul_pos (inv_pos.mpr hS)
        (hpos j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩))
    · intro i hi
      show (∑ j, (ℓ (x j) + δ))⁻¹ * (ℓ (x i) + δ) = 0
      rw [h0 i hi, mul_zero]
    · calc ∑ i, ((∑ j, (ℓ (x j) + δ))⁻¹ • (fun i => ℓ (x i) + δ)) i • G.g i
          = (∑ j, (ℓ (x j) + δ))⁻¹ • ∑ i, (ℓ (x i) + δ) • G.g i := by
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Pi.smul_apply, smul_eq_mul, mul_smul]
        _ = 0 := by rw [hμ, smul_zero]
    · show ∑ i, (∑ j, (ℓ (x j) + δ))⁻¹ * (ℓ (x i) + δ) = 1
      rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']
  · rintro ⟨w, hpos, h0, hsum, -⟩
    have hker : w ∈ LinearMap.ker G.comb := by
      rw [LinearMap.mem_ker, G.comb_apply]
      exact hsum
    rw [← G.ker_comb_eq_range_affineFun h i₀] at hker
    obtain ⟨⟨c, δ⟩, hcd⟩ := hker
    refine ⟨dotProductLin c, δ, ?_, ?_⟩
    · intro i hi
      have hieq : c ⬝ᵥ x i + δ = w i := by
        have hi := congrFun hcd i
        rwa [GaleDiagram.affineFun_apply] at hi
      rw [dotProductLin_apply, hieq, h0 i hi]
    · intro j hj
      have hj2 : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hjeq : c ⬝ᵥ x j + δ = w j := by
        have hj := congrFun hcd j
        rwa [GaleDiagram.affineFun_apply] at hj
      rw [dotProductLin_apply, hjeq]
      exact hpos j hj2

/-!
## Larman's partition theorem: the Gale–Radon correspondence

The hard core of the Holmsen 2009 route is Larman's partition theorem: every set of
`2d + 3` points in general position in `ℝ^d` admits a partition `X = A ∪ B` with
`conv (A \ {x}) ∩ conv (B \ {x}) ≠ ∅` for every `x ∈ X`. (Note the constant: the
roadmap draft said `2d + 4`, but the sharp form is `2d + 3`; see `mcmullen-larman.md`.
The `2d + 4` form would be too weak for the assembly, which needs `λ(d - 1) ≤ 2d + 1`.)

What is proved here is the *Gale reformulation* of the partition property: the exact
equivalence between the partition property and a sign condition on the Gale diagram,
via the correspondence between convex-hull intersections and affine dependencies.
The existence of a good partition (finding the signs) is NOT proved here: it needs
Holmsen's simple Gale proof, whose text is not recoverable from the available sources
(the 2009 NYU talk PDF is only the announcement), or the Sarkaria / Soberón–Strausz
route, which needs the Borsuk–Ulam theorem (not in Mathlib). See `mcmullen-larman.md`.
-/

/-- Larman's partition property for a point configuration `x`: a partition of the index
set into two parts such that deleting any single point leaves the convex hulls of the
two parts meeting. -/
def LarmanPartition {d n : ℕ} (x : Fin n → (Fin d → ℝ)) : Prop :=
  ∃ A B : Finset (Fin n), A ∪ B = Finset.univ ∧ Disjoint A B ∧
    ∀ i₀ : Fin n,
      (convexHull ℝ (x '' (↑(A.erase i₀) : Set (Fin n)))) ∩
        (convexHull ℝ (x '' (↑(B.erase i₀) : Set (Fin n)))) ≠ ∅

/-- Extract a convex combination over an index set from hull membership: if `p` is in
the convex hull of the points `x i` for `i ∈ A`, then `p` is a convex combination of
those points with weights indexed by `A`. -/
lemma exists_weights_of_mem_convexHull {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    {A : Finset (Fin n)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (x '' (A : Set (Fin n)))) :
    ∃ α : Fin n → ℝ, (∀ i ∈ A, 0 ≤ α i) ∧ (∀ i ∉ A, α i = 0) ∧
      (∑ i ∈ A, α i = 1) ∧ (∑ i ∈ A, α i • x i = p) := by
  classical
  rw [convexHull_eq] at hp
  obtain ⟨ι, t, w, z, hw₀, hw₁, hz, hcm⟩ := hp
  have hchoice : ∀ i : ↥t, ∃ a ∈ A, z i = x a := by
    intro i
    have hzi := hz i i.2
    simp only [Set.mem_image, Finset.mem_coe] at hzi
    obtain ⟨a, ha, hax⟩ := hzi
    exact ⟨a, ha, hax.symm⟩
  choose a ha hza using hchoice
  refine ⟨fun j => ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i, ?_, ?_, ?_, ?_⟩
  · intro j hj
    show 0 ≤ ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i
    apply Finset.sum_nonneg
    intro i hi
    exact hw₀ i.1 i.2
  · intro j hj
    show (∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i) = 0
    have hfil : t.attach.filter (fun i : ↥t => a i = j) = ∅ := by
      apply Finset.filter_false_of_mem
      intro i hi h
      exact hj (h ▸ ha i)
    rw [hfil, Finset.sum_empty]
  · show (∑ j ∈ A, ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i) = 1
    have hfib : (∑ j ∈ A, ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i)
        = ∑ i ∈ t, w i := by
      have h := Finset.sum_fiberwise_of_maps_to
        (fun i (_ : i ∈ t.attach) => ha i) (fun i : ↥t => w i)
      rw [Finset.sum_attach] at h
      exact h
    rw [hw₁] at hfib
    exact hfib
  · show (∑ j ∈ A, (∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i) • x j) = p
    have hstep : ∀ j ∈ A, (∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i) • x j =
        ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i • z i := by
      intro j hj
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a i = j := (Finset.mem_filter.mp hi).2
      have hzi : z i = x (a i) := hza i
      rw [hzi, hai]
    calc ∑ j ∈ A, (∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i) • x j
        = ∑ j ∈ A, ∑ i ∈ t.attach.filter (fun i : ↥t => a i = j), w i • z i :=
          Finset.sum_congr rfl hstep
      _ = ∑ i ∈ t.attach, w i • z i :=
          Finset.sum_fiberwise_of_maps_to
            (fun i (_ : i ∈ t.attach) => ha i) (fun i : ↥t => w i • z i)
      _ = ∑ i ∈ t, w i • z i := Finset.sum_attach t (fun i => w i • z i)
      _ = p := (t.centerMass_eq_of_sum_1 z hw₁).symm.trans hcm

/-- The Gale–Radon correspondence, forward direction: an affine dependency with the
right signs gives a common point of the two convex hulls. -/
lemma dep_to_inter_convexHull {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    {w : Fin n → ℝ} (hw : depMap x w = 0)
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : ∀ i ∈ A, 0 ≤ w i) (hB : ∀ j ∈ B, w j ≤ 0)
    (hApos : ∃ i ∈ A, 0 < w i) (hBneg : ∃ j ∈ B, w j < 0)
    (hsupp : ∀ i, w i ≠ 0 → i ∈ A ∨ i ∈ B) :
    (convexHull ℝ (x '' (A : Set (Fin n)))) ∩
      (convexHull ℝ (x '' (B : Set (Fin n)))) ≠ ∅ := by
  classical
  obtain ⟨iA, hiA, hiApos⟩ := hApos
  obtain ⟨jB, hjB, hjBneg⟩ := hBneg
  have hw1 : ∑ i, w i • x i = 0 := by
    have h := congrArg Prod.fst hw
    simpa [depMap_apply] using h
  have hw2 : ∑ i, w i = 0 := by
    have h := congrArg Prod.snd hw
    simpa [depMap_apply] using h
  have hSpos : 0 < ∑ i ∈ A, w i :=
    Finset.sum_pos' (fun i hi => hA i hi) ⟨iA, hiA, hiApos⟩
  have hsplit : ∑ i ∈ A, w i + ∑ j ∈ B, w j = 0 := by
    have h1 : ∑ i ∈ A ∪ B, w i = ∑ i, w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_contra hne
      exact hi (Finset.mem_union.mpr (hsupp i hne))
    rw [Finset.sum_union hAB] at h1
    exact h1.trans hw2
  set S := ∑ i ∈ A, w i with hS
  have hSB : ∑ j ∈ B, (- w j) = S := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hterm : ∀ (a : ℝ) (y : Fin d → ℝ), (a / S) • y = S⁻¹ • (a • y) := by
    intro a y
    rw [div_eq_inv_mul, mul_smul, smul_comm]
  have hsumA1 : ∑ i ∈ A, (w i / S) = 1 := by
    rw [← Finset.sum_div, ← hS, div_self (ne_of_gt hSpos)]
  have hsumB1 : ∑ j ∈ B, ((- w j) / S) = 1 := by
    rw [← Finset.sum_div, hSB, div_self (ne_of_gt hSpos)]
  have hpA : (∑ i ∈ A, (w i / S) • x i) ∈ convexHull ℝ (x '' (A : Set (Fin n))) := by
    have h0 : ∀ i ∈ A, 0 ≤ w i / S := fun i hi => div_nonneg (hA i hi) (le_of_lt hSpos)
    have h1 : 0 < ∑ i ∈ A, w i / S := by rw [hsumA1]; exact zero_lt_one
    have h2 : ∀ i ∈ A, x i ∈ x '' (A : Set (Fin n)) :=
      fun i hi => ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    have h := A.centerMass_mem_convexHull h0 h1 h2
    rwa [A.centerMass_eq_of_sum_1 x hsumA1] at h
  have hpB : (∑ j ∈ B, ((- w j) / S) • x j) ∈ convexHull ℝ (x '' (B : Set (Fin n))) := by
    have h0 : ∀ j ∈ B, 0 ≤ (- w j) / S :=
      fun j hj => div_nonneg (neg_nonneg.mpr (hB j hj)) (le_of_lt hSpos)
    have h1 : 0 < ∑ j ∈ B, (- w j) / S := by rw [hsumB1]; exact zero_lt_one
    have h2 : ∀ j ∈ B, x j ∈ x '' (B : Set (Fin n)) :=
      fun j hj => ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have h := B.centerMass_mem_convexHull h0 h1 h2
    rwa [B.centerMass_eq_of_sum_1 x hsumB1] at h
  have hpeq : (∑ i ∈ A, (w i / S) • x i) = ∑ j ∈ B, ((- w j) / S) • x j := by
    have hsplit1 : ∑ i ∈ A, w i • x i + ∑ j ∈ B, w j • x j = 0 := by
      have h1 : ∑ i ∈ A ∪ B, w i • x i = ∑ i, w i • x i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hwi : w i = 0 := by
          by_contra hne
          exact hi (Finset.mem_union.mpr (hsupp i hne))
        rw [hwi, zero_smul]
      rw [Finset.sum_union hAB] at h1
      exact h1.trans hw1
    have hABeq : ∑ i ∈ A, w i • x i = - ∑ j ∈ B, w j • x j := by
      linear_combination hsplit1
    calc ∑ i ∈ A, (w i / S) • x i
        = ∑ i ∈ A, S⁻¹ • (w i • x i) :=
          Finset.sum_congr rfl (fun i _ => hterm (w i) (x i))
      _ = S⁻¹ • ∑ i ∈ A, w i • x i := by rw [Finset.smul_sum]
      _ = S⁻¹ • (- ∑ j ∈ B, w j • x j) := by rw [hABeq]
      _ = S⁻¹ • ∑ j ∈ B, ((- w j) • x j) := by
          have h4 : ∑ j ∈ B, ((- w j) • x j) = - ∑ j ∈ B, w j • x j := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl (fun j _ => neg_smul _ _)
          rw [h4]
      _ = ∑ j ∈ B, S⁻¹ • ((- w j) • x j) := by rw [Finset.smul_sum]
      _ = ∑ j ∈ B, ((- w j) / S) • x j :=
          Finset.sum_congr rfl (fun j _ => (hterm (- w j) (x j)).symm)
  have hpB' : (∑ i ∈ A, (w i / S) • x i) ∈ convexHull ℝ (x '' (B : Set (Fin n))) :=
    hpeq.symm ▸ hpB
  exact Set.nonempty_iff_ne_empty.mp ⟨∑ i ∈ A, (w i / S) • x i, hpA, hpB'⟩

/-- The Gale–Radon correspondence, reverse direction: a common point of the two convex
hulls gives an affine dependency with the right signs. -/
lemma inter_to_dep_convexHull {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (h : (convexHull ℝ (x '' (A : Set (Fin n)))) ∩
      (convexHull ℝ (x '' (B : Set (Fin n)))) ≠ ∅) :
    ∃ w : Fin n → ℝ, depMap x w = 0 ∧ (∀ i ∈ A, 0 ≤ w i) ∧ (∀ j ∈ B, w j ≤ 0) ∧
      (∃ i ∈ A, 0 < w i) ∧ (∃ j ∈ B, w j < 0) ∧ (∀ i, w i ≠ 0 → i ∈ A ∨ i ∈ B) := by
  classical
  obtain ⟨p, hpA, hpB⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨α, hα0, hαsupp, hα1, hαp⟩ := exists_weights_of_mem_convexHull hpA
  obtain ⟨β, hβ0, hβsupp, hβ1, hβp⟩ := exists_weights_of_mem_convexHull hpB
  have hαfull : ∑ i, α i • x i = p := by
    rw [← hαp]
    exact (Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi => by
        show α i • x i = 0
        rw [hαsupp i hi, zero_smul])).symm
  have hβfull : ∑ i, β i • x i = p := by
    rw [← hβp]
    exact (Finset.sum_subset (Finset.subset_univ B)
      (fun i _ hi => by
        show β i • x i = 0
        rw [hβsupp i hi, zero_smul])).symm
  have hαsum : ∑ i, α i = 1 := by
    rw [← hα1]
    exact (Finset.sum_subset (Finset.subset_univ A)
      (fun i _ hi => by
        show α i = 0
        exact hαsupp i hi)).symm
  have hβsum : ∑ i, β i = 1 := by
    rw [← hβ1]
    exact (Finset.sum_subset (Finset.subset_univ B)
      (fun i _ hi => by
        show β i = 0
        exact hβsupp i hi)).symm
  have hApos : ∃ i ∈ A, 0 < α i := by
    by_contra hcon
    have hall : ∀ i ∈ A, α i = 0 := by
      intro i hi
      have h1 := hα0 i hi
      have h2 : ¬ (0 < α i) := fun hpos => hcon ⟨i, hi, hpos⟩
      exact le_antisymm (not_lt.mp h2) h1
    have hsum : ∑ i ∈ A, α i = 0 := Finset.sum_eq_zero hall
    rw [hα1] at hsum
    exact one_ne_zero hsum
  have hBpos : ∃ j ∈ B, 0 < β j := by
    by_contra hcon
    have hall : ∀ j ∈ B, β j = 0 := by
      intro j hj
      have h1 := hβ0 j hj
      have h2 : ¬ (0 < β j) := fun hpos => hcon ⟨j, hj, hpos⟩
      exact le_antisymm (not_lt.mp h2) h1
    have hsum : ∑ j ∈ B, β j = 0 := Finset.sum_eq_zero hall
    rw [hβ1] at hsum
    exact one_ne_zero hsum
  refine ⟨α - β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [depMap_apply]
    simp only [Pi.sub_apply]
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · show ∑ i, (α i - β i) • x i = 0
      have h1 : ∑ i, (α i - β i) • x i = ∑ i, α i • x i - ∑ i, β i • x i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => sub_smul (α i) (β i) (x i))
      rw [h1, hαfull, hβfull, sub_self]
    · show ∑ i, (α i - β i) = 0
      have h1 : ∑ i, (α i - β i) = ∑ i, α i - ∑ i, β i := by
        rw [← Finset.sum_sub_distrib]
      rw [h1, hαsum, hβsum, sub_self]
  · intro i hi
    simp only [Pi.sub_apply]
    have hiB : i ∉ B := fun h => (Finset.disjoint_left.mp hAB hi) h
    rw [hβsupp i hiB, sub_zero]
    exact hα0 i hi
  · intro j hj
    simp only [Pi.sub_apply]
    have hjA : j ∉ A := fun h => (Finset.disjoint_left.mp hAB h) hj
    rw [hαsupp j hjA, zero_sub]
    exact neg_nonpos.mpr (hβ0 j hj)
  · obtain ⟨i, hi, hpos⟩ := hApos
    refine ⟨i, hi, ?_⟩
    simp only [Pi.sub_apply]
    have hiB : i ∉ B := fun h => (Finset.disjoint_left.mp hAB hi) h
    rw [hβsupp i hiB, sub_zero]
    exact hpos
  · obtain ⟨j, hj, hpos⟩ := hBpos
    refine ⟨j, hj, ?_⟩
    simp only [Pi.sub_apply]
    have hjA : j ∉ A := fun h => (Finset.disjoint_left.mp hAB h) hj
    rw [hαsupp j hjA, zero_sub]
    linarith [hpos]
  · intro i hi
    simp only [Pi.sub_apply] at hi
    by_contra hcon
    have hiA : i ∉ A := fun h => hcon (Or.inl h)
    have hiB : i ∉ B := fun h => hcon (Or.inr h)
    exact hi (by
      show α i - β i = 0
      rw [hαsupp i hiA, hβsupp i hiB, sub_zero])

/-- Evaluation on the Gale diagram is dotting with the Gale point. -/
lemma GaleDiagram.eval_apply_dotProduct {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (ψ : Fin (n - d - 1) → ℝ) (i : Fin n) :
    G.eval ψ i = ψ ⬝ᵥ G.g i := by
  show (∑ j, ψ j • (fun k => G.g k j)) i = ∑ j, ψ j * G.g i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The Gale sign condition for a sign assignment `ε` on the Gale diagram: for every
deleted index `i₀`, there is a functional on the Gale space that vanishes at `i₀`
and is strictly positive on every other signed Gale point. This is the Gale form of
the partition property in its strong (strict) form. -/
def GaleSignCondition {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x)
    (ε : Fin n → ℝ) : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧
  ∀ i₀ : Fin n, ∃ ψ : Fin (n - d - 1) → ℝ,
    ψ ⬝ᵥ G.g i₀ = 0 ∧ ∀ i ≠ i₀, 0 < ε i * (ψ ⬝ᵥ G.g i)

/-- The sign condition forces both sides to be represented away from any deleted
point: the Gale points sum to `0`, so they cannot all lie strictly on one side of
a hyperplane through the origin. -/
lemma galeSignCondition_both_sides {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) {ε : Fin n → ℝ} (hε : GaleSignCondition G ε)
    (hn : 2 ≤ n) (i₀ : Fin n) :
    (∃ i ≠ i₀, ε i = 1) ∧ (∃ j ≠ i₀, ε j = -1) := by
  obtain ⟨hεsign, hψ⟩ := hε
  obtain ⟨ψ, hψ0, hψpos⟩ := hψ i₀
  have hsum0 : ∑ i, ψ ⬝ᵥ G.g i = 0 := by
    have h := dotProduct_sum_smul ψ G.g (fun _ => (1 : ℝ))
    simp only [one_smul, one_mul] at h
    rw [G.sum_gale_eq_zero] at h
    simpa using h.symm
  have herase : ∑ i ∈ Finset.univ.erase i₀, ψ ⬝ᵥ G.g i = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun i => ψ ⬝ᵥ G.g i) (Finset.mem_univ i₀)
    rw [hsum0, hψ0, zero_add] at h
    exact h
  have hne : (Finset.univ.erase i₀).Nonempty := by
    have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
    obtain ⟨i₁, hi₁⟩ := Fintype.exists_ne_of_one_lt_card hcard i₀
    exact ⟨i₁, Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩⟩
  obtain ⟨i₁, hi₁⟩ := hne
  constructor
  · by_contra hcon
    have hneg : ∀ i ∈ Finset.univ.erase i₀, ψ ⬝ᵥ G.g i < 0 := by
      intro i hi
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hεi : ε i = -1 := by
        rcases hεsign i with h | h
        · exact absurd ⟨i, hi0, h⟩ hcon
        · exact h
      have hpos := hψpos i hi0
      rw [hεi, neg_one_mul] at hpos
      exact neg_pos.mp hpos
    have h1 : 0 < ∑ i ∈ Finset.univ.erase i₀, (- (ψ ⬝ᵥ G.g i)) :=
      Finset.sum_pos' (fun i hi => le_of_lt (neg_pos.mpr (hneg i hi)))
        ⟨i₁, hi₁, neg_pos.mpr (hneg i₁ hi₁)⟩
    rw [Finset.sum_neg_distrib] at h1
    linarith
  · by_contra hcon
    have hpos' : ∀ j ∈ Finset.univ.erase i₀, 0 < ψ ⬝ᵥ G.g j := by
      intro j hj
      have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hεj : ε j = 1 := by
        rcases hεsign j with h | h
        · exact h
        · exact absurd ⟨j, hj0, h⟩ hcon
      have hpos := hψpos j hj0
      rw [hεj, one_mul] at hpos
      exact hpos
    have hsumpos : 0 < ∑ j ∈ Finset.univ.erase i₀, ψ ⬝ᵥ G.g j :=
      Finset.sum_pos' (fun j hj => le_of_lt (hpos' j hj)) ⟨i₁, hi₁, hpos' i₁ hi₁⟩
    rw [herase] at hsumpos
    exact lt_irrefl 0 hsumpos

/-- The strong Gale sign condition implies Larman's partition property. -/
lemma galeSignCondition_to_larmanPartition {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) {ε : Fin n → ℝ} (hε : GaleSignCondition G ε) (hn : 2 ≤ n) :
    LarmanPartition x := by
  obtain ⟨hεsign, hψ⟩ := hε
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun i => ε i = 1))
      (Finset.univ.filter (fun i => ε i = -1)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h1 : ε i = 1 := (Finset.mem_filter.mp hi).2
    have h2 : ε i = -1 := (Finset.mem_filter.mp hj).2
    rw [h1] at h2
    norm_num at h2
  refine ⟨Finset.univ.filter (fun i => ε i = 1), Finset.univ.filter (fun i => ε i = -1),
    ?_, hdisj, ?_⟩
  · apply Finset.eq_univ_of_forall
    intro i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact hεsign i
  · intro i₀
    obtain ⟨ψ, hψ0, hψpos⟩ := hψ i₀
    obtain ⟨⟨iA, hiA0, hiA1⟩, ⟨jB, hjB0, hjB1⟩⟩ :=
      galeSignCondition_both_sides G ⟨hεsign, hψ⟩ hn i₀
    have hwdep : depMap x (G.eval ψ) = 0 := by
      have hmem : G.eval ψ ∈ LinearMap.ker (depMap x) := by
        rw [← G.range_eval]
        exact ⟨ψ, rfl⟩
      exact LinearMap.mem_ker.mp hmem
    have hAB : Disjoint ((Finset.univ.filter (fun i => ε i = 1)).erase i₀)
        ((Finset.univ.filter (fun i => ε i = -1)).erase i₀) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have h1 : ε i = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have h2 : ε i = -1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      rw [h1] at h2
      norm_num at h2
    apply dep_to_inter_convexHull hwdep hAB
    · intro i hi
      have hi1 : ε i = 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
      have hpos := hψpos i (Finset.mem_erase.mp hi).1
      rw [hi1, one_mul, ← G.eval_apply_dotProduct] at hpos
      exact le_of_lt hpos
    · intro j hj
      have hj1 : ε j = -1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      have hpos := hψpos j (Finset.mem_erase.mp hj).1
      rw [hj1, neg_one_mul] at hpos
      have hneg : ψ ⬝ᵥ G.g j < 0 := neg_pos.mp hpos
      rw [G.eval_apply_dotProduct]
      exact le_of_lt hneg
    · refine ⟨iA, Finset.mem_erase.mpr ⟨hiA0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ iA, hiA1⟩⟩, ?_⟩
      have hpos := hψpos iA hiA0
      rw [hiA1, one_mul, ← G.eval_apply_dotProduct] at hpos
      exact hpos
    · refine ⟨jB, Finset.mem_erase.mpr ⟨hjB0,
        Finset.mem_filter.mpr ⟨Finset.mem_univ jB, hjB1⟩⟩, ?_⟩
      have hpos := hψpos jB hjB0
      rw [hjB1, neg_one_mul, ← G.eval_apply_dotProduct] at hpos
      exact neg_pos.mp hpos
    · intro i hi
      have hi0 : i ≠ i₀ := by
        intro h
        apply hi
        rw [h, G.eval_apply_dotProduct]
        exact hψ0
      rcases hεsign i with h1 | h1
      · left
        exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩
      · right
        exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩

/-- The partition property implies the weak Gale sign condition: for every deleted
point there is a functional vanishing there with the right signs on the two sides. -/
lemma larmanPartition_to_galeSignWeak {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (h : LarmanPartition x) :
    ∃ A B : Finset (Fin n), A ∪ B = Finset.univ ∧ Disjoint A B ∧
      ∀ i₀ : Fin n, ∃ ψ : Fin (n - d - 1) → ℝ,
        ψ ⬝ᵥ G.g i₀ = 0 ∧ (∀ i ∈ A.erase i₀, 0 ≤ ψ ⬝ᵥ G.g i) ∧
        (∀ j ∈ B.erase i₀, ψ ⬝ᵥ G.g j ≤ 0) ∧
        (∃ i ∈ A.erase i₀, 0 < ψ ⬝ᵥ G.g i) ∧ (∃ j ∈ B.erase i₀, ψ ⬝ᵥ G.g j < 0) := by
  obtain ⟨A, B, hAB, hdisj, hpart⟩ := h
  refine ⟨A, B, hAB, hdisj, fun i₀ => ?_⟩
  have hdisj' : Disjoint (A.erase i₀) (B.erase i₀) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hi)
      (Finset.mem_of_mem_erase hj)
  obtain ⟨w, hwdep, hwA, hwB, hwApos, hwBneg, hwsupp⟩ :=
    inter_to_dep_convexHull hdisj' (hpart i₀)
  have hmem : w ∈ LinearMap.range G.eval := by
    rw [G.range_eval]
    exact LinearMap.mem_ker.mpr hwdep
  obtain ⟨ψ, hψ⟩ := hmem
  have hw0 : w i₀ = 0 := by
    by_contra hne
    rcases hwsupp i₀ hne with h | h
    · exact Finset.notMem_erase i₀ A h
    · exact Finset.notMem_erase i₀ B h
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← G.eval_apply_dotProduct, hψ]
    exact hw0
  · intro i hi
    rw [← G.eval_apply_dotProduct, hψ]
    exact hwA i hi
  · intro j hj
    rw [← G.eval_apply_dotProduct, hψ]
    exact hwB j hj
  · obtain ⟨i, hi, hpos⟩ := hwApos
    exact ⟨i, hi, by
      rw [← G.eval_apply_dotProduct, hψ]
      exact hpos⟩
  · obtain ⟨j, hj, hneg⟩ := hwBneg
    exact ⟨j, hj, by
      rw [← G.eval_apply_dotProduct, hψ]
      exact hneg⟩

/-!
# Phase 2, fourth lemma: the hemisphere sign-choice / existence lemma

The existence of the signs in `GaleSignCondition` is the hard core left open by
the Larman phase. On paper (see `~/workspace/lefttosolve/mcmullen-hemisphere.md`)
the sign condition is equivalent to a "fully surrounded" region pattern in the dual
hyperplane arrangement; the known proofs of that go through Borsuk–Ulam (not in
Mathlib) or Holmsen's unpublished elementary argument, so the existence itself is
not proved here. What IS proved here is the concrete supporting step the eventual
sign argument needs: Gale general position.
-/

/-- An affine function vanishing on `d + 1` affinely independent points is zero.
The differences of those points span `ℝ^d`, so the linear part vanishes; the
constant part then vanishes at any one of the points. -/
lemma affine_eq_zero_of_eq_zero_on {d n : ℕ} {x : Fin n → (Fin d → ℝ)} (hd : 1 ≤ d)
    {s : Finset (Fin n)} (hs : s.card = d + 1)
    (hindep : AffineIndependent ℝ (fun i : s => x i))
    {c : Fin d → ℝ} {δ : ℝ} (h : ∀ j ∈ s, c ⬝ᵥ x j + δ = 0) :
    c = 0 ∧ δ = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [hs]; omega)
  have hli : LinearIndependent ℝ
      (fun i : {i : s // i ≠ ⟨j₀, hj₀⟩} => x (i : Fin n) - x j₀) := by
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ (fun i : s => x i)
      ⟨j₀, hj₀⟩).mp hindep
    simpa only [vsub_eq_sub] using h0
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (α := ↥s)
    (by rw [Fintype.card_coe, hs]; omega) ⟨j₀, hj₀⟩
  haveI : Nonempty {i : ↥s // i ≠ ⟨j₀, hj₀⟩} := ⟨⟨b, hb⟩⟩
  have hcard : Fintype.card {i : ↥s // i ≠ ⟨j₀, hj₀⟩} = d := by
    have h1 : Fintype.card {i : ↥s // i = ⟨j₀, hj₀⟩} = 1 := Fintype.card_unique
    have h2 : Fintype.card {i : ↥s // i ≠ ⟨j₀, hj₀⟩} =
        Fintype.card ↥s - Fintype.card {i : ↥s // i = ⟨j₀, hj₀⟩} :=
      Fintype.card_subtype_compl _
    rw [Fintype.card_coe, hs, h1] at h2
    omega
  have hspan : Submodule.span ℝ (Set.range
      (fun i : {i : s // i ≠ ⟨j₀, hj₀⟩} => x (i : Fin n) - x j₀)) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by
      rw [hcard, Module.finrank_pi, Fintype.card_fin])
  have hdiff : ∀ i : {i : s // i ≠ ⟨j₀, hj₀⟩}, c ⬝ᵥ (x (i : Fin n) - x j₀) = 0 := by
    intro i
    rw [dotProduct_sub]
    linear_combination h i.1.1 i.1.2 - h j₀ hj₀
  have hc : c = 0 := by
    funext k
    have hmem : (Pi.single k (1 : ℝ) : Fin d → ℝ) ∈ Submodule.span ℝ (Set.range
        (fun i : {i : s // i ≠ ⟨j₀, hj₀⟩} => x (i : Fin n) - x j₀)) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have hck : c ⬝ᵥ (Pi.single k (1 : ℝ) : Fin d → ℝ) = 0 := by
      rw [← ha, dotProduct_sum_smul]
      apply Finset.sum_eq_zero
      intro i _
      rw [hdiff i, mul_zero]
    have hck2 : c k = c ⬝ᵥ (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
      show c k = ∑ j, c j * (Pi.single k (1 : ℝ) : Fin d → ℝ) j
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne hjk]
      · simp
    simp only [hck2, hck, Pi.zero_apply]
  refine ⟨hc, ?_⟩
  have h0 := h j₀ hj₀
  rw [hc] at h0
  simpa using h0

/-- A dependency supported on a small set is zero: if `w` is an affine dependency
of `x` and `w` vanishes outside a set `I` of `≤ n - d - 1` indices, then `w = 0`.
The dependency is an affine function (via `ker_comb_eq_range_affineFun`); it
vanishes on the complementary `≥ d + 1` points, so it is zero by
`affine_eq_zero_of_eq_zero_on`. -/
lemma GaleDiagram.comb_eq_zero_of_support {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (hGen : ∀ s : Finset (Fin n), s.card = d + 1 → AffineIndependent ℝ (fun i : s => x i))
    {I : Finset (Fin n)} (hI : I.card ≤ n - d - 1)
    {w : Fin n → ℝ} (hw : G.comb w = 0) (hsupp : ∀ i ∉ I, w i = 0) :
    w = 0 := by
  classical
  have hn' : d + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn
  obtain ⟨s₀, _, hs₀card⟩ := Finset.exists_subset_card_eq hn'
  have hrange : LinearMap.range (depMap x) = ⊤ :=
    range_depMap_eq_top x hs₀card hd (hGen s₀ hs₀card)
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀⟩ := hne
  have hwker : w ∈ LinearMap.ker G.comb := LinearMap.mem_ker.mpr hw
  rw [← GaleDiagram.ker_comb_eq_range_affineFun G hrange i₀] at hwker
  obtain ⟨⟨c, δ⟩, hcd⟩ := hwker
  have hJ : d + 1 ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, hsJ, hscard⟩ := Finset.exists_subset_card_eq hJ
  have hvan : ∀ j ∈ s, c ⬝ᵥ x j + δ = 0 := by
    intro j hj
    have hjI : j ∉ I := (Finset.mem_sdiff.mp (hsJ hj)).2
    have h1 := congrFun hcd j
    rw [GaleDiagram.affineFun_apply] at h1
    rw [h1]
    exact hsupp j hjI
  obtain ⟨hc, hδ⟩ := affine_eq_zero_of_eq_zero_on hd hscard (hGen s hscard) hvan
  funext j
  have h1 := congrFun hcd j
  rw [GaleDiagram.affineFun_apply, hc, hδ] at h1
  simpa using h1.symm

/-- A relation among few Gale points is zero: if `a` is a coefficient vector on a
set `I` of `≤ n - d - 1` indices with `∑ i, a i • G.g i = 0`, then `a = 0`.
Extend `a` to a weight vector on all of `Fin n` (zero off `I`) and apply
`comb_eq_zero_of_support`. -/
lemma GaleDiagram.eq_zero_of_sum_gale_eq_zero {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (hGen : ∀ s : Finset (Fin n), s.card = d + 1 → AffineIndependent ℝ (fun i : s => x i))
    {I : Finset (Fin n)} (hI : I.card ≤ n - d - 1)
    {a : ↥I → ℝ} (ha : ∑ i, a i • G.g i = 0) : a = 0 := by
  classical
  let w : Fin n → ℝ := fun j => if h : j ∈ I then a ⟨j, h⟩ else 0
  have hw_eq : ∀ i : ↥I, w (i : Fin n) = a i := by
    intro i
    show (if h : (i : Fin n) ∈ I then a ⟨(i : Fin n), h⟩ else 0) = a i
    rw [dif_pos i.2]
  have hwcomb : G.comb w = 0 := by
    rw [G.comb_apply]
    have h1 : (∑ j, w j • G.g j) = ∑ i, a i • G.g i := by
      have h2 : (∑ i : ↥I, a i • G.g i) = ∑ i : ↥I, w (i : Fin n) • G.g i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hw_eq i]
      calc (∑ j, w j • G.g j) = ∑ j ∈ I, w j • G.g j :=
            (Finset.sum_subset (Finset.subset_univ I)
              (fun j _ hj => by
                have hwj : w j = 0 := dif_neg hj
                rw [hwj, zero_smul])).symm
        _ = ∑ i : ↥I, w (i : Fin n) • G.g i :=
            (Finset.sum_coe_sort I (fun j => w j • G.g j)).symm
        _ = ∑ i, a i • G.g i := h2.symm
    rw [h1, ha]
  have hw0 : w = 0 :=
    GaleDiagram.comb_eq_zero_of_support G hd hn hGen hI hwcomb (by
      intro j hj
      show (if h : j ∈ I then a ⟨j, h⟩ else 0) = 0
      exact dif_neg hj)
  funext i
  rw [← hw_eq i]
  exact congrFun hw0 (i : Fin n)

/-- Gale general position: any `≤ n - d - 1` Gale points are linearly independent,
assuming the points of `x` are in general position (every `d + 1` affinely
independent). This is the supporting step the eventual sign argument needs: it is
what makes the "bad" sets proper subspaces. -/
lemma GaleDiagram.linearIndependent_gale_of_card_le {d n : ℕ}
    {x : Fin n → (Fin d → ℝ)} (G : GaleDiagram x) (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (hGen : ∀ s : Finset (Fin n), s.card = d + 1 → AffineIndependent ℝ (fun i : s => x i))
    {I : Finset (Fin n)} (hI : I.card ≤ n - d - 1) :
    LinearIndependent ℝ (fun i : I => G.g i) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have ha0 := GaleDiagram.eq_zero_of_sum_gale_eq_zero G hd hn hGen hI ha
  exact congrFun ha0 i

/- ## The lambda to nu conversion

The conversion from the partition property to `McMullenProp d (2 * d + 1)` runs
through the Gale diagram. The existence of a good partition is still open (see
`mcmullen-larman.md` and `mcmullen-hemisphere.md`), so every lemma in this section
takes the needed sign / hemisphere property as an explicit hypothesis.

The chain is: the hemisphere property on the signed Gale points gives, by a
Farkas-type lemma, a strictly positive combination of the signed Gale points
summing to zero; that combination is a Gale dependency, hence an affine function
of the points, whose signs are the given signs; and that affine function is the
denominator of the projective transformation sending the points to convex
position. -/

/-- The linear combination map for an arbitrary finite family of vectors. -/
noncomputable def linComb {n m : ℕ} (s : Fin n → (Fin m → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun α := ∑ i, α i • s i
  map_add' α β := by
    show (∑ i, (α + β) i • s i) = (∑ i, α i • s i) + ∑ i, β i • s i
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, add_smul]
  map_smul' r α := by
    show (∑ i, (r • α) i • s i) = r • ∑ i, α i • s i
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

lemma linComb_apply {n m : ℕ} (s : Fin n → (Fin m → ℝ)) (α : Fin n → ℝ) :
    linComb s α = ∑ i, α i • s i := rfl

/-- The strictly positive combination lemma (a Farkas-type fact): if every nonzero
linear functional is strictly positive on some member of a finite family, then
some strictly positive combination of the family sums to zero. Note the spanning
hypothesis is not needed: the hemisphere hypothesis already implies it, since a
nonzero functional orthogonal to the whole family would contradict it. The proof
is Hahn-Banach separation of the open positive orthant from the kernel of the
combination map, followed by the finite-dimensional dual fact that a functional
vanishing on that kernel lies in the span of the coordinate functionals. -/
theorem exists_pos_comb_eq_zero_of_hemisphere {n m : ℕ}
    (s : Fin n → (Fin m → ℝ))
    (hhalf : ∀ ψ : Fin m → ℝ, ψ ≠ 0 → ∃ i, 0 < ψ ⬝ᵥ s i) :
    ∃ β : Fin n → ℝ, (∀ i, 0 < β i) ∧ ∑ i, β i • s i = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  -- the open positive orthant
  have hUconvex : Convex ℝ {α : Fin n → ℝ | ∀ i, 0 < α i} := by
    intro α hα β hβ a b ha hb hab
    simp only [Set.mem_setOf_eq] at hα hβ ⊢
    intro i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hα i))
        (mul_nonneg hb (le_of_lt (hβ i)))
    · have hb1 : b = 1 := by
        have ha0 : a = 0 := ha'.symm
        rw [ha0] at hab
        simpa using hab
      rw [show a = 0 from ha'.symm, hb1, zero_mul, one_mul, zero_add]
      exact hβ i
  have hUopen : IsOpen {α : Fin n → ℝ | ∀ i, 0 < α i} := by
    have hEq : {α : Fin n → ℝ | ∀ i, 0 < α i} =
        ⋂ i, (fun α : Fin n → ℝ => α i) ⁻¹' Set.Ioi 0 := by
      ext α
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  have hdisj : Disjoint {α : Fin n → ℝ | ∀ i, 0 < α i}
      (↑(LinearMap.ker (linComb s)) : Set (Fin n → ℝ)) := by
    rw [Set.disjoint_left]
    intro α hα hker
    simp only [Set.mem_setOf_eq] at hα
    rw [SetLike.mem_coe, LinearMap.mem_ker, linComb_apply] at hker
    exact hcon α hα hker
  obtain ⟨f, u, hfu, hfk⟩ := geometric_hahn_banach_open hUconvex hUopen
    (Submodule.convex (LinearMap.ker (linComb s))) hdisj
  -- `f` vanishes on the kernel of the combination map
  have hfker : ∀ α ∈ LinearMap.ker (linComb s), f α = 0 := by
    intro α hα
    have h1 : ∀ t : ℝ, u ≤ t * f α := by
      intro t
      have hmem : t • α ∈ LinearMap.ker (linComb s) := by
        rw [LinearMap.mem_ker, map_smul, LinearMap.mem_ker.mp hα, smul_zero]
      have h2 := hfk (t • α) (SetLike.mem_coe.mpr hmem)
      rwa [map_smul, smul_eq_mul] at h2
    by_contra hne
    have ht := h1 ((u - 1) / f α)
    rw [div_mul_cancel₀ _ hne] at ht
    linarith
  -- the vector `v i = f (single i 1)` has all coordinates `≤ 0`
  set v : Fin n → ℝ := fun i => f (Pi.single i (1 : ℝ)) with hvdef
  have hvdef' : ∀ i, v i = f (Pi.single i (1 : ℝ)) := fun i => rfl
  have hv : ∀ i, v i ≤ 0 := by
    intro i
    by_contra h
    push_neg at h
    set t := |u - f 1| / v i + 1 with htdef
    have ht0 : 0 ≤ t := by
      have hdiv : 0 ≤ |u - f 1| / v i := div_nonneg (abs_nonneg _) (le_of_lt h)
      rw [htdef]
      linarith
    have hmemU : (1 : Fin n → ℝ) + t • Pi.single i (1 : ℝ) ∈
        {α : Fin n → ℝ | ∀ j, 0 < α j} := by
      intro j
      by_cases hji : j = i
      · have hcomp : ((1 : Fin n → ℝ) + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j
            = 1 + t := by
          rw [hji]
          simp
        rw [hcomp]
        linarith [ht0]
      · have hcomp : ((1 : Fin n → ℝ) + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j
            = 1 := by
          simp [Pi.single_eq_of_ne hji]
        rw [hcomp]
        exact zero_lt_one
    have hlt := hfu _ hmemU
    have hfeq : f ((1 : Fin n → ℝ) + t • Pi.single i (1 : ℝ)) = f 1 + t * v i := by
      rw [map_add, map_smul, smul_eq_mul, hvdef']
    have hge : f 1 + t * v i ≥ u + v i := by
      have h1 : t * v i = |u - f 1| + v i := by
        rw [htdef, add_mul, div_mul_cancel₀ _ (ne_of_gt h), one_mul]
      rw [h1]
      have h2 : u - f 1 ≤ |u - f 1| := le_abs_self _
      linarith
    rw [hfeq] at hlt
    linarith
  -- the dual step: `v` is in the range of the transpose map
  have hker_le : ⨅ j, LinearMap.ker ((LinearMap.proj j) ∘ₗ linComb s) ≤
      LinearMap.ker (dotProductLin v) := by
    intro α hα
    rw [Submodule.mem_iInf] at hα
    rw [LinearMap.mem_ker, dotProductLin_apply]
    have hαker : linComb s α = 0 := by
      funext j
      show (linComb s α) j = 0
      have hj := hα j
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at hj
      exact hj
    have hfv : v ⬝ᵥ α = f α := by
      have hdecomp : ∀ γ : Fin n → ℝ, ∑ i, γ i • Pi.single i (1 : ℝ) = γ := by
        intro γ
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have h1 : f (∑ i, α i • Pi.single i (1 : ℝ)) = ∑ i, v i * α i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, hvdef']
        exact mul_comm _ _
      show (∑ i, v i * α i) = f α
      rw [← h1, hdecomp]
    rw [hfv]
    exact hfker α (LinearMap.mem_ker.mpr hαker)
  have hmem := mem_span_of_iInf_ker_le_ker hker_le
  obtain ⟨ψ, hψ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hvi : ∀ i, v i = ψ ⬝ᵥ s i := by
    intro i
    have h1 : dotProductLin v (Pi.single i (1 : ℝ)) = v i := by
      rw [dotProductLin_apply]
      show (∑ j, v j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j) = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have h2 : linComb s (Pi.single i (1 : ℝ)) = s i := by
      rw [linComb_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    rw [← hψ] at h1
    rw [← h1]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, h2, smul_eq_mul]
    rfl
  -- `ψ` must be zero, but then `f = 0`, contradicting the separation
  have hψne : ψ ≠ 0 := by
    intro hψ0
    have hv0 : v = 0 := by
      funext i
      rw [hvi i, hψ0]
      simp
    have hf0 : ∀ α : Fin n → ℝ, f α = 0 := by
      intro α
      have hdecomp : ∑ i, α i • Pi.single i (1 : ℝ) = α := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_eq_of_ne hij.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hstep : f α = ∑ i, α i * v i := by
        conv_lhs => rw [← hdecomp]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, hvdef']
      rw [hstep, hv0]
      simp
    have h1mem : (1 : Fin n → ℝ) ∈ {α : Fin n → ℝ | ∀ i, 0 < α i} := by
      intro i
      simp
    have hlt := hfu 1 h1mem
    rw [hf0 1] at hlt
    have h0mem : (0 : Fin n → ℝ) ∈ (↑(LinearMap.ker (linComb s)) : Set (Fin n → ℝ)) :=
      SetLike.mem_coe.mpr (LinearMap.ker (linComb s)).zero_mem
    have hle := hfk 0 h0mem
    rw [map_zero] at hle
    linarith
  obtain ⟨i, hi⟩ := hhalf ψ hψne
  rw [← hvi i] at hi
  exact absurd hi (not_lt_of_ge (hv i))

/-- From the hemisphere property on the signed Gale points, an affine functional
of the points whose signs are exactly the given signs. The hemisphere property
here is the two-point form the eventual `μ`-`λ` bridge will deliver; only one
point per halfspace is used. -/
lemma exists_affineFun_of_hemisphere {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hHemi : ∀ ψ : Fin (n - d - 1) → ℝ, ψ ≠ 0 →
      ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • G.g i) ∧ 0 < ψ ⬝ᵥ (ε j • G.g j)) :
    ∃ (c : Fin d → ℝ) (δ : ℝ), (∀ i, 0 < ε i * (c ⬝ᵥ x i + δ)) ∧
      (∀ i, c ⬝ᵥ x i + δ ≠ 0) := by
  classical
  have hεsq : ∀ i, ε i * ε i = 1 := by
    intro i
    rcases hε i with h | h <;> rw [h] <;> norm_num
  have hhalf : ∀ ψ : Fin (n - d - 1) → ℝ, ψ ≠ 0 →
      ∃ i, 0 < ψ ⬝ᵥ (ε i • G.g i) := by
    intro ψ hψ
    obtain ⟨i, -, -, hi, -⟩ := hHemi ψ hψ
    exact ⟨i, hi⟩
  obtain ⟨β, hβpos, hβ0⟩ :=
    exists_pos_comb_eq_zero_of_hemisphere (fun i => ε i • G.g i) hhalf
  -- the combination `β i * ε i` is a Gale dependency
  have hcomb : G.comb (fun i => β i * ε i) = 0 := by
    rw [G.comb_apply]
    have hsum : ∑ i, (β i * ε i) • G.g i = ∑ i, β i • (ε i • G.g i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
    rw [hsum]
    exact hβ0
  -- so it is an affine function of the points
  have hmem : (fun i => β i * ε i) ∈ LinearMap.range (GaleDiagram.affineFun x) := by
    rw [G.ker_comb_eq_range_affineFun h i₀, LinearMap.mem_ker]
    exact hcomb
  obtain ⟨⟨c, δ⟩, hcd⟩ := hmem
  refine ⟨c, δ, ?_, ?_⟩
  · intro i
    have hi := congrFun hcd i
    rw [GaleDiagram.affineFun_apply] at hi
    have hprod : ε i * (c ⬝ᵥ x i + δ) = β i := by
      rw [hi, mul_comm (β i) (ε i), ← mul_assoc, hεsq i, one_mul]
    rw [hprod]
    exact hβpos i
  · intro i
    have hi := congrFun hcd i
    rw [GaleDiagram.affineFun_apply] at hi
    have hprod : ε i * (c ⬝ᵥ x i + δ) = β i := by
      rw [hi, mul_comm (β i) (ε i), ← mul_assoc, hεsq i, one_mul]
    have hpos : 0 < ε i * (c ⬝ᵥ x i + δ) := by
      rw [hprod]
      exact hβpos i
    intro h0
    rw [h0, mul_zero] at hpos
    exact (lt_irrefl 0) hpos

/- ## The projective transformation and convex position -/

/-- The lift of a point of `R^d` to the affine hyperplane in `R^(d+1)`. -/
def liftPt {d : ℕ} (p : Fin d → ℝ) : Fin d ⊕ Unit → ℝ := Sum.elim p (fun _ => 1)

lemma liftPt_inl {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : liftPt p (Sum.inl k) = p k :=
  rfl

lemma liftPt_inr {d : ℕ} (p : Fin d → ℝ) : liftPt p (Sum.inr ()) = 1 := rfl

/-- Scratch-level mirror of the statement file's `ConvexPos`: no point of `y` lies
in the convex hull of the others. -/
def ConvexPos' {d n : ℕ} (y : Fin n → (Fin d → ℝ)) : Prop :=
  ∀ i, y i ∉ convexHull ℝ (y '' {j | j ≠ i})

/-- Scratch-level mirror of the statement file's `ProjToConvex`. -/
def ProjToConvex' {d n : ℕ} (x : Fin n → (Fin d → ℝ)) : Prop :=
  ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ),
    (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
        (Matrix.of fun (_ : Unit) j => c j)
        (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0 ∧
    (∀ i, c ⬝ᵥ x i + δ ≠ 0) ∧
    ConvexPos' (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))

/-- The determinant of the block matrix with `A = 1`, by the Schur complement. -/
lemma det_fromBlocks_one_of {d : ℕ} (b c : Fin d → ℝ) (δ : ℝ) :
    (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ)
        (Matrix.of fun i (_ : Unit) => b i)
        (Matrix.of fun (_ : Unit) j => c j)
        (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det = δ - c ⬝ᵥ b := by
  rw [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
  simp [Matrix.mul_apply, Matrix.of_apply, dotProduct]

/-- The hemisphere property on the Gale diagram, together with an affine functional
with the prescribed signs, forces the projective image into convex position.
This is step (b) of the lambda to nu conversion: the sign argument contradicts
the hemisphere property via a Gale dependency built from the supposed convex
relation in the image. -/
lemma convexPos'_of_affineFun {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hHemi : ∀ ψ : Fin (n - d - 1) → ℝ, ψ ≠ 0 →
      ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • G.g i) ∧ 0 < ψ ⬝ᵥ (ε j • G.g j))
    (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ) (δ : ℝ)
    (hdet : (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b i)
        (Matrix.of fun (_ : Unit) j => c j)
        (Matrix.of fun (_ : Unit) (_ : Unit) => δ)).det ≠ 0)
    (hne : ∀ i, c ⬝ᵥ x i + δ ≠ 0)
    (hsign : ∀ i, 0 < ε i * (c ⬝ᵥ x i + δ)) :
    ConvexPos' (fun i => (c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) := by
  classical
  set M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ := Matrix.fromBlocks A
      (Matrix.of fun i (_ : Unit) => b i) (Matrix.of fun (_ : Unit) j => c j)
      (Matrix.of fun (_ : Unit) (_ : Unit) => δ) with hMdef
  -- `M.mulVec ·` is injective, since `det M ≠ 0`.
  have hMinj : Function.Injective (M.mulVec ·) := by
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    intro u v huv
    have key : ∀ w : Fin d ⊕ Unit → ℝ, M⁻¹.mulVec (M.mulVec w) = w := by
      intro w
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    have h1 := congrArg (fun w => M⁻¹.mulVec w) huv
    rw [key u, key v] at h1
    exact h1
  -- The lift of the projective image.
  have hlift : ∀ i, liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) =
      (c ⬝ᵥ x i + δ)⁻¹ • M.mulVec (liftPt (x i)) := by
    intro i
    have hM : M.mulVec (liftPt (x i)) =
        Sum.elim (A.mulVec (x i) + b) (fun _ : Unit => c ⬝ᵥ x i + δ) := by
      rw [hMdef, Matrix.fromBlocks_mulVec]
      have hcomp1 : (liftPt (x i)) ∘ Sum.inl = x i := by funext k; rfl
      have hcomp2 : (liftPt (x i)) ∘ Sum.inr = (fun _ : Unit => (1 : ℝ)) := by
        funext _; rfl
      rw [hcomp1, hcomp2]
      congr 1
      · congr 1
        funext k
        simp [Matrix.mulVec, dotProduct, Matrix.of_apply]
      · funext _
        simp [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hM]
    funext k
    cases k with
    | inl k => simp only [liftPt, Sum.elim_inl, Pi.smul_apply]
    | inr _ =>
      simp only [liftPt, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        inv_mul_cancel₀ (hne i)]
  -- The key scalar identity: `M.mulVec (liftPt (x i)) = (f i) • liftPt (y i)`.
  have hMlift : ∀ i, M.mulVec (liftPt (x i)) =
      (c ⬝ᵥ x i + δ) • liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)) := by
    intro i
    rw [hlift i, smul_smul, mul_inv_cancel₀ (hne i), one_smul]
  intro j hj
  -- Rewrite the deleted index set as an erased finset.
  have hset : {k : Fin n | k ≠ j} = ↑(Finset.univ.erase j) := by
    ext k
    simp [Finset.mem_erase]
  rw [hset] at hj
  obtain ⟨α, hα0, hαsupp, hα1, hαp⟩ := exists_weights_of_mem_convexHull hj
  -- The coefficients of the affine relation in `x`.
  set β : Fin n → ℝ := fun i => α i * (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ) with hβdef
  -- Lift the convex combination to the hyperplane.
  have hliftcomb : ∑ i ∈ Finset.univ.erase j,
        α i • liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))
      = liftPt ((c ⬝ᵥ x j + δ)⁻¹ • (A.mulVec (x j) + b)) := by
    funext k
    cases k with
    | inl k =>
      have hk := congrFun hαp k
      simp only [Finset.sum_apply, Pi.smul_apply, liftPt, Sum.elim_inl] at hk ⊢
      exact hk
    | inr _ =>
      simp only [Finset.sum_apply, Pi.smul_apply, liftPt, Sum.elim_inr, smul_eq_mul,
        mul_one]
      exact hα1
  -- Transfer through `M` (using injectivity) to a lifted relation in `x`.
  have hU : ∑ i ∈ Finset.univ.erase j, β i • liftPt (x i) = liftPt (x j) := by
    apply hMinj
    show M.mulVec (∑ i ∈ Finset.univ.erase j, β i • liftPt (x i)) =
      M.mulVec (liftPt (x j))
    have h1 : M.mulVec (∑ i ∈ Finset.univ.erase j, β i • liftPt (x i))
        = ∑ i ∈ Finset.univ.erase j, β i • (M.mulVec (liftPt (x i))) := by
      rw [← Matrix.mulVecLin_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Matrix.mulVecLin_apply]
    rw [h1]
    have h2 : ∀ i ∈ Finset.univ.erase j,
        β i • (M.mulVec (liftPt (x i)))
        = α i • ((c ⬝ᵥ x j + δ) •
            liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))) := by
      intro i _
      rw [hβdef]
      show (α i * (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ)) • (M.mulVec (liftPt (x i))) = _
      rw [hMlift i, smul_smul, div_mul_cancel₀ _ (hne i), ← smul_smul]
    rw [Finset.sum_congr rfl h2]
    have h3 : (∑ i ∈ Finset.univ.erase j,
          α i • ((c ⬝ᵥ x j + δ) •
            liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))))
        = (c ⬝ᵥ x j + δ) • liftPt ((c ⬝ᵥ x j + δ)⁻¹ • (A.mulVec (x j) + b)) := by
      have hterm : ∀ i ∈ Finset.univ.erase j,
          α i • ((c ⬝ᵥ x j + δ) •
            liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b)))
          = (c ⬝ᵥ x j + δ) • (α i •
            liftPt ((c ⬝ᵥ x i + δ)⁻¹ • (A.mulVec (x i) + b))) := by
        intro i _
        rw [smul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hliftcomb]
    rw [h3, hMlift j]
  -- Read off the two components of the lifted relation.
  have hβ1 : ∑ i ∈ Finset.univ.erase j, β i = 1 := by
    have h := congrFun hU (Sum.inr ())
    simpa [Finset.sum_apply, Pi.smul_apply, liftPt, Sum.elim_inr, smul_eq_mul,
      mul_one] using h
  have hβx : ∑ i ∈ Finset.univ.erase j, β i • x i = x j := by
    funext k
    have h := congrFun hU (Sum.inl k)
    simpa [Finset.sum_apply, Pi.smul_apply, liftPt, Sum.elim_inl] using h
  -- The Gale dependency: `β` off `j`, and `-1` at `j`.
  set w : Fin n → ℝ := Function.update β j (-1) with hwdef
  have hwj : w j = -1 := by simp [hwdef]
  have hwi : ∀ i ∈ Finset.univ.erase j, w i = β i := by
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hwdef, hne]
  have hwsum : ∑ i, w i • x i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => w i • x i) (Finset.mem_univ j), hwj]
    have hsum : ∑ i ∈ Finset.univ.erase j, w i • x i =
        ∑ i ∈ Finset.univ.erase j, β i • x i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hwi i hi]
    rw [hsum, hβx]
    simp
  have hwsum0 : ∑ i, w i = 0 := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j), hwj,
      Finset.sum_congr rfl hwi, hβ1]
    norm_num
  -- `w` is a Gale dependency, hence an evaluation on the Gale diagram.
  have hwker : w ∈ LinearMap.ker (depMap x) := by
    rw [LinearMap.mem_ker, depMap_apply]
    exact Prod.ext hwsum hwsum0
  have hwrange : w ∈ LinearMap.range G.eval := by
    rw [G.range_eval]
    exact hwker
  obtain ⟨ψ, hψ⟩ := hwrange
  have hψi : ∀ i, ψ ⬝ᵥ G.g i = w i := by
    intro i
    rw [← G.eval_apply_dotProduct, hψ]
  -- The signed dot products of `ψ' = -ε j • ψ`.
  set ψ' : Fin (n - d - 1) → ℝ := (-ε j) • ψ with hψ'def
  have hψ'ne : ψ' ≠ 0 := by
    intro h0
    have h1 : ψ' ⬝ᵥ (ε j • G.g j) = 1 := by
      rw [hψ'def, smul_dotProduct, dotProduct_smul, hψi j, hwj, smul_eq_mul,
        smul_eq_mul]
      have hεj : ε j * ε j = 1 := by
        rcases hε j with h | h <;> rw [h] <;> norm_num
      calc (-ε j) * (ε j * (-1)) = ε j * ε j := by ring
        _ = 1 := hεj
    rw [h0] at h1
    simp at h1
  have hdot : ∀ i, ψ' ⬝ᵥ (ε i • G.g i) = (-ε j) * ε i * w i := by
    intro i
    rw [hψ'def, smul_dotProduct, dotProduct_smul, hψi i]
    simp [smul_eq_mul, mul_assoc]
  -- Off `j`, the signed dot product is nonpositive.
  have hpos : ∀ i, i ≠ j → ψ' ⬝ᵥ (ε i • G.g i) ≤ 0 := by
    intro i hij
    rw [hdot i, hwi i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩), hβdef]
    show (-ε j) * ε i * (α i * (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ)) ≤ 0
    -- `ε i * ε j * β i ≥ 0`, since `α i ≥ 0` and `f j / f i` has sign `ε j * ε i`.
    have hαi : 0 ≤ α i := hα0 i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have hrat : 0 < (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ) * (ε j * ε i) := by
      have h1 : 0 < ε j * (c ⬝ᵥ x j + δ) := hsign j
      have h2 : 0 < ε i * (c ⬝ᵥ x i + δ) := hsign i
      have heq : (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ) * (ε j * ε i)
          = (ε j * (c ⬝ᵥ x j + δ)) / (ε i * (c ⬝ᵥ x i + δ)) := by
        have hεi : ε i * ε i = 1 := by
          rcases hε i with h | h <;> rw [h] <;> norm_num
        rw [div_mul_eq_mul_div, mul_comm ((c ⬝ᵥ x j + δ)) (ε j * ε i),
          div_eq_div_iff (hne i) (by
            apply mul_ne_zero
            · rcases hε i with h | h <;> rw [h] <;> norm_num
            · exact hne i)]
        linear_combination ((ε j * (c ⬝ᵥ x j + δ)) * (c ⬝ᵥ x i + δ)) * hεi
      rw [heq]
      exact div_pos h1 h2
    have h5 : 0 ≤ α i * ((c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ) * (ε j * ε i)) :=
      mul_nonneg hαi (le_of_lt hrat)
    -- Rearrange to `(-ε j) * ε i * β i ≤ 0`.
    have h6 : (-ε j) * ε i * (α i * (c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ))
        = -(α i * ((c ⬝ᵥ x j + δ) / (c ⬝ᵥ x i + δ) * (ε j * ε i))) := by
      ring
    rw [h6]
    exact neg_nonpos.mpr h5
  -- But the hemisphere property gives two indices with positive signed dot product.
  obtain ⟨i, j', hij', hposi, hposj'⟩ := hHemi ψ' hψ'ne
  have hi : i = j := by
    by_contra hne
    exact absurd hposi (not_lt_of_ge (hpos i hne))
  have hj' : j' = j := by
    by_contra hne
    exact absurd hposj' (not_lt_of_ge (hpos j' hne))
  exact hij' (hi.trans hj'.symm)

/-- The full lambda to nu conversion for general `n`: the hemisphere property on the
Gale diagram implies the configuration is projectively transformable to convex
position. The functional is supplied by the Farkas lemma `exists_affineFun_of_hemisphere`,
and the block matrix is chosen with `A = 1` and `b = 0` or `b = c` so that its
determinant `δ - c ⬝ᵥ b` is nonzero. -/
lemma projToConvex'_of_hemisphere {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (G : GaleDiagram x) (h : LinearMap.range (depMap x) = ⊤) (i₀ : Fin n)
    (ε : Fin n → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hHemi : ∀ ψ : Fin (n - d - 1) → ℝ, ψ ≠ 0 →
      ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • G.g i) ∧ 0 < ψ ⬝ᵥ (ε j • G.g j)) :
    ProjToConvex' x := by
  obtain ⟨c, δ, hsign, hne⟩ := exists_affineFun_of_hemisphere G h i₀ ε hε hHemi
  -- Choose `b` so that `δ - c ⬝ᵥ b ≠ 0`: `b = 0` if `δ ≠ 0`, else `b = c`.
  by_cases hδ : δ = 0
  · -- `δ = 0`, so `c ≠ 0` (else `f i₀ = 0`); take `b = c`, `det = -‖c‖² < 0`.
    have hc : c ≠ 0 := by
      intro hcz
      have := hne i₀
      rw [hcz, hδ] at this
      simp at this
    refine ⟨1, c, c, δ, ?_, hne, ?_⟩
    · rw [det_fromBlocks_one_of]
      have h1 : c ⬝ᵥ c ≠ 0 := by
        rw [ne_eq, dotProduct_self_eq_zero]
        exact hc
      have h2 : δ - c ⬝ᵥ c ≠ 0 := by
        rw [hδ]
        exact sub_ne_zero.mpr h1.symm
      exact h2
    · exact convexPos'_of_affineFun G h i₀ ε hε hHemi 1 c c δ (by
        rw [det_fromBlocks_one_of, hδ]
        have h1 : c ⬝ᵥ c ≠ 0 := by
          rw [ne_eq, dotProduct_self_eq_zero]
          exact hc
        exact sub_ne_zero.mpr h1.symm) hne hsign
  · -- `δ ≠ 0`; take `b = 0`, `det = δ`.
    refine ⟨1, 0, c, δ, ?_, hne, ?_⟩
    · rw [det_fromBlocks_one_of]
      simp [hδ]
    · exact convexPos'_of_affineFun G h i₀ ε hε hHemi 1 0 c δ (by
        rw [det_fromBlocks_one_of]
        simp [hδ]) hne hsign

/-- General position gives `range (depMap x) = ⊤`, via a `(d+1)`-subset. -/
lemma range_depMap_eq_top_of_genPos {d n : ℕ} (hn : d + 1 ≤ n) (hd : 1 ≤ d)
    {x : Fin n → (Fin d → ℝ)}
    (hGen : ∀ s : Finset (Fin n), s.card = d + 1 →
      AffineIndependent ℝ (fun i : s => x i)) :
    LinearMap.range (depMap x) = ⊤ := by
  apply range_depMap_eq_top x (s := Finset.image (Fin.castLE hn) Finset.univ)
  · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hn)]
    simp
  · exact hd
  · exact hGen _ (by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hn)]
      simp)

/-- The conditional lambda to nu conversion: if the hemisphere property holds for
the Gale diagram of every `(2d+1)`-point configuration in general position (with
suitable signs), then every such configuration is projectively transformable to
convex position. The hemisphere property itself is the mu to lambda bridge, still
to be proved from the partition property. -/
theorem lambda_nu_conversion {d : ℕ} (hd : 2 ≤ d)
    (hHemi : ∀ {x : Fin (2 * d + 1) → (Fin d → ℝ)} (G : GaleDiagram x),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d + 1 →
        AffineIndependent ℝ (fun i : s => x i)) →
      ∃ ε : Fin (2 * d + 1) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ ψ : Fin (2 * d + 1 - d - 1) → ℝ, ψ ≠ 0 →
          ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • G.g i) ∧ 0 < ψ ⬝ᵥ (ε j • G.g j)) :
    ∀ x : Fin (2 * d + 1) → (Fin d → ℝ),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d + 1 →
        AffineIndependent ℝ (fun i : s => x i)) → ProjToConvex' x := by
  intro x hGen
  have hrange : LinearMap.range (depMap x) = ⊤ :=
    range_depMap_eq_top_of_genPos (by omega) (by omega) hGen
  have hG : Nonempty (GaleDiagram x) := ⟨GaleDiagram.ofRangeTop x hrange⟩
  obtain ⟨G⟩ := hG
  obtain ⟨ε, hε, hH⟩ := hHemi G hGen
  exact projToConvex'_of_hemisphere G hrange (⟨0, by omega⟩ : Fin (2 * d + 1))
    ε hε hH


/- ## The mu-lambda bridge (lemma 6) -/

/- Central projection onto an affine hyperplane, and the counting bounds
   it needs. See `~/workspace/lefttosolve/mcmullen-mu-lambda.md`. -/


/-- Dotting with a standard basis vector picks out a coordinate. -/
lemma dotProduct_single_one {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    ((Pi.single i (1 : ℝ) : Fin d → ℝ)) ⬝ᵥ v = v i := by
  show (∑ j, ((Pi.single i (1 : ℝ) : Fin d → ℝ)) j * v j) = v i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_apply, hji]
  · intro hi'
    exact absurd (Finset.mem_univ i) hi'

/-- Dotting with a standard basis vector on the right picks out a coordinate. -/
lemma dotProduct_single_one_right {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    v ⬝ᵥ (Pi.single i (1 : ℝ) : Fin d → ℝ) = v i := by
  rw [dotProduct_comm]
  exact dotProduct_single_one v i

/-- A nonzero finite family of vectors in `ℝ^d` is not contained in any
hyperplane through the origin: there is a vector whose dot product with
every member is nonzero. Proved by induction on the finite index set:
for each new vector, at most one value of the parameter `t` along a
transverse direction can spoil a good direction, and `ℝ` is infinite. -/
lemma exists_dotProduct_ne_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → (Fin d → ℝ)) (hv : ∀ i, v i ≠ 0) :
    ∃ a : Fin d → ℝ, ∀ i, a ⬝ᵥ v i ≠ 0 := by
  classical
  suffices h : ∀ (s : Finset (Fin d → ℝ)), (∀ w ∈ s, w ≠ 0) →
      ∃ a : Fin d → ℝ, ∀ w ∈ s, a ⬝ᵥ w ≠ 0 by
    obtain ⟨a, ha⟩ := h (Finset.image v Finset.univ) (fun w hw => by
      rw [Finset.mem_image] at hw
      obtain ⟨i, -, rfl⟩ := hw
      exact hv i)
    exact ⟨a, fun i => ha (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => intro _; exact ⟨0, fun w hw => (Finset.notMem_empty w hw).elim⟩
  | insert w s hw ih =>
    intro hs
    obtain ⟨a₀, ha₀⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    have hw0 : w ≠ 0 := hs w (Finset.mem_insert_self w s)
    -- A direction `b` transverse to `w`.
    obtain ⟨b, hb⟩ : ∃ b : Fin d → ℝ, b ⬝ᵥ w ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hw0 (funext h)
      exact ⟨(Pi.single i (1 : ℝ) : Fin d → ℝ), by
        rw [dotProduct_single_one]
        exact hi⟩
    -- The bad values of `t`: `t = -(a₀ ⬝ᵥ u) / (b ⬝ᵥ u)` for `u ∈ s`,
    -- plus `t = -(a₀ ⬝ᵥ w) / (b ⬝ᵥ w)`.
    let bad : Finset ℝ :=
      (Finset.image (fun u => -(a₀ ⬝ᵥ u) / (b ⬝ᵥ u)) s) ∪ {-(a₀ ⬝ᵥ w) / (b ⬝ᵥ w)}
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
      by_contra hcon
      push_neg at hcon
      exact Set.infinite_univ
        (Set.Finite.subset bad.finite_toSet (fun t _ => hcon t))
    refine ⟨a₀ + t • b, fun u hu => ?_⟩
    have hdot : ∀ u : Fin d → ℝ, (a₀ + t • b) ⬝ᵥ u = (a₀ ⬝ᵥ u) + t * (b ⬝ᵥ u) := by
      intro u
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · rw [hdot]
      intro hzero
      apply ht
      rw [Finset.mem_union]
      right
      rw [Finset.mem_singleton]
      rw [eq_div_iff hb]
      linarith [hzero]
    · rw [hdot]
      by_cases hbu : b ⬝ᵥ u = 0
      · rw [hbu, mul_zero, add_zero]
        exact ha₀ u hu
      · intro hzero
        apply ht
        rw [Finset.mem_union]
        left
        rw [Finset.mem_image]
        refine ⟨u, hu, ?_⟩
        rw [div_eq_iff hbu]
        linarith [hzero]

/-- The kernel of a nonzero dot-product functional on `Fin d → ℝ` has
finrank `d - 1` (rank-nullity plus surjectivity). -/
lemma finrank_ker_dotProductLin {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dotProductLin a)) = d - 1 := by
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0
      exact absurd (Subsingleton.elim a 0) ha
    · exact hpos
  have hsurj : LinearMap.range (dotProductLin a) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push_neg at h
      exact ha (funext h)
    refine ⟨(r / a i) • (Pi.single i (1 : ℝ) : Fin d → ℝ), ?_⟩
    rw [dotProductLin_apply, dotProduct_smul, dotProduct_single_one_right,
      smul_eq_mul, div_mul_cancel₀ r hi]
  have h1 := LinearMap.finrank_range_add_finrank_ker (dotProductLin a)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at h1
  omega

/-- A basepoint on the affine hyperplane `{x | a ⬝ᵥ x = 1}`. -/
noncomputable def hyperBase {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) : Fin d → ℝ :=
  (a ⬝ᵥ a)⁻¹ • a

lemma dotProduct_hyperBase {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    a ⬝ᵥ hyperBase a ha = 1 := by
  have hpos : a ⬝ᵥ a ≠ 0 := by
    rw [ne_eq, dotProduct_self_eq_zero]
    exact ha
  rw [hyperBase, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos]

/-- A basis of the kernel of `a ⬝ᵥ ·`, indexed by `Fin (d - 1)`. -/
noncomputable def kerBasis {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    Module.Basis (Fin (d - 1)) ℝ (LinearMap.ker (dotProductLin a)) :=
  Module.finBasisOfFinrankEq ℝ _ (finrank_ker_dotProductLin a ha)

/-- Coordinates on the kernel, as a linear equivalence to `Fin (d - 1) → ℝ`. -/
noncomputable def kerCoord {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    (LinearMap.ker (dotProductLin a)) ≃ₗ[ℝ] (Fin (d - 1) → ℝ) :=
  (kerBasis a ha).repr.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (d - 1)))

/-- The linear map `x ↦ x - (a ⬝ᵥ x) • x₀`, the projection onto the kernel
direction along `x₀`. Written out explicitly rather than as
`LinearMap.id - LinearMap.smulRight …`, whose elaboration needs an
`IsScalarTower` instance that is not found here. -/
noncomputable def projMap {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (a ⬝ᵥ x) • hyperBase a ha
  map_add' x y := by
    show x + y - (a ⬝ᵥ (x + y)) • hyperBase a ha =
      (x - (a ⬝ᵥ x) • hyperBase a ha) + (y - (a ⬝ᵥ y) • hyperBase a ha)
    rw [dotProduct_add, add_smul]
    abel
  map_smul' r x := by
    show r • x - (a ⬝ᵥ (r • x)) • hyperBase a ha =
      r • (x - (a ⬝ᵥ x) • hyperBase a ha)
    rw [dotProduct_smul, smul_sub, smul_smul, smul_eq_mul]

/-- Central projection onto the hyperplane `{x | a ⬝ᵥ x = 1}`, followed by
coordinates on the kernel: `x ↦ kerCoord (x - (a ⬝ᵥ x) • x₀)`. -/
noncomputable def projCoord {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin (d - 1) → ℝ) :=
  (kerCoord a ha).toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (dotProductLin a)) (projMap a ha)
      (fun x => by
        have h1 : projMap a ha x = x - (a ⬝ᵥ x) • hyperBase a ha := rfl
        rw [LinearMap.mem_ker, dotProductLin_apply, h1, dotProduct_sub,
          dotProduct_smul, dotProduct_hyperBase a ha, smul_eq_mul, mul_one, sub_self])

lemma projCoord_apply {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0) (x : Fin d → ℝ) :
    projCoord a ha x = kerCoord a ha
      ⟨x - (a ⬝ᵥ x) • hyperBase a ha, by
        rw [LinearMap.mem_ker, dotProductLin_apply, dotProduct_sub, dotProduct_smul,
          dotProduct_hyperBase a ha, smul_eq_mul, mul_one, sub_self]⟩ := by
  simp only [projCoord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  congr 1

/-- If `a ⬝ᵥ v = 0` and the projection of `v` is zero, then `v = 0`: on the
kernel the projection is `kerCoord`, hence injective. (Stated separately so
no proof ever rewrites inside a subtype element's membership proof.) -/
lemma projCoord_eq_zero_of_dotProduct_eq_zero {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0)
    {v : Fin d → ℝ} (hv : a ⬝ᵥ v = 0) (h : projCoord a ha v = 0) : v = 0 := by
  rw [projCoord_apply] at h
  have hA0 : (⟨v - (a ⬝ᵥ v) • hyperBase a ha,
      by
        rw [LinearMap.mem_ker, dotProductLin_apply, dotProduct_sub, dotProduct_smul,
          dotProduct_hyperBase a ha, smul_eq_mul, mul_one, sub_self]⟩ :
      LinearMap.ker (dotProductLin a)) = 0 := by
    apply (kerCoord a ha).injective
    simp only [map_zero]
    exact h
  have hval : v - (a ⬝ᵥ v) • hyperBase a ha = 0 := congrArg Subtype.val hA0
  rw [hv, zero_smul, sub_zero] at hval
  exact hval

/-- On the hyperplane `{x | a ⬝ᵥ x = 1}`, the projection is injective:
it is `x ↦ kerCoord (x - x₀)` with `kerCoord` an equivalence. -/
lemma projCoord_injOn_hyperplane {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0)
    {x y : Fin d → ℝ} (hx : a ⬝ᵥ x = 1) (hy : a ⬝ᵥ y = 1)
    (h : projCoord a ha x = projCoord a ha y) : x = y := by
  rw [projCoord_apply, projCoord_apply] at h
  have h2 := (kerCoord a ha).injective h
  have h3 : x - (a ⬝ᵥ x) • hyperBase a ha = y - (a ⬝ᵥ y) • hyperBase a ha :=
    congrArg Subtype.val h2
  rw [hx, hy, one_smul] at h3
  have h4 : (x - hyperBase a ha) + hyperBase a ha = (y - hyperBase a ha) + hyperBase a ha :=
    congrArg (· + hyperBase a ha) h3
  rwa [sub_add_cancel, sub_add_cancel] at h4

/-- For points in a vector space, a sum-zero weighted subtraction is just
the weighted sum. -/
lemma weightedVSub_eq_sum_smul {d : ℕ} {ι : Type*} (p : ι → (Fin d → ℝ))
    {s : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 0) :
    s.weightedVSub p w = ∑ i ∈ s, w i • p i := by
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero (s := s) (w := w)
      (p := p) (h := hw) (b := (0 : Fin d → ℝ)),
    Finset.weightedVSubOfPoint_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [vsub_eq_sub, sub_zero]

/-- Scaling each vector of a linearly independent family by a nonzero scalar
preserves linear independence. -/
lemma linearIndependent_smul {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → (Fin d → ℝ)) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (h : LinearIndependent ℝ v) : LinearIndependent ℝ (fun i => c i • v i) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have h2 : ∑ j, (g j * c j) • v j = 0 := by
    have heq : (∑ j, (g j * c j) • v j) = ∑ j, g j • (c j • v j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
    rw [heq, hg]
  have h3 := h (fun j => g j * c j) h2 i
  exact (mul_eq_zero.mp h3).resolve_right (hc i)

/-- The image of a family on the hyperplane `{x | a ⬝ᵥ x = 1}` under the
central projection is affinely independent on every `≤ d`-subset, provided
the family itself is linearly independent on every `≤ d`-subset. An affine
relation among the projected points lifts, via linearity of `projCoord`
and the fact that the relation has total weight `0`, to a linear relation
among the original points. (The full family is NOT affinely independent:
there are more points than the dimension; only `≤ d`-subsets are.) -/
lemma affineIndependent_proj {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin d → ℝ) (ha : a ≠ 0) (p : ι → (Fin d → ℝ))
    (hp1 : ∀ i, a ⬝ᵥ p i = 1)
    (hlin : ∀ T : Finset ι, T.card ≤ d →
      LinearIndependent ℝ (fun i : ↥T => p i)) :
    ∀ T : Finset ι, T.card ≤ d →
      AffineIndependent ℝ (fun i : ↥T => projCoord a ha (p i)) := by
  intro T hT
  rw [affineIndependent_iff_of_fintype]
  intro w hw hws i
  -- The weighted subtraction of the projected points is the weighted sum.
  have hsum : ∑ j, w j • projCoord a ha (p j) = 0 := by
    rw [weightedVSub_eq_sum_smul (s := Finset.univ)
      (fun j : ↥T => projCoord a ha (p j)) hw] at hws
    exact hws
  -- Lift to a weighted sum of the original points; it is zero because its
  -- projection is zero and its dot product with `a` is zero.
  have hv : ∑ j, w j • p j = 0 := by
    have hlift : projCoord a ha (∑ j, w j • p j) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hsum
    -- The lifted vector has `a ⬝ᵥ · = 0` (total weight zero, `a ⬝ᵥ p j = 1`).
    have hdot : a ⬝ᵥ (∑ j, w j • p j) = 0 := by
      rw [← dotProductLin_apply, map_sum]
      simp only [map_smul, dotProductLin_apply, hp1, smul_eq_mul, mul_one]
      exact hw
    exact projCoord_eq_zero_of_dotProduct_eq_zero a ha hdot hlift
  -- Conclude from linear independence of `p` on `T`.
  have hli := (Fintype.linearIndependent_iff.mp (hlin T hT)) w hv
  exact hli i

/-- At most `d - 1` points of a family in general position in `ℝ^d` can lie
on a hyperplane through the origin: `d` of them would be linearly
independent inside a `(d - 1)`-dimensional kernel. -/
lemma card_filter_dotProduct_eq_zero_le {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → (Fin d → ℝ))
    (hGen : ∀ T : Finset ι, T.card ≤ d → LinearIndependent ℝ (fun i : ↥T => z i))
    (a : Fin d → ℝ) (ha : a ≠ 0) (hd : 1 ≤ d) :
    (Finset.univ.filter (fun i => a ⬝ᵥ z i = 0)).card ≤ d - 1 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show d ≤ (Finset.univ.filter (fun i => a ⬝ᵥ z i = 0)).card by omega)
  have hmem : ∀ i : ↥T, z i ∈ LinearMap.ker (dotProductLin a) := by
    intro i
    rw [LinearMap.mem_ker, dotProductLin_apply]
    have hi : (i : ι) ∈ Finset.univ.filter (fun i => a ⬝ᵥ z i = 0) := hTsub i.2
    rw [Finset.mem_filter] at hi
    exact hi.2
  have hw : LinearIndependent ℝ
      (fun i : ↥T => (⟨z i, hmem i⟩ : LinearMap.ker (dotProductLin a))) := by
    apply LinearIndependent.of_comp (LinearMap.ker (dotProductLin a)).subtype
    exact hGen T (by rw [hTcard])
  have hle := hw.fintype_card_le_finrank
  rw [Fintype.card_coe, hTcard, finrank_ker_dotProductLin a ha] at hle
  omega

/-- At most `d - 1` points of a family in general position in `ℝ^(d-1)`
can lie on one affine hyperplane. (The differences from a basepoint on
the hyperplane are `d - 1` linearly independent vectors in the kernel of
the defining functional, which has finrank `d - 2`.) -/
lemma card_filter_affineHyperplane_le {d : ℕ} (hd : 2 ≤ d) {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (q : ι → (Fin (d - 1) → ℝ))
    (hGen : ∀ T : Finset ι, T.card ≤ d →
      AffineIndependent ℝ (fun i : ↥T => q i))
    (ψ : Fin (d - 1) → ℝ) (hψ : ψ ≠ 0) (t : ℝ) :
    (Finset.univ.filter (fun i => ψ ⬝ᵥ q i = t)).card ≤ d - 1 := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (show d ≤ (Finset.univ.filter (fun i => ψ ⬝ᵥ q i = t)).card by omega)
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
  obtain ⟨i₀, hi₀⟩ := hTne
  -- The differences from `q i₀` are linearly independent (the `vsub` form
  -- of affine independence of `q` over `T`).
  have hli : LinearIndependent ℝ
      (fun j : {j : ↥T // j ≠ ⟨i₀, hi₀⟩} => q (j : ι) - q i₀) := by
    have hv := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun i : ↥T => q (i : ι)) ⟨i₀, hi₀⟩).mp (hGen T (by omega))
    simpa [vsub_eq_sub] using hv
  -- Every difference lies in the kernel of `ψ ⬝ᵥ ·`.
  have hmem : ∀ j : {j : ↥T // j ≠ ⟨i₀, hi₀⟩},
      q (j : ι) - q i₀ ∈ LinearMap.ker (dotProductLin ψ) := by
    intro j
    rw [LinearMap.mem_ker, dotProductLin_apply, dotProduct_sub]
    have hjT : ((j : ↥T) : ι) ∈ T := (j : ↥T).2
    have hj : ((j : ↥T) : ι) ∈ Finset.univ.filter (fun i => ψ ⬝ᵥ q i = t) :=
      hTsub hjT
    rw [Finset.mem_filter] at hj
    rw [hj.2]
    have hi₀f : i₀ ∈ Finset.univ.filter (fun i => ψ ⬝ᵥ q i = t) := hTsub hi₀
    rw [Finset.mem_filter] at hi₀f
    rw [hi₀f.2, sub_self]
  -- So the differences, as vectors in the kernel, are linearly independent.
  have hliK : LinearIndependent ℝ
      (fun j : {j : ↥T // j ≠ ⟨i₀, hi₀⟩} =>
        (⟨q (j : ι) - q i₀, hmem j⟩ : LinearMap.ker (dotProductLin ψ))) := by
    apply LinearIndependent.of_comp (LinearMap.ker (dotProductLin ψ)).subtype
    exact hli
  have hle := hliK.fintype_card_le_finrank
  have hcard : Fintype.card {j : ↥T // j ≠ ⟨i₀, hi₀⟩} = d - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_coe, hTcard]
  rw [hcard, finrank_ker_dotProductLin ψ hψ] at hle
  omega


/- The mu-lambda bridge (lemma 7): the partition property for `(2d+1)`-point
   sets in `ℝ^(d-1)` implies the hemisphere property for `(2d+1)`-point sets
   on `S^(d-1)`. See `~/workspace/lefttosolve/mcmullen-mu-lambda.md`. -/

/-- Linear independence on every `d`-subset implies linear independence on
every `≤ d`-subset (extend to a `d`-subset). -/
lemma linearIndependent_of_card_le {d n : ℕ} (hn : d ≤ n)
    {z : Fin n → (Fin d → ℝ)}
    (hGen : ∀ T : Finset (Fin n), T.card = d →
      LinearIndependent ℝ (fun i : ↥T => z i)) :
    ∀ T : Finset (Fin n), T.card ≤ d →
      LinearIndependent ℝ (fun i : ↥T => z i) := by
  intro T hT
  -- Extend `T` to a `d`-subset `T'`, by adding points outside `T`.
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (show d - T.card ≤ (Finset.univ \ T).card by
      rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
        Finset.inter_univ]
      omega)
  set T' := T ∪ S with hT'_def
  have hTsub : T ⊆ T' := Finset.subset_union_left
  have hT'disj : Disjoint T S := by
    rw [Finset.disjoint_right]
    intro i hi
    exact (Finset.mem_sdiff.mp (hSsub hi)).2
  have hT'card : T'.card = d := by
    rw [hT'_def, Finset.card_union_of_disjoint hT'disj, hScard]
    omega
  have hli := hGen T' hT'card
  have hinj : Function.Injective (fun i : ↥T => (⟨i.1, hTsub i.2⟩ : ↥T')) := by
    have hEq : (Subtype.val : ↥T' → Fin n) ∘
        (fun i : ↥T => (⟨i.1, hTsub i.2⟩ : ↥T')) =
          (Subtype.val : ↥T → Fin n) := rfl
    have hcomp : Function.Injective
        ((Subtype.val : ↥T' → Fin n) ∘
          (fun i : ↥T => (⟨i.1, hTsub i.2⟩ : ↥T'))) := by
      rw [hEq]
      exact Subtype.val_injective
    exact Function.Injective.of_comp hcomp
  exact hli.comp (fun i : ↥T => (⟨i.1, hTsub i.2⟩ : ↥T')) hinj

/-- Dotting with `ψ` on the kernel is dotting with the coordinate functional
`ψ' k = ψ ⬝ᵥ kerBasis k` on the coordinates. -/
lemma dotProduct_eq_dotProduct_kerCoord {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0)
    (ψ : Fin d → ℝ) (v : LinearMap.ker (dotProductLin a)) :
    ψ ⬝ᵥ (v : Fin d → ℝ) =
      (fun k => ψ ⬝ᵥ (kerBasis a ha k : Fin d → ℝ)) ⬝ᵥ (kerCoord a ha v) := by
  have hcoord : ∀ k, (kerCoord a ha v) k = (kerBasis a ha).repr v k := by
    intro k
    simp [kerCoord]
  have hrepr : (v : Fin d → ℝ) =
      ∑ k, (kerCoord a ha v) k • ((kerBasis a ha) k : Fin d → ℝ) := by
    have h4 : ((∑ k, (kerBasis a ha).repr v k • (kerBasis a ha) k :
        LinearMap.ker (dotProductLin a)) : Fin d → ℝ)
        = ∑ k, (kerBasis a ha).repr v k • ((kerBasis a ha) k : Fin d → ℝ) := by
      rw [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Submodule.coe_smul]
    calc (v : Fin d → ℝ)
        = ((∑ k, (kerBasis a ha).repr v k • (kerBasis a ha) k :
            LinearMap.ker (dotProductLin a)) : Fin d → ℝ) := by
          rw [(kerBasis a ha).sum_repr v]
      _ = ∑ k, (kerBasis a ha).repr v k • ((kerBasis a ha) k : Fin d → ℝ) := h4
      _ = ∑ k, (kerCoord a ha v) k • ((kerBasis a ha) k : Fin d → ℝ) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hcoord k]
  rw [hrepr, ← dotProductLin_apply, map_sum]
  show (∑ k, dotProductLin ψ ((kerCoord a ha v) k •
      ((kerBasis a ha) k : Fin d → ℝ))) =
    ∑ k, (ψ ⬝ᵥ (kerBasis a ha k : Fin d → ℝ)) * (kerCoord a ha v) k
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, dotProductLin_apply, smul_eq_mul]
  exact mul_comm _ _

/-- Every functional `ψ` splits into its value on the basepoint and a
functional `ψ'` on the kernel coordinates: `ψ ⬝ᵥ x =
(a ⬝ᵥ x) * (ψ ⬝ᵥ x₀) + ψ' ⬝ᵥ projCoord x`. On the hyperplane
`{a ⬝ᵥ · = 1}` the first factor is `1`. -/
lemma dotProduct_split_projCoord {d : ℕ} (a : Fin d → ℝ) (ha : a ≠ 0)
    (ψ : Fin d → ℝ) (x : Fin d → ℝ) :
    ψ ⬝ᵥ x = (a ⬝ᵥ x) * (ψ ⬝ᵥ hyperBase a ha) +
      (fun k => ψ ⬝ᵥ (kerBasis a ha k : Fin d → ℝ)) ⬝ᵥ (projCoord a ha x) := by
  have hx : x = (a ⬝ᵥ x) • hyperBase a ha +
      (x - (a ⬝ᵥ x) • hyperBase a ha) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hx]
  rw [dotProduct_add, dotProduct_smul]
  congr 1
  rw [projCoord_apply]
  exact dotProduct_eq_dotProduct_kerCoord a ha ψ
    ⟨x - (a ⬝ᵥ x) • hyperBase a ha, by
      rw [LinearMap.mem_ker, dotProductLin_apply, dotProduct_sub, dotProduct_smul,
        dotProduct_hyperBase a ha, smul_eq_mul, mul_one, sub_self]⟩

/-- The hemisphere property is invariant under positive rescaling of the
points: signs for `u` work for `c i • u i` when `c i > 0`. (The
sphere-to-Gale transfer in the assembly: `G.g i = ‖G.g i‖ • u i`.) -/
lemma hemisphere_of_smul {d n : ℕ} {u : Fin n → (Fin d → ℝ)} {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (ε : Fin n → ℝ)
    (h : ∀ ψ : Fin d → ℝ, ψ ≠ 0 →
      ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • u i) ∧ 0 < ψ ⬝ᵥ (ε j • u j)) :
    ∀ ψ : Fin d → ℝ, ψ ≠ 0 →
      ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • (c i • u i)) ∧
        0 < ψ ⬝ᵥ (ε j • (c j • u j)) := by
  intro ψ hψ
  obtain ⟨i, j, hij, hi, hj⟩ := h ψ hψ
  refine ⟨i, j, hij, ?_, ?_⟩
  · have h1 : ψ ⬝ᵥ (ε i • (c i • u i)) = c i * (ψ ⬝ᵥ (ε i • u i)) := by
      simp only [dotProduct_smul]
      ring
    rw [h1]
    exact mul_pos (hc i) hi
  · have h1 : ψ ⬝ᵥ (ε j • (c j • u j)) = c j * (ψ ⬝ᵥ (ε j • u j)) := by
      simp only [dotProduct_smul]
      ring
    rw [h1]
    exact mul_pos (hc j) hj

/-- The mu-lambda bridge: the partition property for `(2d+1)`-point sets in
`ℝ^(d-1)` implies the hemisphere property for `(2d+1)`-point sets on
`S^(d-1)`. The partition existence itself is taken as an explicit hypothesis
(it is still open); the bridge is the link that turns it into the input of
`lambda_nu_conversion`. -/
theorem mu_lambda_bridge {d : ℕ} (hd : 2 ≤ d)
    (hPart : ∀ y : Fin (2 * d + 1) → (Fin (d - 1) → ℝ),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d →
        AffineIndependent ℝ (fun i : s => y i)) →
      LarmanPartition y)
    {z : Fin (2 * d + 1) → (Fin d → ℝ)}
    (hz : ∀ i, ‖z i‖ = 1)
    (hGen : ∀ s : Finset (Fin (2 * d + 1)), s.card = d →
      LinearIndependent ℝ (fun i : s => z i)) :
    ∃ ε : Fin (2 * d + 1) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ ψ : Fin d → ℝ, ψ ≠ 0 →
        ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • z i) ∧ 0 < ψ ⬝ᵥ (ε j • z j) := by
  -- Step 1 (a): a projection direction, and the projected points.
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i hi
    have h1 := hz i
    rw [hi, norm_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨a, ha⟩ := exists_dotProduct_ne_zero z hz0
  have ha0 : a ≠ 0 := by
    intro h
    have h1 := ha ⟨0, by omega⟩
    rw [h] at h1
    simp at h1
  set p : Fin (2 * d + 1) → (Fin d → ℝ) :=
    fun i => (a ⬝ᵥ z i)⁻¹ • z i with hp_def
  have hp_eq : ∀ i, p i = (a ⬝ᵥ z i)⁻¹ • z i := fun _ => rfl
  have hp1 : ∀ i, a ⬝ᵥ p i = 1 := by
    intro i
    rw [hp_eq i, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (ha i)]
  have hlin_p : ∀ T : Finset (Fin (2 * d + 1)), T.card ≤ d →
      LinearIndependent ℝ (fun i : ↥T => p i) := by
    intro T hT
    have h := linearIndependent_of_card_le (n := 2 * d + 1)
      (show d ≤ 2 * d + 1 by omega) hGen T hT
    have h2 := linearIndependent_smul (fun i : ↥T => z (i : Fin (2 * d + 1)))
      (fun i : ↥T => (a ⬝ᵥ z (i : Fin (2 * d + 1)))⁻¹)
      (fun i => inv_ne_zero (ha i)) h
    exact h2
  set q : Fin (2 * d + 1) → (Fin (d - 1) → ℝ) :=
    fun i => projCoord a ha0 (p i) with hq_def
  have hq_aff : ∀ T : Finset (Fin (2 * d + 1)), T.card ≤ d →
      AffineIndependent ℝ (fun i : ↥T => q i) :=
    fun T hT => affineIndependent_proj a ha0 p hp1 hlin_p T hT
  -- Step 3 (a): the partition and the signs.
  obtain ⟨A, B, hAB, hdisj, hpart⟩ := hPart q
    (fun s hs => hq_aff s (le_of_eq hs))
  set ε : Fin (2 * d + 1) → ℝ := fun i =>
    (if 0 < a ⬝ᵥ z i then (1 : ℝ) else -1) * (if i ∈ A then (1 : ℝ) else -1)
    with hε_def
  have hε_eq : ∀ i, ε i =
      (if 0 < a ⬝ᵥ z i then (1 : ℝ) else -1) *
        (if i ∈ A then (1 : ℝ) else -1) := fun _ => rfl
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := by
    intro i
    rw [hε_eq i]
    by_cases h1 : 0 < a ⬝ᵥ z i <;> by_cases h2 : i ∈ A <;> simp [h1, h2]
  refine ⟨ε, hε, ?_⟩
  -- Step 4: the hemisphere verification, by contradiction.
  intro ψ hψ
  by_contra hcon
  push_neg at hcon
  -- A single index `j` such that all other signed dots are `≤ 0`.
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, i ≠ j → ψ ⬝ᵥ (ε i • z i) ≤ 0 := by
    by_cases hpos : ∃ i₀, 0 < ψ ⬝ᵥ (ε i₀ • z i₀)
    · obtain ⟨i₀, hi₀⟩ := hpos
      exact ⟨i₀, fun i hi => hcon i₀ i (Ne.symm hi) hi₀⟩
    · exact ⟨⟨0, by omega⟩, fun i _ => by
        by_contra hlt
        push_neg at hlt
        exact hpos ⟨i, hlt⟩⟩
  -- Step 4 (b): the split of `ψ` into `(t, ψ')`.
  set t : ℝ := ψ ⬝ᵥ hyperBase a ha0 with ht_def
  set ψ' : Fin (d - 1) → ℝ :=
    fun k => ψ ⬝ᵥ (kerBasis a ha0 k : Fin d → ℝ) with hψ'_def
  have hsplit : ∀ i, ψ ⬝ᵥ p i = t + ψ' ⬝ᵥ q i := by
    intro i
    have h := dotProduct_split_projCoord a ha0 ψ (p i)
    rw [hp1 i, one_mul] at h
    exact h
  have hzp : ∀ i, z i = (a ⬝ᵥ z i) • p i := by
    intro i
    rw [hp_eq i, smul_smul, mul_inv_cancel₀ (ha i), one_smul]
  have hσr : ∀ i, (if 0 < a ⬝ᵥ z i then (1 : ℝ) else -1) * (a ⬝ᵥ z i)
      = |a ⬝ᵥ z i| := by
    intro i
    by_cases h : 0 < a ⬝ᵥ z i
    · rw [if_pos h, one_mul, abs_of_pos h]
    · rw [if_neg h, neg_one_mul, abs_of_nonpos (le_of_not_gt h)]
  have hsign : ∀ i, ψ ⬝ᵥ (ε i • z i) =
      (if i ∈ A then (1 : ℝ) else -1) * |a ⬝ᵥ z i| * (ψ ⬝ᵥ p i) := by
    intro i
    have e1 : ψ ⬝ᵥ (ε i • z i) = ε i * (ψ ⬝ᵥ z i) := by
      rw [dotProduct_smul, smul_eq_mul]
    have e2 : ψ ⬝ᵥ z i = (a ⬝ᵥ z i) * (ψ ⬝ᵥ p i) := by
      conv_lhs => rw [hzp i]
      rw [dotProduct_smul, smul_eq_mul]
    rw [e1, e2, hε_eq i]
    rw [show ((if 0 < a ⬝ᵥ z i then (1 : ℝ) else -1) *
          (if i ∈ A then (1 : ℝ) else -1)) * ((a ⬝ᵥ z i) * (ψ ⬝ᵥ p i))
        = ((if i ∈ A then (1 : ℝ) else -1) *
          ((if 0 < a ⬝ᵥ z i then (1 : ℝ) else -1) * (a ⬝ᵥ z i))) *
          (ψ ⬝ᵥ p i) by ring, hσr i]
  have hsignA : ∀ i ∈ A.erase j, ψ ⬝ᵥ p i ≤ 0 := by
    intro i hi
    have h1 := hj i (Finset.mem_erase.mp hi).1
    rw [hsign i] at h1
    have h2 : (if i ∈ A then (1 : ℝ) else -1) = 1 :=
      if_pos (Finset.mem_of_mem_erase hi)
    rw [h2, one_mul] at h1
    have h3 : (0 : ℝ) < |a ⬝ᵥ z i| := abs_pos.mpr (ha i)
    rcases (mul_nonpos_iff.mp h1) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hB
    · exact absurd hA (not_le_of_gt h3)
  have hsignB : ∀ i ∈ B.erase j, 0 ≤ ψ ⬝ᵥ p i := by
    intro i hi
    have h1 := hj i (Finset.mem_erase.mp hi).1
    rw [hsign i] at h1
    have h2 : (if i ∈ A then (1 : ℝ) else -1) = -1 := by
      apply if_neg
      intro hiA
      exact (Finset.disjoint_left.mp hdisj) hiA (Finset.mem_of_mem_erase hi)
    rw [h2, neg_one_mul] at h1
    have h3 : (0 : ℝ) < |a ⬝ᵥ z i| := abs_pos.mpr (ha i)
    rcases (mul_nonpos_iff.mp h1) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have h4 : |a ⬝ᵥ z i| ≤ 0 := by linarith [hA]
      exact absurd h4 (not_le_of_gt h3)
    · exact hB
  -- The common point from the partition at the deletion of `j`.
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr (hpart j)
  obtain ⟨hcA, hcB⟩ := hc
  obtain ⟨α, hα0, hαsupp, hα1, hαp⟩ := exists_weights_of_mem_convexHull hcA
  obtain ⟨β, hβ0, hβsupp, hβ1, hβp⟩ := exists_weights_of_mem_convexHull hcB
  -- The two-sided bound on `ψ' ⬝ᵥ c`.
  have hleA : ∀ i ∈ A.erase j, ψ' ⬝ᵥ q i ≤ -t := by
    intro i hi
    have h1 := hsignA i hi
    rw [hsplit i] at h1
    linarith
  have hgeB : ∀ i ∈ B.erase j, -t ≤ ψ' ⬝ᵥ q i := by
    intro i hi
    have h1 := hsignB i hi
    rw [hsplit i] at h1
    linarith
  have hψwA : ψ' ⬝ᵥ c = ∑ i ∈ A.erase j, α i * (ψ' ⬝ᵥ q i) := by
    rw [← dotProductLin_apply, ← hαp, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, dotProductLin_apply, smul_eq_mul]
  have hψwB : ψ' ⬝ᵥ c = ∑ i ∈ B.erase j, β i * (ψ' ⬝ᵥ q i) := by
    rw [← dotProductLin_apply, ← hβp, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, dotProductLin_apply, smul_eq_mul]
  have hψw : ψ' ⬝ᵥ c = -t := by
    apply le_antisymm
    · rw [hψwA]
      calc ∑ i ∈ A.erase j, α i * (ψ' ⬝ᵥ q i)
          ≤ ∑ i ∈ A.erase j, α i * (-t) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hleA i hi) (hα0 i hi)
        _ = -t := by rw [← Finset.sum_mul, hα1, one_mul]
    · rw [hψwB]
      calc -t = ∑ i ∈ B.erase j, β i * (-t) := by
            rw [← Finset.sum_mul, hβ1, one_mul]
        _ ≤ ∑ i ∈ B.erase j, β i * (ψ' ⬝ᵥ q i) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hgeB i hi) (hβ0 i hi)
  -- Step 4 (c): the `ψ' = 0` case.
  by_cases hψ'0 : ψ' = 0
  · -- Then `t = 0` (from `hψw`), so `ψ` vanishes on every `p i`, hence on
    -- every `z i`; but at most `d - 1` sphere points can lie in
    -- `ker (ψ ⬝ᵥ ·)` unless `ψ = 0`.
    have ht0 : t = 0 := by
      have h := hψw
      rw [hψ'0] at h
      simp only [zero_dotProduct] at h
      exact neg_eq_zero.mp h.symm
    have hψz : ∀ i, ψ ⬝ᵥ z i = 0 := by
      intro i
      rw [hzp i, dotProduct_smul, hsplit i, ht0, hψ'0]
      simp
    have hcard := card_filter_dotProduct_eq_zero_le z
      (linearIndependent_of_card_le (n := 2 * d + 1)
        (show d ≤ 2 * d + 1 by omega) hGen)
      ψ hψ (show 1 ≤ d by omega)
    have hfilter : (Finset.univ.filter (fun i => ψ ⬝ᵥ z i = 0)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hψz i⟩
    rw [hfilter, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · -- Step 4 (d): the support-counting contradiction, for `ψ' ≠ 0`.
    set SA : Finset (Fin (2 * d + 1)) :=
      (A.erase j).filter (fun i => α i ≠ 0) with hSA_def
    set SB : Finset (Fin (2 * d + 1)) :=
      (B.erase j).filter (fun i => β i ≠ 0) with hSB_def
    set U : Finset (Fin (2 * d + 1)) := SA ∪ SB with hU_def
    have hdisjAB : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro i hiSA hiSB
      have hiA : i ∈ A.erase j := (Finset.mem_filter.mp hiSA).1
      have hiB : i ∈ B.erase j := (Finset.mem_filter.mp hiSB).1
      exact (Finset.disjoint_left.mp hdisj)
        (Finset.mem_of_mem_erase hiA) (Finset.mem_of_mem_erase hiB)
    have hsumA0 : ∑ i ∈ A.erase j, α i * (ψ' ⬝ᵥ q i + t) = 0 := by
      have h1 : ∑ i ∈ A.erase j, α i * (ψ' ⬝ᵥ q i + t)
          = (∑ i ∈ A.erase j, α i * (ψ' ⬝ᵥ q i)) +
            (∑ i ∈ A.erase j, α i * t) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1, ← hψwA, hψw, ← Finset.sum_mul, hα1, one_mul]
      ring
    have hsumB0 : ∑ i ∈ B.erase j, β i * (ψ' ⬝ᵥ q i + t) = 0 := by
      have h1 : ∑ i ∈ B.erase j, β i * (ψ' ⬝ᵥ q i + t)
          = (∑ i ∈ B.erase j, β i * (ψ' ⬝ᵥ q i)) +
            (∑ i ∈ B.erase j, β i * t) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1, ← hψwB, hψw, ← Finset.sum_mul, hβ1, one_mul]
      ring
    have htermA : ∀ i ∈ SA, ψ' ⬝ᵥ q i = -t := by
      intro i hi
      have hiA : i ∈ A.erase j := (Finset.mem_filter.mp hi).1
      have hne : α i ≠ 0 := (Finset.mem_filter.mp hi).2
      -- On the `A` side the terms are nonpositive (`ψ' ⬝ᵥ q ≤ -t`), and
      -- their sum is `0`, so each term is `0`.
      have hnonpos : ∀ k ∈ A.erase j, α k * (ψ' ⬝ᵥ q k + t) ≤ 0 := by
        intro k hk
        apply mul_nonpos_of_nonneg_of_nonpos (hα0 k hk)
        have h2 := hleA k hk
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsumA0 i hiA
      have h3 : ψ' ⬝ᵥ q i + t = 0 := by
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h hne
        · exact h
      linarith
    have htermB : ∀ i ∈ SB, ψ' ⬝ᵥ q i = -t := by
      intro i hi
      have hiB : i ∈ B.erase j := (Finset.mem_filter.mp hi).1
      have hne : β i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hnonneg : ∀ k ∈ B.erase j, 0 ≤ β k * (ψ' ⬝ᵥ q k + t) := by
        intro k hk
        apply mul_nonneg (hβ0 k hk)
        have h2 := hgeB k hk
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumB0 i hiB
      have h3 : ψ' ⬝ᵥ q i + t = 0 := by
        rcases mul_eq_zero.mp hzero with h | h
        · exact absurd h hne
        · exact h
      linarith
    -- The combined weight function on `U`, supported on `SA ∪ SB`.
    set ω : Fin (2 * d + 1) → ℝ :=
      fun i => if i ∈ SA then α i else -β i with hω_def
    have hωeq : ∀ i, ω i = if i ∈ SA then α i else -β i := fun _ => rfl
    have hwSA : ∀ i ∈ SA, ω i = α i := by
      intro i hi
      rw [hωeq i, if_pos hi]
    have hwSB : ∀ i ∈ SB, ω i = -β i := by
      intro i hi
      have hiSA : i ∉ SA := by
        intro h
        exact (Finset.disjoint_left.mp hdisjAB) h hi
      rw [hωeq i, if_neg hiSA]
    have hsumSA : ∑ i ∈ SA, α i = 1 := by
      rw [hSA_def, Finset.sum_filter]
      have h2 : (∑ i ∈ A.erase j, (if α i ≠ 0 then α i else 0))
          = ∑ i ∈ A.erase j, α i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : α i ≠ 0
        · rw [if_pos h]
        · rw [if_neg h, not_not.mp h]
      rw [h2, hα1]
    have hsumSB : ∑ i ∈ SB, β i = 1 := by
      rw [hSB_def, Finset.sum_filter]
      have h2 : (∑ i ∈ B.erase j, (if β i ≠ 0 then β i else 0))
          = ∑ i ∈ B.erase j, β i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : β i ≠ 0
        · rw [if_pos h]
        · rw [if_neg h, not_not.mp h]
      rw [h2, hβ1]
    have hsumw : ∑ i : ↥U, ω (i : Fin (2 * d + 1)) = 0 := by
      rw [Finset.sum_coe_sort U ω, hU_def, Finset.sum_union hdisjAB,
        Finset.sum_congr rfl hwSA, Finset.sum_congr rfl hwSB, hsumSA,
        Finset.sum_neg_distrib, hsumSB]
      ring
    have hsmSA : ∑ i ∈ SA, ω i • q i = c := by
      have h1 : ∑ i ∈ SA, ω i • q i = ∑ i ∈ A.erase j, α i • q i := by
        rw [hSA_def, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : α i ≠ 0
        · rw [if_pos h, hωeq i, if_pos (Finset.mem_filter.mpr ⟨hi, h⟩)]
        · rw [if_neg h, not_not.mp h, zero_smul]
      rw [h1, hαp]
    have hsmSB : ∑ i ∈ SB, ω i • q i = -c := by
      have h1 : ∑ i ∈ SB, ω i • q i = ∑ i ∈ B.erase j, (-β i) • q i := by
        rw [hSB_def, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : β i ≠ 0
        · rw [if_pos h, hωeq i]
          have hiSA : i ∉ SA := by
            intro hSAi
            have hiSB : i ∈ SB := Finset.mem_filter.mpr ⟨hi, h⟩
            exact (Finset.disjoint_left.mp hdisjAB) hSAi hiSB
          rw [if_neg hiSA]
        · rw [if_neg h, not_not.mp h, neg_zero, zero_smul]
      have h2 : ∑ i ∈ B.erase j, (-β i) • q i = -c := by
        have h3 : (∑ i ∈ B.erase j, (-β i) • q i)
            = -(∑ i ∈ B.erase j, β i • q i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [neg_smul]
        rw [h3, hβp]
      rw [h1, h2]
    have hvsub : Finset.univ.weightedVSub (fun i : ↥U => q i)
        (fun i : ↥U => ω (i : Fin (2 * d + 1))) = 0 := by
      rw [weightedVSub_eq_sum_smul (s := Finset.univ) (fun i : ↥U => q i) hsumw]
      show (∑ i : ↥U, ω (i : Fin (2 * d + 1)) • q i) = 0
      rw [Finset.sum_coe_sort U (fun i => ω i • q i), hU_def,
        Finset.sum_union hdisjAB, hsmSA, hsmSB]
      ring
    -- `U` has at most `d - 1` elements, but `q` on `U` is affinely
    -- dependent: contradiction with general position.
    have hUcard : U.card ≤ d - 1 := by
      have hsub : U ⊆ Finset.univ.filter (fun i => ψ' ⬝ᵥ q i = -t) := by
        intro i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        rcases (Finset.mem_union.mp hi) with hiSA | hiSB
        · exact htermA i hiSA
        · exact htermB i hiSB
      have hle := Finset.card_le_card hsub
      have hbound := card_filter_affineHyperplane_le hd q hq_aff ψ' hψ'0 (-t)
      exact le_trans hle hbound
    have hSAne : SA.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsum0 : ∑ i ∈ SA, α i = 0 := by rw [hne, Finset.sum_empty]
      rw [hsumSA] at hsum0
      exact one_ne_zero hsum0
    obtain ⟨i₀, hi₀SA⟩ := hSAne
    have hne : ω i₀ ≠ 0 := by
      rw [hωeq i₀, if_pos hi₀SA]
      have hi₀f : i₀ ∈ (A.erase j).filter (fun i => α i ≠ 0) := hi₀SA
      exact (Finset.mem_filter.mp hi₀f).2
    have hcontra := (affineIndependent_iff_of_fintype ℝ (fun i : ↥U => q i)).mp
      (hq_aff U (by omega)) (fun i : ↥U => ω (i : Fin (2 * d + 1))) hsumw hvsub
    exact hne (hcontra ⟨i₀, Finset.mem_union_left SB hi₀SA⟩)

/- ## The assembly (stage 4)

The assembly combines the bridge (`mu_lambda_bridge`), the conversion
(`lambda_nu_conversion`), and the still-open partition existence into
`McMullenProp d (2 * d + 1)`, conditional on the partition property.
The only point where the two sides meet is the dimension of the Gale
space: for `n = 2d+1` points the Gale space is `Fin (n - d - 1)`, and
`n - d - 1 = d` as natural numbers (proved by `omega`, not definitionally),
so the Gale points are reindexed to `Fin d` by `finCongr` before the bridge
is applied. The `d = 2` pentagon case is the first end-to-end check. -/

/-- Mirror of the statement file's `McMullenProp`, using the scratch-level
`ProjToConvex'`. The bodies are identical, so this is defeq to the statement
file's definition, and the assembly plugs into the proof file directly. -/
def McMullenProp' (d n : ℕ) : Prop :=
  ∀ x : Fin n → (Fin d → ℝ),
    (∀ s : Finset (Fin n), s.card = d + 1 → AffineIndependent ℝ (fun i : s => x i)) →
    ProjToConvex' x

/-- Reindexing a vector by an equivalence of finite index types, as a linear map. -/
noncomputable def reindexLin {m d : ℕ} (e : Fin m ≃ Fin d) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v := fun k => v (e.symm k)
  map_add' v w := by funext k; rfl
  map_smul' r v := by funext k; rfl

/-- Reindexing is injective, so its kernel is trivial. -/
lemma reindex_ker_eq_bot {m d : ℕ} (e : Fin m ≃ Fin d) :
    LinearMap.ker (reindexLin e) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro v w hvw
  funext j
  have h : v (e.symm (e j)) = w (e.symm (e j)) := congrFun hvw (e j)
  simpa using h

/-- Reindexing preserves the sup norm. -/
lemma norm_reindex {m d : ℕ} [Nonempty (Fin m)] [Nonempty (Fin d)]
    (e : Fin m ≃ Fin d) (v : Fin m → ℝ) :
    ‖fun k => v (e.symm k)‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro k
    show ‖v (e.symm k)‖ ≤ ‖v‖
    exact norm_le_pi_norm v (e.symm k)
  · rw [pi_norm_le_iff_of_nonempty]
    intro j
    have h : ‖v j‖ = ‖(fun k => v (e.symm k)) (e j)‖ := by simp
    rw [h]
    exact norm_le_pi_norm (fun k => v (e.symm k)) (e j)

/-- Reindexing preserves dot products. -/
lemma dotProduct_reindex {m d : ℕ} (e : Fin m ≃ Fin d) (v w : Fin m → ℝ) :
    (fun k => v (e.symm k)) ⬝ᵥ (fun k => w (e.symm k)) = v ⬝ᵥ w := by
  show (∑ k, v (e.symm k) * w (e.symm k)) = ∑ j, v j * w j
  exact Equiv.sum_comp e.symm (fun j => v j * w j)

/-- The hemisphere property on the Gale diagram, from the bridge: normalize the
Gale points to the sphere in `Fin d`, apply `mu_lambda_bridge`, and transfer
the signs back to the Gale points. The partition property is taken as an
explicit hypothesis (it is still open). -/
lemma hemisphere_of_bridge {d : ℕ} (hd : 2 ≤ d)
    (hPart : ∀ y : Fin (2 * d + 1) → (Fin (d - 1) → ℝ),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d →
        AffineIndependent ℝ (fun i : s => y i)) →
      LarmanPartition y)
    {x : Fin (2 * d + 1) → (Fin d → ℝ)} (G : GaleDiagram x)
    (hGen : ∀ s : Finset (Fin (2 * d + 1)), s.card = d + 1 →
      AffineIndependent ℝ (fun i : s => x i)) :
    ∃ ε : Fin (2 * d + 1) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ ψ : Fin (2 * d + 1 - d - 1) → ℝ, ψ ≠ 0 →
        ∃ i j, i ≠ j ∧ 0 < ψ ⬝ᵥ (ε i • G.g i) ∧ 0 < ψ ⬝ᵥ (ε j • G.g j) := by
  have hdim : 2 * d + 1 - d - 1 = d := by omega
  haveI : Nonempty (Fin (2 * d + 1 - d - 1)) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set e : Fin (2 * d + 1 - d - 1) ≃ Fin d := finCongr hdim with he_def
  -- Each Gale point is nonzero (a singleton is linearly independent).
  have hg0 : ∀ i, G.g i ≠ 0 := by
    intro i hi
    have hli := G.linearIndependent_gale_of_card_le (show 1 ≤ d by omega)
      (show d + 1 ≤ 2 * d + 1 by omega) hGen (I := {i})
      (by rw [Finset.card_singleton]; omega)
    exact LinearIndependent.ne_zero ⟨i, Finset.mem_singleton_self i⟩ hli hi
  -- The Gale points, reindexed to `Fin d`.
  set g : Fin (2 * d + 1) → (Fin d → ℝ) := fun i k => G.g i (e.symm k) with hg_def
  have hg_ne : ∀ i, g i ≠ 0 := by
    intro i hgi
    apply hg0 i
    funext j
    have h := congrFun hgi (e j)
    simp only [hg_def, Pi.zero_apply, Equiv.symm_apply_apply] at h
    exact h
  -- The normalized Gale points on the sphere.
  set z : Fin (2 * d + 1) → (Fin d → ℝ) := fun i => (‖g i‖)⁻¹ • g i with hz_def
  have hnorm : ∀ i, ‖z i‖ = 1 := by
    intro i
    show ‖(‖g i‖)⁻¹ • g i‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne i))]
  -- Every `d`-subset of the normalized Gale points is linearly independent.
  have hGenZ : ∀ s : Finset (Fin (2 * d + 1)), s.card = d →
      LinearIndependent ℝ (fun i : ↥s => z i) := by
    intro s hs
    have hGale : LinearIndependent ℝ (fun i : ↥s => G.g i) :=
      G.linearIndependent_gale_of_card_le (show 1 ≤ d by omega)
        (show d + 1 ≤ 2 * d + 1 by omega) hGen (I := s) (by rw [hs]; omega)
    have hRe : LinearIndependent ℝ (fun i : ↥s => g i) :=
      LinearIndependent.map' hGale (reindexLin e) (reindex_ker_eq_bot e)
    exact linearIndependent_smul (fun i : ↥s => g i) (fun i => (‖g i‖)⁻¹)
      (fun i => inv_ne_zero (norm_ne_zero_iff.mpr (hg_ne i))) hRe
  obtain ⟨ε, hε, hH⟩ := mu_lambda_bridge hd hPart hnorm hGenZ
  refine ⟨ε, hε, ?_⟩
  intro ψ' hψ'
  set ψ : Fin d → ℝ := fun k => ψ' (e.symm k) with hψ_def
  have hψ : ψ ≠ 0 := by
    intro hψ0
    apply hψ'
    funext j
    have h := congrFun hψ0 (e j)
    simp only [hψ_def, Pi.zero_apply, Equiv.symm_apply_apply] at h
    exact h
  obtain ⟨i, j, hij, hi, hj⟩ := hH ψ hψ
  refine ⟨i, j, hij, ?_, ?_⟩
  · have hkey : ψ' ⬝ᵥ (ε i • G.g i) = ‖g i‖ * (ψ ⬝ᵥ (ε i • z i)) := by
      have hgn : ‖g i‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_ne i)
      have h1 : ψ ⬝ᵥ g i = ψ' ⬝ᵥ G.g i := dotProduct_reindex e ψ' (G.g i)
      have h2 : ψ ⬝ᵥ (ε i • z i) = (ε i * (‖g i‖)⁻¹) * (ψ ⬝ᵥ g i) := by
        show ψ ⬝ᵥ (ε i • ((‖g i‖)⁻¹ • g i)) = _
        rw [smul_smul, dotProduct_smul, smul_eq_mul]
      rw [h2, h1, dotProduct_smul]
      calc ε i * (ψ' ⬝ᵥ G.g i)
          = (‖g i‖ * (‖g i‖)⁻¹) * (ε i * (ψ' ⬝ᵥ G.g i)) := by
            rw [mul_inv_cancel₀ hgn, one_mul]
        _ = ‖g i‖ * ((ε i * (‖g i‖)⁻¹) * (ψ' ⬝ᵥ G.g i)) := by ring
    rw [hkey]
    exact mul_pos (norm_pos_iff.mpr (hg_ne i)) hi
  · have hkey : ψ' ⬝ᵥ (ε j • G.g j) = ‖g j‖ * (ψ ⬝ᵥ (ε j • z j)) := by
      have hgn : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr (hg_ne j)
      have h1 : ψ ⬝ᵥ g j = ψ' ⬝ᵥ G.g j := dotProduct_reindex e ψ' (G.g j)
      have h2 : ψ ⬝ᵥ (ε j • z j) = (ε j * (‖g j‖)⁻¹) * (ψ ⬝ᵥ g j) := by
        show ψ ⬝ᵥ (ε j • ((‖g j‖)⁻¹ • g j)) = _
        rw [smul_smul, dotProduct_smul, smul_eq_mul]
      rw [h2, h1, dotProduct_smul]
      calc ε j * (ψ' ⬝ᵥ G.g j)
          = (‖g j‖ * (‖g j‖)⁻¹) * (ε j * (ψ' ⬝ᵥ G.g j)) := by
            rw [mul_inv_cancel₀ hgn, one_mul]
        _ = ‖g j‖ * ((ε j * (‖g j‖)⁻¹) * (ψ' ⬝ᵥ G.g j)) := by ring
    rw [hkey]
    exact mul_pos (norm_pos_iff.mpr (hg_ne j)) hj

/-- The conditional assembly: the partition property for `(2d+1)`-point sets in
`ℝ^(d-1)` implies `McMullenProp d (2 * d + 1)`. The partition existence itself
is still open, so it is an explicit hypothesis. -/
theorem mcmullenProp_of_larmanPartition {d : ℕ} (hd : 2 ≤ d)
    (hPart : ∀ y : Fin (2 * d + 1) → (Fin (d - 1) → ℝ),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d →
        AffineIndependent ℝ (fun i : s => y i)) →
      LarmanPartition y) :
    McMullenProp' d (2 * d + 1) := by
  intro x hGen
  exact lambda_nu_conversion hd (fun {x} G hG => hemisphere_of_bridge hd hPart G hG) x hGen

/-- The `d = 2` pentagon case, conditional on the one-dimensional partition
property `λ(1) = 5`. This is the first end-to-end check of the pipeline:
once `larmanPartition_oneD` is proved, `mcmullenProp_two` is unconditional. -/
theorem mcmullenProp_two_of_larmanPartition
    (hPart : ∀ y : Fin 5 → (Fin 1 → ℝ),
      (∀ s : Finset (Fin 5), s.card = 2 → AffineIndependent ℝ (fun i : s => y i)) →
      LarmanPartition y) :
    McMullenProp' 2 5 :=
  mcmullenProp_of_larmanPartition (by omega) hPart

/- ## The one-dimensional partition property, and the unconditional pentagon

The `d = 2` case needs the partition property for 5-point sets in `ℝ^1`,
which is elementary: rank each point by how many of the five lie strictly
below it, split by parity of rank, and a remaining point of a neighbouring
rank is squeezed between a point of each side. -/

/-- A point of `ℝ^1` lies in the convex hull of a set of points of `ℝ^1`
    exactly when it is squeezed between two points of the set.  (In one
    dimension the convex hull is an interval, and the interval is the
    convex hull of its endpoints.) -/
lemma mem_convexHull_line {S : Finset (Fin 5)} {y : Fin 5 → (Fin 1 → ℝ)}
    {p : Fin 1 → ℝ} :
    p ∈ convexHull ℝ (y '' (S : Set (Fin 5))) ↔
      (∃ a ∈ S, y a 0 ≤ p 0) ∧ (∃ b ∈ S, p 0 ≤ y b 0) := by
  have coord : ∀ (c₁ c₂ : ℝ) (u v : Fin 1 → ℝ),
      (c₁ • u + c₂ • v) 0 = c₁ * u 0 + c₂ * v 0 := by
    intro c₁ c₂ u v
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hp
    -- The two-sided set is convex and contains the image.
    set T : Set (Fin 1 → ℝ) :=
      {q | (∃ a ∈ S, y a 0 ≤ q 0) ∧ (∃ b ∈ S, q 0 ≤ y b 0)} with hT_def
    have hsub : y '' (S : Set (Fin 5)) ⊆ T := by
      rintro q ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi, le_refl _⟩, ⟨i, hi, le_refl _⟩⟩
    have hconv : Convex ℝ T := by
      intro q hq r hr a b ha hb hab
      simp only [hT_def, Set.mem_setOf_eq] at hq hr
      show (∃ a₁ ∈ S, y a₁ 0 ≤ (a • q + b • r) 0) ∧
        (∃ b₁ ∈ S, (a • q + b • r) 0 ≤ y b₁ 0)
      obtain ⟨⟨a₁, ha₁, hq₁⟩, ⟨b₁, hb₁, hq₂⟩⟩ := hq
      obtain ⟨⟨a₂, ha₂, hr₁⟩, ⟨b₂, hb₂, hr₂⟩⟩ := hr
      constructor
      · -- Lower bound: use the smaller of `y a₁ 0`, `y a₂ 0` as the witness.
        rcases le_total (y a₁ 0) (y a₂ 0) with hle | hle
        · refine ⟨a₁, ha₁, ?_⟩
          rw [coord]
          have h1 : a * y a₁ 0 ≤ a * q 0 := mul_le_mul_of_nonneg_left hq₁ ha
          have h2 : b * y a₁ 0 ≤ b * r 0 :=
            mul_le_mul_of_nonneg_left (le_trans hle hr₁) hb
          calc y a₁ 0 = (a + b) * y a₁ 0 := by rw [hab, one_mul]
            _ = a * y a₁ 0 + b * y a₁ 0 := by rw [add_mul]
            _ ≤ a * q 0 + b * r 0 := add_le_add h1 h2
        · refine ⟨a₂, ha₂, ?_⟩
          rw [coord]
          have h1 : a * y a₂ 0 ≤ a * q 0 :=
            mul_le_mul_of_nonneg_left (le_trans hle hq₁) ha
          have h2 : b * y a₂ 0 ≤ b * r 0 := mul_le_mul_of_nonneg_left hr₁ hb
          calc y a₂ 0 = (a + b) * y a₂ 0 := by rw [hab, one_mul]
            _ = a * y a₂ 0 + b * y a₂ 0 := by rw [add_mul]
            _ ≤ a * q 0 + b * r 0 := add_le_add h1 h2
      · -- Upper bound: use the larger of `y b₁ 0`, `y b₂ 0` as the witness.
        rcases le_total (y b₁ 0) (y b₂ 0) with hle | hle
        · refine ⟨b₂, hb₂, ?_⟩
          rw [coord]
          have h1 : a * q 0 ≤ a * y b₂ 0 :=
            mul_le_mul_of_nonneg_left (le_trans hq₂ hle) ha
          have h2 : b * r 0 ≤ b * y b₂ 0 := mul_le_mul_of_nonneg_left hr₂ hb
          calc a * q 0 + b * r 0 ≤ a * y b₂ 0 + b * y b₂ 0 := add_le_add h1 h2
            _ = (a + b) * y b₂ 0 := by rw [add_mul]
            _ = y b₂ 0 := by rw [hab, one_mul]
        · refine ⟨b₁, hb₁, ?_⟩
          rw [coord]
          have h1 : a * q 0 ≤ a * y b₁ 0 := mul_le_mul_of_nonneg_left hq₂ ha
          have h2 : b * r 0 ≤ b * y b₁ 0 :=
            mul_le_mul_of_nonneg_left (le_trans hr₂ hle) hb
          calc a * q 0 + b * r 0 ≤ a * y b₁ 0 + b * y b₁ 0 := add_le_add h1 h2
            _ = (a + b) * y b₁ 0 := by rw [add_mul]
            _ = y b₁ 0 := by rw [hab, one_mul]
    exact convexHull_min hsub hconv hp
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    -- `p` lies on the segment from `y a` to `y b`.
    have hab : y a 0 ≤ y b 0 := le_trans h1 h2
    by_cases h_eq : y a 0 = y b 0
    · have hpa : p = y a := by
        funext k
        have hk : k = 0 := Subsingleton.elim k 0
        rw [hk]
        exact le_antisymm (by rw [← h_eq] at h2; exact h2) h1
      rw [hpa]
      exact subset_convexHull ℝ (y '' (S : Set (Fin 5))) (Set.mem_image_of_mem y ha)
    · have hlt : y a 0 < y b 0 := lt_of_le_of_ne hab h_eq
      have hne : y b 0 - y a 0 ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hθ0 : 0 ≤ (p 0 - y a 0) / (y b 0 - y a 0) :=
        div_nonneg (by linarith) (by linarith)
      have hθ1 : (p 0 - y a 0) / (y b 0 - y a 0) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by linarith)
      set θ : ℝ := (p 0 - y a 0) / (y b 0 - y a 0) with hθ_def
      have hseg : p = (1 - θ) • y a + θ • y b := by
        funext k
        have hk : k = 0 := Subsingleton.elim k 0
        rw [hk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hθ_def]
        field_simp
        ring
      rw [hseg]
      have hmem : (1 - θ) • y a + θ • y b ∈ convexHull ℝ (y '' (S : Set (Fin 5))) := by
        have hsub : ({y a, y b} : Set (Fin 1 → ℝ)) ⊆ y '' (S : Set (Fin 5)) := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl
          · exact ⟨a, ha, rfl⟩
          · exact ⟨b, hb, rfl⟩
        have hseg : (1 - θ) • y a + θ • y b ∈ segment ℝ (y a) (y b) := by
          rw [segment_eq_image]
          refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
          rfl
        have hseg' : (1 - θ) • y a + θ • y b ∈
            convexHull ℝ ({y a, y b} : Set (Fin 1 → ℝ)) := by
          rw [convexHull_pair]
          exact hseg
        exact convexHull_mono hsub hseg'
      exact hmem

/-- Two points of a 2-point affinely independent family are distinct. -/
lemma eq_of_genPos_pair {y : Fin 5 → (Fin 1 → ℝ)}
    (hGen : ∀ s : Finset (Fin 5), s.card = 2 →
      AffineIndependent ℝ (fun i : s => y i)) {i j : Fin 5} (hij : y i = y j) :
    i = j := by
  by_contra hne
  have hs : ({i, j} : Finset (Fin 5)).card = 2 := Finset.card_pair hne
  have hinj := (hGen {i, j} hs).injective
  have h := hinj (a₁ := ⟨i, Finset.mem_insert_self i {j}⟩)
    (a₂ := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩) hij
  exact hne (Subtype.ext_iff.mp h)

/-- The d = 1 partition property for 5 points on a line, proved directly.

    Rank each point by how many of the five lie strictly below it; the
    ranks are `0, 1, 2, 3, 4` in some order.  Split by parity of rank:
    `A = {rank even}`, `B = {rank odd}`.  For any deleted point `i₀`,
    a remaining point of a neighbouring rank is squeezed between a point
    of `A` and a point of `B` on the other side, so its coordinate lies in
    both one-dimensional convex hulls, and the hulls meet. -/
lemma larmanPartition_oneD {y : Fin 5 → (Fin 1 → ℝ)}
    (hGen : ∀ s : Finset (Fin 5), s.card = 2 →
      AffineIndependent ℝ (fun i : s => y i)) :
    LarmanPartition y := by
  unfold LarmanPartition
  have hdist : Function.Injective y := fun i j hij => eq_of_genPos_pair hGen hij
  have hr_inj : Function.Injective (fun i => y i 0) := by
    intro i j hij
    apply hdist
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    rw [hk]
    exact hij
  set rank : Fin 5 → ℕ :=
    fun i => (Finset.univ.filter (fun j => y j 0 < y i 0)).card with hrank_def
  have hrank_lt : ∀ i, rank i < 5 := by
    intro i
    have hsub : Finset.univ.filter (fun j => y j 0 < y i 0) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, lt_irrefl _⟩
    calc rank i = (Finset.univ.filter (fun j => y j 0 < y i 0)).card := rfl
      _ < Finset.univ.card := Finset.card_lt_card hsub
      _ = 5 := by simp
  have hrank_mono : ∀ {i j}, y i 0 < y j 0 → rank i < rank j := by
    intro i j hij
    show (Finset.univ.filter (fun k => y k 0 < y i 0)).card <
      (Finset.univ.filter (fun k => y k 0 < y j 0)).card
    apply Finset.card_lt_card
    constructor
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk hij
    · intro hsub
      have hi : i ∈ Finset.univ.filter (fun k => y k 0 < y j 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hij
      have hi' := hsub hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      exact lt_irrefl _ hi'
  have hrank_inj : Function.Injective rank := by
    intro i j hij
    by_contra hne
    rcases lt_trichotomy (y i 0) (y j 0) with h | h | h
    · have h1 := hrank_mono h
      rw [hij] at h1
      exact lt_irrefl _ h1
    · exact hne (hr_inj h)
    · have h1 := hrank_mono h
      rw [hij] at h1
      exact lt_irrefl _ h1
  have hlt_of_rank : ∀ {i j}, rank i < rank j → y i 0 < y j 0 := by
    intro i j hij
    by_contra h
    push_neg at h
    rcases h.lt_or_eq with h' | h'
    · have h1 := hrank_mono h'
      omega
    · have hji : i = j := hr_inj h'.symm
      subst hji
      exact lt_irrefl _ hij
  have hrank_surj : ∀ k : ℕ, k < 5 → ∃ i, rank i = k := by
    intro k hk
    have hinj : Function.Injective (fun i => (⟨rank i, hrank_lt i⟩ : Fin 5)) := by
      intro i j hij
      apply hrank_inj
      exact congrArg Fin.val hij
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  set A : Finset (Fin 5) := Finset.univ.filter (fun i => rank i % 2 = 0) with hA_def
  set B : Finset (Fin 5) := Finset.univ.filter (fun i => rank i % 2 = 1) with hB_def
  have hmem : ∀ (S : Finset (Fin 5)) (w a b : Fin 5),
      a ∈ S → b ∈ S → y a 0 ≤ y w 0 → y w 0 ≤ y b 0 →
      y w ∈ convexHull ℝ (y '' (S : Set (Fin 5))) := by
    intro S w a b ha hb h1 h2
    rw [mem_convexHull_line]
    exact ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Finset.eq_univ_iff_forall]
    intro i
    simp only [Finset.mem_union, hA_def, hB_def, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Nat.mod_two_eq_zero_or_one (rank i)
  · rw [Finset.disjoint_left]
    intro i hiA hiB
    have hA : rank i % 2 = 0 := by
      rw [hA_def] at hiA
      exact (Finset.mem_filter.mp hiA).2
    have hB : rank i % 2 = 1 := by
      rw [hB_def] at hiB
      exact (Finset.mem_filter.mp hiB).2
    rw [hA] at hB
    exact Nat.zero_ne_one hB
  · intro i₀
    have memA : ∀ {i : Fin 5}, rank i % 2 = 0 → i ≠ i₀ → i ∈ A.erase i₀ := by
      intro i hi hne
      rw [Finset.mem_erase, hA_def, Finset.mem_filter]
      exact ⟨hne, Finset.mem_univ i, hi⟩
    have memB : ∀ {i : Fin 5}, rank i % 2 = 1 → i ≠ i₀ → i ∈ B.erase i₀ := by
      intro i hi hne
      rw [Finset.mem_erase, hB_def, Finset.mem_filter]
      exact ⟨hne, Finset.mem_univ i, hi⟩
    have ne_of_rank : ∀ {i : Fin 5} {k : ℕ}, rank i = k → rank i₀ ≠ k → i ≠ i₀ := by
      intro i k hi hk hcon
      exact hk (by rw [← hcon]; exact hi)
    have hlt : ∀ {i j : Fin 5} {a b : ℕ}, rank i = a → rank j = b → a < b →
        y i 0 < y j 0 := by
      intro i j a b hi hj hab
      apply hlt_of_rank
      rw [hi, hj]
      exact hab
    have hk5 : rank i₀ < 5 := hrank_lt i₀
    rcases (show rank i₀ = 0 ∨ rank i₀ = 1 ∨ rank i₀ = 2 ∨ rank i₀ = 3 ∨
      rank i₀ = 4 by omega) with h | h | h | h | h
    · -- rank i₀ = 0: witness rank 2 (in A), bracketed by ranks 1, 3 (in B).
      obtain ⟨w, hw⟩ := hrank_surj 2 (by norm_num)
      obtain ⟨l, hl⟩ := hrank_surj 1 (by norm_num)
      obtain ⟨u, hu⟩ := hrank_surj 3 (by norm_num)
      have hwA : w ∈ A.erase i₀ := memA (by rw [hw]) (ne_of_rank hw (by rw [h]; norm_num))
      have hlB : l ∈ B.erase i₀ := memB (by rw [hl]) (ne_of_rank hl (by rw [h]; norm_num))
      have huB : u ∈ B.erase i₀ := memB (by rw [hu]) (ne_of_rank hu (by rw [h]; norm_num))
      have h1 : y l 0 < y w 0 := hlt hl hw (by norm_num)
      have h2 : y w 0 < y u 0 := hlt hw hu (by norm_num)
      rw [← Set.nonempty_iff_ne_empty]
      exact ⟨y w, hmem _ w w w hwA hwA le_rfl le_rfl,
        hmem _ w l u hlB huB h1.le h2.le⟩
    · -- rank i₀ = 1: witness rank 3 (in B), bracketed by ranks 0, 4 (in A).
      obtain ⟨w, hw⟩ := hrank_surj 3 (by norm_num)
      obtain ⟨l, hl⟩ := hrank_surj 0 (by norm_num)
      obtain ⟨u, hu⟩ := hrank_surj 4 (by norm_num)
      have hwB : w ∈ B.erase i₀ := memB (by rw [hw]) (ne_of_rank hw (by rw [h]; norm_num))
      have hlA : l ∈ A.erase i₀ := memA (by rw [hl]) (ne_of_rank hl (by rw [h]; norm_num))
      have huA : u ∈ A.erase i₀ := memA (by rw [hu]) (ne_of_rank hu (by rw [h]; norm_num))
      have h1 : y l 0 < y w 0 := hlt hl hw (by norm_num)
      have h2 : y w 0 < y u 0 := hlt hw hu (by norm_num)
      rw [← Set.nonempty_iff_ne_empty]
      exact ⟨y w, hmem _ w l u hlA huA h1.le h2.le,
        hmem _ w w w hwB hwB le_rfl le_rfl⟩
    · -- rank i₀ = 2: witness rank 1 (in B), bracketed by ranks 0, 4 (in A).
      obtain ⟨w, hw⟩ := hrank_surj 1 (by norm_num)
      obtain ⟨l, hl⟩ := hrank_surj 0 (by norm_num)
      obtain ⟨u, hu⟩ := hrank_surj 4 (by norm_num)
      have hwB : w ∈ B.erase i₀ := memB (by rw [hw]) (ne_of_rank hw (by rw [h]; norm_num))
      have hlA : l ∈ A.erase i₀ := memA (by rw [hl]) (ne_of_rank hl (by rw [h]; norm_num))
      have huA : u ∈ A.erase i₀ := memA (by rw [hu]) (ne_of_rank hu (by rw [h]; norm_num))
      have h1 : y l 0 < y w 0 := hlt hl hw (by norm_num)
      have h2 : y w 0 < y u 0 := hlt hw hu (by norm_num)
      rw [← Set.nonempty_iff_ne_empty]
      exact ⟨y w, hmem _ w l u hlA huA h1.le h2.le,
        hmem _ w w w hwB hwB le_rfl le_rfl⟩
    · -- rank i₀ = 3: witness rank 1 (in B), bracketed by ranks 0, 4 (in A).
      obtain ⟨w, hw⟩ := hrank_surj 1 (by norm_num)
      obtain ⟨l, hl⟩ := hrank_surj 0 (by norm_num)
      obtain ⟨u, hu⟩ := hrank_surj 4 (by norm_num)
      have hwB : w ∈ B.erase i₀ := memB (by rw [hw]) (ne_of_rank hw (by rw [h]; norm_num))
      have hlA : l ∈ A.erase i₀ := memA (by rw [hl]) (ne_of_rank hl (by rw [h]; norm_num))
      have huA : u ∈ A.erase i₀ := memA (by rw [hu]) (ne_of_rank hu (by rw [h]; norm_num))
      have h1 : y l 0 < y w 0 := hlt hl hw (by norm_num)
      have h2 : y w 0 < y u 0 := hlt hw hu (by norm_num)
      rw [← Set.nonempty_iff_ne_empty]
      exact ⟨y w, hmem _ w l u hlA huA h1.le h2.le,
        hmem _ w w w hwB hwB le_rfl le_rfl⟩
    · -- rank i₀ = 4: witness rank 2 (in A), bracketed by ranks 1, 3 (in B).
      obtain ⟨w, hw⟩ := hrank_surj 2 (by norm_num)
      obtain ⟨l, hl⟩ := hrank_surj 1 (by norm_num)
      obtain ⟨u, hu⟩ := hrank_surj 3 (by norm_num)
      have hwA : w ∈ A.erase i₀ := memA (by rw [hw]) (ne_of_rank hw (by rw [h]; norm_num))
      have hlB : l ∈ B.erase i₀ := memB (by rw [hl]) (ne_of_rank hl (by rw [h]; norm_num))
      have huB : u ∈ B.erase i₀ := memB (by rw [hu]) (ne_of_rank hu (by rw [h]; norm_num))
      have h1 : y l 0 < y w 0 := hlt hl hw (by norm_num)
      have h2 : y w 0 < y u 0 := hlt hw hu (by norm_num)
      rw [← Set.nonempty_iff_ne_empty]
      exact ⟨y w, hmem _ w w w hwA hwA le_rfl le_rfl,
        hmem _ w l u hlB huB h1.le h2.le⟩

/-- The d = 2 pentagon case, UNCONDITIONAL, in mirror form: five points in
    general position in `ℝ^2` are projectively transformable to convex
    position. The bridge needs the partition property for 5-point sets in
    `ℝ^1`, which `larmanPartition_oneD` proves directly, so the whole
    pipeline closes end to end for `d = 2`. -/
theorem mcmullenProp_two : McMullenProp' 2 5 :=
  mcmullenProp_two_of_larmanPartition (fun y hGen => larmanPartition_oneD hGen)

/-- The full assembly, conditional on the still open partition existence,
    stated for the PINNED `McMullenProp`. The mirror `McMullenProp'` has
    exactly the pinned definition's body, so this follows by defeq. -/
theorem mcmullen_conditional {d : ℕ} (hd : 2 ≤ d)
    (hPart : ∀ y : Fin (2 * d + 1) → (Fin (d - 1) → ℝ),
      (∀ s : Finset (Fin (2 * d + 1)), s.card = d →
        AffineIndependent ℝ (fun i : s => y i)) → LarmanPartition y) :
    OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio.McMullenProp d (2 * d + 1) :=
  mcmullenProp_of_larmanPartition hd hPart

/-- The d = 2 pentagon case, UNCONDITIONAL, for the PINNED `McMullenProp`. -/
theorem mcmullen_pentagon :
    OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio.McMullenProp 2 5 :=
  mcmullenProp_two


end GaleMcMullen
/- ## Colourful Carathéodory (ported from a third-party development)
Ported from sneed-and-feed/lean-theorems-1, commit
4fce2c92ad4321064a06afdc86d0272bc625ce14, CC0 licensed, file
Formalization/ColorfulCaratheodory.lean and the four support modules
Basic, Separation, Transversals, Perturbation, plus the two definitions
`IsColorfulChoice` and `colorfulSimplex` from Dim1.lean. The port is
restricted to what the Soberón–Strausz argument needs: the general point
and origin forms of Bárány's colourful Carathéodory theorem and the
supporting minimisation lemmas. Not ported: the Selection module, the
dimension 0/1/2 specialisations, and the classical Carathéodory
rederivations (Mathlib already has classical Carathéodory). The only
adaptations are the removal of the per-module `import` lines (the scratch
file already imports all of Mathlib) and the per-module namespace headers.
Verified to compile against our pinned Mathlib (rev
0df444a360eaa60ab8c11dca51a86af692955474, Lean 4.33.1) in the standalone
check script `third-party-check.sh`; see `mcmullen-soberon-strausz.md`. -/

namespace ColorfulCaratheodory

noncomputable section

open BigOperators Finset

variable {d : ℕ}

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def dotProd (x y : Fin d → ℝ) : ℝ := ∑ i, x i * y i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def euclideanSq (x : Fin d → ℝ) : ℝ := dotProd x x

@[simp]
lemma dotProd_comm (x y : Fin d → ℝ) : dotProd x y = dotProd y x := by
  simp only [dotProd, mul_comm]

@[simp] lemma dotProd_zero_left (x : Fin d → ℝ) : dotProd 0 x = 0 := by simp [dotProd]
@[simp] lemma dotProd_zero_right (x : Fin d → ℝ) : dotProd x 0 = 0 := by simp [dotProd]

lemma dotProd_add_left (x y z : Fin d → ℝ) : dotProd (x + y) z = dotProd x z + dotProd y z := by
  simp only [dotProd, Pi.add_apply, add_mul, sum_add_distrib]

lemma dotProd_add_right (x y z : Fin d → ℝ) : dotProd x (y + z) = dotProd x y + dotProd x z := by
  simp only [dotProd, Pi.add_apply, mul_add, sum_add_distrib]

lemma dotProd_neg_left (x y : Fin d → ℝ) : dotProd (-x) y = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, neg_mul, ← sum_neg_distrib]

lemma dotProd_neg_right (x y : Fin d → ℝ) : dotProd x (-y) = -dotProd x y := by
  simp only [dotProd, Pi.neg_apply, mul_neg, ← sum_neg_distrib]

lemma dotProd_sub_left (x y z : Fin d → ℝ) : dotProd (x - y) z = dotProd x z - dotProd y z := by
  simp only [sub_eq_add_neg, dotProd_add_left, dotProd_neg_left]

lemma dotProd_sub_right (x y z : Fin d → ℝ) : dotProd x (y - z) = dotProd x y - dotProd x z := by
  simp only [sub_eq_add_neg, dotProd_add_right, dotProd_neg_right]

lemma dotProd_smul_left (c : ℝ) (x y : Fin d → ℝ) : dotProd (c • x) y = c * dotProd x y := by
  simp only [dotProd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

lemma dotProd_smul_right (c : ℝ) (x y : Fin d → ℝ) : dotProd x (c • y) = c * dotProd x y := by
  simp only [dotProd_comm x (c • y), dotProd_smul_left, dotProd_comm x y]

lemma dotProd_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    dotProd (∑ i ∈ s, f i) y = ∑ i ∈ s, dotProd (f i) y := by
  simp only [dotProd, Finset.sum_apply, sum_mul, sum_comm (s := univ) (t := s)]

lemma dotProd_sum_right {ι : Type*} (s : Finset ι) (x : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    dotProd x (∑ i ∈ s, f i) = ∑ i ∈ s, dotProd x (f i) := by
  simp only [dotProd, Finset.sum_apply, mul_sum, sum_comm (s := univ) (t := s)]

lemma dotProd_sum_smul_left {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    dotProd (∑ i ∈ s, w i • f i) y = ∑ i ∈ s, w i * dotProd (f i) y := by
  simp only [dotProd_sum_left, dotProd_smul_left]

lemma dotProd_sum_smul_right {ι : Type*} (s : Finset ι) (x : Fin d → ℝ) (w : ι → ℝ) (f : ι → Fin d → ℝ) :
    dotProd x (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * dotProd x (f i) := by
  simp only [dotProd_sum_right, dotProd_smul_right]

lemma euclideanSq_eq_sum_sq (x : Fin d → ℝ) : euclideanSq x = ∑ i, (x i) ^ 2 := by
  simp [euclideanSq, dotProd, sq]

lemma euclideanSq_nonneg (x : Fin d → ℝ) : 0 ≤ euclideanSq x :=
  euclideanSq_eq_sum_sq x ▸ sum_nonneg fun i _ ↦ sq_nonneg (x i)

@[simp] lemma euclideanSq_zero : euclideanSq (0 : Fin d → ℝ) = 0 := by simp [euclideanSq]

lemma euclideanSq_eq_zero_iff (x : Fin d → ℝ) : euclideanSq x = 0 ↔ x = 0 := by
  rw [euclideanSq_eq_sum_sq, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [funext_iff]

lemma euclideanSq_pos_iff (x : Fin d → ℝ) : 0 < euclideanSq x ↔ x ≠ 0 := by
  simp [lt_iff_le_and_ne, euclideanSq_nonneg, ne_comm, euclideanSq_eq_zero_iff]

lemma euclideanSq_sub_self_eq_zero (x : Fin d → ℝ) : euclideanSq (x - x) = 0 := by
  rw [sub_self, euclideanSq_zero]

lemma euclideanSq_sub_comm (x y : Fin d → ℝ) : euclideanSq (x - y) = euclideanSq (y - x) := by
  simp only [euclideanSq_eq_sum_sq, Pi.sub_apply]; congr 1; ext i; ring

lemma euclideanSq_smul_add_smul (a b : ℝ) (v u : Fin d → ℝ) :
    euclideanSq (a • v + b • u) =
      a ^ 2 * euclideanSq v + 2 * a * b * dotProd v u + b ^ 2 * euclideanSq u := by
  simp only [euclideanSq, dotProd_add_left, dotProd_add_right, dotProd_smul_left, dotProd_smul_right,
    dotProd_comm u v]; ring

lemma sum_smul_sub_eq_zero {S : Finset (Fin d → ℝ)} {w : (Fin d → ℝ) → ℝ} {p : Fin d → ℝ}
    (hw_sum : ∑ y ∈ S, w y = 1) (hp : ∑ y ∈ S, w y • y = p) :
    ∑ y ∈ S, w y • (y - p) = 0 := by
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul, hp, hw_sum, one_smul, sub_self]

/-- If $p \in \operatorname{conv}(S)$ for a finite set $S$, and $\langle v, s - p \rangle > 0$
for all $s \in S$, we obtain a contradiction $0 > 0$. -/
lemma dotProd_sub_pos_contradiction {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ)
    (h_pos : ∀ s ∈ S, 0 < dotProd v (s - p)) : False := by
  obtain ⟨w, hw_nonneg, hw_sum, hp_cm⟩ := Finset.mem_convexHull.mp hp
  have hp_eq : ∑ y ∈ S, w y • y = p := by dsimp [centerMass] at hp_cm; rwa [hw_sum, inv_one, one_smul] at hp_cm
  have h_zero : ∑ y ∈ S, w y * dotProd v (y - p) = 0 := by
    rw [← dotProd_sum_smul_right, sum_smul_sub_eq_zero hw_sum hp_eq, dotProd_zero_right]
  have ⟨s0, hs0, hw_s0⟩ : ∃ s ∈ S, 0 < w s := by
    by_contra! h_le
    exact ne_of_gt (by linarith : 0 < ∑ s ∈ S, w s) (sum_eq_zero fun s hs ↦ le_antisymm (h_le s hs) (hw_nonneg s hs))
  have h_pos_sum : 0 < ∑ y ∈ S, w y * dotProd v (y - p) :=
    (mul_pos hw_s0 (h_pos s0 hs0)).trans_le
      (single_le_sum (fun y hy ↦ mul_nonneg (hw_nonneg y hy) (le_of_lt (h_pos y hy))) hs0)
  linarith

/-- Linear functional separation on convex hulls: If $p \in \operatorname{conv}(S)$ for a finite set $S$,
there exists $s \in S$ satisfying $\langle v, s - p \rangle \le 0$. -/
lemma exists_nonpos_dotProd_of_mem_convexHull {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ) :
    ∃ s ∈ S, dotProd v (s - p) ≤ 0 := by
  by_contra! h; exact dotProd_sub_pos_contradiction hp v h

/-- Alias for `exists_nonpos_dotProd_of_mem_convexHull`. -/
lemma exists_dotProd_sub_le_zero {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ (S : Set (Fin d → ℝ))) (v : Fin d → ℝ) :
    ∃ s ∈ S, dotProd v (s - p) ≤ 0 :=
  exists_nonpos_dotProd_of_mem_convexHull hp v

/-- Colorful transversal type: dependent functions selecting an element from each color class. -/
def ColorfulChoice (S : Fin (d + 1) → Finset (Fin d → ℝ)) :=
  (i : Fin (d + 1)) → { x : Fin d → ℝ // x ∈ S i }

instance (S : Fin (d + 1) → Finset (Fin d → ℝ)) : Fintype (ColorfulChoice S) := by
  dsimp [ColorfulChoice]; infer_instance

/-- The point selection function associated to a colorful choice. -/
def ColorfulChoice.val {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S) :
    Fin (d + 1) → (Fin d → ℝ) := fun i ↦ (c i).1

lemma ColorfulChoice.val_mem {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S) (i : Fin (d + 1)) :
    c.val i ∈ S i := (c i).2

/-- Finset of all colorful point selections. -/
def colorfulTransversals (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    Finset (Fin (d + 1) → (Fin d → ℝ)) :=
  (Finset.univ : Finset (ColorfulChoice S)).image ColorfulChoice.val

lemma mem_colorfulTransversals_iff (S : Fin (d + 1) → Finset (Fin d → ℝ))
    (f : Fin (d + 1) → (Fin d → ℝ)) :
    f ∈ colorfulTransversals S ↔ ∀ i : Fin (d + 1), f i ∈ S i := by
  simp only [colorfulTransversals, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ i ↦ hc ▸ (c i).2, fun hf ↦ ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩⟩

lemma colorfulTransversals_nonempty_iff (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    (colorfulTransversals S).Nonempty ↔ ∀ i : Fin (d + 1), (S i).Nonempty := by
  simp_rw [Finset.Nonempty, mem_colorfulTransversals_iff]
  exact ⟨fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩, fun h ↦ by choose f hf using h; exact ⟨f, hf⟩⟩

lemma colorfulChoice_nonempty_iff (S : Fin (d + 1) → Finset (Fin d → ℝ)) :
    Nonempty (ColorfulChoice S) ↔ ∀ i : Fin (d + 1), (S i).Nonempty := by
  simp_rw [Finset.Nonempty]
  exact ⟨fun ⟨c⟩ i ↦ ⟨(c i).1, (c i).2⟩, fun h ↦ by choose f hf using h; exact ⟨fun i ↦ ⟨f i, hf i⟩⟩⟩

/-- Update a colorful choice at coordinate `k` with a new point `s ∈ S k`. -/
def updateColorfulChoice {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) : ColorfulChoice S :=
  fun i ↦ if h : i = k then ⟨s, by subst h; exact hs⟩ else c i

@[simp]
lemma updateColorfulChoice_same {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) :
    (updateColorfulChoice c k s hs).val k = s := by
  dsimp [updateColorfulChoice, ColorfulChoice.val]; simp

@[simp]
lemma updateColorfulChoice_ne {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k)
    {i : Fin (d + 1)} (hik : i ≠ k) :
    (updateColorfulChoice c k s hs).val i = c.val i := by
  dsimp [updateColorfulChoice, ColorfulChoice.val]; simp [hik]

lemma range_updateColorfulChoice {S : Fin (d + 1) → Finset (Fin d → ℝ)} (c : ColorfulChoice S)
    (k : Fin (d + 1)) (s : Fin d → ℝ) (hs : s ∈ S k) :
    Set.range (updateColorfulChoice c k s hs).val = insert s (c.val '' (Set.univ \ {k})) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hik : i = k
    · subst hik; exact Or.inl (updateColorfulChoice_same c i s hs)
    · exact Or.inr ⟨i, hik, (updateColorfulChoice_ne c k s hs hik).symm⟩
  · rintro (rfl | ⟨i, hik, rfl⟩)
    · exact ⟨k, updateColorfulChoice_same c k _ hs⟩
    · exact ⟨i, updateColorfulChoice_ne c k s hs hik⟩

/-- Given $q, p, s$ with $\|q - p\|^2 > 0$ and $\langle q - p, s - p \rangle \le 0$,
there exists $\varepsilon \in (0, 1)$ such that the interpolated point
$y = (1 - \varepsilon) q + \varepsilon s$ satisfies $\|y - p\|^2 < \|q - p\|^2$. -/
lemma exists_strictly_decreasing_segment_point (p q s : Fin d → ℝ)
    (hv : 0 < euclideanSq (q - p)) (hdot : dotProd (q - p) (s - p) ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      euclideanSq ((1 - ε) • q + ε • s - p) < euclideanSq (q - p) := by
  let v := q - p; let u := s - p
  let Ev := euclideanSq v; let Eu := euclideanSq u
  have hdenom : 0 < Ev + Eu + 1 := by linarith [euclideanSq_nonneg u]
  let ε := Ev / (Ev + Eu + 1)
  have hε : 0 < ε := div_pos hv hdenom
  have hε1 : ε < 1 := (div_lt_one hdenom).mpr (by linarith [euclideanSq_nonneg u])
  refine ⟨ε, hε, hε1, ?_⟩
  have h_comb : (1 - ε) • q + ε • s - p = (1 - ε) • v + ε • u := by
    ext i; simp only [v, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h_comb, euclideanSq_smul_add_smul (1 - ε) ε v u]
  have h_frac : ε * (Ev + Eu) < Ev := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]; nlinarith
  have h_bound : (1 - ε) ^ 2 * Ev + 2 * (1 - ε) * ε * dotProd v u + ε ^ 2 * Eu ≤ (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu := by
    have : 2 * (1 - ε) * ε * dotProd v u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hdot
    linarith
  have h_quad : (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu < Ev := by
    have : (1 - ε) ^ 2 * Ev + ε ^ 2 * Eu - Ev = ε * (ε * (Ev + Eu) - Ev) - ε * Ev := by ring
    have : ε * (ε * (Ev + Eu) - Ev) < 0 := mul_neg_of_pos_of_neg hε (by linarith [h_frac])
    linarith [mul_pos hε hv]
  exact lt_of_le_of_lt h_bound h_quad

/-- Point-existence form of the segment distance strictly decreasing lemma. -/
lemma exists_closer_point_on_segment (p q s : Fin d → ℝ)
    (hv : q ≠ p) (hdot : dotProd (q - p) (s - p) ≤ 0) :
    ∃ y : Fin d → ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      y = (1 - ε) • q + ε • s ∧ euclideanSq (y - p) < euclideanSq (q - p) := by
  have hpos : 0 < euclideanSq (q - p) := (euclideanSq_pos_iff _).mpr (sub_ne_zero.mpr hv)
  obtain ⟨ε, hε_pos, hε_lt1, hlt⟩ := exists_strictly_decreasing_segment_point p q s hpos hdot
  exact ⟨_, ε, hε_pos, hε_lt1, rfl, hlt⟩

/-- Convex hull membership preservation under segment interpolation. -/
lemma segment_mem_convexHull_insert (s : Fin d → ℝ) (T : Set (Fin d → ℝ)) (q : Fin d → ℝ)
    (hq : q ∈ convexHull ℝ T) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) • q + ε • s ∈ convexHull ℝ (insert s T) :=
  convex_convexHull ℝ _ (convexHull_mono (Set.subset_insert s T) hq)
    (subset_convexHull ℝ _ (Set.mem_insert s T)) (by linarith) hε0 (by ring)

/-- Predicate stating that `f` is a colorful choice (transversal) from a family of sets `S`. -/
def IsColorfulChoice {d : ℕ} (S : Fin (d + 1) → Set (Fin d → ℝ)) (f : Fin (d + 1) → Fin d → ℝ) : Prop :=
  ∀ i : Fin (d + 1), f i ∈ S i

/-- The colorful simplex (convex hull of the points) formed by a transversal `f`. -/
def colorfulSimplex {d : ℕ} (f : Fin (d + 1) → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range f)

/-- Cardinality bound for affine-independent subsets in `Fin d → ℝ`: any affine-independent
finset has cardinality at most $d + 1$. -/
lemma card_le_of_affineIndependent {d : ℕ} {T : Finset (Fin d → ℝ)}
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ))) :
    T.card ≤ d + 1 := by
  have h_le := AffineIndependent.card_le_finrank_succ h_aff
  have h_sub : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : T → Fin d → ℝ))) ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
  have h_dim : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  rw [Fintype.card_coe] at h_le
  omega

lemma exists_subset_erase_of_not_injective {n m : ℕ} (f : Fin n → Fin m → ℝ)
    {q : Fin m → ℝ} (hq : q ∈ convexHull ℝ (Set.range f))
    (h_not_inj : ¬ Function.Injective f) :
    ∃ k : Fin n, q ∈ convexHull ℝ (f '' (Set.univ \ {k})) := by
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp h_not_inj
  refine ⟨j, convexHull_mono ?_ hq⟩
  rintro y ⟨k, rfl⟩
  by_cases h : k = j
  · subst h; exact ⟨i, ⟨Set.mem_univ i, hij_ne⟩, hij_eq⟩
  · exact ⟨k, ⟨Set.mem_univ k, h⟩, rfl⟩

lemma exists_subset_erase_of_not_all {n m : ℕ} (f : Fin n → Fin m → ℝ)
    {q : Fin m → ℝ} (_hq : q ∈ convexHull ℝ (Set.range f))
    {T : Finset (Fin m → ℝ)} (hT_sub : (T : Set (Fin m → ℝ)) ⊆ Set.range f)
    (hT_mem : q ∈ convexHull ℝ (T : Set (Fin m → ℝ)))
    {k : Fin n} (hk : f k ∉ T) :
    ∃ j : Fin n, q ∈ convexHull ℝ (f '' (Set.univ \ {j})) := by
  refine ⟨k, convexHull_mono (fun y hy ↦ ?_) hT_mem⟩
  obtain ⟨m_idx, rfl⟩ := hT_sub hy
  exact ⟨m_idx, ⟨Set.mem_univ m_idx, fun h_eq ↦ hk (h_eq ▸ hy)⟩, rfl⟩

/-- If a point $q \in \operatorname{conv}(\operatorname{range} f)$ can be supported by at most $d$ points,
there exists a color index $k \in \operatorname{Fin}(d + 1)$ that is not needed to represent $q$,
so $q \in \operatorname{conv}(f '' (\operatorname{univ} \setminus \{k\}))$. -/
lemma exists_subset_erase_of_mem_convexHull {d : ℕ} (f : Fin (d + 1) → Fin d → ℝ)
    {q : Fin d → ℝ} (hq : q ∈ convexHull ℝ (Set.range f))
    (h_card : (Caratheodory.minCardFinsetOfMemConvexHull hq).card ≤ d) :
    ∃ k : Fin (d + 1), q ∈ convexHull ℝ (f '' (Set.univ \ {k})) := by
  let T := Caratheodory.minCardFinsetOfMemConvexHull hq
  have hT_sub := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hq
  have hT_mem := Caratheodory.mem_minCardFinsetOfMemConvexHull hq
  by_cases h_all : ∀ i : Fin (d + 1), f i ∈ T
  · have h_not_inj : ¬ Function.Injective f := fun h_inj ↦ by
      have h_card_univ : (Finset.univ.image f).card = d + 1 := by
        rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_fin]
      have h_image_sub : Finset.univ.image f ⊆ T := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact h_all i
      have h_le := (Finset.card_le_card h_image_sub).trans h_card
      omega
    exact exists_subset_erase_of_not_injective f hq h_not_inj
  · obtain ⟨k, hk⟩ : ∃ k, f k ∉ T := by contrapose! h_all; exact h_all
    exact exists_subset_erase_of_not_all f hq hT_sub hT_mem hk

/-- If a linear functional vanishes on a difference spanning set, it vanishes on the vectorSpan. -/
lemma dotProd_eq_zero_of_mem_vectorSpan {d : ℕ} {s : Set (Fin d → ℝ)} (v : Fin d → ℝ)
    (h_orth : ∀ x ∈ s, ∀ y ∈ s, dotProd v (x - y) = 0) :
    ∀ w ∈ vectorSpan ℝ s, dotProd v w = 0 := by
  intro w hw
  rw [vectorSpan_def] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact h_orth a ha b hb
  | zero => simp [dotProd_zero_right]
  | add x y _ _ ihx ihy => rw [dotProd_add_right, ihx, ihy, add_zero]
  | smul c x _ ih => rw [dotProd_smul_right, ih, mul_zero]

/-- If the vectorSpan of `s` is `⊤` and `v` is orthogonal to all differences in `s`, then `v = 0`. -/
lemma eq_zero_of_dotProd_vectorSpan_top {d : ℕ} {s : Set (Fin d → ℝ)} (v : Fin d → ℝ)
    (h_span : vectorSpan ℝ s = ⊤)
    (h_orth : ∀ x ∈ s, ∀ y ∈ s, dotProd v (x - y) = 0) :
    v = 0 := by
  have h_w : dotProd v v = 0 := by
    apply dotProd_eq_zero_of_mem_vectorSpan v h_orth
    rw [h_span]
    exact Submodule.mem_top
  exact (euclideanSq_eq_zero_iff v).mp h_w

/-- If `T` is an affinely independent subset of `Fin d → ℝ` with `card T = d + 1`, its vectorSpan is `⊤`. -/
lemma vectorSpan_eq_top_of_card_eq {d : ℕ} {T : Finset (Fin d → ℝ)}
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ)))
    (h_card : T.card = d + 1) :
    vectorSpan ℝ (T : Set (Fin d → ℝ)) = ⊤ := by
  have hc : Fintype.card T = Module.finrank ℝ (Fin d → ℝ) + 1 := by
    rw [Fintype.card_coe, h_card, Module.finrank_fin_fun]
  have h_top := AffineIndependent.vectorSpan_eq_top_of_card_eq_finrank_add_one h_aff hc
  have h_range : Set.range ((↑) : T → Fin d → ℝ) = (T : Set (Fin d → ℝ)) := Subtype.range_coe
  rwa [h_range] at h_top

/-- First-order optimality condition: at a distance-minimizing point `q` in a convex hull,
the directional derivative towards any point `s` in the set is non-negative. -/
lemma dotProd_sub_nonneg_of_isMinOn {d : ℕ} {T : Finset (Fin d → ℝ)} {q p : Fin d → ℝ}
    (hq : q ∈ convexHull ℝ (T : Set (Fin d → ℝ)))
    (h_min : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (q - p) ≤ euclideanSq (x - p))
    (s : Fin d → ℝ) (hs : s ∈ T) :
    0 ≤ dotProd (q - p) (s - q) := by
  by_contra! h_neg
  let v := q - p; let u := s - q
  have hu_nonneg : 0 ≤ euclideanSq u := euclideanSq_nonneg u
  have hdenom : 0 < euclideanSq u + 1 := by linarith
  let ε := (- dotProd v u) / (euclideanSq u + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) hdenom
  let ε' := min (1 / 2) ε
  have hε'_pos : 0 < ε' := lt_min (by norm_num) hε_pos
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_left _ _
  have hε'_le_ε : ε' ≤ ε := min_le_right _ _
  have hε'_lt1 : ε' < 1 := by linarith
  let y := (1 - ε') • q + ε' • s
  have hy_mem : y ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := by
    exact convex_convexHull ℝ (T : Set (Fin d → ℝ)) hq (subset_convexHull ℝ _ hs) (by linarith) (by linarith) (by ring)
  have hy_dist : euclideanSq (y - p) < euclideanSq (q - p) := by
    have h_comb : y - p = v + ε' • u := by
      ext i; simp only [y, v, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h_exp : euclideanSq (y - p) = euclideanSq v + 2 * ε' * dotProd v u + ε' ^ 2 * euclideanSq u := by
      rw [h_comb]
      simp only [euclideanSq, dotProd_add_left, dotProd_add_right, dotProd_smul_left, dotProd_smul_right, dotProd_comm u v]
      ring
    rw [h_exp]
    have h1 : 2 * ε' * dotProd v u + ε' ^ 2 * euclideanSq u < 0 := by
      have : ε' * (2 * dotProd v u + ε' * euclideanSq u) < 0 := by
        apply mul_neg_of_pos_of_neg hε'_pos
        have h_le : ε' * euclideanSq u ≤ ε * euclideanSq u := mul_le_mul_of_nonneg_right hε'_le_ε hu_nonneg
        have h_eps_val : ε * euclideanSq u < - dotProd v u := by
          dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
          nlinarith [show 0 < - dotProd v u by linarith]
        linarith
      linarith
    linarith
  have h_le := h_min y hy_mem
  linarith

lemma exists_erase_mem_convexHull_of_isMinOn {d : ℕ} {T : Finset (Fin d → ℝ)} {q p : Fin d → ℝ}
    (hq : q ∈ convexHull ℝ (T : Set (Fin d → ℝ)))
    (h_min : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (q - p) ≤ euclideanSq (x - p))
    (h_aff : AffineIndependent ℝ ((↑) : T → (Fin d → ℝ)))
    (h_card : T.card = d + 1)
    (hne : q ≠ p) :
    ∃ s ∈ T, q ∈ convexHull ℝ ((T.erase s : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  obtain ⟨w, hw_nonneg, hw_sum, hq_cm⟩ := Finset.mem_convexHull.mp hq
  have hq_eq : ∑ y ∈ T, w y • y = q := by dsimp [centerMass] at hq_cm; rwa [hw_sum, inv_one, one_smul] at hq_cm
  have h_nonneg_dot : ∀ s ∈ T, 0 ≤ dotProd (q - p) (s - q) := fun s hs ↦ dotProd_sub_nonneg_of_isMinOn hq h_min s hs
  by_cases h_exists_zero : ∃ s ∈ T, w s = 0
  · obtain ⟨s, hs, hw_s⟩ := h_exists_zero
    refine ⟨s, hs, Finset.mem_convexHull.mpr ?_⟩
    have hw'_sum : ∑ y ∈ T.erase s, w y = 1 := by
      have := (Finset.sum_erase_add T w hs).symm
      rwa [hw_s, add_zero, hw_sum, eq_comm] at this
    have hq'_cm : q = (T.erase s).centerMass w id := by
      dsimp [centerMass]
      rw [hw'_sum, inv_one, one_smul]
      have := (Finset.sum_erase_add T (fun y ↦ w y • y) hs).symm
      rwa [hw_s, zero_smul, add_zero, hq_eq] at this
    exact ⟨w, fun y hy ↦ hw_nonneg y (Finset.mem_of_mem_erase hy), hw'_sum, hq'_cm.symm⟩
  · have h_pos_w : ∀ s ∈ T, 0 < w s := fun s hs ↦ lt_of_le_of_ne (hw_nonneg s hs) (fun h ↦ h_exists_zero ⟨s, hs, h.symm⟩)
    have h_dot_zero : ∀ s ∈ T, dotProd (q - p) (s - q) = 0 := by
      intro s hs
      by_contra! h_gt
      have h_term_pos : 0 < w s * dotProd (q - p) (s - q) := mul_pos (h_pos_w s hs) (lt_of_le_of_ne (h_nonneg_dot s hs) h_gt.symm)
      have h_sum_pos : 0 < ∑ y ∈ T, w y * dotProd (q - p) (y - q) :=
        h_term_pos.trans_le (single_le_sum (fun y hy ↦ mul_nonneg (hw_nonneg y hy) (h_nonneg_dot y hy)) hs)
      have h_zero : ∑ y ∈ T, w y * dotProd (q - p) (y - q) = 0 := by
        rw [← dotProd_sum_smul_right, sum_smul_sub_eq_zero hw_sum hq_eq, dotProd_zero_right]
      linarith
    have h_orth : ∀ x ∈ (T : Set (Fin d → ℝ)), ∀ y ∈ (T : Set (Fin d → ℝ)), dotProd (q - p) (x - y) = 0 := by
      intro x hx y hy
      have : x - y = (x - q) - (y - q) := by simp
      rw [this, dotProd_sub_right, h_dot_zero x hx, h_dot_zero y hy, sub_self]
    have h_top : vectorSpan ℝ (T : Set (Fin d → ℝ)) = ⊤ := vectorSpan_eq_top_of_card_eq h_aff h_card
    have h_qp_zero : q - p = 0 := eq_zero_of_dotProd_vectorSpan_top (q - p) h_top h_orth
    exact False.elim (hne (sub_eq_zero.mp h_qp_zero))

-- ============================================================================
-- Section 3: Low-Dimensional Colorful Carathéodory Theorems
-- ============================================================================

/-- **Bárány's Colorful Carathéodory Theorem (General Point Form, 1982)**:
Let $S_0, \dots, S_d \subset \mathbb{R}^d$ be $d+1$ sets of points such that a target point
$p \in \mathbb{R}^d$ belongs to the convex hull of each set:
$$p \in \operatorname{conv}(S_i) \quad \text{for all } i \in \{0, 1, \dots, d\}.$$
Then there exists a colorful choice $f$ ($f(i) \in S_i$ for each $i$) such that $p$ lies
in the colorful simplex formed by $f$:
$$p \in \operatorname{conv}(\operatorname{range} f) = \operatorname{conv}(\{f(0), \dots, f(d)\}).$$ -/
theorem colorful_caratheodory_point (S : Fin (d + 1) → Set (Fin d → ℝ)) (p : Fin d → ℝ)
    (hp : ∀ i : Fin (d + 1), p ∈ convexHull ℝ (S i)) :
    ∃ f : Fin (d + 1) → Fin d → ℝ, IsColorfulChoice S f ∧ p ∈ colorfulSimplex f := by
  let F : Fin (d + 1) → Finset (Fin d → ℝ) := fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull (hp i)
  have hF_sub : ∀ i, (F i : Set (Fin d → ℝ)) ⊆ S i := fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull_subseteq (hp i)
  have hF_mem : ∀ i, p ∈ convexHull ℝ (F i : Set (Fin d → ℝ)) := fun i ↦ Caratheodory.mem_minCardFinsetOfMemConvexHull (hp i)
  have hChoice : Nonempty (ColorfulChoice F) :=
    (colorfulChoice_nonempty_iff F).mpr (fun i ↦ Caratheodory.minCardFinsetOfMemConvexHull_nonempty (hp i))
  have hChoice_univ : (Finset.univ : Finset (ColorfulChoice F)).Nonempty := ⟨Classical.choice hChoice, Finset.mem_univ _⟩
  have h_witness : ∀ c : ColorfulChoice F, ∃ q ∈ convexHull ℝ (Set.range c.val),
      ∀ x ∈ convexHull ℝ (Set.range c.val), euclideanSq (q - p) ≤ euclideanSq (x - p) := fun c ↦ by
    have h_cont : Continuous (fun x ↦ euclideanSq (x - p)) := by
      simp only [euclideanSq_eq_sum_sq]
      exact continuous_finsetSum Finset.univ (fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2)
    exact (Set.finite_range c.val).isCompact_convexHull ℝ |>.exists_isMinOn ⟨c.val 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩ h_cont.continuousOn
  let closest (c : ColorfulChoice F) : Fin d → ℝ := Classical.choose (h_witness c)
  have closest_mem (c : ColorfulChoice F) : closest c ∈ convexHull ℝ (Set.range c.val) := (Classical.choose_spec (h_witness c)).1
  have closest_min (c : ColorfulChoice F) (x : Fin d → ℝ) (hx : x ∈ convexHull ℝ (Set.range c.val)) :
      euclideanSq (closest c - p) ≤ euclideanSq (x - p) := (Classical.choose_spec (h_witness c)).2 x hx
  obtain ⟨best, -, hbest⟩ := Finset.exists_min_image (Finset.univ : Finset (ColorfulChoice F)) (fun c ↦ euclideanSq (closest c - p)) hChoice_univ
  let f_best := best.val
  refine ⟨f_best, fun i ↦ hF_sub i (best.val_mem i), ?_⟩
  dsimp [colorfulSimplex, f_best]
  by_contra h_not_in
  have h_closest_ne_p : closest best ≠ p := fun h_eq ↦ h_not_in (h_eq ▸ closest_mem best)
  have hq_mem := closest_mem best
  have h_unused : ∃ k : Fin (d + 1), closest best ∈ convexHull ℝ (f_best '' (Set.univ \ {k})) := by
    let T := Caratheodory.minCardFinsetOfMemConvexHull hq_mem
    have hT_sub : (T : Set (Fin d → ℝ)) ⊆ Set.range f_best := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hq_mem
    have hT_mem : closest best ∈ convexHull ℝ (T : Set (Fin d → ℝ)) := Caratheodory.mem_minCardFinsetOfMemConvexHull hq_mem
    have h_aff := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hq_mem
    rcases lt_or_eq_of_le (card_le_of_affineIndependent h_aff) with h_lt | h_eq
    · exact exists_subset_erase_of_mem_convexHull f_best hq_mem (Nat.le_of_lt_succ h_lt)
    · have h_min_T : ∀ x ∈ convexHull ℝ (T : Set (Fin d → ℝ)), euclideanSq (closest best - p) ≤ euclideanSq (x - p) :=
        fun x hx ↦ closest_min best x (convexHull_mono hT_sub hx)
      obtain ⟨s, hs, hq_erase⟩ := exists_erase_mem_convexHull_of_isMinOn hT_mem h_min_T h_aff h_eq h_closest_ne_p
      obtain ⟨m_idx, rfl⟩ := hT_sub hs
      have hs_not_in : f_best m_idx ∉ T.erase (f_best m_idx) := Finset.notMem_erase (f_best m_idx) T
      have h_sub_erase : ((T.erase (f_best m_idx) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ Set.range f_best :=
        (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hT_sub
      exact exists_subset_erase_of_not_all f_best hq_mem h_sub_erase hq_erase hs_not_in
  obtain ⟨k, hk_erase⟩ := h_unused
  obtain ⟨s, hs, hdot_s⟩ := exists_nonpos_dotProd_of_mem_convexHull (hF_mem k) (closest best - p)
  let replacement := updateColorfulChoice best k s hs
  obtain ⟨y, ε, hε0, hε1, hy_eq, hy_lt⟩ := exists_closer_point_on_segment p (closest best) s h_closest_ne_p hdot_s
  have hy_mem_replacement : y ∈ convexHull ℝ (Set.range replacement.val) := by
    rw [hy_eq, range_updateColorfulChoice]
    exact segment_mem_convexHull_insert s (f_best '' (Set.univ \ {k})) (closest best) hk_erase (le_of_lt hε0) (le_of_lt hε1)
  have h_closest_repl := closest_min replacement y hy_mem_replacement
  have h_best_le := hbest replacement (Finset.mem_univ replacement)
  linarith

/-- **Bárány's Colorful Carathéodory Theorem (Origin Form, 1982)**:
If the origin $0 \in \mathbb{R}^d$ belongs to the convex hull of each of the $d + 1$
color classes $S_i \subset \mathbb{R}^d$, then there exists a colorful choice $f$
such that $0 \in \operatorname{conv}(\operatorname{range} f)$. -/
theorem colorful_caratheodory_origin (S : Fin (d + 1) → Set (Fin d → ℝ))
    (h_origin : ∀ i : Fin (d + 1), (0 : Fin d → ℝ) ∈ convexHull ℝ (S i)) :
    ∃ f : Fin (d + 1) → Fin d → ℝ, IsColorfulChoice S f ∧ (0 : Fin d → ℝ) ∈ colorfulSimplex f :=
  colorful_caratheodory_point S 0 h_origin
end

end ColorfulCaratheodory

/- ## Soberón–Strausz: the partition existence (Theorem 1, k = 2, r = 1)

This section formalises the missing input for the McMullen R2.H1 assembly:
Soberón and Strausz, "A Generalisation of Tverberg's Theorem", Discrete and
Computational Geometry 47 (2012), Theorem 1, specialised to k = 2 and r = 1.
See `mcmullen-holmsen-search.md` (especially sections 5.3–5.5 and 9) for the
paper argument and the on-paper design.

Theorem: given `2d + 3` points in `ℝ^d` in general position (every `d + 1` of
them affinely independent), there is a partition of the points into two parts
`A, B` such that deleting any single point leaves the convex hulls of the two
parts meeting. The proof is elementary: finite minimisation over sign vectors
plus induction-free linear algebra plus colourful Carathéodory (ported above),
no Borsuk–Ulam, no tensors in the k = 2 case, just signs on the lifted points
`b i = (y i, 1)` in `ℝ^{d+1}`.

WARNING (paper, section 5.5 of the search report): do NOT try to shortcut
Lemma 1 with a tolerated colourful Carathéodory; the paper states that is
false and gives the counterexample (each colour class the vertices of the
same simplex).

Structure of this section:
- `liftSS`: the lift `a ↦ (a, 1)` into `ℝ^{d+1}`.
- `exists_closest_point`: the closest point to the origin in the convex hull
  of a finite nonempty set (Euclidean squared distance).
- `signedSetDel`: the set of signed lifted points with one index deleted.
- `exists_closer_point_on_segment_sharp`: the segment improvement with the
  SHARP inner-product hypothesis `⟪q - p, s - p⟫ < ‖q - p‖²`. The ported
  `exists_closer_point_on_segment` assumes `⟪q - p, s - p⟫ ≤ 0`, which is too
  strong here: the point `x` in `Hneg` only satisfies `⟪q, x⟫ < ‖q‖²`.
- `injective_of_affineIndependent`: general position implies injectivity.
- `origin_mem_conv_signed_imp_meet`: the final coordinate computation: from
  `0 ∈ conv` of the signed lifted points (one index deleted), extract a point
  in the intersection of the two hulls.
- `larmanPartition_soberon_strausz`: the main existence theorem.
-/

namespace GaleMcMullen

/-- The lift of a point `a` in `ℝ^d` to `ℝ^{d+1}`: `(a, 1)` with the `1` in
coordinate `0`. -/
def liftSS {d : ℕ} (a : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 a

lemma liftSS_zero {d : ℕ} (a : Fin d → ℝ) : liftSS a 0 = 1 := by
  simp [liftSS]

lemma liftSS_succ {d : ℕ} (a : Fin d → ℝ) (i : Fin d) : liftSS a i.succ = a i := by
  simp [liftSS]

/-- The closest point to the origin in the convex hull of a finite nonempty set,
measured by the Euclidean squared distance `euclideanSq`. -/
lemma exists_closest_point {m : ℕ} {s : Set (Fin m → ℝ)} (hs : s.Finite)
    (hne : s.Nonempty) :
    ∃ q ∈ convexHull ℝ s, ∀ x ∈ convexHull ℝ s,
      ColorfulCaratheodory.euclideanSq q ≤ ColorfulCaratheodory.euclideanSq x := by
  have hcomp : IsCompact (convexHull ℝ s) := hs.isCompact_convexHull ℝ
  have hne' : (convexHull ℝ s).Nonempty := hne.mono (subset_convexHull ℝ s)
  have hcont : Continuous (fun x : Fin m → ℝ => ColorfulCaratheodory.euclideanSq x) := by
    simp only [ColorfulCaratheodory.euclideanSq_eq_sum_sq]
    exact continuous_finsetSum Finset.univ (fun i _ ↦ (continuous_apply i).pow 2)
  obtain ⟨q, hq, hmin⟩ := hcomp.exists_isMinOn hne' hcont.continuousOn
  exact ⟨q, hq, hmin⟩

/-- The set of signed lifted points with index `j` deleted. -/
def signedSetDel {d n : ℕ} (b : Fin n → (Fin (d + 1) → ℝ)) (ε : Fin n → ℝ) (j : Fin n) :
    Set (Fin (d + 1) → ℝ) :=
  (fun i => ε i • b i) '' (Set.univ \ {j})

lemma signedSetDel_finite {d n : ℕ} (b : Fin n → (Fin (d + 1) → ℝ)) (ε : Fin n → ℝ)
    (j : Fin n) : (signedSetDel b ε j).Finite := by
  unfold signedSetDel
  exact Set.Finite.image _ (Set.finite_univ.subset Set.sdiff_subset)

lemma signedSetDel_nonempty {d n : ℕ} (hn : 2 ≤ n) (b : Fin n → (Fin (d + 1) → ℝ))
    (ε : Fin n → ℝ) (j : Fin n) : (signedSetDel b ε j).Nonempty := by
  have hne : (Finset.univ.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := hne
  refine ⟨ε i • b i, i, ?_, rfl⟩
  rw [Finset.mem_erase] at hi
  exact ⟨Set.mem_univ i, by simpa using hi.1⟩

/-- Moving from `q` toward `s` along the segment strictly decreases the Euclidean
squared distance to `p`, under the sharp inner-product hypothesis
`⟪q - p, s - p⟫ < ‖q - p‖²`. This is the sharp form of the ported
`exists_closer_point_on_segment`, whose hypothesis `⟪q - p, s - p⟫ ≤ 0` is too
strong for the Soberón–Strausz improvement step. -/
lemma exists_closer_point_on_segment_sharp {m : ℕ} (p q s : Fin m → ℝ)
    (hq : q ≠ p)
    (h : ColorfulCaratheodory.dotProd (q - p) (s - p) <
      ColorfulCaratheodory.euclideanSq (q - p)) :
    ∃ y : Fin m → ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ y = (1 - ε) • q + ε • s ∧
      ColorfulCaratheodory.euclideanSq (y - p) <
        ColorfulCaratheodory.euclideanSq (q - p) := by
  have hδpos : 0 < ColorfulCaratheodory.euclideanSq (q - p) -
      ColorfulCaratheodory.dotProd (q - p) (s - p) := by linarith
  have hEnn : 0 ≤ ColorfulCaratheodory.euclideanSq (s - q) :=
    ColorfulCaratheodory.euclideanSq_nonneg _
  obtain ⟨t, htpos, htlt, htC⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      t * ColorfulCaratheodory.euclideanSq (s - q) ≤
        ColorfulCaratheodory.euclideanSq (q - p) -
          ColorfulCaratheodory.dotProd (q - p) (s - p) := by
    refine ⟨min (1 / 2 : ℝ) ((ColorfulCaratheodory.euclideanSq (q - p) -
      ColorfulCaratheodory.dotProd (q - p) (s - p)) /
        (ColorfulCaratheodory.euclideanSq (s - q) + 1)), ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (div_pos hδpos (by linarith))
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · have hC1 : (0 : ℝ) < ColorfulCaratheodory.euclideanSq (s - q) + 1 := by linarith
      have hle : min (1 / 2 : ℝ) ((ColorfulCaratheodory.euclideanSq (q - p) -
            ColorfulCaratheodory.dotProd (q - p) (s - p)) /
              (ColorfulCaratheodory.euclideanSq (s - q) + 1)) ≤
          (ColorfulCaratheodory.euclideanSq (q - p) -
            ColorfulCaratheodory.dotProd (q - p) (s - p)) /
            (ColorfulCaratheodory.euclideanSq (s - q) + 1) := min_le_right _ _
      rw [le_div_iff₀ hC1] at hle
      have hpos : 0 ≤ min (1 / 2 : ℝ) ((ColorfulCaratheodory.euclideanSq (q - p) -
            ColorfulCaratheodory.dotProd (q - p) (s - p)) /
              (ColorfulCaratheodory.euclideanSq (s - q) + 1)) :=
        le_of_lt (lt_min (by norm_num) (div_pos hδpos (by linarith)))
      have h2 : min (1 / 2 : ℝ) ((ColorfulCaratheodory.euclideanSq (q - p) -
              ColorfulCaratheodory.dotProd (q - p) (s - p)) /
                (ColorfulCaratheodory.euclideanSq (s - q) + 1)) *
              ColorfulCaratheodory.euclideanSq (s - q) ≤
            min (1 / 2 : ℝ) ((ColorfulCaratheodory.euclideanSq (q - p) -
              ColorfulCaratheodory.dotProd (q - p) (s - p)) /
                (ColorfulCaratheodory.euclideanSq (s - q) + 1)) *
              (ColorfulCaratheodory.euclideanSq (s - q) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
      linarith
  refine ⟨(1 - t) • q + t • s, t, htpos, htlt, rfl, ?_⟩
  have hy : (1 - t) • q + t • s - p = (q - p) + t • (s - q) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hy]
  have hexp : ColorfulCaratheodory.euclideanSq ((q - p) + t • (s - q)) =
      ColorfulCaratheodory.euclideanSq (q - p) +
        2 * t * ColorfulCaratheodory.dotProd (q - p) (s - q) +
        t ^ 2 * ColorfulCaratheodory.euclideanSq (s - q) := by
    have h := ColorfulCaratheodory.euclideanSq_smul_add_smul (1 : ℝ) t (q - p) (s - q)
    simpa using h
  have hdot : ColorfulCaratheodory.dotProd (q - p) (s - q) =
      -(ColorfulCaratheodory.euclideanSq (q - p) -
        ColorfulCaratheodory.dotProd (q - p) (s - p)) := by
    have h1 : s - q = (s - p) - (q - p) := by
      ext i
      simp only [Pi.sub_apply]
      ring
    rw [h1, ColorfulCaratheodory.dotProd_sub_right]
    have h2 : ColorfulCaratheodory.dotProd (q - p) (q - p) =
        ColorfulCaratheodory.euclideanSq (q - p) := rfl
    rw [h2]
    ring
  rw [hexp, hdot]
  have h3 : t ^ 2 * ColorfulCaratheodory.euclideanSq (s - q) =
      t * (t * ColorfulCaratheodory.euclideanSq (s - q)) := by ring
  rw [h3]
  have h4 : t * (t * ColorfulCaratheodory.euclideanSq (s - q)) ≤
      t * (ColorfulCaratheodory.euclideanSq (q - p) -
        ColorfulCaratheodory.dotProd (q - p) (s - p)) :=
    mul_le_mul_of_nonneg_left htC (le_of_lt htpos)
  have h5 : t * (ColorfulCaratheodory.euclideanSq (q - p) -
        ColorfulCaratheodory.dotProd (q - p) (s - p)) <
      2 * t * (ColorfulCaratheodory.euclideanSq (q - p) -
        ColorfulCaratheodory.dotProd (q - p) (s - p)) := by
    have hpos : 0 < t * (ColorfulCaratheodory.euclideanSq (q - p) -
        ColorfulCaratheodory.dotProd (q - p) (s - p)) := mul_pos htpos hδpos
    linarith
  linarith

/-- General position (every `d + 1` points affinely independent) implies the
configuration is injective, provided there are at least `d + 1` points. -/
lemma injective_of_affineIndependent {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    {y : Fin n → (Fin d → ℝ)}
    (hGen : ∀ s : Finset (Fin n), s.card = d + 1 →
      AffineIndependent ℝ (fun i : s => y i)) :
    Function.Injective y := by
  intro i j hij
  by_contra hne
  obtain ⟨t, ht_sub, ht_card⟩ :
      ∃ t ⊆ Finset.univ \ ({i, j} : Finset (Fin n)), t.card = d - 1 := by
    apply Finset.exists_subset_card_eq
    have hcard : (Finset.univ \ ({i, j} : Finset (Fin n))).card = n - 2 := by
      rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, Finset.card_pair hne,
        Fintype.card_fin]
    rw [hcard]
    omega
  -- the set s := {i, j} ∪ t has card d + 1 and contains i and j
  set s : Finset (Fin n) := {i, j} ∪ t with hs_def
  have his : i ∈ s := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hjs : j ∈ s := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hs_card : s.card = d + 1 := by
    rw [hs_def, Finset.card_union_of_disjoint]
    · rw [Finset.card_pair hne, ht_card]
      omega
    · apply Finset.disjoint_left.mpr
      intro k hk1 hk2
      exact (Finset.mem_sdiff.mp (ht_sub hk2)).2 hk1
  have haff := hGen s hs_card
  have hsub : (⟨i, his⟩ : ↥s) = ⟨j, hjs⟩ :=
    AffineIndependent.injective haff (by simp [hij])
  exact hne (Subtype.ext_iff.mp hsub)

/-- From `0 ∈ conv` of the signed lifted points (one index deleted), extract a
point in the intersection of the convex hulls of the two parts. This is the
final coordinate computation: the `0`-th coordinate of the convex combination
forces the two sign classes to carry equal total weight `1 / 2`, and the
remaining coordinates then give the same point as a convex combination of
each part. -/
lemma origin_mem_conv_signed_imp_meet {d n : ℕ} {y : Fin n → (Fin d → ℝ)}
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {j : Fin n}
    (h0 : (0 : Fin (d + 1) → ℝ) ∈
      convexHull ℝ ((fun i => σ i • liftSS (y i)) '' (Set.univ \ {j}))) :
    (convexHull ℝ (y '' (↑((Finset.univ.filter (fun i => σ i = 1)).erase j) :
        Set (Fin n)))) ∩
      (convexHull ℝ (y '' (↑((Finset.univ.filter (fun i => σ i = -1)).erase j) :
        Set (Fin n)))) ≠ ∅ := by
  classical
  have h0' : (0 : Fin (d + 1) → ℝ) ∈
      convexHull ℝ ((fun i => σ i • liftSS (y i)) ''
        (↑(Finset.univ.erase j) : Set (Fin n))) := by
    rw [← Finset.coe_univ, ← Finset.coe_erase] at h0
    exact h0
  obtain ⟨α, hα₀, hα₁, hsum, hvec⟩ :=
    exists_weights_of_mem_convexHull h0'
  -- the two sign classes among the undeleted indices
  set Apos := (Finset.univ.erase j).filter (fun i => σ i = 1) with hApos
  set Aneg := (Finset.univ.erase j).filter (fun i => σ i = -1) with hAneg
  -- the complement filter equals Aneg, since every sign is ±1
  have hfeq : (Finset.univ.erase j).filter (fun i => ¬ σ i = 1) = Aneg := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h
      rcases hσ i with h1 | h1
      · exact absurd h1 h
      · exact h1
    · intro h hne
      rw [h] at hne
      norm_num at hne
  -- coordinate 0: ∑ α i * σ i = 0
  have hcoord0 : ∑ i ∈ Finset.univ.erase j, α i * σ i = 0 := by
    have h := congrFun hvec 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      liftSS_zero, mul_one] at h
    exact h
  -- split the coordinate-0 sum by sign
  have hsplit : (∑ i ∈ Finset.univ.erase j, α i * σ i) =
      (∑ i ∈ Apos, α i) - (∑ i ∈ Aneg, α i) := by
    have h1 : ∑ i ∈ Apos, α i * σ i = ∑ i ∈ Apos, α i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2, mul_one]
    have h2 : ∑ i ∈ (Finset.univ.erase j).filter (fun i => ¬ σ i = 1), α i * σ i =
        -(∑ i ∈ Aneg, α i) := by
      rw [hfeq, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hi.2]
      simp
    have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
      (fun i => σ i = 1) (fun i => α i * σ i)
    rw [← h3, h1, h2, sub_eq_add_neg]
  -- split the total weight by sign
  have hsplit_sum : (∑ i ∈ Finset.univ.erase j, α i) =
      (∑ i ∈ Apos, α i) + (∑ i ∈ Aneg, α i) := by
    have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
      (fun i => σ i = 1) (fun i => α i)
    rw [hfeq] at h3
    rw [← h3]
  -- hence each class carries weight 1 / 2
  have hWsum : (∑ i ∈ Apos, α i) = 1 / 2 ∧ (∑ i ∈ Aneg, α i) = 1 / 2 := by
    have e1 : (∑ i ∈ Apos, α i) - (∑ i ∈ Aneg, α i) = 0 := by
      rw [← hsplit]; exact hcoord0
    have e2 : (∑ i ∈ Apos, α i) + (∑ i ∈ Aneg, α i) = 1 := by
      rw [← hsplit_sum]; exact hsum
    constructor <;> linarith
  -- succ coordinates: the two partial sums of y are equal
  have hvec_eq : (∑ i ∈ Apos, α i • y i) = ∑ i ∈ Aneg, α i • y i := by
    have hsucc : ∑ i ∈ Finset.univ.erase j, α i • (σ i • y i) = 0 := by
      funext k
      have h := congrFun hvec k.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        liftSS_succ] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h
    have hsplit_vec : (∑ i ∈ Finset.univ.erase j, α i • (σ i • y i)) =
        (∑ i ∈ Apos, α i • y i) - (∑ i ∈ Aneg, α i • y i) := by
      have h1 : ∑ i ∈ Apos, α i • (σ i • y i) = ∑ i ∈ Apos, α i • y i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [hi.2, one_smul]
      have h2 : ∑ i ∈ (Finset.univ.erase j).filter (fun i => ¬ σ i = 1),
          α i • (σ i • y i) = -(∑ i ∈ Aneg, α i • y i) := by
        rw [hfeq, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [hi.2]
        simp
      have h3 := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
        (fun i => σ i = 1) (fun i => α i • (σ i • y i))
      rw [← h3, h1, h2, sub_eq_add_neg]
    rw [hsplit_vec] at hsucc
    exact sub_eq_zero.mp hsucc
  -- the two sign classes are the erased parts of the two filter sets
  have hAposeq : Apos = (Finset.univ.filter (fun i => σ i = 1)).erase j := by
    ext i
    rw [hApos]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  have hAnegeq : Aneg = (Finset.univ.filter (fun i => σ i = -1)).erase j := by
    ext i
    rw [hAneg]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  -- the common point, as a convex combination of each part
  have hsum1 : ∑ i ∈ Apos, (2 * α i) = 1 := by
    rw [← Finset.mul_sum, hWsum.1]
    norm_num
  have hsum2 : ∑ i ∈ Aneg, (2 * α i) = 1 := by
    rw [← Finset.mul_sum, hWsum.2]
    norm_num
  have hnn1 : ∀ i ∈ Apos, 0 ≤ (2 : ℝ) * α i := by
    intro i hi
    have hi' : i ∈ Finset.univ.erase j := (Finset.mem_filter.mp hi).1
    have := hα₀ i hi'
    linarith
  have hnn2 : ∀ i ∈ Aneg, 0 ≤ (2 : ℝ) * α i := by
    intro i hi
    have hi' : i ∈ Finset.univ.erase j := (Finset.mem_filter.mp hi).1
    have := hα₀ i hi'
    linarith
  have hp_eq : (∑ i ∈ Apos, (2 * α i) • y i) = ∑ i ∈ Aneg, (2 * α i) • y i := by
    have e1 : (∑ i ∈ Apos, (2 * α i) • y i) = 2 • (∑ i ∈ Apos, α i • y i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : (∑ i ∈ Aneg, (2 * α i) • y i) = 2 • (∑ i ∈ Aneg, α i • y i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      funext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1, e2, hvec_eq]
  have hmem1 : (∑ i ∈ Apos, (2 * α i) • y i) ∈
      convexHull ℝ (y '' (↑((Finset.univ.filter (fun i => σ i = 1)).erase j) :
        Set (Fin n))) := by
    rw [← hAposeq]
    apply (convex_convexHull ℝ _).sum_mem (t := Apos) (w := fun i => 2 * α i) (z := y)
      hnn1 hsum1
    intro i hi
    apply subset_convexHull ℝ _
    exact ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  have hmem2 : (∑ i ∈ Apos, (2 * α i) • y i) ∈
      convexHull ℝ (y '' (↑((Finset.univ.filter (fun i => σ i = -1)).erase j) :
        Set (Fin n))) := by
    rw [← hAnegeq, hp_eq]
    apply (convex_convexHull ℝ _).sum_mem (t := Aneg) (w := fun i => 2 * α i) (z := y)
      hnn2 hsum2
    intro i hi
    apply subset_convexHull ℝ _
    exact ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  exact Set.nonempty_iff_ne_empty.mp
    ⟨∑ i ∈ Apos, (2 * α i) • y i, hmem1, hmem2⟩

/-- The finite set of sign vectors `ε : Fin n → ℝ` with `ε i = ±1` for all `i`,
realised as the image of `Fin n → Bool` under the sign map. -/
noncomputable def signVecs (n : ℕ) : Finset (Fin n → ℝ) :=
  Finset.univ.image (fun σ : Fin n → Bool => fun i => if σ i then (1 : ℝ) else -1)

lemma mem_signVecs {n : ℕ} {ε : Fin n → ℝ} :
    ε ∈ signVecs n ↔ ∀ i, ε i = 1 ∨ ε i = -1 := by
  constructor
  · intro h i
    rw [signVecs, Finset.mem_image] at h
    obtain ⟨σ, _, hσ⟩ := h
    have hi : ε i = if σ i then (1 : ℝ) else -1 := (congrFun hσ i).symm
    rw [hi]
    cases hσi : σ i <;> simp [hσi]
  · intro h
    rw [signVecs, Finset.mem_image]
    refine ⟨fun i => decide (ε i = 1), Finset.mem_univ _, ?_⟩
    funext i
    show (if decide (ε i = 1) then (1 : ℝ) else -1) = ε i
    by_cases hi : ε i = 1
    · rw [decide_eq_true hi]
      exact hi.symm
    · have h2 : ε i = -1 := by
        rcases h i with h1 | h1
        · exact absurd h1 hi
        · exact h1
      rw [decide_eq_false hi]
      exact h2.symm

set_option maxHeartbeats 800000 in
lemma signVecs_nonempty (n : ℕ) : (signVecs n).Nonempty := by
  rw [signVecs]
  exact Finset.univ_nonempty.image _

open scoped Pointwise

set_option maxHeartbeats 1600000 in
/-- Soberón and Strausz 2012, Theorem 1, k = 2, r = 1: given `2d + 3` points in
`ℝ^d` in general position (every `d + 1` of them affinely independent), there is
a partition into two parts such that deleting any single point leaves the convex
hulls of the two parts meeting. The proof is the paper's finite minimisation
argument: minimise the worst deleted-point distance over sign vectors; if the
minimum is zero the minimiser is the partition, and if it is positive the
small-support set, the colourful Carathéodory base case, and a pigeonhole
flip produce a strictly better sign vector, contradicting minimality. -/
theorem larmanPartition_soberon_strausz {d : ℕ} (hd : 1 ≤ d)
    (y : Fin (2 * d + 3) → (Fin d → ℝ))
    (hGen : ∀ s : Finset (Fin (2 * d + 3)), s.card = d + 1 →
      AffineIndependent ℝ (fun i : s => y i)) :
    LarmanPartition y := by
  classical
  -- the lifted points and their injectivity
  have hyinj : Function.Injective y :=
    injective_of_affineIndependent hd (by omega) hGen
  have hinj : ∀ ε : Fin (2 * d + 3) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
      Function.Injective (fun i => ε i • liftSS (y i)) := by
    intro ε hε i j hij
    have h0 : ε i = ε j := by
      have h := congrFun hij 0
      simp only [Pi.smul_apply, smul_eq_mul, liftSS_zero, mul_one] at h
      exact h
    have hy : y i = y j := by
      funext k
      have h := congrFun hij k.succ
      simp only [Pi.smul_apply, smul_eq_mul, liftSS_succ] at h
      rw [h0] at h
      have hεj : ε j ≠ 0 := by
        rcases hε j with h1 | h1 <;> rw [h1] <;> norm_num
      exact mul_left_cancel₀ hεj h
    exact hyinj hy
  -- the closest point for each sign vector and deleted index
  have hex : ∀ ε : Fin (2 * d + 3) → ℝ,
      ∀ j : Fin (2 * d + 3),
      ∃ q ∈ convexHull ℝ (signedSetDel (fun i => liftSS (y i)) ε j),
        ∀ x ∈ convexHull ℝ (signedSetDel (fun i => liftSS (y i)) ε j),
          ColorfulCaratheodory.euclideanSq q ≤ ColorfulCaratheodory.euclideanSq x := by
    intro ε j
    exact exists_closest_point (signedSetDel_finite _ _ _)
      (signedSetDel_nonempty (by omega) _ _ _)
  choose q hq_mem hq_min using hex
  -- the minimising sign vector
  obtain ⟨ε₀, hε₀, hmin⟩ : ∃ ε₀ ∈ signVecs (2 * d + 3),
      ∀ ε ∈ signVecs (2 * d + 3),
        Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) ≤
          Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q ε j)) :=
    Finset.exists_min_image (signVecs (2 * d + 3))
      (fun ε => Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j => ColorfulCaratheodory.euclideanSq (q ε j)))
      (signVecs_nonempty _)
  -- the worst deleted index for ε₀
  obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ Finset.univ,
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) =
        ColorfulCaratheodory.euclideanSq (q ε₀ j₀) :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j))
  -- case split: the minimum is already zero, or it is positive
  by_cases hP0 : Finset.sup' Finset.univ Finset.univ_nonempty
      (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) = 0
  · -- zero case: ε₀ already works
    refine ⟨Finset.univ.filter (fun i => ε₀ i = 1),
      Finset.univ.filter (fun i => ε₀ i = -1), ?_, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (mem_signVecs.mp hε₀ i) trivial
    · apply Finset.disjoint_left.mpr
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      rw [hi1.2] at hi2
      norm_num at hi2
    · intro i₀
      have hq0 : ColorfulCaratheodory.euclideanSq (q ε₀ i₀) = 0 := by
        have hle : ColorfulCaratheodory.euclideanSq (q ε₀ i₀) ≤
            Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) :=
          Finset.le_sup' (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) (Finset.mem_univ i₀)
        have hnn := ColorfulCaratheodory.euclideanSq_nonneg (q ε₀ i₀)
        rw [hP0] at hle
        linarith
      have hq0' : q ε₀ i₀ = 0 :=
        (ColorfulCaratheodory.euclideanSq_eq_zero_iff _).mp hq0
      have h0mem : (0 : Fin (d + 1) → ℝ) ∈
          convexHull ℝ (signedSetDel (fun i => liftSS (y i)) ε₀ i₀) := by
        rw [← hq0']
        exact hq_mem ε₀ i₀
      exact origin_mem_conv_signed_imp_meet (mem_signVecs.mp hε₀) h0mem
  · -- positive case: derive a contradiction by improving ε₀
    have hPpos : 0 < Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) := by
      have hnn : 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty
          (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) :=
        le_trans (ColorfulCaratheodory.euclideanSq_nonneg (q ε₀ j₀))
          (Finset.le_sup' (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) (Finset.mem_univ j₀))
      exact lt_of_le_of_ne hnn (Ne.symm hP0)
    have hq₀ne : q ε₀ j₀ ≠ 0 := by
      have hpos : 0 < ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := by
        rw [← hj₀]; exact hPpos
      exact (ColorfulCaratheodory.euclideanSq_pos_iff _).mp hpos
    -- Step 2: a small support T of q₀, with |T| ≤ d + 1
    set S₀ := signedSetDel (fun i => liftSS (y i)) ε₀ j₀ with hS₀
    set T := Caratheodory.minCardFinsetOfMemConvexHull (hq_mem ε₀ j₀) with hT
    have hTsub : (T : Set (Fin (d + 1) → ℝ)) ⊆ S₀ :=
      Caratheodory.minCardFinsetOfMemConvexHull_subseteq _
    have hq₀T : q ε₀ j₀ ∈ convexHull ℝ (T : Set (Fin (d + 1) → ℝ)) :=
      Caratheodory.mem_minCardFinsetOfMemConvexHull _
    have haffT : AffineIndependent ℝ ((↑) : T → (Fin (d + 1) → ℝ)) :=
      Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull _
    have hTcard : T.card ≤ d + 1 := by
      by_contra hgt
      push_neg at hgt
      have hle : T.card ≤ d + 2 := by
        have h := ColorfulCaratheodory.card_le_of_affineIndependent haffT
        omega
      have hcard2 : T.card = d + 2 := by omega
      have hminT : ∀ x ∈ convexHull ℝ (T : Set (Fin (d + 1) → ℝ)),
          ColorfulCaratheodory.euclideanSq (q ε₀ j₀ - 0) ≤
            ColorfulCaratheodory.euclideanSq (x - 0) := by
        intro x hx
        simp only [sub_zero]
        exact hq_min ε₀ j₀ x (convexHull_mono hTsub hx)
      obtain ⟨s, hsT, hs⟩ :=
        ColorfulCaratheodory.exists_erase_mem_convexHull_of_isMinOn (d := d + 1)
          hq₀T hminT haffT (by omega) hq₀ne
      have hsub2 : (↑(T.erase s) : Set (Fin (d + 1) → ℝ)) ⊆ S₀ := by
        intro z hz
        apply hTsub
        rw [Finset.coe_erase] at hz
        exact hz.1
      have hle2 := Caratheodory.minCardFinsetOfMemConvexHull_card_le_card
        (hq_mem ε₀ j₀) (t := T.erase s) hsub2 hs
      rw [← hT] at hle2
      have hlt : (T.erase s).card < T.card := Finset.card_erase_lt_of_mem hsT
      omega
    -- Step 3: the index sets A_idx (support) and B_idx (the rest)
    set A_idx := Finset.univ.filter
      (fun i => (ε₀ i • liftSS (y i)) ∈ T) with hA_idx
    set B_idx := Finset.univ \ A_idx with hB_idx
    have hdisj : Disjoint B_idx A_idx := by
      rw [hB_idx]
      exact Finset.disjoint_sdiff.symm
    have hAcard : A_idx.card = T.card := by
      have himg : A_idx.image (fun i => ε₀ i • liftSS (y i)) = T := by
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro hz
          have hzS : z ∈ S₀ := hTsub hz
          rw [hS₀] at hzS
          simp only [signedSetDel, Set.mem_image] at hzS
          obtain ⟨i, hi, rfl⟩ := hzS
          refine ⟨i, ?_, rfl⟩
          rw [hA_idx, Finset.mem_filter]
          exact ⟨Finset.mem_univ i, hz⟩
      rw [← himg, Finset.card_image_of_injective _
        (hinj ε₀ (mem_signVecs.mp hε₀))]
    have hBcard : d + 2 ≤ B_idx.card := by
      have h1 : B_idx.card = (2 * d + 3) - A_idx.card := by
        rw [hB_idx, Finset.card_univ_sdiff, Fintype.card_fin]
      rw [h1, hAcard]
      omega
    obtain ⟨B', hB'sub, hB'card⟩ : ∃ B' ⊆ B_idx, B'.card = d + 2 :=
      Finset.exists_subset_card_eq hBcard
    set e : ↥B' ≃ Fin (d + 2) := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]; exact hB'card) with he
    -- the base case: colourful Carathéodory on d + 2 antipodal pairs
    set c : Fin (d + 2) → (Fin (d + 1) → ℝ) :=
      fun k => liftSS (y (e.symm k : Fin (2 * d + 3))) with hc
    have h_origin : ∀ k : Fin (d + 2),
        (0 : Fin (d + 1) → ℝ) ∈ convexHull ℝ ({c k, -c k} : Set (Fin (d + 1) → ℝ)) := by
      intro k
      have hsum : ∑ i : Fin 2, (1 / 2 : ℝ) • ![c k, -c k] i = 0 := by
        rw [Fin.sum_univ_two]
        simp
      have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ![c k, -c k] i ∈
          convexHull ℝ ({c k, -c k} : Set (Fin (d + 1) → ℝ)) := by
        intro i _
        fin_cases i
        · simp only [Matrix.cons_val_zero]
          exact subset_convexHull ℝ _ (Set.mem_insert _ _)
        · simp only [Matrix.cons_val_one, Matrix.head_cons]
          exact subset_convexHull ℝ _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have h := (convex_convexHull ℝ _).sum_mem (t := Finset.univ)
        (w := fun _ => (1 / 2 : ℝ)) (z := ![c k, -c k])
        (by intro i _; norm_num)
        (by simp [Fin.sum_univ_two])
        hmem
      rw [hsum] at h
      exact h
    obtain ⟨f, hf_choice, hf_conv⟩ :=
      ColorfulCaratheodory.colorful_caratheodory_origin
        (fun k => ({c k, -c k} : Set (Fin (d + 1) → ℝ))) h_origin
    have hf_conv' : (0 : Fin (d + 1) → ℝ) ∈ convexHull ℝ (Set.range f) := hf_conv
    -- the base-case signs, extended to all indices
    set βext : Fin (2 * d + 3) → ℝ := fun i =>
      if h : i ∈ B' then (if f (e ⟨i, h⟩) = c (e ⟨i, h⟩) then 1 else -1) else 1
      with hβext
    have hβext_val : ∀ i (hi : i ∈ B'),
        βext i • liftSS (y i) = f (e ⟨i, hi⟩) := by
      intro i hi
      have h1 : βext i = if f (e ⟨i, hi⟩) = c (e ⟨i, hi⟩) then (1 : ℝ) else -1 := by
        rw [hβext]
        exact dif_pos hi
      rw [h1]
      have hci : c (e ⟨i, hi⟩) = liftSS (y i) := by
        rw [hc]
        simp [Equiv.symm_apply_apply]
      rw [← hci]
      by_cases hf : f (e ⟨i, hi⟩) = c (e ⟨i, hi⟩)
      · rw [if_pos hf, one_smul]
        exact hf.symm
      · have hf2 : f (e ⟨i, hi⟩) = -c (e ⟨i, hi⟩) := by
          have hmem := hf_choice (e ⟨i, hi⟩)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h1 | h1
          · exact absurd h1 hf
          · exact h1
        rw [if_neg hf, neg_one_smul]
        exact hf2.symm
    -- Hneg : the open half-space of points strictly closer to the origin than q₀
    set Hneg : Set (Fin (d + 1) → ℝ) := {x |
      ColorfulCaratheodory.dotProd x (q ε₀ j₀) <
        ColorfulCaratheodory.euclideanSq (q ε₀ j₀)} with hHneg
    have hone : ∀ i ∈ B_idx,
        (βext i • liftSS (y i)) ∈ Hneg ∨ (-(βext i • liftSS (y i))) ∈ Hneg := by
      intro i hi
      by_cases h : (βext i • liftSS (y i)) ∈ Hneg
      · exact Or.inl h
      · right
        have hge : ColorfulCaratheodory.euclideanSq (q ε₀ j₀) ≤
            ColorfulCaratheodory.dotProd (βext i • liftSS (y i)) (q ε₀ j₀) := by
          by_contra hc
          push_neg at hc
          exact h hc
        have hpos : 0 < ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := by
          rw [← hj₀]; exact hPpos
        show ColorfulCaratheodory.dotProd (-(βext i • liftSS (y i))) (q ε₀ j₀) <
          ColorfulCaratheodory.euclideanSq (q ε₀ j₀)
        rw [ColorfulCaratheodory.dotProd_neg_left]
        linarith
    -- count the two flips; one of them has at least two points in Hneg
    set Ppos := B_idx.filter (fun i => (βext i • liftSS (y i)) ∈ Hneg) with hPpos_def
    set Pneg := B_idx.filter (fun i => (-(βext i • liftSS (y i))) ∈ Hneg) with hPneg_def
    have hcover : B_idx ⊆ Ppos ∪ Pneg := by
      intro i hi
      rcases hone i hi with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    have hcard_le : B_idx.card ≤ Ppos.card + Pneg.card := by
      calc B_idx.card ≤ (Ppos ∪ Pneg).card := Finset.card_le_card hcover
        _ ≤ Ppos.card + Pneg.card := Finset.card_union_le _ _
    obtain ⟨g, hg, htwo⟩ : ∃ g : ℝ, (g = 1 ∨ g = -1) ∧
        ∃ i₁ i₂, i₁ ∈ B_idx ∧ i₂ ∈ B_idx ∧ i₁ ≠ i₂ ∧
          ((g * βext i₁) • liftSS (y i₁)) ∈ Hneg ∧
          ((g * βext i₂) • liftSS (y i₂)) ∈ Hneg := by
      by_cases hP : 2 ≤ Ppos.card
      · refine ⟨1, Or.inl rfl, ?_⟩
        obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ :=
          Finset.one_lt_card_iff.mp (by omega : 1 < Ppos.card)
        refine ⟨i₁, i₂, (Finset.mem_filter.mp hi₁).1, (Finset.mem_filter.mp hi₂).1,
          hne, ?_, ?_⟩
        · rw [one_mul]
          exact (Finset.mem_filter.mp hi₁).2
        · rw [one_mul]
          exact (Finset.mem_filter.mp hi₂).2
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have hPle : Ppos.card ≤ 1 := by omega
        have h2 : 2 ≤ Pneg.card := by omega
        obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ :=
          Finset.one_lt_card_iff.mp (by omega : 1 < Pneg.card)
        refine ⟨i₁, i₂, (Finset.mem_filter.mp hi₁).1, (Finset.mem_filter.mp hi₂).1,
          hne, ?_, ?_⟩
        · have h1 : ((-1 : ℝ) * βext i₁) • liftSS (y i₁) =
              -(βext i₁ • liftSS (y i₁)) := by
            rw [neg_one_mul, neg_smul]
          rw [h1]
          exact (Finset.mem_filter.mp hi₁).2
        · have h1 : ((-1 : ℝ) * βext i₂) • liftSS (y i₂) =
              -(βext i₂ • liftSS (y i₂)) := by
            rw [neg_one_mul, neg_smul]
          rw [h1]
          exact (Finset.mem_filter.mp hi₂).2
    -- the improved sign vector
    set α₁ : Fin (2 * d + 3) → ℝ := fun i =>
      if i ∈ B_idx then g * βext i else ε₀ i with hα₁
    have hα₁mem : α₁ ∈ signVecs (2 * d + 3) := by
      rw [mem_signVecs]
      intro i
      by_cases hi : i ∈ B_idx
      · have hβ : βext i = 1 ∨ βext i = -1 := by
          by_cases hB' : i ∈ B'
          · have h1 : βext i =
                if f (e ⟨i, hB'⟩) = c (e ⟨i, hB'⟩) then (1 : ℝ) else -1 := by
              rw [hβext]; exact dif_pos hB'
            rw [h1]
            by_cases hf : f (e ⟨i, hB'⟩) = c (e ⟨i, hB'⟩) <;> simp [hf]
          · have h1 : βext i = 1 := by
              rw [hβext]; exact dif_neg hB'
            rw [h1]; left; rfl
        have hα : α₁ i = g * βext i := by
          rw [hα₁]; exact dif_pos hi
        rw [hα]
        rcases hg with rfl | rfl
        · rw [one_mul]; exact hβ
        · rw [neg_one_mul]
          rcases hβ with h1 | h1 <;> rw [h1] <;> simp
      · have hα : α₁ i = ε₀ i := by
          rw [hα₁]; exact dif_neg hi
        rw [hα]
        exact mem_signVecs.mp hε₀ i
    -- for every deleted index j, the new closest distance is < euclideanSq q₀
    have himprove : ∀ j : Fin (2 * d + 3),
        ColorfulCaratheodory.euclideanSq (q α₁ j) <
          ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := by
      intro j
      by_cases hj : j ∈ B_idx
      · -- case 2: j ∈ B_idx, use the segment argument with a second Hneg point
        obtain ⟨i, hiB, hij, hiH⟩ : ∃ i ∈ B_idx, i ≠ j ∧
            ((g * βext i) • liftSS (y i)) ∈ Hneg := by
          rcases htwo with ⟨i₁, i₂, hi₁, hi₂, hne, hH₁, hH₂⟩
          by_cases h1 : i₁ = j
          · exact ⟨i₂, hi₂, fun h => hne (by rw [h1, h]), hH₂⟩
          · exact ⟨i₁, hi₁, h1, hH₁⟩
        set x := (g * βext i) • liftSS (y i) with hx_def
        have hxH : ColorfulCaratheodory.dotProd x (q ε₀ j₀) <
            ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := hiH
        obtain ⟨yseg, ε, hε0, hε1, hyseg, hylt⟩ :=
          exists_closer_point_on_segment_sharp (0 : Fin (d + 1) → ℝ) (q ε₀ j₀) x hq₀ne
            (by
              rw [sub_zero, sub_zero, ColorfulCaratheodory.dotProd_comm]
              exact hxH)
        have hTsub' : (T : Set (Fin (d + 1) → ℝ)) ⊆
            signedSetDel (fun i => liftSS (y i)) α₁ j := by
          intro z hz
          have hzS : z ∈ S₀ := hTsub hz
          rw [hS₀] at hzS
          simp only [signedSetDel, Set.mem_image] at hzS
          obtain ⟨i', hi', rfl⟩ := hzS
          have hi'A : i' ∈ A_idx := by
            rw [hA_idx, Finset.mem_filter]
            exact ⟨Finset.mem_univ i', hz⟩
          have hi'j : i' ≠ j := by
            intro hcontra
            exact (Finset.disjoint_left.mp hdisj hj) (hcontra ▸ hi'A)
          refine ⟨i', ⟨Set.mem_univ i', hi'j⟩, ?_⟩
          have hα : α₁ i' = ε₀ i' := by
            rw [hα₁]
            exact dif_neg (fun hmem => (Finset.disjoint_left.mp hdisj hmem) hi'A)
          show α₁ i' • liftSS (y i') = ε₀ i' • liftSS (y i')
          rw [hα]
        have hxmem : x ∈ signedSetDel (fun i => liftSS (y i)) α₁ j := by
          refine ⟨i, ⟨Set.mem_univ i, hij⟩, ?_⟩
          have hα : α₁ i = g * βext i := by
            rw [hα₁]; exact dif_pos hiB
          show α₁ i • liftSS (y i) = x
          rw [hx_def, hα]
        have hsub : insert x (↑T : Set (Fin (d + 1) → ℝ)) ⊆
            signedSetDel (fun i => liftSS (y i)) α₁ j := by
          intro z hz
          rw [Set.mem_insert_iff] at hz
          rcases hz with rfl | hz
          · exact hxmem
          · exact hTsub' hz
        have hysegmem : yseg ∈ convexHull ℝ (signedSetDel (fun i => liftSS (y i)) α₁ j) := by
          rw [hyseg]
          exact convexHull_mono hsub
            (ColorfulCaratheodory.segment_mem_convexHull_insert x
              (↑T : Set (Fin (d + 1) → ℝ)) (q ε₀ j₀) hq₀T (le_of_lt hε0) (le_of_lt hε1))
        have hle := hq_min α₁ j yseg hysegmem
        have hlt2 : ColorfulCaratheodory.euclideanSq yseg <
            ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := by
          simpa using hylt
        linarith
      · -- case 1: j ∉ B_idx, the origin is in the hull
        have h0f : (0 : Fin (d + 1) → ℝ) ∈ convexHull ℝ
            ((fun i : ↥B' => βext i • liftSS (y i)) '' Set.univ) := by
          have hrange : Set.range f =
              (fun i : ↥B' => βext i • liftSS (y i)) '' Set.univ := by
            ext z
            constructor
            · rintro ⟨k, rfl⟩
              have h1 : βext (e.symm k : Fin (2 * d + 3)) •
                    liftSS (y (e.symm k : Fin (2 * d + 3))) = f k := by
                have h := hβext_val (e.symm k : Fin (2 * d + 3)) (e.symm k).2
                rwa [Equiv.apply_symm_apply] at h
              exact ⟨e.symm k, Set.mem_univ _, h1⟩
            · rintro ⟨i, -, rfl⟩
              exact ⟨e i, (hβext_val i i.2).symm⟩
          rw [← hrange]
          exact hf_conv'
        have h0g : (0 : Fin (d + 1) → ℝ) ∈ convexHull ℝ
            (g • ((fun i : ↥B' => βext i • liftSS (y i)) '' Set.univ)) := by
          rw [convexHull_smul]
          refine ⟨0, h0f, ?_⟩
          simp
        have hsub2 : g • ((fun i : ↥B' => βext i • liftSS (y i)) '' Set.univ) ⊆
            (fun i => α₁ i • liftSS (y i)) '' (↑B_idx : Set (Fin (2 * d + 3))) := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := hz
          obtain ⟨i, -, rfl⟩ := hw
          refine ⟨(i : Fin (2 * d + 3)), Finset.mem_coe.mpr (hB'sub i.2), ?_⟩
          have hα : α₁ (i : Fin (2 * d + 3)) = g * βext (i : Fin (2 * d + 3)) := by
            rw [hα₁]; exact dif_pos (hB'sub i.2)
          show α₁ (i : Fin (2 * d + 3)) • liftSS (y (i : Fin (2 * d + 3))) =
            g • (βext (i : Fin (2 * d + 3)) • liftSS (y (i : Fin (2 * d + 3))))
          rw [hα, smul_smul]
        have h0B : (0 : Fin (d + 1) → ℝ) ∈ convexHull ℝ
            ((fun i => α₁ i • liftSS (y i)) '' (↑B_idx : Set (Fin (2 * d + 3)))) :=
          convexHull_mono hsub2 h0g
        have hsub : (fun i => α₁ i • liftSS (y i)) '' (↑B_idx : Set (Fin (2 * d + 3))) ⊆
            signedSetDel (fun i => liftSS (y i)) α₁ j := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := hz
          refine ⟨i, ⟨Set.mem_univ i, ?_⟩, rfl⟩
          exact fun hcontra => hj (hcontra ▸ Finset.mem_coe.mp hi)
        have h0mem : (0 : Fin (d + 1) → ℝ) ∈
            convexHull ℝ (signedSetDel (fun i => liftSS (y i)) α₁ j) :=
          convexHull_mono hsub h0B
        have hle := hq_min α₁ j 0 h0mem
        have h0sq : ColorfulCaratheodory.euclideanSq (0 : Fin (d + 1) → ℝ) = 0 :=
          (ColorfulCaratheodory.euclideanSq_eq_zero_iff _).mpr rfl
        rw [h0sq] at hle
        have hpos : 0 < ColorfulCaratheodory.euclideanSq (q ε₀ j₀) := by
          rw [← hj₀]; exact hPpos
        linarith
    -- P(α₁) < P(ε₀), contradicting minimality
    obtain ⟨j₁, -, hj₁⟩ : ∃ j₁ ∈ Finset.univ,
        Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q α₁ j)) =
          ColorfulCaratheodory.euclideanSq (q α₁ j₁) :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => ColorfulCaratheodory.euclideanSq (q α₁ j))
    have hlt : Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q α₁ j)) <
        Finset.sup' Finset.univ Finset.univ_nonempty (fun j => ColorfulCaratheodory.euclideanSq (q ε₀ j)) := by
      rw [hj₁, hj₀]
      exact himprove j₁
    have hle := hmin α₁ hα₁mem
    linarith


/-- Transport of the partition property along a reindexing of the points:
if the reindexed points admit a Larman partition, so do the original points. -/
lemma larmanPartition_of_equiv {d n m : ℕ} (e : Fin n ≃ Fin m)
    (y : Fin n → (Fin d → ℝ)) (h : LarmanPartition (fun j => y (e.symm j))) :
    LarmanPartition y := by
  obtain ⟨A', B', hunion, hdisj, hmeet⟩ := h
  refine ⟨A'.map ⟨e.symm, e.symm.injective⟩, B'.map ⟨e.symm, e.symm.injective⟩, ?_, ?_, ?_⟩
  · rw [← Finset.map_union, hunion]
    apply Finset.eq_univ_of_forall
    intro i
    rw [Finset.mem_map]
    exact ⟨e i, Finset.mem_univ _, Equiv.symm_apply_apply e i⟩
  · exact (Finset.disjoint_map _).mpr hdisj
  · intro i₀
    have hmapA : (A'.map ⟨e.symm, e.symm.injective⟩).erase i₀
        = (A'.erase (e i₀)).map ⟨e.symm, e.symm.injective⟩ := by
      rw [Finset.map_erase]
      congr 1
      exact (Equiv.symm_apply_apply e i₀).symm
    have hA : (fun j => y (e.symm j)) '' (↑(A'.erase (e i₀)) : Set (Fin m))
        = y '' (↑((A'.map ⟨e.symm, e.symm.injective⟩).erase i₀) : Set (Fin n)) := by
      rw [hmapA, Finset.coe_map, Set.image_image]
      rfl
    have hmapB : (B'.map ⟨e.symm, e.symm.injective⟩).erase i₀
        = (B'.erase (e i₀)).map ⟨e.symm, e.symm.injective⟩ := by
      rw [Finset.map_erase]
      congr 1
      exact (Equiv.symm_apply_apply e i₀).symm
    have hB : (fun j => y (e.symm j)) '' (↑(B'.erase (e i₀)) : Set (Fin m))
        = y '' (↑((B'.map ⟨e.symm, e.symm.injective⟩).erase i₀) : Set (Fin n)) := by
      rw [hmapB, Finset.coe_map, Set.image_image]
      rfl
    rw [← hA, ← hB]
    exact hmeet (e i₀)

/-- The Soberón–Strausz partition existence at dimension `d - 1`,
transported to the `2 * d + 1` point shape the assembly consumes:
`2 * (d - 1) + 3 = 2 * d + 1` for `d ≥ 2`. -/
theorem larmanPartition_for_assembly {d : ℕ} (hd : 2 ≤ d)
    (y : Fin (2 * d + 1) → (Fin (d - 1) → ℝ))
    (hGen : ∀ s : Finset (Fin (2 * d + 1)), s.card = d →
      AffineIndependent ℝ (fun i : s => y i)) :
    LarmanPartition y := by
  have hcast : 2 * (d - 1) + 3 = 2 * d + 1 := by omega
  have hGen' : ∀ s : Finset (Fin (2 * (d - 1) + 3)), s.card = (d - 1) + 1 →
      AffineIndependent ℝ (fun i : s => y (finCongr hcast i)) := by
    intro s hs
    have hsd : s.card = d := by omega
    have ht : (s.map (finCongr hcast).toEmbedding).card = d := by
      rw [Finset.card_map]; exact hsd
    have h := hGen (s.map (finCongr hcast).toEmbedding) ht
    exact AffineIndependent.comp_embedding
      ⟨fun i => ⟨finCongr hcast i, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩,
        fun i j hij => Subtype.ext ((finCongr hcast).injective (congrArg Subtype.val hij))⟩ h
  have hSS' := larmanPartition_soberon_strausz (d := d - 1) (by omega)
    (fun j => y (finCongr hcast j)) hGen'
  exact larmanPartition_of_equiv (finCongr hcast).symm y hSS'

end GaleMcMullen

/-- The unconditional solution: every `2d + 1` points in general position
in `ℝ^d` can be projectively transformed into convex position. -/
theorem OMA.solution :
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H1 :=
  fun d hd => GaleMcMullen.mcmullen_conditional hd
    (fun y hGen => GaleMcMullen.larmanPartition_for_assembly hd y hGen)
