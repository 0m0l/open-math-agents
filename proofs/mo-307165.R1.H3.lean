import OMAReductions.R_mo_307165_R1
import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Equiv.Fin.Basic

-- Credit: @andreafulcheri

namespace H3Proof

open OMA.S_mo_307165 (polytope IsFullDim vertices IsEdge IsVertexTransitive IsEdgeTransitive)

private def coordEquiv (d m : ℕ) : Fin m × Fin d ≃ Fin (d * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m d))

private def block {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin (d * m))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => x (e (j, i)))

private def pack {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (f : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d * m)) :=
  WithLp.toLp 2 (fun k : Fin (d * m) => f (e.symm k).1 (e.symm k).2)

@[simp]
private lemma block_pack {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (f : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    block e j (pack e f) = f j := by
  ext i
  simp [block, pack]

@[simp]
private lemma pack_block {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (x : EuclideanSpace ℝ (Fin (d * m))) :
    pack e (fun j => block e j x) = x := by
  ext k
  simp [block, pack]

private lemma block_inj {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {x y : EuclideanSpace ℝ (Fin (d * m))}
    (h : ∀ j, block e j x = block e j y) : x = y := by
  rw [← pack_block e x, ← pack_block e y]
  congr 1
  funext j
  exact h j

private def blockLM {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m)) (j : Fin m) :
    EuclideanSpace ℝ (Fin (d * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := block e j
  map_add' x y := by ext i; simp [block]
  map_smul' c x := by ext i; simp [block]

private def ins {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (f₀ : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d * m)) where
  toFun v := pack e (Function.update f₀ j v)
  linear :=
    { toFun := fun v => pack e (Function.update 0 j v)
      map_add' := fun u v => by
        ext k
        change Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j (u + v)
            (e.symm k).1 (e.symm k).2 =
          Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j u
            (e.symm k).1 (e.symm k).2 +
          Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j v
            (e.symm k).1 (e.symm k).2
        simp only [Function.update_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext k
        change Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j (c • v)
            (e.symm k).1 (e.symm k).2 =
          c * Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j v
            (e.symm k).1 (e.symm k).2
        simp only [Function.update_apply]
        split_ifs <;> simp }
  map_vadd' p v := by
    ext k
    simp only [vadd_eq_add]
    change Function.update f₀ j (v + p) (e.symm k).1 (e.symm k).2 =
      Function.update (0 : Fin m → EuclideanSpace ℝ (Fin d)) j v
        (e.symm k).1 (e.symm k).2 +
      Function.update f₀ j p (e.symm k).1 (e.symm k).2
    simp only [Function.update_apply]
    split_ifs <;> simp

@[simp]
private lemma block_ins_self {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (f₀ : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) (v : EuclideanSpace ℝ (Fin d)) :
    block e j (ins e f₀ j v) = v := by
  simp [ins, block_pack]

private lemma block_ins_ne {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (f₀ : Fin m → EuclideanSpace ℝ (Fin d)) {j k : Fin m} (hk : k ≠ j)
    (v : EuclideanSpace ℝ (Fin d)) :
    block e k (ins e f₀ j v) = f₀ k := by
  simp [ins, block_pack, Function.update_of_ne hk]

@[simp]
private lemma ins_block_self {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (x : EuclideanSpace ℝ (Fin (d * m))) (j : Fin m) :
    ins e (fun k => block e k x) j (block e j x) = x := by
  apply block_inj e
  intro k
  by_cases hk : k = j
  · subst hk; simp
  · simp [block_ins_ne e _ hk]

private lemma nonempty_of_isFullDim {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    (h : IsFullDim V) : V.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hbot : affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) ≤ ⊥ := by
    rw [hne, Finset.coe_empty]
    exact affineSpan_le.mpr (Set.empty_subset _)
  rw [h] at hbot
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (⊥ : AffineSubspace ℝ _) := hbot (by trivial)
  exact Set.notMem_empty 0 h0

private lemma isFullDim_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V})
    (hfull : IsFullDim V) : IsFullDim W := by
  obtain ⟨v₀, hv₀⟩ := nonempty_of_isFullDim hfull
  let f₀ : Fin m → EuclideanSpace ℝ (Fin d) := fun _ => v₀
  let x₀ : EuclideanSpace ℝ (Fin (d * m)) := pack e f₀
  have hx₀W : x₀ ∈ (W : Set (EuclideanSpace ℝ (Fin (d * m)))) := by
    rw [hW]
    intro j
    simpa [x₀, f₀] using hv₀
  have hx₀ : x₀ ∈ affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin (d * m)))) :=
    subset_affineSpan ℝ _ hx₀W
  rw [IsFullDim, eq_top_iff]
  intro x _
  have hmem_dir : ∀ j : Fin m,
      ins e f₀ j (block e j x) -ᵥ x₀ ∈
        (affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin (d * m))))).direction := by
    intro j
    have hV : block e j x ∈ affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [hfull]; trivial
    have himg : (ins e f₀ j) '' (V : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (W : Set (EuclideanSpace ℝ (Fin (d * m)))) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [hW]
      intro k
      by_cases hk : k = j
      · subst hk; simpa using hv
      · simpa [block_ins_ne e f₀ hk, f₀] using hv₀
    have hin : ins e f₀ j (block e j x) ∈
        affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin (d * m)))) := by
      have h1 : ins e f₀ j (block e j x) ∈
          (affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d)))).map (ins e f₀ j) :=
        AffineSubspace.mem_map_of_mem _ hV
      rw [AffineSubspace.map_span] at h1
      exact affineSpan_mono ℝ himg h1
    exact AffineSubspace.vsub_mem_direction hin hx₀
  have hsum_dir : ∑ j : Fin m, (ins e f₀ j (block e j x) -ᵥ x₀) ∈
      (affineSpan ℝ (W : Set (EuclideanSpace ℝ (Fin (d * m))))).direction :=
    Submodule.sum_mem _ (fun j _ => hmem_dir j)
  have hsum_eq : ∑ j : Fin m, (ins e f₀ j (block e j x) -ᵥ x₀) = x -ᵥ x₀ := by
    apply block_inj e
    intro k
    simp only [vsub_eq_sub]
    change blockLM e k (∑ j : Fin m, (ins e f₀ j (block e j x) - x₀)) = blockLM e k (x - x₀)
    rw [map_sum, map_sub]
    have hterm : ∀ j : Fin m,
        blockLM e k (ins e f₀ j (block e j x) - x₀) =
          if j = k then block e k x - v₀ else 0 := by
      intro j
      rw [map_sub]
      change block e k (ins e f₀ j (block e j x)) - block e k x₀ = _
      by_cases hj : j = k
      · subst hj; simp [x₀, f₀]
      · rw [if_neg hj]
        simp [block_ins_ne e f₀ (Ne.symm hj), x₀, f₀]
    simp_rw [hterm]
    simp [x₀, f₀, blockLM]
  rw [hsum_eq] at hsum_dir
  have hvadd := AffineSubspace.vadd_mem_of_mem_direction hsum_dir hx₀
  rw [vsub_vadd] at hvadd
  exact hvadd

private lemma mem_polytope_prod_of_blocks {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V}) :
    ∀ (s : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin (d * m))),
      (∀ j ∈ s, block e j x ∈ polytope V) →
      (∀ j ∉ s, block e j x ∈ V) →
      x ∈ polytope W := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx
    apply subset_convexHull ℝ (W : Set (EuclideanSpace ℝ (Fin (d * m))))
    rw [hW]
    intro j
    exact hx j (Finset.notMem_empty j)
  | @insert j₀ s hj₀ ih =>
    intro x hxs hxns
    let f := fun j => block e j x
    have himg : (ins e f j₀) '' (V : Set (EuclideanSpace ℝ (Fin d))) ⊆ polytope W := by
      rintro _ ⟨v, hv, rfl⟩
      apply ih (ins e f j₀ v)
      · intro j hj
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        rw [block_ins_ne e f hne]
        exact hxs j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hjj : j = j₀
        · subst hjj; simpa using hv
        · rw [block_ins_ne e f hjj]
          exact hxns j (by simp [Finset.mem_insert, hjj, hj])
    have hhull : (ins e f j₀) '' polytope V ⊆ polytope W := by
      rw [polytope, AffineMap.image_convexHull]
      exact convexHull_min himg (convex_convexHull ℝ _)
    have hxj : block e j₀ x ∈ polytope V := hxs j₀ (Finset.mem_insert_self j₀ s)
    rw [← ins_block_self e x j₀]
    exact hhull ⟨block e j₀ x, hxj, rfl⟩

private lemma polytope_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V}) :
    polytope W = {x | ∀ j, block e j x ∈ polytope V} := by
  apply Set.Subset.antisymm
  · have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin (d * m)) | ∀ j, block e j x ∈ polytope V} := by
      have heq : {x : EuclideanSpace ℝ (Fin (d * m)) | ∀ j, block e j x ∈ polytope V} =
          ⋂ j : Fin m, (blockLM e j) ⁻¹' polytope V := by
        ext x; simp [blockLM]
      rw [heq]
      exact convex_iInter (fun j => (convex_convexHull ℝ _).linear_preimage (blockLM e j))
    refine convexHull_min ?_ hconv
    intro x hx j
    rw [hW] at hx
    exact subset_convexHull ℝ _ (hx j)
  · intro x hx
    exact mem_polytope_prod_of_blocks e hW Finset.univ x (fun j _ => hx j)
      (fun j hj => False.elim (hj (Finset.mem_univ j)))

private lemma vertices_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V}) :
    vertices W = {x | ∀ j, block e j x ∈ vertices V} := by
  have hP := polytope_prod e hW
  ext x
  simp only [vertices, Set.extremePoints, Set.mem_ofPred_eq, hP]
  constructor
  · rintro ⟨hxP, hxext⟩ j₀
    refine ⟨hxP j₀, fun u hu v hv huv => ?_⟩
    rcases huv with ⟨a, b, ha, hb, hab, huv⟩
    let f := fun j => block e j x
    have huW : ∀ j, block e j (ins e f j₀ u) ∈ polytope V := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simpa using hu
      · rw [block_ins_ne e f hj]; exact hxP j
    have hvW : ∀ j, block e j (ins e f j₀ v) ∈ polytope V := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simpa using hv
      · rw [block_ins_ne e f hj]; exact hxP j
    have hxseg : x ∈ openSegment ℝ (ins e f j₀ u) (ins e f j₀ v) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      apply block_inj e
      intro j
      change blockLM e j (a • ins e f j₀ u + b • ins e f j₀ v) = block e j x
      rw [map_add, map_smul, map_smul]
      change a • block e j (ins e f j₀ u) + b • block e j (ins e f j₀ v) = block e j x
      by_cases hj : j = j₀
      · subst hj; simpa using huv
      · rw [block_ins_ne e f hj, block_ins_ne e f hj, ← add_smul, hab, one_smul]
    have hux : ins e f j₀ u = x := hxext huW hvW hxseg
    simpa using congrArg (block e j₀) hux
  · intro hx
    refine ⟨fun j => (hx j).1, fun y hy z hz hyz => ?_⟩
    rcases hyz with ⟨a, b, ha, hb, hab, hyz⟩
    apply block_inj e
    intro j
    refine (hx j).2 (hy j) (hz j) ⟨a, b, ha, hb, hab, ?_⟩
    have := congrArg (blockLM e j) hyz
    rw [map_add, map_smul, map_smul] at this
    exact this

private lemma ncard_vertices_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V}) :
    (vertices W).ncard = (vertices V).ncard ^ m := by
  have hV := vertices_prod e hW
  let eqv : ↥(vertices W) ≃ (Fin m → ↥(vertices V)) :=
    { toFun := fun x j => ⟨block e j x.1, by
        have hx : x.1 ∈ {x | ∀ j, block e j x ∈ vertices V} := hV ▸ x.2
        exact hx j⟩
      invFun := fun f => ⟨pack e (fun j => (f j).1), by
        rw [hV]
        intro j
        simp [(f j).2]⟩
      left_inv := fun x => Subtype.ext (pack_block e x.1)
      right_inv := fun f => funext fun j => Subtype.ext (block_pack e (fun j => (f j).1) j) }
  rw [← Nat.card_coe_set_eq (vertices W), ← Nat.card_coe_set_eq (vertices V),
    Nat.card_congr eqv, Nat.card_fun, Nat.card_fin]

private noncomputable def prodFun {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (σ : Equiv.Perm (Fin m))
    (g : Fin m → EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d * m))) : EuclideanSpace ℝ (Fin (d * m)) :=
  pack e (fun j => g j (block e (σ⁻¹ j) x))

@[simp]
private lemma block_prodFun {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (σ : Equiv.Perm (Fin m))
    (g : Fin m → EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin (d * m))) (j : Fin m) :
    block e j (prodFun e σ g x) = g j (block e (σ⁻¹ j) x) := by
  simp [prodFun]

private noncomputable def prodIso {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    (σ : Equiv.Perm (Fin m))
    (g : Fin m → EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d * m)) ≃ᵢ EuclideanSpace ℝ (Fin (d * m)) where
  toFun := prodFun e σ g
  invFun := fun y => pack e (fun j => (g (σ j)).symm (block e (σ j) y))
  left_inv := fun x => by
    apply block_inj e
    intro j
    simp
  right_inv := fun y => by
    apply block_inj e
    intro j
    simp
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin (d * m)),
        ‖z‖ ^ 2 = ∑ k : Fin (d * m), ‖z k‖ ^ 2 := by
      intro z
      simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (d * m) => ℝ) z
    have hnorm_d : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ 2 = ∑ i : Fin d, ‖w i‖ ^ 2 := by
      intro w
      simpa using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin d => ℝ) w
    rw [hnorm, hnorm]
    have hL : ∑ k : Fin (d * m), ‖(prodFun e σ g x - prodFun e σ g y) k‖ ^ 2 =
        ∑ j : Fin m, ∑ i : Fin d,
          ‖(g j (block e (σ⁻¹ j) x) - g j (block e (σ⁻¹ j) y)) i‖ ^ 2 := by
      rw [← Fintype.sum_equiv e (fun p : Fin m × Fin d =>
        ‖(g p.1 (block e (σ⁻¹ p.1) x) - g p.1 (block e (σ⁻¹ p.1) y)) p.2‖ ^ 2) _]
      · exact Fintype.sum_prod_type _
      · intro p
        simp [prodFun, pack]
    have hR : ∑ k : Fin (d * m), ‖(x - y) k‖ ^ 2 =
        ∑ j : Fin m, ∑ i : Fin d, ‖(block e j x - block e j y) i‖ ^ 2 := by
      rw [← Fintype.sum_equiv e (fun p : Fin m × Fin d =>
        ‖(block e p.1 x - block e p.1 y) p.2‖ ^ 2) _]
      · exact Fintype.sum_prod_type _
      · intro p
        simp [block]
    rw [hL, hR]
    calc
      ∑ j : Fin m, ∑ i : Fin d,
          ‖(g j (block e (σ⁻¹ j) x) - g j (block e (σ⁻¹ j) y)) i‖ ^ 2
        = ∑ j : Fin m, ‖g j (block e (σ⁻¹ j) x) - g j (block e (σ⁻¹ j) y)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (hnorm_d _).symm
      _ = ∑ j : Fin m, dist (g j (block e (σ⁻¹ j) x)) (g j (block e (σ⁻¹ j) y)) ^ 2 := by
          simp_rw [dist_eq_norm]
      _ = ∑ j : Fin m, dist (block e (σ⁻¹ j) x) (block e (σ⁻¹ j) y) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(g j).dist_eq]
      _ = ∑ j : Fin m, dist (block e j x) (block e j y) ^ 2 := by
          exact Equiv.sum_comp σ⁻¹ (fun j => dist (block e j x) (block e j y) ^ 2)
      _ = ∑ j : Fin m, ‖block e j x - block e j y‖ ^ 2 := by
          simp_rw [dist_eq_norm]
      _ = ∑ j : Fin m, ∑ i : Fin d, ‖(block e j x - block e j y) i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact hnorm_d _

private lemma prodIso_image_polytope {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V})
    (σ : Equiv.Perm (Fin m))
    (g : Fin m → EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    (hg : ∀ j, g j '' polytope V = polytope V) :
    (prodIso e σ g) '' polytope W = polytope W := by
  have hP := polytope_prod e hW
  have hmem : ∀ x, prodIso e σ g x ∈ polytope W ↔ x ∈ polytope W := by
    intro x
    rw [hP]
    constructor
    · intro hx j
      have h1 := hx (σ j)
      change block e (σ j) (prodFun e σ g x) ∈ polytope V at h1
      rw [block_prodFun] at h1
      have h1' : (g (σ j)) (block e j x) ∈ polytope V := by simpa using h1
      rw [← hg (σ j)] at h1'
      obtain ⟨z, hz, hgz⟩ := h1'
      have hzx : z = block e j x := (g (σ j)).injective hgz
      rwa [← hzx]
    · intro hx j
      change block e j (prodFun e σ g x) ∈ polytope V
      rw [block_prodFun, ← hg j]
      exact ⟨block e (σ⁻¹ j) x, hx (σ⁻¹ j), rfl⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mpr hx
  · intro hy
    refine ⟨(prodIso e σ g).symm y, ?_, (prodIso e σ g).apply_symm_apply y⟩
    rw [← hmem, (prodIso e σ g).apply_symm_apply]
    exact hy

private lemma isVertexTransitive_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V})
    (hvt : IsVertexTransitive V) : IsVertexTransitive W := by
  have hvert := vertices_prod e hW
  intro u hu v hv
  rw [hvert] at hu hv
  have hex : ∀ j : Fin m, ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      g '' polytope V = polytope V ∧ g (block e j u) = block e j v :=
    fun j => hvt (block e j u) (hu j) (block e j v) (hv j)
  choose g hg_poly hg_uv using hex
  refine ⟨prodIso e (Equiv.refl _) g, prodIso_image_polytope e hW _ g hg_poly, ?_⟩
  apply block_inj e
  intro j
  change block e j (prodFun e (Equiv.refl _) g u) = block e j v
  rw [block_prodFun]
  simpa using hg_uv j

private lemma edge_classify {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V})
    {u v : EuclideanSpace ℝ (Fin (d * m))} (huv : IsEdge W u v) :
    ∃ j₀ : Fin m, (∀ j ≠ j₀, block e j u = block e j v) ∧
      IsEdge V (block e j₀ u) (block e j₀ v) := by
  have hP := polytope_prod e hW
  have hvert := vertices_prod e hW
  rcases huv with ⟨hne, hu, hv, ℓ, c, hle, hface⟩
  have huV : ∀ j, block e j u ∈ vertices V := fun j => (hvert ▸ hu) j
  have hvV : ∀ j, block e j v ∈ vertices V := fun j => (hvert ▸ hv) j
  have huP : u ∈ polytope W := by rw [hP]; intro j; exact (huV j).1
  have hvP : v ∈ polytope W := by rw [hP]; intro j; exact (hvV j).1
  have hj₀ : ∃ j₀ : Fin m, block e j₀ u ≠ block e j₀ v := by
    by_contra h
    push Not at h
    exact hne (block_inj e h)
  obtain ⟨j₀, hne₀⟩ := hj₀
  let w : EuclideanSpace ℝ (Fin (d * m)) :=
    pack e (Function.update (fun j => block e j u) j₀ (block e j₀ v))
  let w' : EuclideanSpace ℝ (Fin (d * m)) :=
    pack e (Function.update (fun j => block e j v) j₀ (block e j₀ u))
  have hwP : w ∈ polytope W := by
    rw [hP]
    intro j
    by_cases hj : j = j₀
    · subst hj; simpa [w] using (hvV j).1
    · simpa [w, Function.update_of_ne hj] using (huV j).1
  have hw'P : w' ∈ polytope W := by
    rw [hP]
    intro j
    by_cases hj : j = j₀
    · subst hj; simpa [w'] using (huV j).1
    · simpa [w', Function.update_of_ne hj] using (hvV j).1
  have hsum : w + w' = u + v := by
    apply block_inj e
    intro j
    change blockLM e j (w + w') = blockLM e j (u + v)
    rw [map_add, map_add]
    change block e j w + block e j w' = block e j u + block e j v
    by_cases hj : j = j₀
    · subst hj; simp [w, w', add_comm]
    · simp [w, w', Function.update_of_ne hj]
  have hℓu : ℓ u = c := by
    have hmem : u ∈ segment ℝ u v := left_mem_segment ℝ u v
    rw [← hface] at hmem
    exact hmem.2
  have hℓv : ℓ v = c := by
    have hmem : v ∈ segment ℝ u v := right_mem_segment ℝ u v
    rw [← hface] at hmem
    exact hmem.2
  have hℓw : ℓ w = c := by
    have h1 := hle w hwP
    have h2 := hle w' hw'P
    have h3 : ℓ w + ℓ w' = ℓ u + ℓ v := by
      rw [← map_add, hsum, map_add]
    linarith
  have hw_seg : w ∈ segment ℝ u v := by
    rw [← hface]
    exact ⟨hwP, hℓw⟩
  rcases hw_seg with ⟨a, b, ha, hb, hab, hw_eq⟩
  have hblock0 : a • block e j₀ u + b • block e j₀ v = block e j₀ v := by
    have h0 := congrArg (blockLM e j₀) hw_eq
    rw [map_add, map_smul, map_smul] at h0
    simpa [blockLM, w] using h0
  have ha0 : a = 0 := by
    have hdiff : a • (block e j₀ u - block e j₀ v) = 0 := by
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq, sub_smul, one_smul] at hblock0
      rw [smul_sub]
      apply add_right_cancel (b := block e j₀ v)
      calc
        a • block e j₀ u - a • block e j₀ v + block e j₀ v
            = a • block e j₀ u + (block e j₀ v - a • block e j₀ v) := by abel
        _ = block e j₀ v := hblock0
        _ = 0 + block e j₀ v := (zero_add _).symm
    rcases smul_eq_zero.mp hdiff with ha' | hdiff0
    · exact ha'
    · exact False.elim (hne₀ (sub_eq_zero.mp hdiff0))
  have hb1 : b = 1 := by linarith
  have hwv : w = v := by
    rw [← hw_eq, ha0, hb1, zero_smul, one_smul, zero_add]
  have hagree : ∀ j ≠ j₀, block e j u = block e j v := by
    intro j hj
    have := congrArg (block e j) hwv
    simpa [w, Function.update_of_ne hj] using this
  refine ⟨j₀, hagree, hne₀, huV j₀, hvV j₀, ?_⟩
  let f := fun j => block e j u
  let ℓ₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := ℓ.comp (ins e f j₀).linear
  let c₀ : ℝ := c - ℓ (ins e f j₀ 0)
  have hℓ₀_val : ∀ z : EuclideanSpace ℝ (Fin d),
      ℓ₀ z = ℓ (ins e f j₀ z) - ℓ (ins e f j₀ 0) := by
    intro z
    have hdec : ins e f j₀ z = (ins e f j₀).linear z + ins e f j₀ 0 := by
      conv_lhs => rw [← add_zero z, ← vadd_eq_add]
      rw [AffineMap.map_vadd, vadd_eq_add]
    rw [hdec, map_add]
    simp [ℓ₀]
  refine ⟨ℓ₀, c₀, ?_, ?_⟩
  · intro z hz
    have hzW : ins e f j₀ z ∈ polytope W := by
      rw [hP]
      intro j
      by_cases hj : j = j₀
      · subst hj; simpa using hz
      · rw [block_ins_ne e f hj]; exact (huV j).1
    rw [hℓ₀_val z]
    exact sub_le_sub_right (hle _ hzW) _
  · ext z
    simp only [Set.mem_ofPred_eq, hℓ₀_val, c₀, sub_left_inj]
    constructor
    · rintro ⟨_, hℓz⟩
      have hzW : ins e f j₀ z ∈ polytope W := by
        rw [hP]
        intro j
        by_cases hj : j = j₀
        · subst hj; simpa using ‹z ∈ polytope V›
        · rw [block_ins_ne e f hj]; exact (huV j).1
      have hseg : ins e f j₀ z ∈ segment ℝ u v := by
        rw [← hface]
        exact ⟨hzW, hℓz⟩
      rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hcomb0 := congrArg (blockLM e j₀) hcomb
      rw [map_add, map_smul, map_smul] at hcomb0
      simpa [blockLM] using hcomb0
    · rintro ⟨a, b, ha, hb, hab, hcomb⟩
      have hcombW : a • u + b • v = ins e f j₀ z := by
        apply block_inj e
        intro j
        change blockLM e j (a • u + b • v) = block e j (ins e f j₀ z)
        rw [map_add, map_smul, map_smul]
        change a • block e j u + b • block e j v = block e j (ins e f j₀ z)
        by_cases hj : j = j₀
        · subst hj; simpa using hcomb
        · rw [block_ins_ne e f hj, ← hagree j hj, ← add_smul, hab, one_smul]
      have hmemW : ins e f j₀ z ∈ segment ℝ u v := ⟨a, b, ha, hb, hab, hcombW⟩
      rw [← hface] at hmemW
      refine ⟨?_, hmemW.2⟩
      rw [hP] at hmemW
      simpa using hmemW.1 j₀

private lemma isEdgeTransitive_prod {d m : ℕ} (e : Fin m × Fin d ≃ Fin (d * m))
    {V : Finset (EuclideanSpace ℝ (Fin d))} {W : Finset (EuclideanSpace ℝ (Fin (d * m)))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) = {x | ∀ j, block e j x ∈ V})
    (hvt : IsVertexTransitive V) (het : IsEdgeTransitive V) : IsEdgeTransitive W := by
  have hvert := vertices_prod e hW
  intro u₁ v₁ u₂ v₂ h1 h2
  obtain ⟨j₁, hag1, hed1⟩ := edge_classify e hW h1
  obtain ⟨j₂, hag2, hed2⟩ := edge_classify e hW h2
  have hu₁ : ∀ j, block e j u₁ ∈ vertices V := fun j => (hvert ▸ h1.2.1) j
  have hu₂ : ∀ j, block e j u₂ ∈ vertices V := fun j => (hvert ▸ h2.2.1) j
  let σ : Equiv.Perm (Fin m) := Equiv.swap j₁ j₂
  obtain ⟨g₂, hg₂_poly, hg₂_edge⟩ :=
    het (block e j₁ u₁) (block e j₁ v₁) (block e j₂ u₂) (block e j₂ v₂) hed1 hed2
  have hex : ∀ j : Fin m, ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      g '' polytope V = polytope V ∧ g (block e (σ⁻¹ j) u₁) = block e j u₂ :=
    fun j => hvt (block e (σ⁻¹ j) u₁) (hu₁ _) (block e j u₂) (hu₂ j)
  choose g' hg'_poly hg'_uv using hex
  classical
  let g : Fin m → EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) :=
    fun j => if j = j₂ then g₂ else g' j
  have hg_poly : ∀ j, g j '' polytope V = polytope V := by
    intro j
    by_cases hj : j = j₂
    · simp [g, hj, hg₂_poly]
    · simp [g, hj, hg'_poly]
  let G := prodIso e σ g
  refine ⟨G, prodIso_image_polytope e hW σ g hg_poly, ?_⟩
  have hσ_j₂ : σ⁻¹ j₂ = j₁ := by simp [σ]
  have hσ_ne : ∀ j ≠ j₂, σ⁻¹ j ≠ j₁ := by
    intro j hj h
    apply hj
    have : σ (σ⁻¹ j) = σ j₁ := congrArg σ h
    simpa [σ] using this
  have hpair : g₂ (block e j₁ u₁) = block e j₂ u₂ ∧ g₂ (block e j₁ v₁) = block e j₂ v₂ ∨
      g₂ (block e j₁ u₁) = block e j₂ v₂ ∧ g₂ (block e j₁ v₁) = block e j₂ u₂ := by
    have hmem1 : g₂ (block e j₁ u₁) ∈ ({block e j₂ u₂, block e j₂ v₂} : Set _) := by
      rw [← hg₂_edge]; simp
    have hmem2 : g₂ (block e j₁ v₁) ∈ ({block e j₂ u₂, block e j₂ v₂} : Set _) := by
      rw [← hg₂_edge]; simp
    have hne12 : g₂ (block e j₁ u₁) ≠ g₂ (block e j₁ v₁) :=
      fun h => hed1.1 (g₂.injective h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem1 hmem2
    rcases hmem1 with h1u | h1v <;> rcases hmem2 with h2u | h2v
    · exact False.elim (hne12 (h1u.trans h2u.symm))
    · exact Or.inl ⟨h1u, h2v⟩
    · exact Or.inr ⟨h1v, h2u⟩
    · exact False.elim (hne12 (h1v.trans h2v.symm))
  rcases hpair with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
  · have hGu : G u₁ = u₂ := by
      apply block_inj e
      intro j
      change block e j (prodFun e σ g u₁) = block e j u₂
      rw [block_prodFun]
      by_cases hj : j = j₂
      · subst hj; simp [g, hσ_j₂, hu_eq]
      · simp only [g, if_neg hj]
        exact hg'_uv j
    have hGv : G v₁ = v₂ := by
      apply block_inj e
      intro j
      change block e j (prodFun e σ g v₁) = block e j v₂
      rw [block_prodFun]
      by_cases hj : j = j₂
      · subst hj; simp [g, hσ_j₂, hv_eq]
      · simp only [g, hj, ↓reduceIte]
        rw [← hag1 _ (hσ_ne j hj), hg'_uv j, hag2 j hj]
    rw [hGu, hGv]
  · have hGu : G u₁ = v₂ := by
      apply block_inj e
      intro j
      change block e j (prodFun e σ g u₁) = block e j v₂
      rw [block_prodFun]
      by_cases hj : j = j₂
      · subst hj; simp [g, hσ_j₂, hu_eq]
      · simp only [g, hj, ↓reduceIte]
        rw [hg'_uv j, hag2 j hj]
    have hGv : G v₁ = u₂ := by
      apply block_inj e
      intro j
      change block e j (prodFun e σ g v₁) = block e j u₂
      rw [block_prodFun]
      by_cases hj : j = j₂
      · subst hj; simp [g, hσ_j₂, hv_eq]
      · simp only [g, hj, ↓reduceIte]
        rw [← hag1 _ (hσ_ne j hj), hg'_uv j]
    rw [hGu, hGv, Set.pair_comm]

end H3Proof

theorem OMA.solution : OMA.R_mo_307165_R1.H3 := by
  intro d m V hm hfull hvt het
  classical
  let e := H3Proof.coordEquiv d m
  let W : Finset (EuclideanSpace ℝ (Fin (d * m))) :=
    (Fintype.piFinset fun _ : Fin m => V).image (H3Proof.pack e)
  have hW : (W : Set (EuclideanSpace ℝ (Fin (d * m)))) =
      {x | ∀ j : Fin m, WithLp.toLp 2 (fun i : Fin d => x (e (j, i))) ∈ V} := by
    ext x
    simp only [W, Finset.mem_coe, Finset.mem_image, Fintype.mem_piFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩ j
      have hfj := hf j
      rw [← H3Proof.block_pack e f j] at hfj
      exact hfj
    · intro hx
      refine ⟨fun j => H3Proof.block e j x, hx, ?_⟩
      exact H3Proof.pack_block e x
  refine ⟨e, W, hW, ?_, ?_, ?_, ?_⟩
  · exact H3Proof.isFullDim_prod e hW hfull
  · exact H3Proof.isVertexTransitive_prod e hW hvt
  · exact H3Proof.isEdgeTransitive_prod e hW hvt het
  · exact H3Proof.ncard_vertices_prod e hW
