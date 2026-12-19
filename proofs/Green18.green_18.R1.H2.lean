import OMAReductions.R_Green18_green_18_R1

-- Step Green18.green_18.R1.H2: hypothesis H2 of reduction Green18.green_18.R1
-- Author tag: maha1
-- Proof of the counting corners theorem for finite abelian groups via Solymosi's
-- tripartite graph construction and Mathlib's triangle removal lemma.

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles

theorem OMA.solution : OMA.R_Green18_green_18_R1.H2 := by
  classical
  intro α hα
  let ε : ℝ := α / 9
  have hε : 0 < ε := by positivity
  let δ : ℝ := SimpleGraph.triangleRemovalBound ε
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε
  let c : ℝ := 27 * δ / 2
  have hc : 0 < c := by positivity
  refine ⟨c, hc, Nat.ceil (1 / c) + 1, ?_⟩
  intro G _ _ _ A hcomm hm₀ hdense
  let N : ℕ := Fintype.card G
  have hN_ge : (Nat.ceil (1 / c) + 1 : ℕ) ≤ N := hm₀
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hN_inv : 1 / c ≤ (N : ℝ) :=
    (Nat.le_ceil (1 / c)).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c) ≤ N))
  -- Build the tripartite-from-triangles graph on t = {(x, y, x * y) | (x, y) ∈ A}
  let t : Finset (G × G × G) := A.image fun p => (p.1, p.2, p.1 * p.2)
  have ht_card : t.card = A.card := by
    refine Finset.card_image_of_injective A ?_
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have ht_mem : ∀ x y z : G, (x, y, z) ∈ t ↔ (x, y) ∈ A ∧ z = x * y := by
    intro x y z
    simp only [t, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl, rfl⟩
      exact ⟨hab, rfl⟩
    · rintro ⟨hxy, rfl⟩
      exact ⟨x, y, hxy, rfl, rfl, rfl⟩
  have hdisj : ExplicitDisjoint t :=
    { inj₀ := fun a b c a' h1 h2 => by
        rcases (ht_mem a b c).mp h1 with ⟨_, hc1⟩
        rcases (ht_mem a' b c).mp h2 with ⟨_, hc2⟩
        exact mul_right_cancel (hc1.symm.trans hc2)
      inj₁ := fun a b c b' h1 h2 => by
        rcases (ht_mem a b c).mp h1 with ⟨_, hc1⟩
        rcases (ht_mem a b' c).mp h2 with ⟨_, hc2⟩
        exact mul_left_cancel (hc1.symm.trans hc2)
      inj₂ := fun a b c c' h1 h2 => by
        rcases (ht_mem a b c).mp h1 with ⟨_, hc1⟩
        rcases (ht_mem a b c').mp h2 with ⟨_, hc2⟩
        exact hc1.trans hc2.symm }
  -- Apply Mathlib's tripartite FarFromTriangleFree + Triangle Removal Lemma
  have hfar : (graph t).FarFromTriangleFree ε := by
    apply SimpleGraph.TripartiteFromTriangles.farFromTriangleFree (t := t)
    have hcalc : ε * ((Fintype.card G + Fintype.card G + Fintype.card G) ^ 2 : ℕ) =
        α * (N : ℝ) ^ 2 := by
      simp only [ε, N]
      push_cast
      ring
    rw [hcalc, ht_card]
    exact hdense
  have htri_lb : 27 * δ * (N : ℝ) ^ 3 ≤ (((graph t).cliqueFinset 3).card : ℝ) := by
    have hrem := hfar.le_card_cliqueFinset
    have hcard_sum : Fintype.card (G ⊕ G ⊕ G) = 3 * N := by
      simp only [Fintype.card_sum, N]
      omega
    rw [hcard_sum] at hrem
    push_cast at hrem
    have hcalc : (27 : ℝ) * δ * (N : ℝ) ^ 3 = δ * (3 * (N : ℝ)) ^ 3 := by ring
    rw [hcalc]
    exact hrem
  -- Upper bound the number of 3-cliques in (graph t) by numNaiveCorners A + N^2
  let corners : Finset (G × G × G) :=
    (Finset.univ : Finset (G × G × G)).filter
      fun q => q.2.2 ≠ 1 ∧ (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A
  let triv : Finset (G × G) := Finset.univ
  have htri_ub : ((graph t).cliqueFinset 3).card ≤ Green18.numNaiveCorners A + N ^ 2 := by
    have hsub : (graph t).cliqueFinset 3 ⊆
        corners.image (fun q => toTriangle (q.1, q.2.1, q.2.2 * (q.1 * q.2.1))) ∪
        triv.image (fun p => toTriangle (p.1, p.2, p.1 * p.2)) := by
      intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
      rcases hs with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      obtain ⟨a, b, c0, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
      rw [← habc]
      obtain ⟨c1, hc1⟩ := (Graph.in₀₁_iff).mp hab
      obtain ⟨b1, hb1⟩ := (Graph.in₀₂_iff).mp hac
      obtain ⟨a1, ha1⟩ := (Graph.in₁₂_iff).mp hbc
      rcases (ht_mem a b c1).mp hc1 with ⟨habA, _⟩
      rcases (ht_mem a b1 c0).mp hb1 with ⟨hab1A, hc0_b1⟩
      rcases (ht_mem a1 b c0).mp ha1 with ⟨ha1bA, hc0_a1⟩
      let g : G := c0 * (a * b)⁻¹
      have hc0_eq : g * (a * b) = c0 := inv_mul_cancel_right c0 (a * b)
      have hga_eq : g * a = a1 := by
        calc g * a = c0 * (a * b)⁻¹ * a := rfl
          _ = c0 * (b⁻¹ * a⁻¹) * a := by rw [mul_inv_rev]
          _ = c0 * b⁻¹ * (a⁻¹ * a) := by simp [mul_assoc]
          _ = c0 * b⁻¹ := by simp
          _ = a1 * b * b⁻¹ := by rw [hc0_a1]
          _ = a1 := by simp
      have hgb_eq : g * b = b1 := by
        calc g * b = c0 * (a * b)⁻¹ * b := rfl
          _ = c0 * (b * a)⁻¹ * b := by rw [hcomm a b]
          _ = c0 * (a⁻¹ * b⁻¹) * b := by rw [mul_inv_rev]
          _ = c0 * a⁻¹ * (b⁻¹ * b) := by simp [mul_assoc]
          _ = c0 * a⁻¹ := by simp
          _ = a⁻¹ * c0 := hcomm c0 a⁻¹
          _ = a⁻¹ * (a * b1) := by rw [hc0_b1]
          _ = b1 := by simp
      by_cases hg : g = 1
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(a, b), Finset.mem_univ _, ?_⟩
        have hc0_triv : a * b = c0 := by simpa [hg] using hc0_eq
        simp only [toTriangle_apply, hc0_triv]
      · apply Finset.mem_union_left
        rw [Finset.mem_image]
        refine ⟨(a, b, g), ?_, ?_⟩
        · simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hg, habA, hga_eq ▸ ha1bA, hgb_eq ▸ hab1A⟩
        · simp only [toTriangle_apply, hc0_eq]
    calc ((graph t).cliqueFinset 3).card
        ≤ (corners.image (fun q => toTriangle (q.1, q.2.1, q.2.2 * (q.1 * q.2.1))) ∪
           triv.image (fun p => toTriangle (p.1, p.2, p.1 * p.2))).card := Finset.card_le_card hsub
      _ ≤ (corners.image (fun q => toTriangle (q.1, q.2.1, q.2.2 * (q.1 * q.2.1)))).card +
          (triv.image (fun p => toTriangle (p.1, p.2, p.1 * p.2))).card := Finset.card_union_le _ _
      _ ≤ corners.card + triv.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = Green18.numNaiveCorners A + N ^ 2 := by
        have htriv : triv.card = N ^ 2 := by
          simp [triv, N, sq]
        rw [htriv]
        rfl
  -- Combine lower and upper bounds
  have htri_ub_real : (((graph t).cliqueFinset 3).card : ℝ) ≤
      (Green18.numNaiveCorners A : ℝ) + (N : ℝ) ^ 2 := by
    exact_mod_cast htri_ub
  have hN2_le : (N : ℝ) ^ 2 ≤ c * (N : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ c * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_inv hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    nlinarith [sq_nonneg (N : ℝ)]
  have htri_lb' : 2 * c * (N : ℝ) ^ 3 ≤ (((graph t).cliqueFinset 3).card : ℝ) := by
    have hc2 : 2 * c = 27 * δ := by dsimp only [c]; ring
    rw [hc2]
    exact htri_lb
  change c * (N : ℝ) ^ 3 ≤ (Green18.numNaiveCorners A : ℝ)
  linarith
