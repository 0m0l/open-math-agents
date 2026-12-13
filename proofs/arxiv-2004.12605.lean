import OMAStatements.S_arxiv_2004_12605

open OMA.S_arxiv_2004_12605

private lemma rightCommutator_pow {G : Type*} [Group G] (x y : G) :
    ∀ n : ℕ, rightCommutator x (y ^ n) =
      ((List.range n).map fun i => (y ^ i)⁻¹ * rightCommutator x y * y ^ i).prod
  | 0 => by simp [rightCommutator]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← rightCommutator_pow x y n]
    simp only [rightCommutator, pow_succ']
    group

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p _ x y
  dsimp only
  intro hz
  have h1 : rightCommutator x (y ^ p) =
      ((List.range p).map fun i => (y ^ i)⁻¹ * rightCommutator x y * y ^ i).prod :=
    rightCommutator_pow x y p
  have h2 : ((List.range p).map fun i => (y ^ i)⁻¹ * rightCommutator x y * y ^ i).prod =
      (rightCommutator x y) ^ p := by
    have hmap : ((List.range p).map fun i => (y ^ i)⁻¹ * rightCommutator x y * y ^ i) =
        List.replicate p (rightCommutator x y) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [mul_assoc, (hz.pow_right i).eq]
        group
    rw [hmap, List.prod_replicate]
  exact ⟨h1, h2⟩
