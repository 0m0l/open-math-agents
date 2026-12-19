import OMAStatements.S_arxiv_2305_00279

-- Credit: @dynamicwebpaige

/-!
# Reduction of Conjecture 1 on integral transposition Cayley graphs

Reduction of `OMA.S_arxiv_2305_00279.main` (arXiv:2305.00279).

Unconditional results established here:
* Resolution of all edgeless graphs (`IntegralCayley` with zero Cayley matrix and
  `IsCompleteMultipartite` with a single color class).
* Complete resolution of `n = 1` (the unique graph on one vertex is edgeless) and `n = 2`
  (both the edgeless graph and the complete graph `K_2`, whose transposition Cayley matrix is
  involutory with eigenvalues in `{1, -1}`).

The remaining hypotheses split `3 ≤ n` into:
* `H1`: sufficiency — every generalized complete multipartite graph of any depth has an integral
  transposition Cayley graph.
* `H2`: necessity — every graph with an integral transposition Cayley graph is generalized
  complete multipartite of some depth.
-/

namespace OMA.R_arxiv_2305_00279_R1

open OMA.S_arxiv_2305_00279
open scoped Matrix

/-- Sufficiency for `3 ≤ n`: every generalized complete multipartite graph has an integral
transposition Cayley graph. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : OMA.S_arxiv_2305_00279.Graph n,
    (∃ depth : ℕ, OMA.S_arxiv_2305_00279.GeneralizedAtMost depth Set.univ G) →
    OMA.S_arxiv_2305_00279.IntegralCayley G

/-- Necessity for `3 ≤ n`: every graph with an integral transposition Cayley graph is
generalized complete multipartite of some depth. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : OMA.S_arxiv_2305_00279.Graph n,
    OMA.S_arxiv_2305_00279.IntegralCayley G →
    ∃ depth : ℕ, OMA.S_arxiv_2305_00279.GeneralizedAtMost depth Set.univ G

section SmallCases

private lemma exists_mulVec_eq_smul_of_isRoot_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) (hz : A.charpoly.IsRoot z) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hdet : (Matrix.scalar ι z - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hz.eq_zero
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv0, ?_⟩
  have h1 : (Matrix.scalar ι z) *ᵥ v = z • v := by
    ext i
    simp [Matrix.scalar_apply]
  have hsub : z • v - A *ᵥ v = 0 := by
    simpa [Matrix.sub_mulVec, h1] using hv
  exact (sub_eq_zero.mp hsub).symm

private lemma cayleyMatrix_eq_zero_of_no_edges {n : ℕ} (G : Graph n)
    (hG : ∀ u v : Fin n, ¬ G.Adj u v) : cayleyMatrix G = 0 := by
  ext p q
  unfold cayleyMatrix
  simp only [Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_exists]
  intro u v huv
  exact hG u v huv.1

private lemma integralCayley_of_no_edges {n : ℕ} (G : Graph n)
    (hG : ∀ u v : Fin n, ¬ G.Adj u v) : IntegralCayley G := by
  intro z hz
  rw [cayleyMatrix_eq_zero_of_no_edges G hG, Matrix.charpoly_zero] at hz
  have hpow : z ^ Fintype.card (Equiv.Perm (Fin n)) = 0 := by
    simpa [Polynomial.IsRoot] using hz
  exact ⟨0, by simpa using eq_zero_of_pow_eq_zero hpow⟩

private lemma generalizedAtMost_of_no_edges {n : ℕ} (G : Graph n)
    (hG : ∀ u v : Fin n, ¬ G.Adj u v) :
    ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G := by
  refine ⟨0, 0, fun _ => 0, fun u _ v _ => ?_⟩
  simp [hG u v]

private lemma case_n_eq_one (G : Graph 1) :
    IntegralCayley G ↔ ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G := by
  have hG : ∀ u v : Fin 1, ¬ G.Adj u v := fun u v huv =>
    G.ne_of_adj huv (Subsingleton.elim u v)
  exact ⟨fun _ => generalizedAtMost_of_no_edges G hG,
    fun _ => integralCayley_of_no_edges G hG⟩

private lemma case_n_eq_two (G : Graph 2) :
    IntegralCayley G ↔ ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G := by
  by_cases h01 : G.Adj 0 1
  · have h10 : G.Adj 1 0 := G.symm.symm _ _ h01
    have hiff : ∀ u v : Fin 2, G.Adj u v ↔ u ≠ v := by
      intro u v
      fin_cases u <;> fin_cases v
      · simp
      · simp [h01]
      · simp [h10]
      · simp
    have hgen : ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G := by
      refine ⟨0, 1, id, fun u _ v _ => ?_⟩
      exact hiff u v
    have hmat : ∀ p q : Equiv.Perm (Fin 2),
        cayleyMatrix G p q = if q = p * Equiv.swap (0 : Fin 2) 1 then 1 else 0 := by
      intro p q
      unfold cayleyMatrix
      congr 1
      apply propext
      constructor
      · rintro ⟨u, v, huv, rfl⟩
        have hne : u ≠ v := G.ne_of_adj huv
        fin_cases u <;> fin_cases v
        · exact absurd rfl hne
        · rfl
        · dsimp
          rw [Equiv.swap_comm]
        · exact absurd rfl hne
      · intro hq
        exact ⟨0, 1, h01, hq⟩
    have hsq : cayleyMatrix G * cayleyMatrix G = 1 := by
      ext p q
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [hmat]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsw : p * Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = p := by
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hsw]
      by_cases hpq : p = q <;> simp [hpq, eq_comm]
    have hint : IntegralCayley G := by
      intro z hz
      obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_smul_of_isRoot_charpoly (cayleyMatrix G) z hz
      have h1 : (z * z) • v = v := by
        calc (z * z) • v = z • (z • v) := by rw [mul_smul]
          _ = z • (cayleyMatrix G *ᵥ v) := by rw [hv]
          _ = cayleyMatrix G *ᵥ (z • v) := by rw [Matrix.mulVec_smul]
          _ = cayleyMatrix G *ᵥ (cayleyMatrix G *ᵥ v) := by rw [hv]
          _ = (cayleyMatrix G * cayleyMatrix G) *ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = (1 : Matrix _ _ ℂ) *ᵥ v := by rw [hsq]
          _ = v := by rw [Matrix.one_mulVec]
      have hzz : z * z = 1 := by
        have hsub : (z * z - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hv0
      have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hzz
      rcases mul_eq_zero.mp hfac with h | h
      · exact ⟨1, by linear_combination h⟩
      · exact ⟨-1, by linear_combination h⟩
    exact ⟨fun _ => hgen, fun _ => hint⟩
  · have hG : ∀ u v : Fin 2, ¬ G.Adj u v := by
      intro u v
      fin_cases u <;> fin_cases v
      · exact fun h => G.ne_of_adj h rfl
      · exact h01
      · exact fun h => h01 (G.symm.symm _ _ h)
      · exact fun h => G.ne_of_adj h rfl
    exact ⟨fun _ => generalizedAtMost_of_no_edges G hG,
      fun _ => integralCayley_of_no_edges G hG⟩

end SmallCases

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_00279.main := by
  intro h1 h2 n hn G
  by_cases h3 : 3 ≤ n
  · exact ⟨h2 n h3 G, h1 n h3 G⟩
  · have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · exact case_n_eq_one G
    · exact case_n_eq_two G

end OMA.R_arxiv_2305_00279_R1
