import OMAReductions.R_arxiv_2609_15591_R1_H2_R1

-- Reduction arxiv-2609.15591.R1.H2.R1.H2.R1 of step arxiv-2609.15591.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_arxiv_2609_15591_R1_H2_R1_H2_R1

open OMA.S_arxiv_2609_15591
open scoped Matrix Kronecker BigOperators

/-- The nonbipartite finite catalogue through ten vertices. -/
def H1 : Prop := ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → IsRamanujan G d →
    ¬ G.Colorable 2 → ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ ν : ℝ,
    Module.End.HasEigenvalue ((Matrix.toLin' (signedAdj G σ))^2) ν → ν ≤ 4*((d:ℝ)-1)

/-- Large graphs for which no dyadic Walsh compression meets the required norm bound. -/
def H2 : Prop := ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → IsRamanujan G d →
    ¬ G.Colorable 2 →
    (∀ k : ℕ, Fintype.card V ≤ 2^k → 4*((d:ℝ)-1) <
      (Real.sqrt (2^k) + ((Fintype.card V-d:ℕ):ℝ))^2) →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧ ∀ ν : ℝ,
    Module.End.HasEigenvalue ((Matrix.toLin' (signedAdj G σ))^2) ν → ν ≤ 4*((d:ℝ)-1)

private theorem symmetric_hadamard_exists (k : ℕ) :
    ∃ W : Matrix (Fin k → Bool) (Fin k → Bool) ℝ, W.IsHadamard ∧ Wᵀ = W := by
  induction k with
  | zero =>
    refine ⟨1, ⟨?_, ?_, ?_⟩, Matrix.transpose_one⟩
    · intro i j
      obtain rfl := Subsingleton.elim j i
      simp
    · simp
    · simp
  | succ k ih =>
    obtain ⟨W, hW, hsym⟩ := ih
    let walshStep : Matrix Bool Bool ℝ := Matrix.of fun i j => if i && j then -1 else 1
    have walshStep_transpose : walshStepᵀ = walshStep := by
      ext i j
      simp [walshStep, and_comm]

    have walshStep_isHadamard : walshStep.IsHadamard := by
      have hmul : walshStep * walshStep = (Fintype.card Bool : ℝ) • 1 := by
        ext i j
        cases i <;> cases j <;>
          norm_num [walshStep, Matrix.mul_apply, Matrix.one_apply, Fintype.univ_bool]
      have hconj : walshStepᴴ = walshStep :=
        (Matrix.conjTranspose_eq_transpose_of_trivial _).trans walshStep_transpose
      refine ⟨?_, by simpa only [hconj] using hmul, by simpa only [hconj] using hmul⟩
      intro i j
      apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      cases i <;> cases j <;> simp [walshStep]
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    refine ⟨Matrix.reindex e e (walshStep ⊗ₖ W),
      (walshStep_isHadamard.kronecker hW).reindex e e, ?_⟩
    rw [Matrix.transpose_reindex, ← Matrix.kroneckerMap_transpose, walshStep_transpose, hsym]

/-- The Sylvester construction gives a real symmetric Walsh matrix on `k` Boolean coordinates. -/
theorem walsh_exists (k : ℕ) :
    ∃ W : Matrix (Fin k → Bool) (Fin k → Bool) ℝ,
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧ Wᵀ = W ∧
        Wᵀ * W = (2 ^ k : ℝ) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ) := by
  obtain ⟨W, hW, hsym⟩ := symmetric_hadamard_exists k
  refine ⟨W, fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem i j), hsym, ?_⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fun] using hW.conjTranspose_mul


private theorem deleted_euclidean_sq {V : Type*} [Fintype V] (x : V → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private theorem principal_mulVec_norm_le {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] (W : Matrix I I ℝ) (N : ℕ) (e : V ↪ I)
    (horth : Wᵀ * W = (N : ℝ) • (1 : Matrix I I ℝ)) (x : V → ℝ) :
    ‖WithLp.toLp 2 ((W.submatrix e e) *ᵥ x)‖ ≤ Real.sqrt (N : ℝ) * ‖WithLp.toLp 2 x‖ := by
  let s : Finset I := Finset.univ.map e
  let x₀ : I → ℝ := Function.extend e x 0
  have hx₀ (i : V) : x₀ (e i) = x i := e.injective.extend_apply x 0 i
  have hx₀_zero (i : I) (hi : i ∉ s) : x₀ i = 0 := by
    apply Function.extend_apply' x (0 : I → ℝ) i
    rintro ⟨j, rfl⟩
    exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have sum_extend (f : I → ℝ) : ∑ i, f i * x₀ i = ∑ i : V, f (e i) * x i := by
    calc
      _ = ∑ i ∈ s, f i * x₀ i :=
        (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          rw [hx₀_zero i hi, mul_zero])).symm
      _ = _ := by simp [s, Finset.sum_map, hx₀]
  have hext : ‖WithLp.toLp 2 x₀‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [deleted_euclidean_sq x₀, deleted_euclidean_sq x]
    simpa only [pow_two, hx₀] using sum_extend x₀
  have henergy : ‖WithLp.toLp 2 (W *ᵥ x₀)‖ ^ 2 = (N : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 := by
    calc
      _ = (W *ᵥ x₀) ⬝ᵥ (W *ᵥ x₀) := by
        rw [deleted_euclidean_sq, dotProduct]
        simp [pow_two]
      _ = x₀ ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ x₀)) :=
        (Matrix.dotProduct_transpose_mulVec W x₀ (W *ᵥ x₀)).symm
      _ = _ := by
        rw [Matrix.mulVec_mulVec, horth, Matrix.smul_mulVec, Matrix.one_mulVec, ← hext,
          deleted_euclidean_sq x₀, Finset.mul_sum]
        simp [dotProduct, pow_two, mul_left_comm]
  have hrestrict (i : V) : ((W.submatrix e e) *ᵥ x) i = (W *ᵥ x₀) (e i) :=
    (sum_extend (W (e i))).symm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← henergy, deleted_euclidean_sq,
    deleted_euclidean_sq]
  simp_rw [hrestrict]
  rw [← Finset.sum_map Finset.univ e (fun i => (W *ᵥ x₀) i ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _

private theorem mulVec_norm_le_of_abs_sums {V : Type*} [Fintype V]
    (D : Matrix V V ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hrow : ∀ i, ∑ j, |D i j| ≤ b) (hcol : ∀ j, ∑ i, |D i j| ≤ b) (x : V → ℝ) :
    ‖WithLp.toLp 2 (D *ᵥ x)‖ ≤ b * ‖WithLp.toLp 2 x‖ := by
  have hentry (i : V) : ((D *ᵥ x) i) ^ 2 ≤ b * ∑ j, |D i j| * x j ^ 2 := by
    let w : V → ℝ := fun j => Real.sqrt |D i j|
    have hw (j : V) : w j ^ 2 = |D i j| := Real.sq_sqrt (abs_nonneg _)
    have hsum : ∑ j, w j * (w j * |x j|) = ∑ j, |D i j * x j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, ← hw]
      ring
    have hsquares : ∑ j, (w j * |x j|) ^ 2 = ∑ j, |D i j| * x j ^ 2 := by
      simp only [mul_pow, hw, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => w j * |x j|)
    simp_rw [hsum, hw, hsquares] at hcs
    calc
      _ = |∑ j, D i j * x j| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |D i j * x j|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
      _ ≤ (∑ j, |D i j|) * ∑ j, |D i j| * x j ^ 2 := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  rw [mul_pow, deleted_euclidean_sq, deleted_euclidean_sq]
  calc
    _ ≤ ∑ i, b * ∑ j, |D i j| * x j ^ 2 := Finset.sum_le_sum fun i _ => hentry i
    _ = b * ∑ j, (∑ i, |D i j|) * x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ b * ∑ j, b * x j ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hb
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_two]

/-- Deleting a matrix with bounded absolute row and column sums from an orthogonal
principal submatrix gives a bound on the eigenvalues of the squared linear map. -/
theorem densePrincipal_deleted_sq_eigenvalue_le {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (W : Matrix I I ℝ) (N : ℕ) (e : V ↪ I)
    (A D : Matrix V V ℝ) (b : ℝ) (hb : 0 ≤ b)
    (horth : Wᵀ * W = (N : ℝ) • (1 : Matrix I I ℝ))
    (hA : A = W.submatrix e e - D)
    (hrow : ∀ i, ∑ j, |D i j| ≤ b) (hcol : ∀ j, ∑ i, |D i j| ≤ b)
    (ν : ℝ) (hν : Module.End.HasEigenvalue ((Matrix.toLin' A) ^ 2) ν) :
    ν ≤ (Real.sqrt (N : ℝ) + b) ^ 2 := by
  have hstep (x : V → ℝ) :
      ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ (Real.sqrt (N : ℝ) + b) * ‖WithLp.toLp 2 x‖ := by
    rw [hA, Matrix.sub_mulVec, WithLp.toLp_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (principal_mulVec_norm_le W N e horth x)
      (mulVec_norm_le_of_abs_sums D b hb hrow hcol x))
  obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
  have hx_ne : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have hxeq : A *ᵥ (A *ᵥ x) = ν • x := by
    simpa only [pow_two, Module.End.mul_apply, Matrix.toLin'_apply] using hx.apply_eq_smul
  have hxpos : 0 < ‖WithLp.toLp 2 x‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hx_ne
    apply WithLp.toLp_injective 2
    simpa only [WithLp.toLp_zero] using hzero
  have hc : 0 ≤ Real.sqrt (N : ℝ) + b := by positivity
  have hbound : |ν| * ‖WithLp.toLp 2 x‖ ≤ (Real.sqrt (N : ℝ) + b) ^ 2 * ‖WithLp.toLp 2 x‖ := by
    calc
      _ = ‖WithLp.toLp 2 (A *ᵥ (A *ᵥ x))‖ := by rw [hxeq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ (Real.sqrt (N : ℝ) + b) * ‖WithLp.toLp 2 (A *ᵥ x)‖ := hstep (A *ᵥ x)
      _ ≤ (Real.sqrt (N : ℝ) + b) * ((Real.sqrt (N : ℝ) + b) * ‖WithLp.toLp 2 x‖) :=
        mul_le_mul_of_nonneg_left (hstep x) hc
      _ = _ := by ring
  exact (le_abs_self ν).trans (le_of_mul_le_mul_right hbound hxpos)



lemma deletion_rows {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d)
    (σ : V → V → ℝ) (hs : ∀ i j, σ i j = 1 ∨ σ i j = -1) (v : V) :
    ∑ j, |σ v j - signedAdj G σ v j| = ((Fintype.card V - d : ℕ) : ℝ) := by
  classical
  have he (j : V) : |σ v j - signedAdj G σ v j| =
      if j ∈ (G.neighborFinset v)ᶜ then (1:ℝ) else 0 := by
    by_cases hj : G.Adj v j
    · simp [signedAdj,hj]
    · rcases hs v j with h|h <;> simp [signedAdj,hj,h]
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun j => j ∈ (G.neighborFinset v)ᶜ) = (G.neighborFinset v)ᶜ := by ext; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
    SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq]


theorem main : H1 → H2 → OMA.R_arxiv_2609_15591_R1_H2_R1.H2 := by
  intro h₁ h₂ d hd V _ _ G _ hG hn
  by_cases hs : Fintype.card V ≤ 10
  · exact h₁ d hd V G hs hG hn
  by_cases h : ∃ k : ℕ, Fintype.card V ≤ 2^k ∧ (Real.sqrt (2^k) + ((Fintype.card V-d:ℕ):ℝ))^2 ≤ 4*((d:ℝ)-1)
  · obtain ⟨k,hcard,hbound⟩ := h
    obtain ⟨W,hsg,hsym,hw⟩ := walsh_exists k
    obtain ⟨e⟩ : Nonempty (V ↪ (Fin k → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
    let σ := fun i j => W (e i) (e j)
    have hsym' (i j : V) : σ i j = σ j i := congrFun (congrFun hsym (e j)) (e i)
    have hσsg (i j : V) : σ i j = 1 ∨ σ i j = -1 := hsg _ _
    refine ⟨σ, ⟨hsym', fun i j _ => hσsg i j⟩, ?_⟩
    let A := signedAdj G σ
    let D := W.submatrix e e - A
    have hrow (i : V) : ∑ j, |D i j| ≤ ((Fintype.card V-d:ℕ):ℝ) :=
      (deletion_rows G d hG.2.1 σ hσsg i).le
    have hD (i j : V) : D i j = D j i := by
      change σ i j - signedAdj G σ i j = σ j i - signedAdj G σ j i
      simp only [signedAdj, Matrix.of_apply, hsym' i j, G.adj_comm (u:=i) (v:=j)]
    have hcol (j : V) : ∑ i, |D i j| ≤ ((Fintype.card V-d:ℕ):ℝ) := by
      simpa only [fun i => hD i j] using hrow j
    intro ν hν
    apply le_trans _ hbound
    have hh := densePrincipal_deleted_sq_eigenvalue_le W (2^k) e A D _ (Nat.cast_nonneg _)
      (by simpa using hw) (by simp [D]) hrow hcol ν hν
    simpa using hh
  · apply h₂ d hd V G (by omega) hG hn
    intro k hk
    exact lt_of_not_ge (fun hh => h ⟨k,hk,hh⟩)

end OMA.R_arxiv_2609_15591_R1_H2_R1_H2_R1
