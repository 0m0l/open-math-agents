import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The matrix form of the Hodge-Riemann inequality in dimension 4: symmetric normal form, and the
splitting by decomposable arrangements.

-- Credit: @bigdegenenergy

The Hodge value and the wall equations depend only on the symmetric parts of A and B, and the
diagonal of A has no effect. So A and B can be symmetric and A can have zero diagonal.
* H1: the arrangement is decomposable. The members lie in the union of two complementary planes.
* H2: the arrangement is not decomposable.
In both cases no hyperplane contains all members except one.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The matrix with rows u (g 0), u (g 1), u (g 2), ν. -/
private def wallRows {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![u (g 0), u (g 1), u (g 2), ν]

/-- The sign of the coordinate of η at row i of wallRows u g ν (Cramer rule). -/
private noncomputable def wallSign {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (i : Fin 4) : ℝ :=
  Real.sign (((wallRows u g ν).updateRow i η).det * (wallRows u g ν).det)

open Classical in
/-- The density at η of the product of the class (A, B) with the constant mass 1, on the hyperplane
orthogonal to ν, up to a positive factor. -/
private noncomputable def wallSum {ι : Type} [Fintype ι] (u : ι → Space 4) (ν η : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ g : Fin 3 → ι, if ∀ p, dot ν (u (g p)) = 0 then
    |(wallRows u g ν).det| *
      (A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * B (g 0) (g 1)) else 0

/-- The product of the class (A, B) with the constant mass 1 is zero. -/
private def wallZero {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ) : Prop :=
  ∀ ν : Space 4, ν ≠ 0 → ∀ η : Space 4, dot ν η = 0 →
    (∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j}) →
    wallSum u ν η A B = 0

/-- The Hodge value of the class (A, B). -/
private noncomputable def matHodge {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 4 → ι, |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3)))
/-- The members lie in the union of two complementary planes. The rows of m are linear coordinates;
m 2 and m 3 vanish on the first plane, m 0 and m 1 vanish on the second plane. -/
private def twoPlanes {ι : Type} (u : ι → Space 4) : Prop :=
  ∃ (S : ι → Prop) (m : Fin 4 → Space 4), (Matrix.of m).det ≠ 0 ∧
    (∀ i, S i → dot (m 2) (u i) = 0 ∧ dot (m 3) (u i) = 0) ∧
    ∀ i, ¬ S i → dot (m 0) (u i) = 0 ∧ dot (m 1) (u i) = 0

/-- The decomposable case, for symmetric A and B, with zero diagonal in A. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (¬ ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    twoPlanes u →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) → (∀ i, A i i = 0) →
      (∀ i, ∑ j, B i j • u j = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-- The indecomposable case with a dependent quadruple, for symmetric A and B, with zero diagonal
in A. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (¬ ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    ¬ twoPlanes u →
    (∃ f : Fin 4 → ι, Function.Injective f ∧ (rows u f).det = 0) →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) → (∀ i, A i i = 0) →
      (∀ i, ∑ j, B i j • u j = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

lemma sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma det_sub (M : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4)) :
    |(M.submatrix σ id).det| = |M.det| := by
  rw [Matrix.det_permute, abs_mul]
  rcases sign_real σ with h | h <;> rw [h] <;> simp

lemma cramer_sub (M : Matrix (Fin 4) (Fin 4) ℝ) (σ : Equiv.Perm (Fin 4)) (i : Fin 4)
    (ξ : Space 4) : Real.sign (((M.submatrix σ id).updateRow i ξ).det * (M.submatrix σ id).det) =
      Real.sign ((M.updateRow (σ i) ξ).det * M.det) := by
  have h2 : (M.submatrix σ id).updateRow i ξ = (M.updateRow (σ i) ξ).submatrix σ id := by
    ext a b
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, σ.injective.eq_iff]
    rfl
  rw [h2, Matrix.det_permute, Matrix.det_permute]
  congr 1
  rcases sign_real σ with h | h <;> rw [h] <;> ring

/-- The normalised first matrix. -/
private noncomputable def nA {ι : Type} (A : ι → ι → ℝ) (i j : ι) : ℝ :=
  open Classical in if i = j then 0 else (A i j + A j i) / 2

/-- The normalised second matrix. -/
private noncomputable def nB {ι : Type} (B : ι → ι → ℝ) (i j : ι) : ℝ := (B i j + B j i) / 2

lemma nA_term {ι : Type} (A : ι → ι → ℝ) (i j : ι) (d : ℝ) (h : i = j → d = 0) :
    d * nA A i j = d * ((A i j + A j i) / 2) := by
  unfold nA
  split_ifs with hij
  · rw [h hij]; simp
  · rfl

private def τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3

lemma wallSum_norm {ι : Type} [Fintype ι] (u : ι → Space 4) (ν η : Space 4) (A B : ι → ι → ℝ) :
    wallSum u ν η (nA A) (nB B) = wallSum u ν η A B := by
  classical
  unfold wallSum
  set t : (Fin 3 → ι) → ℝ := fun g => if ∀ p, dot ν (u (g p)) = 0 then
    |(wallRows u g ν).det| *
      (A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * B (g 0) (g 1)) else 0 with ht
  have h1 : ∑ g, t (g ∘ τ) = ∑ g, t g := Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl ι)) t
  have t0 : τ 0 = 1 := by decide
  have t1 : τ 1 = 0 := by decide
  have hr : ∀ g : Fin 3 → ι, wallRows u (g ∘ τ) ν = (wallRows u g ν).submatrix σ₁ id := by
    intro g
    ext i j
    fin_cases i <;> rfl
  have s0 : σ₁ 0 = 1 := by decide
  have s1 : σ₁ 1 = 0 := by decide
  have h2 : ∀ g, (if ∀ p, dot ν (u (g p)) = 0 then |(wallRows u g ν).det| *
      (nA A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * nB B (g 0) (g 1)) else 0) =
      (t g + t (g ∘ τ)) / 2 := by
    intro g
    have hc : (∀ p, dot ν (u ((g ∘ τ) p)) = 0) ↔ ∀ p, dot ν (u (g p)) = 0 :=
      ⟨fun h p => by simpa using h (τ.symm p), fun h p => h (τ p)⟩
    have w0 : wallSign u (g ∘ τ) ν η 0 = wallSign u g ν η 1 := by
      unfold wallSign; rw [hr, cramer_sub, s0]
    have w1 : wallSign u (g ∘ τ) ν η 1 = wallSign u g ν η 0 := by
      unfold wallSign; rw [hr, cramer_sub, s1]
    have hd : |(wallRows u (g ∘ τ) ν).det| = |(wallRows u g ν).det| := by rw [hr, det_sub]
    simp only [ht, hc, w0, w1, hd]
    simp only [Function.comp_apply, t0, t1]
    split_ifs with h
    · rw [mul_add, nA_term A (g 0) (g 1) _ (fun e => by
        rw [Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
          (by show u (g 0) = u (g 1); rw [e]), abs_zero])]
      unfold nB
      ring
    · simp
  rw [Finset.sum_congr rfl fun g _ => h2 g, ← Finset.sum_div, Finset.sum_add_distrib, h1]
  ring

lemma matHodge_norm {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4) (A B : ι → ι → ℝ) :
    matHodge u ξ (nA A) (nB B) = matHodge u ξ A B := by
  classical
  unfold matHodge
  set t : (Fin 4 → ι) → ℝ := fun f => |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3))) with ht
  have hs : ∀ (σ : Equiv.Perm (Fin 4)) (r : (Fin 4 → ι) → ℝ), ∑ f, r (f ∘ σ) = ∑ f, r f :=
    fun σ r => Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl ι)) r
  have hr : ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ι),
      rows u (f ∘ σ) = (rows u f).submatrix σ id := fun _ _ => rfl
  have hv : ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ι) (i : Fin 4),
      vsign u ξ (f ∘ σ) i = vsign u ξ f (σ i) := by
    intro σ f i
    unfold vsign
    rw [hr, cramer_sub]
  have hd : ∀ (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ι),
      |(rows u (f ∘ σ)).det| = |(rows u f).det| := by
    intro σ f
    rw [hr, det_sub]
  have a0 : σ₁ 0 = 1 := by decide
  have a1 : σ₁ 1 = 0 := by decide
  have a2 : σ₁ 2 = 2 := by decide
  have a3 : σ₁ 3 = 3 := by decide
  have b0 : σ₂ 0 = 0 := by decide
  have b1 : σ₂ 1 = 1 := by decide
  have b2 : σ₂ 2 = 3 := by decide
  have b3 : σ₂ 3 = 2 := by decide
  have h2 : ∀ f : Fin 4 → ι, |(rows u f).det| *
      ((nA A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * nB B (f 0) (f 1)) *
        (nA A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * nB B (f 2) (f 3))) =
      (t f + t (f ∘ σ₁) + (t (f ∘ σ₂) + t ((f ∘ σ₂) ∘ σ₁))) / 4 := by
    intro f
    have e1 := nA_term A (f 0) (f 1) |(rows u f).det| (fun e => by
      rw [Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
        (by show u (f 0) = u (f 1); rw [e]), abs_zero])
    have e2 := nA_term A (f 2) (f 3) |(rows u f).det| (fun e => by
      rw [Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide)
        (by show u (f 2) = u (f 3); rw [e]), abs_zero])
    simp only [ht, hd, hv, Function.comp_apply, a0, a1, a2, a3, b0, b1, b2, b3]
    unfold nB
    linear_combination
      (nA A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * ((B (f 2) (f 3) + B (f 3) (f 2)) / 2)) *
        e1 + ((A (f 0) (f 1) + A (f 1) (f 0)) / 2 +
        vsign u ξ f 0 * vsign u ξ f 1 * ((B (f 0) (f 1) + B (f 1) (f 0)) / 2)) * e2
  rw [Finset.sum_congr rfl fun f _ => h2 f, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hs σ₁ t, hs σ₂ t,
    hs σ₂ (fun f => t (f ∘ σ₁)), hs σ₁ t]
  ring

theorem main : H1 → H2 →
    OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ι _ hc u hind hsp ho hf ξ hξ A B hr hcol hw
  have sA : ∀ i j, nA A i j = nA A j i := by
    intro i j
    unfold nA
    by_cases h : i = j
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  have sB : ∀ i j, nB B i j = nB B j i := fun i j => by unfold nB; rw [add_comm]
  have dA : ∀ i, nA A i i = 0 := fun i => by simp [nA]
  have rB : ∀ i, ∑ j, nB B i j • u j = 0 := by
    intro i
    have e : ∀ j, nB B i j • u j = (1 / 2 : ℝ) • (B i j • u j + B j i • u j) := by
      intro j
      rw [← add_smul, smul_smul]
      congr 1
      unfold nB
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum, Finset.sum_add_distrib, hr i,
      hcol i, add_zero, smul_zero]
  have w : wallZero u (nA A) (nB B) := fun ν hν η hη hg =>
    (wallSum_norm u ν η A B).trans (hw ν hν η hη hg)
  have key : 0 ≤ matHodge u ξ (nA A) (nB B) := by
    by_cases hp : twoPlanes u
    · exact h1 ι hc u hind hsp ho hp ξ hξ _ _ sA sB dA rB w
    · exact h2 ι hc u hind hsp ho hp hf ξ hξ _ _ sA sB dA rB w
  exact key.trans_eq (matHodge_norm u ξ A B)

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
