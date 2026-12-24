import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The Hodge-Riemann inequality in dimension 4 when the members of the family lie in the union of a
plane and a hyperplane: standard coordinates, and the splitting in even classes and classes with an
odd part.

-- Credit: @bigdegenenergy

A linear change of coordinates multiplies the Hodge value by a positive factor, and it multiplies
each wall equation by a nonzero factor. So the plane is x 2 = x 3 = 0 and the hyperplane is x 0 = 0.
* H1: the matrix B is zero (even classes).
* H2: the matrix B is not zero.

Plan for H1 (the closed formula below was tested with floating point numbers, it is not proved
here). The wall equations give, for every vector z, that the sum over i j k of
A i j * |det (u i, u j, u k, z)| is zero (group the triples by the hyperplane that they span).
Let S be the members with x 0 nonzero and T the other members. Write a s = |x 0| and b s = x 1 / x 0
on S, K s s' = |b s - b s'|, k s = sum of a s' * K s s', and k = sum of a s * k s. Let D be |det| on
triples of T in the coordinates 1 2 3, let R be |det| on pairs of T in the coordinates 2 3, and
let L be the constant mass 1 on T. Put Y s t = 2 * A s t, let y be the mean of Y with
weights a, and let q be the sum of a. The number R (Y s, L) does not depend on s. Put
t = R (y, L) / R (L, L), w = y - t * L and W s = Y s - y. The Hodge value is
  (sum of a s * a s' * K s s' * R (W s, W s')) + 3 * k * t ^ 2 * R (L, L)
    + 2 * q * t ^ 2 * D (L, L, L) - k * R (w, w) - 2 * q * D (w, w, L).
The first term is nonnegative by the Schur product theorem, because K and R are negative
semidefinite on the complement of a and on the complement of L. R (w, w) is at most 0 by the planar
inequality. D (w, w, L) is at most 0 by the Alexandrov-Fenchel inequality in dimension 3: the form
D (., ., L) has one positive direction, and w is orthogonal to the isotropic vector (1, 0, 0),
because D ((1, 0, 0), ., .) = R.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
/-- Every member is in the plane x 2 = x 3 = 0 or in the hyperplane x 0 = 0. -/
private def standard {ι : Type} (u : ι → Space 4) : Prop :=
  ∀ i, (u i 2 = 0 ∧ u i 3 = 0) ∨ u i 0 = 0

/-- Even classes, in standard coordinates. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    standard u →
    ∀ ξ : Space 4, generic u ξ → ∀ A : ι → ι → ℝ,
      (∀ i j, A i j = A j i) → (∀ i, A i i = 0) →
      wallZero u A (fun _ _ => 0) → 0 ≤ matHodge u ξ A (fun _ _ => 0)

/-- Classes with an odd part, in standard coordinates. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    standard u →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) → (∀ i, A i i = 0) →
      (∀ i, ∑ j, B i j • u j = 0) → (∃ i j, B i j ≠ 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-! ### The change of coordinates -/

lemma sgn_sq (a b c : ℝ) (hc : c ≠ 0) : Real.sign (a * c * (b * c)) = Real.sign (a * b) := by
  have h : a * c * (b * c) = a * b * (c * c) := by ring
  have hp : 0 < c * c := mul_self_pos.2 hc
  rw [h]
  rcases lt_trichotomy (a * b) 0 with h1 | h1 | h1
  · rw [Real.sign_of_neg h1, Real.sign_of_neg (mul_neg_of_neg_of_pos h1 hp)]
  · rw [h1, zero_mul]
  · rw [Real.sign_of_pos h1, Real.sign_of_pos (mul_pos h1 hp)]

lemma dot_mv (M : Matrix (Fin 4) (Fin 4) ℝ) (ν v : Space 4) :
    dot ν (M.mulVec v) = dot (M.transpose.mulVec ν) v := by
  change ν ⬝ᵥ M.mulVec v = M.transpose.mulVec ν ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma dot_pos (ν : Space 4) (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

lemma of4 {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    wallRows u g ν = Matrix.of ![u (g 0), u (g 1), u (g 2), ν] := rfl

lemma det_mv (M : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Space 4) :
    (Matrix.of ![M.mulVec a, M.mulVec b, M.mulVec c, M.mulVec d]).det =
      (Matrix.of ![a, b, c, d]).det * M.det := by
  have : Matrix.of ![M.mulVec a, M.mulVec b, M.mulVec c, M.mulVec d] =
      Matrix.of ![a, b, c, d] * M.transpose := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [this, Matrix.det_mul, Matrix.det_transpose]

lemma up0 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 0 x = Matrix.of ![x, b, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up1 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 1 x = Matrix.of ![a, x, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up3 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 3 x = Matrix.of ![a, b, c, x] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]

/-- For three vectors orthogonal to ν, the determinant depends only on the component along ν. -/
lemma det_comp (a b c w ν : Space 4) (hν : ν ≠ 0) (ha : dot ν a = 0) (hb : dot ν b = 0)
    (hc : dot ν c = 0) :
    (Matrix.of ![a, b, c, w]).det * dot ν ν = dot ν w * (Matrix.of ![a, b, c, ν]).det := by
  have h0 : (Matrix.of ![a, b, c, dot ν ν • w + (-dot ν w) • ν]).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨ν, hν, ?_⟩
    have e : ∀ v : Space 4, v ⬝ᵥ ν = dot ν v := fun v => dotProduct_comm v ν
    funext i
    fin_cases i
    · exact (e a).trans ha
    · exact (e b).trans hb
    · exact (e c).trans hc
    · show (dot ν ν • w + (-dot ν w) • ν) ⬝ᵥ ν = 0
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, e, e, smul_eq_mul, smul_eq_mul]
      ring
  have h1 : ∀ v, Matrix.of ![a, b, c, v] = (Matrix.of ![a, b, c, w]).updateRow 3 v :=
    fun v => (up3 a b c w v).symm
  rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    ← h1, ← h1] at h0
  linarith

lemma wall_det (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) (ν : Space 4)
    (hν : M.transpose.mulVec ν ≠ 0) (a b c : Space 4) (ha : dot ν (M.mulVec a) = 0)
    (hb : dot ν (M.mulVec b) = 0) (hc : dot ν (M.mulVec c) = 0) :
    (Matrix.of ![M.mulVec a, M.mulVec b, M.mulVec c, ν]).det =
      (Matrix.of ![a, b, c, M.transpose.mulVec ν]).det *
        (M.det * dot ν ν / dot (M.transpose.mulVec ν) (M.transpose.mulVec ν)) := by
  set w := M⁻¹.mulVec ν with hw
  have hMw : M.mulVec w = ν := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM),
      Matrix.one_mulVec]
  have h := det_comp a b c w _ hν (by rw [← dot_mv]; exact ha) (by rw [← dot_mv]; exact hb)
    (by rw [← dot_mv]; exact hc)
  rw [← dot_mv M ν w, hMw] at h
  have h2 := det_mv M a b c w
  rw [hMw] at h2
  have hp := (dot_pos _ hν).ne'
  rw [h2, mul_div_assoc', eq_div_iff hp]
  linear_combination M.det * h

lemma wall_change {ι : Type} [Fintype ι] (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0)
    (u : ι → Space 4) (A B : ι → ι → ℝ) (hw : wallZero u A B) :
    wallZero (fun i => M.mulVec (u i)) A B := by
  classical
  intro ν hν η hη hg
  have hν' : M.transpose.mulVec ν ≠ 0 := fun h =>
    hν (Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) h)
  set ζ := M⁻¹.mulVec η with hζ
  have hMζ : M.mulVec ζ = η := by
    rw [hζ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM),
      Matrix.one_mulVec]
  have h := hw _ hν' ζ (by rw [← dot_mv, hMζ]; exact hη) (by
    intro i j hi hj hm
    refine hg i j (by rw [dot_mv]; exact hi) (by rw [dot_mv]; exact hj) ?_
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hm
    refine Submodule.mem_span_pair.2 ⟨s, t, ?_⟩
    rw [← hMζ, ← hst, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul])
  set κ := M.det * dot ν ν / dot (M.transpose.mulVec ν) (M.transpose.mulVec ν) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero (mul_ne_zero hM (dot_pos _ hν).ne') (dot_pos _ hν').ne'
  have key : wallSum (fun i => M.mulVec (u i)) ν η A B =
      |κ| * wallSum u (M.transpose.mulVec ν) ζ A B := by
    unfold wallSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hc : (∀ p, dot ν (M.mulVec (u (g p))) = 0) ↔
        ∀ p, dot (M.transpose.mulVec ν) (u (g p)) = 0 :=
      forall_congr' fun p => by rw [dot_mv]
    by_cases h0 : ∀ p, dot ν (M.mulVec (u (g p))) = 0
    swap
    · rw [if_neg h0, if_neg (fun h => h0 (hc.2 h)), mul_zero]
    rw [if_pos h0, if_pos (hc.1 h0)]
    have hz : dot ν (M.mulVec ζ) = 0 := by rw [hMζ]; exact hη
    have d := wall_det M hM ν hν' _ _ _ (h0 0) (h0 1) (h0 2)
    have d0 := wall_det M hM ν hν' _ _ _ hz (h0 1) (h0 2)
    have d1 := wall_det M hM ν hν' _ _ _ (h0 0) hz (h0 2)
    rw [hMζ] at d0 d1
    rw [← hκ] at d d0 d1
    unfold wallSign
    rw [of4, of4, up0, up1, up0, up1, d, d0, d1, sgn_sq _ _ _ hκ0, sgn_sq _ _ _ hκ0, abs_mul]
    ring
  rw [key, h, mul_zero]

lemma rows_change {n : ℕ} {ι : Type} (M : Matrix (Fin n) (Fin n) ℝ) (u : ι → Space n)
    (f : Fin n → ι) : rows (fun i => M.mulVec (u i)) f = rows u f * M.transpose := by
  ext i j
  simp [rows, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma upd_change {n : ℕ} {ι : Type} (M : Matrix (Fin n) (Fin n) ℝ) (u : ι → Space n)
    (f : Fin n → ι) (i : Fin n) (ξ : Space n) :
    (rows (fun i => M.mulVec (u i)) f).updateRow i (M.mulVec ξ) =
      (rows u f).updateRow i ξ * M.transpose := by
  ext a b
  by_cases h : a = i
  · subst h
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, Matrix.updateRow_ne h, rows, Matrix.mulVec, dotProduct, mul_comm]

lemma hodge_change {ι : Type} [Fintype ι] (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0)
    (u : ι → Space 4) (ξ : Space 4) (A B : ι → ι → ℝ) :
    matHodge (fun i => M.mulVec (u i)) (M.mulVec ξ) A B = matHodge u ξ A B * |M.det| := by
  unfold matHodge
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hv : ∀ i, vsign (fun i => M.mulVec (u i)) (M.mulVec ξ) f i = vsign u ξ f i := by
    intro i
    unfold vsign
    rw [upd_change, rows_change, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      sgn_sq _ _ _ hM]
  rw [hv, hv, hv, hv, rows_change, Matrix.det_mul, Matrix.det_transpose, abs_mul]
  ring

lemma gen_change {ι : Type} (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) (u : ι → Space 4)
    (ξ : Space 4) (h : generic u ξ) : generic (fun i => M.mulVec (u i)) (M.mulVec ξ) := by
  intro f i hd
  rw [rows_change, Matrix.det_mul] at hd
  rw [upd_change, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (h f i (left_ne_zero_of_mul hd)) hM

lemma ind_change {ι : Type} (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) (u : ι → Space 4)
    (i j : ι) (h : LinearIndependent ℝ ![u i, u j]) :
    LinearIndependent ℝ ![M.mulVec (u i), M.mulVec (u j)] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t (Matrix.eq_zero_of_mulVec_eq_zero hM ?_)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hst]

lemma span_change {ι : Type} (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det ≠ 0) (u : ι → Space 4)
    (h : Submodule.span ℝ (Set.range u) = ⊤) :
    Submodule.span ℝ (Set.range fun i => M.mulVec (u i)) = ⊤ := by
  have e : (Set.range fun i => M.mulVec (u i)) = M.mulVecLin '' Set.range u := by
    rw [← Set.range_comp]; rfl
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hM hv
  rw [e, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top]
  exact LinearMap.injective_iff_surjective.1 hinj

lemma bal_change {ι : Type} [Fintype ι] (M : Matrix (Fin 4) (Fin 4) ℝ) (u : ι → Space 4)
    (b : ι → ℝ) (h : ∑ j, b j • u j = 0) : ∑ j, b j • M.mulVec (u j) = 0 := by
  have := congrArg M.mulVecLin h
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

theorem main : H1 → H2 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 ι _ hc u hind hsp ho hp hx hq ξ hξ A B sA sB dA hr hw
  obtain ⟨S, m, hm, hS, hT⟩ := hq
  have hst : standard (fun i => (Matrix.of m).mulVec (u i)) := by
    intro i
    by_cases h : S i
    · exact Or.inl (hS i h)
    · exact Or.inr (hT i h)
  have i' := fun i j hij => ind_change _ hm u i j (hind i j hij)
  have s' := span_change _ hm u hsp
  have g' := gen_change _ hm u ξ hξ
  have w' := wall_change _ hm u A B hw
  have key : 0 ≤ matHodge (fun i => (Matrix.of m).mulVec (u i)) ((Matrix.of m).mulVec ξ) A B := by
    by_cases hB : ∃ i j, B i j ≠ 0
    · exact h2 ι _ i' s' hst _ g' A B sA sB dA (fun i => bal_change _ u _ (hr i)) hB w'
    · push Not at hB
      have : B = fun _ _ => 0 := funext fun i => funext fun j => hB i j
      rw [this] at w' ⊢
      exact h1 ι _ i' s' hst _ g' A sA dA w'
  rw [hodge_change _ hm] at key
  exact nonneg_of_mul_nonneg_left key (abs_pos.2 hm)

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
