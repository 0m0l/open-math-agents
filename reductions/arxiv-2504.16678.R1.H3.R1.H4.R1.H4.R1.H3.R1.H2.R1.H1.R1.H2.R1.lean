import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Matrix normal form of the Hodge-Riemann inequality in dimension 4 and degree 2.

-- Credit: @bigdegenenergy

A combination in parity form is replaced by two real matrices on the index set. The matrix A
collects the products of two even masses. The matrix B collects the products of two odd masses, so
its rows and its columns are linear dependences of the family u. Lists, functions on the space,
flats, Gram determinants and sums over rays are removed. The primitive condition is one equation
for each normal vector ν and each generic point η of the hyperplane orthogonal to ν. The signs in
this equation are signs of 4 by 4 determinants.
* H1: the inequality for a family of 5 vectors (exactly one linear dependence).
* H2: the inequality for a family of 6 or more vectors.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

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

/-- The matrix form of the inequality for a family of 5 vectors. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 5 → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i, ∑ j, B i j • u j = 0) → (∀ j, ∑ i, B i j • u i = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-- The matrix form of the inequality for a family of 6 or more vectors. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i, ∑ j, B i j • u j = 0) → (∀ j, ∑ i, B i j • u i = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-! ### Copies of the definitions of the parent -/

/-- The top product of the masses in the list l (of length n), evaluated at ξ. -/
private noncomputable def topProduct {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n) (ξ : Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (vsign u ξ f i • u (f i))

/-- The two rays on the line of u i. -/
private def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
/-- The density at η of the product of the masses in the list l on the flat F. -/
private noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

private def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

private def parityForm {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) : Prop :=
  ∀ a ∈ x, ∃ S : Finset (Fin k), Even S.card ∧ ∀ i,
    (i ∈ S → (∀ v, a.2 i (-v) = -a.2 i v) ∧ ∑ j, a.2 i (u j) • u j = 0) ∧
    (i ∉ S → ∀ v, a.2 i (-v) = a.2 i v)

private noncomputable def plainHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (ξ : Space n) (x : List (ℝ × (Fin k → Space n → ℝ))) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    topProduct u ξ (List.ofFn a.2 ++ List.ofFn b.2)).sum).sum

/-! ### Finite sums -/

lemma list_sum_comm {α β : Type*} [Fintype β] (x : List α) (G : α → β → ℝ) :
    (x.map fun a => ∑ f, G a f).sum = ∑ f, (x.map fun a => G a f).sum := by
  induction x with
  | nil => simp
  | cons a x ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_smul {α : Type*} {n : ℕ} {ι : Type} [Fintype ι] (x : List α) (G : α → ι → ℝ)
    (u : ι → Space n) (h : ∀ a ∈ x, ∑ j, G a j • u j = 0) :
    ∑ j, (x.map fun a => G a j).sum • u j = 0 := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb), add_zero]

/-! ### The matrices of a combination -/

private noncomputable def evenMat {ι : Type} (u : ι → Space 4)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (i j : ι) : ℝ :=
  (x.map fun a => a.1 * ((a.2 0 (u i) + a.2 0 (-u i)) / 2 * a.2 1 (u j))).sum

private noncomputable def oddMat {ι : Type} (u : ι → Space 4)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (i j : ι) : ℝ :=
  (x.map fun a => a.1 * ((a.2 0 (u i) - a.2 0 (-u i)) / 2 * a.2 1 (u j))).sum

lemma parity_cases {ι : Type} [Fintype ι] {u : ι → Space 4}
    {x : List (ℝ × (Fin 2 → Space 4 → ℝ))} (hx : parityForm u x) (a) (ha : a ∈ x) :
    (∀ i v, a.2 i (-v) = a.2 i v) ∨
      ((∀ i v, a.2 i (-v) = -a.2 i v) ∧ ∀ i, ∑ j, a.2 i (u j) • u j = 0) := by
  obtain ⟨S, hS, h⟩ := hx a ha
  have hall : ∀ S : Finset (Fin 2), Even S.card → S = ∅ ∨ S = Finset.univ := by decide
  have hS2 := hall S hS
  rcases hS2 with rfl | rfl
  · exact Or.inl fun i => (h i).2 (by simp)
  · exact Or.inr ⟨fun i => ((h i).1 (by simp)).1, fun i => ((h i).1 (by simp)).2⟩

lemma mat_value {ι : Type} [Fintype ι] {u : ι → Space 4}
    {x : List (ℝ × (Fin 2 → Space 4 → ℝ))} (hx : parityForm u x) (s r : ℝ)
    (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) (i j : ι) :
    (x.map fun a => a.1 * (a.2 0 (s • u i) * a.2 1 (r • u j))).sum =
      evenMat u x i j + s * r * oddMat u x i j := by
  unfold evenMat oddMat
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rcases parity_cases hx a ha with h | ⟨h, -⟩ <;> rcases hs with rfl | rfl <;>
    rcases hr with rfl | rfl <;> simp only [one_smul, neg_one_smul, h] <;> ring

lemma oddMat_row {ι : Type} [Fintype ι] {u : ι → Space 4}
    {x : List (ℝ × (Fin 2 → Space 4 → ℝ))} (hx : parityForm u x) (i : ι) :
    ∑ j, oddMat u x i j • u j = 0 := by
  unfold oddMat
  refine list_sum_smul x _ u fun a ha => ?_
  rcases parity_cases hx a ha with h | ⟨-, h⟩
  · simp [h]
  · have := congrArg (fun v => (a.1 * ((a.2 0 (u i) - a.2 0 (-u i)) / 2)) • v) (h 1)
    simp only [smul_zero, Finset.smul_sum, smul_smul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

lemma oddMat_col {ι : Type} [Fintype ι] {u : ι → Space 4}
    {x : List (ℝ × (Fin 2 → Space 4 → ℝ))} (hx : parityForm u x) (j : ι) :
    ∑ i, oddMat u x i j • u i = 0 := by
  unfold oddMat
  refine list_sum_smul x _ u fun a ha => ?_
  rcases parity_cases hx a ha with h | ⟨h', h⟩
  · simp [h]
  · have := congrArg (fun v => (a.1 * a.2 1 (u j)) • v) (h 0)
    simp only [smul_zero, Finset.smul_sum, smul_smul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h' 0 (u i)]
    congr 1
    ring

/-! ### The Hodge value -/

lemma vsign_cases {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (hξ : generic u ξ)
    (f : Fin n → ι) (h : (rows u f).det ≠ 0) (i : Fin n) :
    vsign u ξ f i = 1 ∨ vsign u ξ f i = -1 :=
  (Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hξ f i h) h)).symm

lemma hodge_eq {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4) (hξ : generic u ξ)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (hx : parityForm u x) :
    plainHodge u ξ x = matHodge u ξ (evenMat u x) (oddMat u x) := by
  have e : ∀ a b : ℝ × (Fin 2 → Space 4 → ℝ), (-1 : ℝ) ^ 2 * a.1 * b.1 *
      topProduct u ξ (List.ofFn a.2 ++ List.ofFn b.2) = ∑ f : Fin 4 → ι, |(rows u f).det| *
        (a.1 * (a.2 0 (vsign u ξ f 0 • u (f 0)) * a.2 1 (vsign u ξ f 1 • u (f 1)))) *
        (b.1 * (b.2 0 (vsign u ξ f 2 • u (f 2)) * b.2 1 (vsign u ξ f 3 • u (f 3)))) := by
    intro a b
    unfold topProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_four]
    simp [List.ofFn_succ]
    ring
  unfold plainHodge matHodge
  simp only [e, list_sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hd : (rows u f).det = 0
  · simp [hd]
  rw [← mat_value hx _ _ (vsign_cases u ξ hξ f hd 0) (vsign_cases u ξ hξ f hd 1),
    ← mat_value hx _ _ (vsign_cases u ξ hξ f hd 2) (vsign_cases u ξ hξ f hd 3)]
  simp only [List.sum_map_mul_left, List.sum_map_mul_right]
  ring

/-! ### The primitive condition -/

private noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma ray_eq {n : ℕ} {ι : Type} (u : ι → Space n) (i : ι) (b : Bool) :
    ray u (i, b) = sg b • u i := by cases b <;> simp [ray, sg]

lemma dot_comm' {n : ℕ} (a b : Space n) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma dot_smul_smul {n : ℕ} (r s : ℝ) (a b : Space n) :
    dot (r • a) (s • b) = r * s * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The linear functional dot ν. -/
private def dotL {n : ℕ} (ν : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun v := dot ν v
  map_add' v w := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma dot_self_pos {n : ℕ} {ν : Space n} (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩

lemma finrank_wall {ν : Space 4} (h : ν ≠ 0) : Module.finrank ℝ (LinearMap.ker (dotL ν)) = 3 := by
  have hs : LinearMap.range (dotL ν) = ⊤ := by
    rw [LinearMap.range_eq_top]
    refine LinearMap.surjective_of_ne_zero fun h0 => ?_
    have := LinearMap.congr_fun h0 ν
    exact (dot_self_pos h).ne' this
  have := LinearMap.finrank_range_add_finrank_ker (dotL ν)
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this
  omega

/-- Cramer rule on the wall. -/
lemma cramer_wall {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) (hν : ν ≠ 0)
    (hg : ∀ p, dot ν (u (g p)) = 0) (v : Space 4) (hv : dot ν v = 0) :
    (wallRows u g ν).det • v = ∑ p : Fin 3, ((wallRows u g ν).updateRow p.castSucc v).det • u (g p) := by
  have h := Matrix.mulVec_cramer (wallRows u g ν).transpose v
  rw [Matrix.det_transpose] at h
  have hc : ∀ p, Matrix.cramer (wallRows u g ν).transpose v p =
      ((wallRows u g ν).updateRow p v).det := fun p => by
    rw [Matrix.cramer_transpose_apply]
  have h2 : (wallRows u g ν).det • v = ((wallRows u g ν).updateRow 0 v).det • u (g 0) +
      ((wallRows u g ν).updateRow 1 v).det • u (g 1) +
      ((wallRows u g ν).updateRow 2 v).det • u (g 2) +
      ((wallRows u g ν).updateRow 3 v).det • ν := by
    rw [← h]
    ext m
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hc, Matrix.transpose_apply]
    simp [wallRows]
    ring
  have h3 : ((wallRows u g ν).updateRow 3 v).det = 0 := by
    have := congrArg (dotL ν) h2
    simp only [map_add, map_smul, smul_eq_mul] at this
    change _ * dot ν v = _ * dot ν (u (g 0)) + _ * dot ν (u (g 1)) + _ * dot ν (u (g 2)) +
      _ * dot ν ν at this
    rw [hv, hg, hg, hg] at this
    have hp := (dot_self_pos hν).ne'
    simp only [mul_zero, add_zero, zero_add] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hp
  rw [h2, h3, zero_smul, add_zero, Fin.sum_univ_three]
  rfl

lemma det_wall_sum {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) (c : Fin 3 → ℝ)
    (p : Fin 3) :
    ((wallRows u g ν).updateRow p.castSucc (∑ q, c q • u (g q))).det =
      c p * (wallRows u g ν).det := by
  have h := Matrix.det_updateRow_sum (wallRows u g ν) p.castSucc (Fin.snoc c 0 : Fin 4 → ℝ)
  have e : ∑ k, (Fin.snoc c 0 : Fin 4 → ℝ) k • (wallRows u g ν) k = ∑ q, c q • u (g q) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
    rfl
  rw [e] at h
  rw [h, Fin.snoc_castSucc, smul_eq_mul]

lemma gram_wall {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (b : Fin 3 → Bool) (ν : Space 4)
    (hν : ν ≠ 0) (hg : ∀ p, dot ν (u (g p)) = 0) :
    Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (g i, b i)) (ray u (g j, b j)))) =
      (Real.sqrt (dot ν ν))⁻¹ * |(wallRows u g ν).det| := by
  have hp := dot_self_pos hν
  have e1 : Matrix.det (Matrix.of fun i j => dot (ray u (g i, b i)) (ray u (g j, b j))) =
      Matrix.det (Matrix.of fun i j : Fin 3 => dot (u (g i)) (u (g j))) := by
    simp only [ray_eq, dot_smul_smul, Matrix.det_fin_three, Matrix.of_apply]
    have h0 := sg_sq (b 0)
    have h1 := sg_sq (b 1)
    have h2 := sg_sq (b 2)
    generalize sg (b 0) = s0 at *
    generalize sg (b 1) = s1 at *
    generalize sg (b 2) = s2 at *
    have : s0 * s0 * (s1 * s1) * (s2 * s2) = 1 := by rw [h0, h1, h2]; norm_num
    generalize dot (u (g 0)) (u (g 0)) = a00
    generalize dot (u (g 0)) (u (g 1)) = a01
    generalize dot (u (g 0)) (u (g 2)) = a02
    generalize dot (u (g 1)) (u (g 0)) = a10
    generalize dot (u (g 1)) (u (g 1)) = a11
    generalize dot (u (g 1)) (u (g 2)) = a12
    generalize dot (u (g 2)) (u (g 0)) = a20
    generalize dot (u (g 2)) (u (g 1)) = a21
    generalize dot (u (g 2)) (u (g 2)) = a22
    linear_combination (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
      a02 * a10 * a21 - a02 * a11 * a20) * this
  have e2 : (wallRows u g ν).det * (wallRows u g ν).det =
      Matrix.det (Matrix.of fun i j : Fin 3 => dot (u (g i)) (u (g j))) * dot ν ν := by
    have hm : wallRows u g ν * (wallRows u g ν).transpose =
        !![dot (u (g 0)) (u (g 0)), dot (u (g 0)) (u (g 1)), dot (u (g 0)) (u (g 2)), 0;
           dot (u (g 1)) (u (g 0)), dot (u (g 1)) (u (g 1)), dot (u (g 1)) (u (g 2)), 0;
           dot (u (g 2)) (u (g 0)), dot (u (g 2)) (u (g 1)), dot (u (g 2)) (u (g 2)), 0;
           0, 0, 0, dot ν ν] := by
      have hg' : ∀ p, dot (u (g p)) ν = 0 := fun p => by rw [dot_comm', hg p]
      ext i j
      have : (wallRows u g ν * (wallRows u g ν).transpose) i j =
          dot (wallRows u g ν i) (wallRows u g ν j) := rfl
      rw [this]
      fin_cases i <;> fin_cases j <;> first | rfl | exact hg _ | exact hg' _
    have := congrArg Matrix.det hm
    rw [Matrix.det_mul, Matrix.det_transpose] at this
    rw [this, Matrix.det_fin_three]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have e3 : Matrix.det (Matrix.of fun i j : Fin 3 => dot (u (g i)) (u (g j))) =
      (dot ν ν)⁻¹ * ((wallRows u g ν).det * (wallRows u g ν).det) := by
    rw [e2]; field_simp
  rw [e1, e3, Real.sqrt_mul (inv_nonneg.2 hp.le), Real.sqrt_inv, Real.sqrt_mul_self_eq_abs]

lemma sign_eq_sg (r : ℝ) (b : Bool) (h : 0 < sg b * r) : Real.sign r = sg b := by
  cases b
  · have : r < 0 := by simpa [sg] using h
    rw [Real.sign_of_neg this]; simp [sg]
  · have : 0 < r := by simpa [sg] using h
    rw [Real.sign_of_pos this]; simp [sg]

lemma span_wall {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (b : Fin 3 → Bool) (ν : Space 4)
    (hν : ν ≠ 0) (hg : ∀ p, dot ν (u (g p)) = 0) :
    Submodule.span ℝ (Set.range fun p => ray u (g p, b p)) = LinearMap.ker (dotL ν) ↔
      (wallRows u g ν).det ≠ 0 := by
  constructor
  · intro hs
    have hli : LinearIndependent ℝ (wallRows u g ν) := by
      refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
      intro v _
      have hp := (dot_self_pos hν).ne'
      have hv : v = (v - (dot ν v / dot ν ν) • ν) + (dot ν v / dot ν ν) • ν := by simp
      have hk : v - (dot ν v / dot ν ν) • ν ∈ LinearMap.ker (dotL ν) := by
        rw [LinearMap.mem_ker, map_sub, map_smul]
        change dot ν v - dot ν v / dot ν ν * dot ν ν = 0
        field_simp
        ring
      rw [hv]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
      rw [← hs] at hk
      refine (Submodule.span_le.2 ?_) hk
      rintro _ ⟨p, rfl⟩
      simp only [ray_eq]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.castSucc, ?_⟩)
      fin_cases p <;> rfl
    have := (Matrix.linearIndependent_rows_iff_isUnit (A := wallRows u g ν)).1 hli
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  · intro hD
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      simp only [ray_eq, SetLike.mem_coe, LinearMap.mem_ker, map_smul]
      change _ • dot ν (u (g p)) = 0
      rw [hg p, smul_zero]
    · intro v hv
      have h := cramer_wall u g ν hν hg v hv
      have hv' : v = (wallRows u g ν).det⁻¹ • ((wallRows u g ν).det • v) := by
        rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
      rw [hv', h]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)
      have : u (g p) = sg (b p) • ray u (g p, b p) := by
        rw [ray_eq, smul_smul, sg_sq, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

lemma cone_wall {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (b : Fin 3 → Bool) (ν η : Space 4)
    (hν : ν ≠ 0) (hg : ∀ p, dot ν (u (g p)) = 0) (hη : dot ν η = 0)
    (hD : (wallRows u g ν).det ≠ 0) :
    (∃ t : Fin 3 → ℝ, (∀ p, 0 < t p) ∧ η = ∑ p, t p • ray u (g p, b p)) ↔
      ∀ p : Fin 3, 0 < sg (b p) *
        (((wallRows u g ν).updateRow p.castSucc η).det * (wallRows u g ν).det) := by
  have hDD := mul_self_pos.2 hD
  constructor
  · rintro ⟨t, ht, rfl⟩ p
    have e : ∑ p, t p • ray u (g p, b p) = ∑ p, (t p * sg (b p)) • u (g p) :=
      Finset.sum_congr rfl fun p _ => by rw [ray_eq, smul_smul]
    rw [e, det_wall_sum]
    have : sg (b p) * (t p * sg (b p) * (wallRows u g ν).det * (wallRows u g ν).det) =
        t p * ((sg (b p) * sg (b p)) * ((wallRows u g ν).det * (wallRows u g ν).det)) := by ring
    rw [this, sg_sq, one_mul]
    exact mul_pos (ht p) hDD
  · intro h
    refine ⟨fun p => sg (b p) * (((wallRows u g ν).updateRow p.castSucc η).det *
      (wallRows u g ν).det) / ((wallRows u g ν).det * (wallRows u g ν).det),
      fun p => div_pos (h p) hDD, ?_⟩
    have h1 := cramer_wall u g ν hν hg η hη
    have hv' : η = (wallRows u g ν).det⁻¹ • ((wallRows u g ν).det • η) := by
      rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    conv_lhs => rw [hv', h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ray_eq, smul_smul, smul_smul]
    congr 1
    have hs := sg_sq (b p)
    field_simp
    linear_combination (-((wallRows u g ν).updateRow p.castSucc η).det) * hs

lemma upd_ne_zero {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (hν : ν ≠ 0) (hg : ∀ p, dot ν (u (g p)) = 0) (hη : dot ν η = 0)
    (hgen : ∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j})
    (hD : (wallRows u g ν).det ≠ 0) (p : Fin 3) :
    ((wallRows u g ν).updateRow p.castSucc η).det ≠ 0 := by
  intro h0
  have h1 := cramer_wall u g ν hν hg η hη
  have hv' : η = (wallRows u g ν).det⁻¹ • ((wallRows u g ν).det • η) := by
    rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [h1, Fin.sum_univ_three] at hv'
  have key : ∀ (i j : ι) (r s : ℝ), dot ν (u i) = 0 → dot ν (u j) = 0 →
      η ≠ (wallRows u g ν).det⁻¹ • (r • u i + s • u j) := by
    intro i j r s hi hj he
    refine hgen i j hi hj ?_
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  fin_cases p
  · change ((wallRows u g ν).updateRow (Fin.castSucc 0) η).det = 0 at h0
    rw [h0, zero_smul, zero_add] at hv'
    exact key _ _ _ _ (hg 1) (hg 2) hv'
  · change ((wallRows u g ν).updateRow (Fin.castSucc 1) η).det = 0 at h0
    rw [h0, zero_smul, add_zero] at hv'
    exact key _ _ _ _ (hg 0) (hg 2) hv'
  · change ((wallRows u g ν).updateRow (Fin.castSucc 2) η).det = 0 at h0
    rw [h0, zero_smul, add_zero] at hv'
    exact key _ _ _ _ (hg 0) (hg 1) hv'

open Classical in
lemma cone_sum {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (hν : ν ≠ 0) (hη : dot ν η = 0)
    (hgen : ∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j})
    (a c : ℝ) :
    ∑ b : Fin 3 → Bool, (if Submodule.span ℝ (Set.range fun p => ray u (g p, b p)) =
        LinearMap.ker (dotL ν) ∧
        ∃ t : Fin 3 → ℝ, (∀ p, 0 < t p) ∧ η = ∑ p, t p • ray u (g p, b p) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (g i, b i)) (ray u (g j, b j)))) *
        (a + sg (b 0) * sg (b 1) * c) else 0) =
    (Real.sqrt (dot ν ν))⁻¹ * (if ∀ p, dot ν (u (g p)) = 0 then
      |(wallRows u g ν).det| * (a + wallSign u g ν η 0 * wallSign u g ν η 1 * c) else 0) := by
  by_cases hg : ∀ p, dot ν (u (g p)) = 0
  swap
  · rw [if_neg hg, mul_zero]
    refine Finset.sum_eq_zero fun b _ => if_neg ?_
    rintro ⟨hs, -⟩
    refine hg fun p => ?_
    have : ray u (g p, b p) ∈ LinearMap.ker (dotL ν) := by
      rw [← hs]; exact Submodule.subset_span ⟨p, rfl⟩
    have h2 : u (g p) = sg (b p) • ray u (g p, b p) := by
      rw [ray_eq, smul_smul, sg_sq, one_smul]
    have h3 : u (g p) ∈ LinearMap.ker (dotL ν) := by
      rw [h2]; exact Submodule.smul_mem _ _ this
    exact h3
  rw [if_pos hg]
  by_cases hD : (wallRows u g ν).det = 0
  · rw [hD, abs_zero, zero_mul, mul_zero]
    refine Finset.sum_eq_zero fun b _ => if_neg ?_
    rintro ⟨hs, -⟩
    exact (span_wall u g b ν hν hg).1 hs hD
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin 3 → Bool, ∀ p : Fin 3, 0 < sg (b₀ p) *
      (((wallRows u g ν).updateRow p.castSucc η).det * (wallRows u g ν).det) := by
    refine ⟨fun p => decide (0 < ((wallRows u g ν).updateRow p.castSucc η).det *
      (wallRows u g ν).det), fun p => ?_⟩
    have hne := mul_ne_zero (upd_ne_zero u g ν η hν hg hη hgen hD p) hD
    rcases lt_or_gt_of_ne hne with h | h
    · simp [sg, not_lt.2 h.le, h]
    · simp [sg, h]
  rw [Finset.sum_eq_single b₀]
  · rw [if_pos ⟨(span_wall u g b₀ ν hν hg).2 hD, (cone_wall u g b₀ ν η hν hg hη hD).2 hb₀⟩,
      gram_wall u g b₀ ν hν hg]
    have e0 : wallSign u g ν η 0 = sg (b₀ 0) := sign_eq_sg _ _ (hb₀ 0)
    have e1 : wallSign u g ν η 1 = sg (b₀ 1) := sign_eq_sg _ _ (hb₀ 1)
    rw [e0, e1, mul_assoc]
  · intro b _ hb
    refine if_neg ?_
    rintro ⟨-, ht⟩
    have h := (cone_wall u g b ν η hν hg hη hD).1 ht
    refine hb (funext fun p => ?_)
    have e := (sign_eq_sg _ _ (h p)).symm.trans (sign_eq_sg _ _ (hb₀ p))
    revert e
    cases b p <;> cases b₀ p <;> simp [sg] <;> norm_num
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma generic_wall {ι : Type} (u : ι → Space 4) (ν η : Space 4) (hν : ν ≠ 0)
    (hgen : ∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j})
    (hne : ∃ i, dot ν (u i) = 0)
    (T : Set ι) (hT : Submodule.span ℝ (u '' T) < LinearMap.ker (dotL ν)) :
    η ∉ Submodule.span ℝ (u '' T) := by
  intro hm
  have hlt := Submodule.finrank_lt_finrank_of_lt hT
  rw [finrank_wall hν] at hlt
  obtain ⟨f, hf, hs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (u '' T)
  rw [← hs] at hm
  have hw : ∀ i, ∃ j, u j = f i ∧ dot ν (u j) = 0 := by
    intro i
    obtain ⟨j, hj, he⟩ := hf i
    exact ⟨j, he, hT.le (Submodule.subset_span ⟨j, hj, rfl⟩)⟩
  choose w hw1 hw2 using hw
  obtain ⟨i₀, hi₀⟩ := hne
  generalize Module.finrank ℝ (Submodule.span ℝ (u '' T)) = m at *
  interval_cases m
  · refine hgen i₀ i₀ hi₀ hi₀ ?_
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨i, -⟩
    exact i.elim0
  · refine hgen (w 0) (w 0) (hw2 _) (hw2 _) ?_
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨i, rfl⟩
    fin_cases i
    simp [hw1]
  · refine hgen (w 0) (w 1) (hw2 _) (hw2 _) ?_
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [hw1]

open Classical in
lemma density_three {ι : Type} [Fintype ι] (u : ι → Space 4) (F : Submodule ℝ (Space 4))
    (η : Space 4) (a : Fin 2 → Space 4 → ℝ) :
    density u F η (List.ofFn a ++ [fun _ => 1]) = ∑ f : Fin 3 → ι × Bool,
      if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin 3 → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        (a 0 (ray u (f 0)) * a 1 (ray u (f 1)))
    else 0 := by
  have hl : List.ofFn a ++ [fun _ => (1 : ℝ)] = [a 0, a 1, fun _ => 1] := by
    simp [List.ofFn_succ]
  rw [hl]
  show (∑ f : Fin 3 → ι × Bool, _) = _
  refine Finset.sum_congr rfl fun f _ => ?_
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  refine (Fin.prod_univ_three _).trans ?_
  simp

lemma wall_of_cycle {ι : Type} [Fintype ι] (u : ι → Space 4)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (hx : parityForm u x)
    (hz : cycleZero u x [fun _ => 1]) : wallZero u (evenMat u x) (oddMat u x) := by
  classical
  intro ν hν η hη hgen
  by_cases hne : ∃ i, dot ν (u i) = 0
  swap
  · unfold wallSum
    exact Finset.sum_eq_zero fun g _ => if_neg fun h => hne ⟨g 0, h 0⟩
  have h := hz (LinearMap.ker (dotL ν)) (finrank_wall hν) η hη
    (generic_wall u ν η hν hgen hne)
  have key : (x.map fun a => a.1 * density u (LinearMap.ker (dotL ν)) η
      (List.ofFn a.2 ++ [fun _ => 1])).sum =
      (Real.sqrt (dot ν ν))⁻¹ * wallSum u ν η (evenMat u x) (oddMat u x) := by
    simp only [density_three, Finset.mul_sum, list_sum_comm, wallSum]
    simp only [← cone_sum u _ ν η hν hη hgen]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ι) (fun _ => Bool)).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
    have hf : ∀ i, (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ι)
      (fun _ => Bool)).symm (g, b) i = (g i, b i) := fun i => rfl
    simp only [hf]
    split_ifs
    · rw [← mat_value hx _ _ (sg_cases (b 0)) (sg_cases (b 1)), ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [ray_eq, ray_eq]
      ring
    · simp
  rw [key] at h
  exact (mul_eq_zero.1 h).resolve_left
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (dot_self_pos hν)))

lemma core (h1 : H1) (h2 : H2) (ι : Type) [Fintype ι] (hc : 4 < Fintype.card ι)
    (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space 4) (hξ : generic u ξ)
    (x : List (ℝ × (Fin 2 → Space 4 → ℝ))) (hx : parityForm u x)
    (hz : cycleZero u x [fun _ => 1]) : 0 ≤ plainHodge u ξ x := by
  rw [hodge_eq u ξ hξ x hx]
  have hw := wall_of_cycle u x hx hz
  rcases Nat.lt_or_ge (Fintype.card ι) 6 with h | h
  · exact h1 ι (by omega) u hind hsp ξ hξ _ _ (oddMat_row hx) (oddMat_col hx) hw
  · exact h2 ι h u hind hsp ξ hξ _ _ (oddMat_row hx) (oddMat_col hx) hw

theorem main : H1 → H2 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 ι _ hc u hind hsp ξ hξ x hx hz
  exact core h1 h2 ι hc u hind hsp ξ hξ x hx hz

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
