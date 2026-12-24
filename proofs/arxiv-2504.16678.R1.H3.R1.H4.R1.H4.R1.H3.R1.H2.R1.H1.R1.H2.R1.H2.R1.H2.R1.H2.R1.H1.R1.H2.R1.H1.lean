import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The pencil equation for a plane member and the walls that do not contain the common line L.

-- Credit: @bigdegenenergy

Fix a plane member p and a wall that contains p and does not contain L. All other members in the
wall are hyperplane members. Take the wall equation at the two points η + p and η - p and add. The
terms B p k cancel. The signs that remain depend only on the projection of η modulo L, so one number
s gives the signs for all walls and for all p. The sum over the walls is the pencil equation.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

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

/-- The area of the pair a, b in the quotient by the line L, with sign. -/
private def ar (a b : Space 3) : ℝ := a 1 * b 2 - a 2 * b 1

/-- The volume of a, b, c in the hyperplane. -/
private noncomputable def vol {β : Type} (v : β → Space 3) (i j k : β) : ℝ :=
  |(Matrix.of ![v i, v j, v k]).det|

/-- The area form of two combinations of members, in the quotient by L. -/
private noncomputable def V2 {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : ℝ :=
  ∑ j, ∑ k, |ar (v j) (v k)| * a j * b k

/-- The volume form of two combinations of members and the sum of all members. -/
private noncomputable def V3 {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, vol v i j k * a i * b j

/-- The area of two plane members. -/
private def pl {α : Type} (d t : α → ℝ) (p q : α) : ℝ := |d p * t q - d q * t p|

/-- The combination of the rows of y with the weights of d. -/
private def mix {α β : Type} [Fintype α] (d : α → ℝ) (y : α → β → ℝ) (j : β) : ℝ :=
  ∑ p, |d p| * y p j

/-- The explicit form in y. The number X is the common value of the pencil equations, and the
number e is the total area of the plane part of the class. -/
private noncomputable def explicit {α β : Type} [Fintype α] [Fintype β] (d t : α → ℝ)
    (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) : ℝ :=
  4 * e * X + ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) -
    2 / (∑ p, |d p|) * (V3 v (mix d y) (mix d y) + ∑ p, (∑ q, pl d t p q) * V2 v (mix d y) (y p))

/-- The equation that determines the number e. -/
private def balance {α β : Type} [Fintype α] [Fintype β] (d t : α → ℝ)
    (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) : Prop :=
  e * V2 v (fun _ => 1) (fun _ => 1) + V3 v (mix d y) (fun _ => 1) = (∑ p, ∑ q, pl d t p q) * X

/-- The last three coordinates. -/
private def low (x : Space 4) : Space 3 := fun i => x i.succ

/-! ### Kit -/

lemma dot_pos (ν : Space 4) (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

private noncomputable def dotL (ν : Space 4) : Space 4 →ₗ[ℝ] ℝ where
  toFun x := dot ν x
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def lastRow (a b c : Space 4) : Space 4 →ₗ[ℝ] ℝ where
  toFun v := (Matrix.of ![a, b, c, v]).det
  map_add' v w := by
    have h : ∀ v, Matrix.of ![a, b, c, v] = (Matrix.of ![a, b, c, 0]).updateRow 3 v := by
      intro v
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply]
    rw [h (v + w), h v, h w]
    exact Matrix.det_updateRow_add _ _ _ _
  map_smul' r v := by
    have h : ∀ v, Matrix.of ![a, b, c, v] = (Matrix.of ![a, b, c, 0]).updateRow 3 v := by
      intro v
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply]
    rw [h (r • v), h v]
    exact Matrix.det_updateRow_smul _ _ _ _

lemma det_ker (a b c z v : Space 4) (hd : (Matrix.of ![a, b, c, z]).det ≠ 0) (ha : dot v a = 0)
    (hb : dot v b = 0) (hc : dot v c = 0) (hz : dot v z = 0) : v = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hd ?_
  have e : ∀ w : Space 4, w ⬝ᵥ v = dot v w := fun w => dotProduct_comm w v
  funext i
  fin_cases i
  · exact (e a).trans ha
  · exact (e b).trans hb
  · exact (e c).trans hc
  · exact (e z).trans hz

/-- For three vectors orthogonal to ν, the determinant depends only on the component along ν. -/
lemma det_comp (a b c w ν : Space 4) (hν : ν ≠ 0) (ha : dot ν a = 0) (hb : dot ν b = 0)
    (hc : dot ν c = 0) :
    (Matrix.of ![a, b, c, w]).det * dot ν ν = dot ν w * (Matrix.of ![a, b, c, ν]).det := by
  have h1 : dotL ν (dot ν ν • w + (-dot ν w) • ν) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    show dot ν ν * dot ν w + -dot ν w * dot ν ν = 0
    ring
  have h0 : lastRow a b c (dot ν ν • w + (-dot ν w) • ν) = 0 := by
    by_contra hd
    exact hν (det_ker a b c _ ν hd ha hb hc h1)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  change dot ν ν * (Matrix.of ![a, b, c, w]).det + -dot ν w * (Matrix.of ![a, b, c, ν]).det = 0 at h0
  linarith

lemma sum3 {ι : Type} [Fintype ι] (F : (Fin 3 → ι) → ℝ) :
    ∑ g, F g = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma pull3 {ι : Type} [Fintype ι] (o : ι) (G : ι → ι → ι → ℝ)
    (h : ∀ x y z, x ≠ o → y ≠ o → z ≠ o → G x y z = 0) (h1 : ∀ z, G o o z = 0)
    (h2 : ∀ y, G o y o = 0) (h3 : ∀ x, G x o o = 0) :
    ∑ x, ∑ y, ∑ z, G x y z = ∑ k, ∑ l, (G o k l + G k o l + G k l o) := by
  classical
  have e : ∀ x y z, G x y z = (if x = o then G x y z else 0) + (if y = o then G x y z else 0) +
      (if z = o then G x y z else 0) := by
    intro x y z
    by_cases hx : x = o <;> by_cases hy : y = o <;> by_cases hz : z = o <;>
      simp [hx, hy, hz, h, h1, h2, h3]
  calc ∑ x, ∑ y, ∑ z, G x y z = ∑ x, ∑ y, ∑ z, ((if x = o then G x y z else 0) +
        (if y = o then G x y z else 0) + (if z = o then G x y z else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => e x y z
    _ = (∑ x, ∑ y, ∑ z, if x = o then G x y z else 0) +
        (∑ x, ∑ y, ∑ z, if y = o then G x y z else 0) +
        (∑ x, ∑ y, ∑ z, if z = o then G x y z else 0) := by simp only [Finset.sum_add_distrib]
    _ = (∑ k, ∑ l, G o k l) + (∑ k, ∑ l, G k o l) + ∑ k, ∑ l, G k l o := by
        congr 1
        · congr 1
          · rw [Finset.sum_eq_single o]
            · simp
            · intro b _ hb; simp [hb]
            · intro hb; exact absurd (Finset.mem_univ o) hb
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single o]
            · simp
            · intro b _ hb; simp [hb]
            · intro hb; exact absurd (Finset.mem_univ o) hb
        · simp
    _ = _ := by simp only [Finset.sum_add_distrib]

/-! ### Volumes modulo the line L -/

/-- The area in the last two coordinates, with sign. -/
private def a2 (a b : Space 4) : ℝ := a 2 * b 3 - a 3 * b 2

/-- The determinant of a, b, c modulo the line L. -/
private def E3 (a b c : Space 4) : ℝ := a 0 * a2 b c - b 0 * a2 a c + c 0 * a2 a b

lemma det_E3 (a b c : Space 4) : (Matrix.of ![a, b, c, ![0, 1, 0, 0]]).det = E3 a b c := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, E3, a2]
  ring

lemma dot4 (ν v : Space 4) : dot ν v = ν 0 * v 0 + ν 1 * v 1 + ν 2 * v 2 + ν 3 * v 3 := by
  simp [dot, Fin.sum_univ_four]

lemma sgn_sq (a b c : ℝ) (hc : c ≠ 0) : Real.sign (c * a * (c * b)) = Real.sign (a * b) := by
  have h : c * a * (c * b) = (c * c) * (a * b) := by ring
  have hp : 0 < c * c := mul_self_pos.2 hc
  rw [h]
  rcases lt_trichotomy (a * b) 0 with h1 | h1 | h1
  · rw [Real.sign_of_neg h1, Real.sign_of_neg (mul_neg_of_pos_of_neg hp h1)]
  · rw [h1, mul_zero]
  · rw [Real.sign_of_pos h1, Real.sign_of_pos (mul_pos hp h1)]

lemma up0 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 0 x = Matrix.of ![x, b, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up1 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 1 x = Matrix.of ![a, x, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]

/-- One term of the wall equation in the coordinates modulo L. -/
private noncomputable def term (η a b c : Space 4) (A B : ℝ) : ℝ :=
  |E3 a b c| * (A + Real.sign (E3 η b c * E3 a b c) * Real.sign (E3 a η c * E3 a b c) * B)

lemma wall_E3 {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ) (ν : Space 4)
    (hν1 : ν 1 ≠ 0) (η : Space 4) (hη : dot ν η = 0) (h : wallSum u ν η A B = 0) :
    ∑ x, ∑ y, ∑ w, (if dot ν (u x) = 0 ∧ dot ν (u y) = 0 ∧ dot ν (u w) = 0 then
      term η (u x) (u y) (u w) (A x y) (B x y) else 0) = 0 := by
  have hν : ν ≠ 0 := fun h => hν1 (by rw [h]; rfl)
  have hp := dot_pos ν hν
  have hl : dot ν ![0, 1, 0, 0] = ν 1 := by rw [dot4]; simp
  have hκ : dot ν ν / ν 1 ≠ 0 := div_ne_zero hp.ne' hν1
  have hd : ∀ a b c : Space 4, dot ν a = 0 → dot ν b = 0 → dot ν c = 0 →
      (Matrix.of ![a, b, c, ν]).det = dot ν ν / ν 1 * E3 a b c := by
    intro a b c ha hb hc
    have := det_comp a b c ![0, 1, 0, 0] ν hν ha hb hc
    rw [hl, det_E3] at this
    field_simp
    linarith
  have key : wallSum u ν η A B = |dot ν ν / ν 1| * ∑ x, ∑ y, ∑ w,
      (if dot ν (u x) = 0 ∧ dot ν (u y) = 0 ∧ dot ν (u w) = 0 then
        term η (u x) (u y) (u w) (A x y) (B x y) else 0) := by
    unfold wallSum
    rw [sum3]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    have hc : (∀ p, dot ν (u ((![x, y, w] : Fin 3 → ι) p)) = 0) ↔
        (dot ν (u x) = 0 ∧ dot ν (u y) = 0 ∧ dot ν (u w) = 0) := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
      simp
    by_cases hm : dot ν (u x) = 0 ∧ dot ν (u y) = 0 ∧ dot ν (u w) = 0
    · rw [if_pos hm, if_pos (hc.2 hm)]
      obtain ⟨m1, m2, m3⟩ := hm
      have hr : wallRows u ![x, y, w] ν = Matrix.of ![u x, u y, u w, ν] := rfl
      unfold wallSign term
      rw [hr, up0, up1, hd _ _ _ m1 m2 m3, hd _ _ _ hη m2 m3, hd _ _ _ m1 hη m3, sgn_sq _ _ _ hκ,
        sgn_sq _ _ _ hκ, abs_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [if_neg hm, if_neg fun h => hm (hc.1 h), mul_zero]
  rw [key] at h
  exact (mul_eq_zero.1 h).resolve_left (abs_ne_zero.2 hκ)

/-- The sign product of the pair k, l in the quotient by L at the point (1, s). -/
private noncomputable def sg (s : ℝ) (k l : Space 4) : ℝ :=
  Real.sign ((l 3 - s * l 2) * a2 k l) * Real.sign ((k 2 * s - k 3) * a2 k l)

lemma sign_pm (σ x : ℝ) (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ 0) :
    Real.sign (σ * x * x) = σ := by
  have hp : 0 < x * x := mul_self_pos.2 hx
  rcases hσ with rfl | rfl
  · rw [one_mul, Real.sign_of_pos hp]
  · rw [show -1 * x * x = -(x * x) by ring, Real.sign_of_neg (neg_neg_of_pos hp)]

/-- One wall that contains the plane member p and does not contain L. -/
lemma pencil_wall {ι : Type} [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (hst : standard u) (A B : ι → ι → ℝ)
    (sA : ∀ i j, A i j = A j i) (hw : wallZero u A B) (s : ℝ) (hs : ∀ j, s ≠ u j 3 / u j 2) (p : ι)
    (hp : u p 0 ≠ 0) (ν : Space 4) (hν1 : ν 1 = 1) (hνp : dot ν (u p) = 0) :
    ∑ k, ∑ l, (if dot ν (u k) = 0 ∧ dot ν (u l) = 0 then
      |a2 (u k) (u l)| * (A k l + sg s (u k) (u l) * B k l + 2 * A p k) else 0) = 0 := by
  obtain ⟨hp2, hp3⟩ := (hst p).resolve_right hp
  have hν0 : ν ≠ 0 := fun h => by rw [h] at hν1; exact zero_ne_one hν1
  have hzero : ∀ k, k ≠ p → dot ν (u k) = 0 → u k 0 = 0 := by
    intro k hk hm
    by_contra h0
    obtain ⟨h2, h3⟩ := (hst k).resolve_right h0
    rw [dot4, hν1] at hm hνp
    refine hp ((LinearIndependent.pair_iff.1 (hind k p hk)) (u p 0) (-u k 0) ?_).1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases i
    · show u p 0 * u k 0 + -u k 0 * u p 0 = 0
      ring
    · show u p 0 * u k 1 + -u k 0 * u p 1 = 0
      rw [h2, h3] at hm
      rw [hp2, hp3] at hνp
      linear_combination u p 0 * hm - u k 0 * hνp
    · show u p 0 * u k 2 + -u k 0 * u p 2 = 0
      rw [h2, hp2]; ring
    · show u p 0 * u k 3 + -u k 0 * u p 3 = 0
      rw [h3, hp3]; ring
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∑ k, ∑ l, (if dot ν (u k) = 0 ∧ dot ν (u l) = 0 then
      |u p 0| * (|a2 (u k) (u l)| * (A k l + sg s (u k) (u l) * B k l + 2 * A p k +
        σ * Real.sign ((u l 3 - s * u l 2) * a2 (u k) (u l)) * (B p k + B k p))) else 0) = 0 := by
    intro σ hσ
    let η : Space 4 := ![σ * u p 0, σ * u p 1 - (ν 2 + ν 3 * s), 1, s]
    have e0 : η 0 = σ * u p 0 := rfl
    have e1 : η 1 = σ * u p 1 - (ν 2 + ν 3 * s) := rfl
    have e2 : η 2 = 1 := rfl
    have e3 : η 3 = s := rfl
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hη : dot ν η = 0 := by
      rw [dot4, hν1, hp2, hp3] at hνp
      rw [dot4, e0, e1, e2, e3, hν1]
      linear_combination σ * hνp
    have hbad : ∀ (j : ι) (b : ℝ), 1 = b * u j 2 → s = b * u j 3 → False := by
      intro j b h1 h2
      have hj : u j 2 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact one_ne_zero h1
      apply hs j
      rw [eq_div_iff hj, h2]
      linear_combination (-u j 3) * h1
    have hgen : ∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 →
        η ∉ Submodule.span ℝ {u i, u j} := by
      intro i j hi hj hm
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hm
      have c0 : a * u i 0 + b * u j 0 = σ * u p 0 := congrFun hab 0
      have c2 : a * u i 2 + b * u j 2 = 1 := congrFun hab 2
      have c3 : a * u i 3 + b * u j 3 = s := congrFun hab 3
      by_cases hip : i = p
      · rw [hip, hp2, mul_zero, zero_add] at c2
        rw [hip, hp3, mul_zero, zero_add] at c3
        exact hbad j b c2.symm c3.symm
      by_cases hjp : j = p
      · rw [hjp, hp2, mul_zero, add_zero] at c2
        rw [hjp, hp3, mul_zero, add_zero] at c3
        exact hbad i a c2.symm c3.symm
      rw [hzero i hip hi, hzero j hjp hj, mul_zero, mul_zero, add_zero] at c0
      exact mul_ne_zero hσ0 hp c0.symm
    have h := wall_E3 u A B ν (by rw [hν1]; exact one_ne_zero) η hη (hw ν hν0 η hη hgen)
    rw [pull3 p] at h
    · refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hm : dot ν (u k) = 0 ∧ dot ν (u l) = 0
      · obtain ⟨hk, hl⟩ := hm
        rw [if_pos ⟨hk, hl⟩, if_pos ⟨hνp, hk, hl⟩, if_pos ⟨hk, hνp, hl⟩, if_pos ⟨hk, hl, hνp⟩]
        by_cases ha : a2 (u k) (u l) = 0
        · have z1 : E3 (u p) (u k) (u l) = 0 ∧ E3 (u k) (u p) (u l) = 0 ∧
              E3 (u k) (u l) (u p) = 0 := by
            by_cases hkp : k = p
            · subst hkp
              refine ⟨?_, ?_, ?_⟩ <;> · unfold E3 a2; rw [hp2, hp3]; ring
            by_cases hlp : l = p
            · subst hlp
              refine ⟨?_, ?_, ?_⟩ <;> · unfold E3 a2; rw [hp2, hp3]; ring
            have k0 := hzero k hkp hk
            have l0 := hzero l hlp hl
            unfold E3
            rw [k0, l0, ha]
            refine ⟨?_, ?_, ?_⟩ <;> ring
          unfold term
          rw [z1.1, z1.2.1, z1.2.2, ha]; simp
        have hkp : k ≠ p := by
          rintro rfl
          exact ha (by unfold a2; rw [hp2, hp3]; ring)
        have hlp : l ≠ p := by
          rintro rfl
          exact ha (by unfold a2; rw [hp2, hp3]; ring)
        have k0 := hzero k hkp hk
        have l0 := hzero l hlp hl
        set D := a2 (u k) (u l) with hD
        have f1 : E3 (u p) (u k) (u l) = u p 0 * D := by unfold E3; rw [k0, l0]; ring
        have f2 : E3 (u k) (u p) (u l) = -u p 0 * D := by unfold E3; rw [k0, l0]; ring
        have f3 : E3 (u k) (u l) (u p) = u p 0 * D := by unfold E3; rw [k0, l0]; ring
        have g1 : E3 η (u k) (u l) = σ * (u p 0 * D) := by unfold E3; rw [k0, l0, e0]; ring
        have g2 : E3 (u p) η (u l) = u p 0 * (u l 3 - s * u l 2) := by
          unfold E3 a2; rw [l0, hp2, hp3, e2, e3]; ring
        have g3 : E3 η (u p) (u l) = -u p 0 * (u l 3 - s * u l 2) := by
          unfold E3 a2; rw [l0, hp2, hp3, e2, e3]; ring
        have g4 : E3 (u k) η (u l) = σ * (-u p 0 * D) := by unfold E3; rw [k0, l0, e0]; ring
        have g5 : E3 η (u l) (u p) = u p 0 * (u l 3 - s * u l 2) := by
          unfold E3 a2; rw [l0, hp2, hp3, e2, e3]; ring
        have g6 : E3 (u k) η (u p) = u p 0 * (u k 2 * s - u k 3) := by
          unfold E3 a2; rw [k0, hp2, hp3, e2, e3]; ring
        have hn : -u p 0 ≠ 0 := neg_ne_zero.2 hp
        unfold term sg
        rw [f1, f2, f3, g1, g2, g3, g4, g5, g6, sgn_sq _ _ _ hp, sgn_sq _ _ _ hp, sgn_sq _ _ _ hn,
          sign_pm σ _ hσ (mul_ne_zero hp ha), sign_pm σ _ hσ (mul_ne_zero hn ha), abs_mul, abs_mul,
          abs_neg, sA k p]
        ring
      · rw [if_neg hm, if_neg fun h => hm ⟨h.2.1, h.2.2⟩, if_neg fun h => hm ⟨h.1, h.2.2⟩,
          if_neg fun h => hm ⟨h.1, h.2.1⟩]
        simp
    · intro x y w hx hy hz
      split_ifs with hm
      · have : E3 (u x) (u y) (u w) = 0 := by
          unfold E3
          rw [hzero x hx hm.1, hzero y hy hm.2.1, hzero w hz hm.2.2]; ring
        unfold term; rw [this]; simp
      · rfl
    · intro w
      have : E3 (u p) (u p) (u w) = 0 := by unfold E3 a2; ring
      unfold term; rw [this]; simp
    · intro w
      have : E3 (u p) (u w) (u p) = 0 := by unfold E3 a2; ring
      unfold term; rw [this]; simp
    · intro w
      have : E3 (u w) (u p) (u p) = 0 := by unfold E3 a2; ring
      unfold term; rw [this]; simp
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  have k3 : 2 * |u p 0| * ∑ k, ∑ l, (if dot ν (u k) = 0 ∧ dot ν (u l) = 0 then
      |a2 (u k) (u l)| * (A k l + sg s (u k) (u l) * B k l + 2 * A p k) else 0) = 0 := by
    have k4 := congrArg₂ (· + ·) k1 k2
    simp only [add_zero] at k4
    refine Eq.trans ?_ k4
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · ring
    · ring
  exact (mul_eq_zero.1 k3).resolve_left (mul_ne_zero two_ne_zero (abs_ne_zero.2 hp))

/-- The sum over all walls that contain p and do not contain L. -/
lemma pencil {ι : Type} [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (hst : standard u) (A B : ι → ι → ℝ)
    (sA : ∀ i j, A i j = A j i) (hw : wallZero u A B) (s : ℝ) (hs : ∀ j, s ≠ u j 3 / u j 2) (p : ι)
    (hp : u p 0 ≠ 0) :
    ∑ k, ∑ l, |a2 (u k) (u l)| * (A k l + sg s (u k) (u l) * B k l + 2 * A p k) = 0 := by
  classical
  obtain ⟨hp2, hp3⟩ := (hst p).resolve_right hp
  set F : ι × ι → ℝ := fun x =>
    |a2 (u x.1) (u x.2)| * (A x.1 x.2 + sg s (u x.1) (u x.2) * B x.1 x.2 + 2 * A p x.1) with hF
  let M : ι × ι → Space 4 := fun x => ![-(u p 1 / u p 0), 1,
    -((u x.1 1 * u x.2 3 - u x.2 1 * u x.1 3) / a2 (u x.1) (u x.2)),
    -((u x.2 1 * u x.1 2 - u x.1 1 * u x.2 2) / a2 (u x.1) (u x.2))]
  rw [← Fintype.sum_prod_type (f := F),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image M) (g := M)
      (fun x _ => Finset.mem_image_of_mem M (Finset.mem_univ x))]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 hν
  have h1 : (M x0) 1 = 1 := rfl
  have hMp : ∀ x, dot (M x) (u p) = 0 := by
    intro x
    rw [dot4, hp2, hp3]
    show -(u p 1 / u p 0) * u p 0 + 1 * u p 1 + _ * 0 + _ * 0 = 0
    field_simp
    ring
  have h := pencil_wall u hind hst A B sA hw s hs p hp (M x0) h1 (hMp x0)
  rw [← Fintype.sum_prod_type (f := fun x : ι × ι =>
    if dot (M x0) (u x.1) = 0 ∧ dot (M x0) (u x.2) = 0 then F x else 0)] at h
  rw [Finset.sum_filter]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : a2 (u x.1) (u x.2) = 0
  · have : F x = 0 := by simp only [hF]; rw [ha]; simp
    rw [this]; simp
  have z0 : ∀ j, (u j 2 ≠ 0 ∨ u j 3 ≠ 0) → u j 0 = 0 := by
    intro j hj
    refine (hst j).resolve_left fun h => ?_
    rcases hj with hj | hj
    · exact hj h.1
    · exact hj h.2
  have k0 : u x.1 0 = 0 := z0 _ (by
    by_contra hcon
    push Not at hcon
    exact ha (by unfold a2; rw [hcon.1, hcon.2]; ring))
  have l0 : u x.2 0 = 0 := z0 _ (by
    by_contra hcon
    push Not at hcon
    exact ha (by unfold a2; rw [hcon.1, hcon.2]; ring))
  have hiff : M x = M x0 ↔ (dot (M x0) (u x.1) = 0 ∧ dot (M x0) (u x.2) = 0) := by
    constructor
    · intro hM
      rw [← hM]
      constructor
      · rw [dot4, k0]
        show _ * 0 + 1 * u x.1 1 + -((u x.1 1 * u x.2 3 - u x.2 1 * u x.1 3) /
          a2 (u x.1) (u x.2)) * u x.1 2 + -((u x.2 1 * u x.1 2 - u x.1 1 * u x.2 2) /
          a2 (u x.1) (u x.2)) * u x.1 3 = 0
        field_simp
        unfold a2; ring
      · rw [dot4, l0]
        show _ * 0 + 1 * u x.2 1 + -((u x.1 1 * u x.2 3 - u x.2 1 * u x.1 3) /
          a2 (u x.1) (u x.2)) * u x.2 2 + -((u x.2 1 * u x.1 2 - u x.1 1 * u x.2 2) /
          a2 (u x.1) (u x.2)) * u x.2 3 = 0
        field_simp
        unfold a2; ring
    · rintro ⟨m1, m2⟩
      rw [dot4, k0, h1] at m1
      rw [dot4, l0, h1] at m2
      have r2 : (M x) 2 = (M x0) 2 := by
        show -((u x.1 1 * u x.2 3 - u x.2 1 * u x.1 3) / a2 (u x.1) (u x.2)) = _
        rw [← neg_div, div_eq_iff ha]
        unfold a2
        linear_combination u x.1 3 * m2 - u x.2 3 * m1
      have r3 : (M x) 3 = (M x0) 3 := by
        show -((u x.2 1 * u x.1 2 - u x.1 1 * u x.2 2) / a2 (u x.1) (u x.2)) = _
        rw [← neg_div, div_eq_iff ha]
        unfold a2
        linear_combination u x.2 2 * m1 - u x.1 2 * m2
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact r2
      · exact r3
  simp only [hiff]

lemma sum_sub {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (g : ι → ℝ)
    (h : ∀ i, ¬ P i → g i = 0) : ∑ i : {i // P i}, g i = ∑ i, g i := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · exact (h i hi).symm

open Classical in
lemma V2_all {ι : Type} [Fintype ι] (u : ι → Space 4) (hst : standard u) (a : ι → ℝ) :
    V2 (fun j : {i // u i 0 = 0} => low (u j)) (fun j => a j) (fun _ => 1) =
      ∑ k, ∑ l, |a2 (u k) (u l)| * a k := by
  have hr : ∀ k l, |ar (low (u k)) (low (u l))| = |a2 (u k) (u l)| := fun k l => rfl
  have z : ∀ k, ¬ u k 0 = 0 → ∀ l, a2 (u k) (u l) = 0 ∧ a2 (u l) (u k) = 0 := by
    intro k hk l
    obtain ⟨h2, h3⟩ := (hst k).resolve_right hk
    unfold a2; rw [h2, h3]; constructor <;> ring
  unfold V2
  simp only [hr, mul_one]
  rw [← sum_sub (fun i => u i 0 = 0) (fun k => ∑ l, |a2 (u k) (u l)| * a k)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact sum_sub (fun i => u i 0 = 0) (fun l => |a2 (u k) (u l)| * a k)
      fun l hl => by rw [(z l hl k).2]; simp
  · intro k hk
    exact Finset.sum_eq_zero fun l _ => by rw [(z k hk l).1]; simp

open Classical in
lemma pencil_const {ι : Type} [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (hst : standard u) (A B : ι → ι → ℝ)
    (sA : ∀ i j, A i j = A j i) (hw : wallZero u A B) (p q : {i // u i 0 ≠ 0}) :
    V2 (fun j : {i // u i 0 = 0} => low (u j)) (fun j => 2 * A p j) (fun _ => 1) =
      V2 (fun j : {i // u i 0 = 0} => low (u j)) (fun j => 2 * A q j) (fun _ => 1) := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun j => u j 3 / u j 2)
  have hs' : ∀ j, s ≠ u j 3 / u j 2 := fun j h =>
    hs (Finset.mem_image.2 ⟨j, Finset.mem_univ j, h.symm⟩)
  have e : ∀ r : {i // u i 0 ≠ 0}, ∑ k, ∑ l, |a2 (u k) (u l)| * (2 * A r k) =
      -∑ k, ∑ l, |a2 (u k) (u l)| * (A k l + sg s (u k) (u l) * B k l) := by
    intro r
    have h := pencil u hind hst A B sA hw s hs' r r.2
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ h
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [V2_all u hst fun j => 2 * A p j, V2_all u hst fun j => 2 * A q j, e, e]

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro ι _ u hind _ hst A B sA _ _ _ hw p q
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.pencil_const u hind hst A B sA hw p q
