import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The matrix form of the Hodge-Riemann inequality in dimension 4 when all members of the family
except one lie in one hyperplane.

-- Credit: @bigdegenenergy

The wall equations reduce the claim to the degree one inequality for lines in dimension 3. That
inequality follows from its planar version by an eigenvalue argument of Bochner type.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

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

/-! ### Normal vectors and walls -/

/-- The determinant with fixed first three rows, as a linear function of the last row. -/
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

/-- The normal vector of the hyperplane spanned by a, b, c. -/
private noncomputable def normal (a b c : Space 4) : Space 4 :=
  fun m => lastRow a b c fun j => if m = j then 1 else 0

lemma dot_normal (a b c x : Space 4) :
    dot (normal a b c) x = (Matrix.of ![a, b, c, x]).det := by
  have h := LinearMap.pi_apply_eq_sum_univ (lastRow a b c) x
  change _ = (lastRow a b c) x
  rw [h]
  unfold dot normal
  exact Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul, mul_comm]

lemma dot_self_pos {n : ℕ} {ν : Space n} (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩

lemma dot_zero_left {n : ℕ} (x : Space n) : dot 0 x = 0 := by simp [dot]

lemma wr_cast {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) (p : Fin 3) :
    wallRows u g ν p.castSucc = u (g p) := by
  fin_cases p <;> rfl

lemma wr_last {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    wallRows u g ν (Fin.last 3) = ν := rfl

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

/-! ### A quadratic inequality for lines in dimension 3 -/

lemma abs_type {ι : Type} [DecidableEq ι] (s : Finset ι) (t y : ι → ℝ) :
    ∀ c, (∀ i ∈ s, t i ≤ c) → ∑ i ∈ s, ∑ j ∈ s, y i * y j * |t i - t j| ≤
      2 * (∑ i ∈ s, y i) * ∑ j ∈ s, y j * (c - t j) := by
  induction s using Finset.induction_on_max_value t with
  | empty => intro c _; simp
  | insert a s ha hmax ih =>
    intro c hc
    have hca : t a ≤ c := hc a (Finset.mem_insert_self a s)
    have h := ih (t a) hmax
    set V := ∑ j ∈ s, y j * (t a - t j) with hV
    set S := ∑ i ∈ s, y i with hS
    have e1 : ∑ j ∈ s, y a * y j * |t a - t j| = y a * V := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_of_nonneg (sub_nonneg.2 (hmax j hj))]; ring
    have e2 : ∑ i ∈ s, y i * y a * |t i - t a| = y a * V := by
      rw [← e1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_sub_comm]; ring
    have e3 : ∑ j ∈ s, y j * (c - t j) = V + S * (c - t a) := by
      rw [hV, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, e3,
      e1]
    have e4 : ∑ i ∈ s, ∑ j ∈ insert a s, y i * y j * |t i - t j| =
        y a * V + ∑ i ∈ s, ∑ j ∈ s, y i * y j * |t i - t j| := by
      rw [← e2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_insert ha
    rw [e4, sub_self, abs_zero, mul_zero, zero_add]
    have hp := mul_nonneg (sub_nonneg.2 hca) (sq_nonneg (y a + S))
    nlinarith [h, hp]

lemma plane_neg {ι : Type} [Fintype ι] (ω : ι → ι → ℝ) (p q : ι → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (hω : ∀ j k, ω j k * κ = p j * q k - p k * q j) (x : ι → ℝ) (hx : ∑ j, x j * |p j| = 0) :
    ∑ j, ∑ k, |ω j k| * x j * x k ≤ 0 := by
  classical
  set y : ι → ℝ := fun j => x j * |p j| with hy
  set t : ι → ℝ := fun j => q j / p j with ht
  set z : ι → ℝ := fun j => if p j = 0 then x j * |q j| else 0 with hz
  have hterm : ∀ j k, |κ| * (|ω j k| * x j * x k) =
      y j * y k * |t j - t k| + z j * y k + y j * z k := by
    intro j k
    have h1 : |κ| * (|ω j k| * x j * x k) = |p j * q k - p k * q j| * x j * x k := by
      rw [← hω, abs_mul]; ring
    rw [h1]
    by_cases hj : p j = 0 <;> by_cases hk : p k = 0
    · simp [hy, hz, hj, hk]
    · simp [hy, hz, hj, hk, abs_mul]; ring
    · simp [hy, hz, hj, hk, abs_mul]; ring
    · have h2 : |p j * q k - p k * q j| = |p j| * |p k| * |t j - t k| := by
        rw [← abs_mul, ← abs_mul, abs_sub_comm]
        congr 1
        simp only [ht]
        field_simp
      rw [h2]
      simp [hy, hz, hj, hk]; ring
  have hsum : |κ| * ∑ j, ∑ k, |ω j k| * x j * x k =
      ∑ j, ∑ k, y j * y k * |t j - t k| + (∑ j, z j) * ∑ k, y k + (∑ j, y j) * ∑ k, z k := by
    rw [Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hterm j k
  have h0 : ∑ j, y j = 0 := hx
  have hmax : ∀ i ∈ (Finset.univ : Finset ι), t i ≤ ∑ j, |t j| := fun i _ =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have h1 := abs_type Finset.univ t y _ hmax
  rw [h0, mul_zero, zero_mul] at h1
  rw [h0, mul_zero, zero_mul, add_zero, add_zero] at hsum
  have h2 : |κ| * ∑ j, ∑ k, |ω j k| * x j * x k ≤ 0 := hsum.le.trans h1
  by_contra hc
  exact absurd (mul_pos (abs_pos.2 hκ) (not_le.1 hc)) (not_lt.2 h2)

lemma reverse_cs {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (h0 : ∀ j k, 0 ≤ W j k)
    (hs : ∀ j k, W j k = W k j) (g : ι → ℝ)
    (hneg : ∀ x : ι → ℝ, ∑ j, x j * g j = 0 → ∑ j, ∑ k, W j k * x j * x k ≤ 0) (x : ι → ℝ) :
    (∑ j, ∑ k, W j k * x j * x k) * (∑ j, ∑ k, W j k) ≤ (∑ j, ∑ k, W j k * x j) ^ 2 := by
  set P := ∑ j, ∑ k, W j k with hP
  set R := ∑ j, ∑ k, W j k * x j with hR
  set Q := ∑ j, ∑ k, W j k * x j * x k with hQ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => h0 j k
  rcases hP0.eq_or_lt with hp | hp
  · rw [← hp, mul_zero]; positivity
  have hR' : ∑ j, ∑ k, W j k * x k = R := by
    rw [hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs]
  have hG : ∑ j, g j ≠ 0 := by
    intro hG
    have := hneg (fun _ => 1) (by simpa using hG)
    simp only [mul_one] at this
    exact absurd hp (not_lt.2 this)
  set r := (∑ j, x j * g j) / ∑ j, g j with hr
  have h1 := hneg (fun j => x j - r) (by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hr, div_mul_cancel₀ _ hG, sub_self])
  have h2 : ∑ j, ∑ k, W j k * (x j - r) * (x k - r) = Q - r * R - r * R + r ^ 2 * P := by
    rw [show Q - r * R - r * R + r ^ 2 * P = Q - r * R - r * (∑ j, ∑ k, W j k * x k) + r ^ 2 * P by
      rw [hR'], hQ, hR, hP]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2] at h1
  nlinarith [mul_nonneg hp.le (neg_nonneg.2 h1), sq_nonneg (R - r * P)]

lemma spectral {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (hS : ∀ i j, S i j = S j i) (z : ι → ℝ)
    (h : ∀ (e : ι → ℝ) (l : ℝ), (∀ i, ∑ j, S i j * e j = l * e i) → ∑ i, e i ^ 2 = 1 →
      l * (∑ i, e i * z i) ^ 2 ≤ 0) : ∑ i, ∑ j, z i * S i j * z j ≤ 0 := by
  classical
  have hH : S.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hS j i]
  have I : ∀ v w : EuclideanSpace ℝ ι, inner ℝ v w = ∑ i, v i * w i := by
    intro v w
    simp [PiLp.inner_apply, mul_comm]
  set b := hH.eigenvectorBasis with hb
  have he : ∀ m i, ∑ j, S i j * b m j = hH.eigenvalues m * b m i := fun m i =>
    congrFun (hH.mulVec_eigenvectorBasis m) i
  have hn : ∀ m, ∑ i, b m i ^ 2 = 1 := by
    intro m
    have h1 : inner ℝ (b m) (b m) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m]; norm_num
    rw [I] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  let w : ι → ℝ := fun i => ∑ j, S i j * z j
  have h1 := b.sum_inner_mul_inner (WithLp.toLp 2 z) (WithLp.toLp 2 w)
  simp only [I] at h1
  have h2 : ∑ i, ∑ j, z i * S i j * z j = ∑ i, z i * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  refine (h1.symm.le).trans (Finset.sum_nonpos fun m _ => ?_)
  have h3 : ∑ i, b m i * w i = hH.eigenvalues m * ∑ i, b m i * z i := by
    simp only [w]
    rw [Finset.mul_sum]
    calc ∑ i, b m i * ∑ j, S i j * z j = ∑ i, ∑ j, b m i * (S i j * z j) := by
          simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, b m i * (S i j * z j) := Finset.sum_comm
      _ = ∑ j, (∑ i, S j i * b m i) * z j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hS i j]; ring
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [he]; ring
  have h4 : ∑ i, z i * b m i = ∑ i, b m i * z i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h5 := h (fun i => b m i) _ (he m) (hn m)
  calc (∑ i, z i * b m i) * ∑ i, b m i * w i =
      hH.eigenvalues m * (∑ i, b m i * z i) ^ 2 := by rw [h3, h4]; ring
    _ ≤ 0 := h5

lemma af {ι : Type} [Fintype ι] (T : ι → ι → ι → ℝ) (h0 : ∀ i j k, 0 ≤ T i j k)
    (hs1 : ∀ i j k, T i j k = T j i k) (hs2 : ∀ i j k, T i j k = T i k j)
    (hloc : ∀ i (x : ι → ℝ), (∑ j, ∑ k, T i j k * x j * x k) * (∑ j, ∑ k, T i j k) ≤
      (∑ j, ∑ k, T i j k * x j) ^ 2)
    (hcon : ∀ i j, i ≠ j → (∑ a, ∑ b, T i a b) ≠ 0 → (∑ a, ∑ b, T j a b) ≠ 0 → ∃ k, T i j k ≠ 0)
    (a : ι → ℝ) (ha : ∑ i, ∑ j, ∑ k, T i j k * a i = 0) :
    ∑ i, ∑ j, ∑ k, T i j k * a i * a j ≤ 0 := by
  classical
  let M : ι → ι → ℝ := fun i j => ∑ k, T i j k
  let P : ι → ℝ := fun i => ∑ j, M i j
  have hMs : ∀ i j, M i j = M j i := fun i j => Finset.sum_congr rfl fun k _ => hs1 i j k
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => Finset.sum_nonneg fun k _ => h0 i j k
  have hP0 : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => hM0 i j
  have hPM : ∀ i, P i = 0 → ∀ j, M i j = 0 := fun i hi j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM0 i j).1 hi j (Finset.mem_univ j)
  have hPT : ∀ i, P i = 0 → ∀ j k, T i j k = 0 := fun i hi j k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 i j k).1 (hPM i hi j) k (Finset.mem_univ k)
  let r : ι → ℝ := fun i => Real.sqrt (P i)
  have hr2 : ∀ i, r i * r i = P i := fun i => Real.mul_self_sqrt (hP0 i)
  have hr0 : ∀ i, P i ≠ 0 → r i ≠ 0 := fun i hi h => hi (by rw [← hr2, h, zero_mul])
  let S : Matrix ι ι ℝ := fun i j => (r i)⁻¹ * M i j * (r j)⁻¹
  have hMS : ∀ i j, M i j = r i * S i j * r j := by
    intro i j
    by_cases hi : P i = 0
    · simp only [S]; rw [hPM i hi j]; simp
    by_cases hj : P j = 0
    · simp only [S]; rw [hMs, hPM j hj i]; simp
    have := hr0 i hi
    have := hr0 j hj
    simp only [S]
    field_simp
  have hgoal : ∑ i, ∑ j, ∑ k, T i j k * a i * a j =
      ∑ i, ∑ j, (r i * a i) * S i j * (r j * a j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change M i j * a i * a j = _
    rw [hMS i j]; ring
  rw [hgoal]
  refine spectral S (fun i j => by simp only [S]; rw [hMs]; ring) (fun i => r i * a i) ?_
  intro e l he hn
  let x : ι → ℝ := fun i => (r i)⁻¹ * e i
  have h1 : ∀ i, ∑ j, M i j * x j = r i * (l * e i) := by
    intro i
    rw [← he i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [S, x]
    by_cases hi : P i = 0
    · rw [hPM i hi j]; simp
    have := hr0 i hi
    calc M i j * ((r j)⁻¹ * e j) = (r i * (r i)⁻¹) * (M i j * ((r j)⁻¹ * e j)) := by
          rw [mul_inv_cancel₀ this, one_mul]
      _ = _ := by ring
  have h2 : ∀ i, P i = 0 → l * e i = 0 := by
    intro i hi
    rw [← he i]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [S]; rw [hPM i hi j]; simp
  have h3 : ∀ i, ∑ j, ∑ k, T i j k * x j * x k ≤ (l * e i) ^ 2 := by
    intro i
    by_cases hi : P i = 0
    · have : ∑ j, ∑ k, T i j k * x j * x k = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [hPT i hi]; ring
      rw [this]; positivity
    have h := hloc i x
    have e1 : ∑ j, ∑ k, T i j k * x j = r i * (l * e i) := by
      rw [← h1 i]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [e1] at h
    change _ * P i ≤ _ at h
    have hp : 0 < P i := lt_of_le_of_ne (hP0 i) (Ne.symm hi)
    refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) hp
    rw [← hr2 i]; ring
  have h4 : ∑ i, ∑ j, ∑ k, T i j k * x j * x k = ∑ j, ∑ k, M j k * x j * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hs1 i j k, hs2 j i k]
  have h5 : ∑ j, ∑ k, M j k * x j * x k = l := by
    have : ∀ j, ∑ k, M j k * x j * x k = l * e j ^ 2 := by
      intro j
      calc ∑ k, M j k * x j * x k = x j * ∑ k, M j k * x k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = x j * (r j * (l * e j)) := by rw [h1]
        _ = l * e j ^ 2 := by
            by_cases hj : P j = 0
            · rw [h2 j hj]
              have := h2 j hj
              calc x j * (r j * 0) = (l * e j) * e j := by rw [this]; ring
                _ = _ := by ring
            · have := hr0 j hj
              simp only [x]
              field_simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hn, mul_one]
  have h6 : l ≤ l ^ 2 := by
    calc l = ∑ i, ∑ j, ∑ k, T i j k * x j * x k := by rw [h4, h5]
      _ ≤ ∑ i, (l * e i) ^ 2 := Finset.sum_le_sum fun i _ => h3 i
      _ = l ^ 2 := by simp only [mul_pow]; rw [← Finset.mul_sum, hn, mul_one]
  have h7 : ∑ i, ∑ j, M i j * (x i - x j) ^ 2 = 2 * ∑ i, P i * x i ^ 2 - 2 * l := by
    have a1 : ∑ i, ∑ j, M i j * x i ^ 2 = ∑ i, P i * x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have a2 : ∑ i, ∑ j, M i j * x j ^ 2 = ∑ i, P i * x i ^ 2 := by
      rw [← a1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hMs]
    rw [two_mul]
    nth_rewrite 1 [← a1]
    rw [← a2, ← h5]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h8 : ∀ i, P i * x i ^ 2 ≤ e i ^ 2 := by
    intro i
    by_cases hi : P i = 0
    · rw [hi, zero_mul]; positivity
    · have := hr0 i hi
      rw [← hr2 i]; simp only [x]
      refine le_of_eq ?_
      field_simp
  have h9 : ∑ i, P i * x i ^ 2 ≤ 1 := hn ▸ Finset.sum_le_sum fun i _ => h8 i
  have hnn : ∀ i j, 0 ≤ M i j * (x i - x j) ^ 2 := fun i j => mul_nonneg (hM0 i j) (sq_nonneg _)
  have h10 : 0 ≤ ∑ i, ∑ j, M i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  rcases le_or_gt l 0 with hl | hl
  · exact mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)
  have hl1 : l = 1 := by
    apply le_antisymm
    · linarith
    · nlinarith
  have h11 : ∑ i, ∑ j, M i j * (x i - x j) ^ 2 = 0 := le_antisymm (by linarith) h10
  have h12 : ∀ i j, M i j * (x i - x j) ^ 2 = 0 := fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1 h11 i
        (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h13 : ∀ i j, P i ≠ 0 → P j ≠ 0 → x i = x j := by
    intro i j hi hj
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨k, hk⟩ := hcon i j hij hi hj
    have hm : M i j ≠ 0 := fun hm =>
      hk ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 i j k).1 hm k (Finset.mem_univ k))
    have := (mul_eq_zero.1 (h12 i j)).resolve_left hm
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  have h14 : ∑ i, P i * a i = 0 := by
    rw [← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, M]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  have h15 : ∑ i, e i * (r i * a i) = 0 := by
    have : ∀ i, e i * (r i * a i) = P i * x i * a i := by
      intro i
      by_cases hi : P i = 0
      · have h := h2 i hi
        rw [hl1, one_mul] at h
        rw [h, hi]; ring
      · have := hr0 i hi
        rw [← hr2 i]; simp only [x]
        field_simp
    rw [Finset.sum_congr rfl fun i _ => this i]
    by_cases hex : ∃ i₀, P i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have : ∀ i, P i * x i * a i = x i₀ * (P i * a i) := by
        intro i
        by_cases hi : P i = 0
        · rw [hi]; ring
        · rw [h13 i i₀ hi hi₀]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, h14, mul_zero]
    · push Not at hex
      exact Finset.sum_eq_zero fun i _ => by rw [hex i]; ring
  rw [h15]; simp

lemma pluecker (a b v w x y : Space 4) :
    (Matrix.of ![a, b, v, w]).det * (Matrix.of ![a, b, x, y]).det =
      (Matrix.of ![a, b, v, x]).det * (Matrix.of ![a, b, w, y]).det -
        (Matrix.of ![a, b, w, x]).det * (Matrix.of ![a, b, v, y]).det := by
  have h : ∀ p q r s : Space 4, (Matrix.of ![p, q, r, s]).det =
      (p 0 * q 1 - p 1 * q 0) * (r 2 * s 3 - r 3 * s 2) -
      (p 0 * q 2 - p 2 * q 0) * (r 1 * s 3 - r 3 * s 1) +
      (p 0 * q 3 - p 3 * q 0) * (r 1 * s 2 - r 2 * s 1) +
      (p 1 * q 2 - p 2 * q 1) * (r 0 * s 3 - r 3 * s 0) -
      (p 1 * q 3 - p 3 * q 1) * (r 0 * s 2 - r 2 * s 0) +
      (p 2 * q 3 - p 3 * q 2) * (r 0 * s 1 - r 1 * s 0) := by
    intro p q r s
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [h, h, h, h, h, h]
  ring

/-! ### Determinants, signs and coordinates -/

/-- The linear functional dot ν. -/
private def dotL {n : ℕ} (ν : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun v := dot ν v
  map_add' v w := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma dot_add (ν v w : Space 4) : dot ν (v + w) = dot ν v + dot ν w := (dotL ν).map_add v w
lemma dot_smul (ν v : Space 4) (r : ℝ) : dot ν (r • v) = r * dot ν v := (dotL ν).map_smul r v
lemma dot_sub (ν v w : Space 4) : dot ν (v - w) = dot ν v - dot ν w := (dotL ν).map_sub v w

lemma rows4 {ι : Type} (u : ι → Space 4) (a b c d : ι) :
    rows u ![a, b, c, d] = Matrix.of ![u a, u b, u c, u d] := by
  ext i j
  fin_cases i <;> rfl

lemma det_orth (M : Matrix (Fin 4) (Fin 4) ℝ) (ν : Space 4) (hν : ν ≠ 0)
    (h : ∀ i, dot ν (M i) = 0) : M.det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨ν, hν, funext fun i => ?_⟩
  rw [Pi.zero_apply, ← h i]
  simp only [Matrix.mulVec, dotProduct, dot]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma det_proj (a b c ν x : Space 4) (hν : ν ≠ 0) (ha : dot ν a = 0) (hb : dot ν b = 0)
    (hc : dot ν c = 0) : (Matrix.of ![a, b, c, x]).det * dot ν ν =
      dot ν x * (Matrix.of ![a, b, c, ν]).det := by
  have h : (Matrix.of ![a, b, c, dot ν ν • x - dot ν x • ν]).det = 0 := by
    refine det_orth _ ν hν fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · show dot ν (dot ν ν • x - dot ν x • ν) = 0
      rw [dot_sub, dot_smul, dot_smul]; ring
  have h2 : (Matrix.of ![a, b, c, dot ν ν • x - dot ν x • ν]).det =
      dot ν ν * (Matrix.of ![a, b, c, x]).det - dot ν x * (Matrix.of ![a, b, c, ν]).det := by
    change lastRow a b c _ = dot ν ν * lastRow a b c x - dot ν x * lastRow a b c ν
    rw [map_sub, map_smul, map_smul]; rfl
  linarith

lemma sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma abs_perm (v : Fin 4 → Space 4) (σ : Equiv.Perm (Fin 4)) :
    |(Matrix.of (v ∘ σ)).det| = |(Matrix.of v).det| := by
  have : Matrix.of (v ∘ σ) = (Matrix.of v).submatrix σ id := rfl
  rw [this, Matrix.det_permute, abs_mul]
  rcases sign_real σ with h | h <;> rw [h] <;> simp

lemma vsign_perm {ι : Type} (u : ι → Space 4) (ξ : Space 4) (f : Fin 4 → ι)
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : vsign u ξ (f ∘ σ) i = vsign u ξ f (σ i) := by
  have h1 : rows u (f ∘ σ) = (rows u f).submatrix σ id := rfl
  have h2 : (rows u (f ∘ σ)).updateRow i ξ = ((rows u f).updateRow (σ i) ξ).submatrix σ id := by
    ext a b
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, σ.injective.eq_iff]
    rfl
  unfold vsign
  rw [h2, h1, Matrix.det_permute, Matrix.det_permute]
  congr 1
  rcases sign_real σ with h | h <;> rw [h] <;> ring

/-- The permutations used to reorder rows. -/
private def σa : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
private def σb : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩
private def σc : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
private def σd : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
private def σe : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

lemma vec_a {α : Type} (o j k l : α) : ![o, j, k, l] = ![k, l, o, j] ∘ σa := by
  funext i; fin_cases i <;> rfl
lemma vec_b {α : Type} (o j k l : α) : ![j, o, k, l] = ![k, l, o, j] ∘ σb := by
  funext i; fin_cases i <;> rfl
lemma vec_c {α : Type} (o j k l : α) : ![k, l, j, o] = ![k, l, o, j] ∘ σc := by
  funext i; fin_cases i <;> rfl
lemma vec_d {α : Type} (o j k l : α) : ![k, o, l, j] = ![k, l, o, j] ∘ σd := by
  funext i; fin_cases i <;> rfl
lemma vec_e {α : Type} (o j k l : α) : ![o, k, l, j] = ![k, l, o, j] ∘ σe := by
  funext i; fin_cases i <;> rfl

lemma sgn_sq (c D : ℝ) (hD : D ≠ 0) : Real.sign (c * D * D) = Real.sign c := by
  have h := mul_self_pos.2 hD
  rw [mul_assoc]
  rcases lt_trichotomy c 0 with hc | hc | hc
  · rw [Real.sign_of_neg hc, Real.sign_of_neg (mul_neg_of_neg_of_pos hc h)]
  · rw [hc, zero_mul]
  · rw [Real.sign_of_pos hc, Real.sign_of_pos (mul_pos hc h)]

lemma exists_coords (M : Matrix (Fin 4) (Fin 4) ℝ) (h : M.det ≠ 0) (ξ : Space 4) :
    ∃ c : Fin 4 → ℝ, ξ = ∑ k, c k • M k := by
  refine ⟨Matrix.vecMul ξ M⁻¹, ?_⟩
  have h1 : Matrix.vecMul (Matrix.vecMul ξ M⁻¹) M = ξ := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]
  funext m
  have h2 := congrFun h1 m
  rw [← h2]
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

/-- The signs of ξ and of its projection to the wall agree. -/
lemma sign_agree {ι : Type} (u : ι → Space 4) (ξ ν : Space 4) (g : Fin 3 → ι) (j : ι)
    (hg : ∀ p, dot ν (u (g p)) = 0) (hj : dot ν (u j) ≠ 0) (hν : ν ≠ 0)
    (hD : (rows u ![g 0, g 1, g 2, j]).det ≠ 0) (p : Fin 3) :
    vsign u ξ ![g 0, g 1, g 2, j] p.castSucc =
      wallSign u g ν (ξ - (dot ν ξ / dot ν (u j)) • u j) p.castSucc := by
  obtain ⟨c, hc⟩ := exists_coords _ hD ξ
  have hc' : ξ = c 0 • u (g 0) + c 1 • u (g 1) + c 2 • u (g 2) + c 3 • u j := by
    rw [hc, Fin.sum_univ_four]; rfl
  have h3 : dot ν ξ / dot ν (u j) = c 3 := by
    rw [div_eq_iff hj]
    conv_lhs => rw [hc']
    rw [dot_add, dot_add, dot_add, dot_smul, dot_smul, dot_smul, dot_smul, hg, hg, hg]; ring
  have hη : ξ - (dot ν ξ / dot ν (u j)) • u j = ∑ q : Fin 3, (c ∘ Fin.castSucc) q • u (g q) := by
    rw [h3]
    conv_lhs => rw [hc']
    rw [Fin.sum_univ_three, add_sub_cancel_right]; rfl
  have hD' : (wallRows u g ν).det ≠ 0 := by
    intro h0
    have h := det_proj (u (g 0)) (u (g 1)) (u (g 2)) ν (u j) hν (hg 0) (hg 1) (hg 2)
    rw [← rows4] at h
    have h0' : (Matrix.of ![u (g 0), u (g 1), u (g 2), ν]).det = 0 := h0
    rw [h0', mul_zero] at h
    exact mul_ne_zero hD (dot_self_pos hν).ne' h
  unfold wallSign vsign
  rw [hη, det_wall_sum, sgn_sq _ _ hD']
  conv_lhs => rw [hc]
  rw [Matrix.det_updateRow_sum, smul_eq_mul, sgn_sq _ _ hD]
  rfl

/-- Three independent members are part of a basis. -/
lemma ext4 {ι : Type} (u : ι → Space 4) (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ν : Space 4)
    (j a b : ι) (hj : dot ν (u j) ≠ 0) (ha : dot ν (u a) = 0) (hb : dot ν (u b) = 0)
    (hli : LinearIndependent ℝ ![u a, u b]) : ∃ d, (rows u ![j, a, b, d]).det ≠ 0 := by
  have h3 : LinearIndependent ℝ (Fin.cons (u j) ![u a, u b] : Fin 3 → Space 4) := by
    refine hli.finCons fun hm => hj ?_
    have hle : Submodule.span ℝ (Set.range ![u a, u b]) ≤ LinearMap.ker (dotL ν) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ha
      · exact hb
    exact hle hm
  have hne : Submodule.span ℝ (Set.range (Fin.cons (u j) ![u a, u b] : Fin 3 → Space 4)) ≠ ⊤ := by
    intro h
    have h1 := finrank_span_eq_card h3
    rw [h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
  have h4 := h3.finSnoc hv
  have hdet : (Matrix.of ![u j, u a, u b, v]).det ≠ 0 := by
    have h5 : LinearIndependent ℝ (Matrix.of ![u j, u a, u b, v]).row := by
      have h6 : (Matrix.of ![u j, u a, u b, v]).row =
          (Fin.snoc (Fin.cons (u j) ![u a, u b] : Fin 3 → Space 4) v : Fin 4 → Space 4) := by
        funext i
        fin_cases i <;> rfl
      rw [h6]
      exact h4
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 h5)).ne_zero
  by_contra hcon
  push Not at hcon
  have h0 : lastRow (u j) (u a) (u b) = 0 := by
    refine LinearMap.ext_on_range hsp fun d => ?_
    have := hcon d
    rw [rows4] at this
    exact this
  exact hdet (LinearMap.congr_fun h0 v)

lemma wall_apply {ι : Type} [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space 4) (hξ : generic u ξ)
    (A B : ι → ι → ℝ) (hw : wallZero u A B) (ν : Space 4) (hν : ν ≠ 0) (j : ι)
    (hj : dot ν (u j) ≠ 0) (hs : ∀ a, dot ν (u a) = 0 → ∃ b, b ≠ a ∧ dot ν (u b) = 0) :
    wallSum u ν (ξ - (dot ν ξ / dot ν (u j)) • u j) A B = 0 := by
  set c := dot ν ξ / dot ν (u j) with hc
  have main : ∀ a b, a ≠ b → dot ν (u a) = 0 → dot ν (u b) = 0 → ∀ x y : ℝ,
      ξ ≠ c • u j + x • u a + y • u b := by
    intro a b hab ha hb x y he
    obtain ⟨d, hd⟩ := ext4 u hsp ν j a b hj ha hb (hind a b hab)
    refine hξ ![j, a, b, d] 3 hd ?_
    have h1 : (rows u ![j, a, b, d]).updateRow 3 ξ = Matrix.of ![u j, u a, u b, ξ] := by
      rw [rows4]
      ext i m
      fin_cases i <;> simp [Matrix.updateRow_apply]
    rw [h1]
    change lastRow (u j) (u a) (u b) ξ = 0
    have z1 : lastRow (u j) (u a) (u b) (u j) = 0 := by
      change (Matrix.of ![u j, u a, u b, u j]).det = 0
      exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    have z2 : lastRow (u j) (u a) (u b) (u a) = 0 := by
      change (Matrix.of ![u j, u a, u b, u a]).det = 0
      exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
    have z3 : lastRow (u j) (u a) (u b) (u b) = 0 := by
      change (Matrix.of ![u j, u a, u b, u b]).det = 0
      exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
    rw [he, map_add, map_add, map_smul, map_smul, map_smul, z1, z2, z3]
    simp
  refine hw ν hν _ ?_ fun a b ha hb hm => ?_
  · rw [dot_sub, dot_smul, hc, div_mul_cancel₀ _ hj, sub_self]
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hm
  have hξe : ξ = c • u j + x • u a + y • u b := by
    rw [add_assoc, hxy]; abel
  by_cases hab : a = b
  · subst hab
    obtain ⟨b, hba, hb'⟩ := hs a ha
    refine main a b hba.symm ha hb' (x + y) 0 ?_
    rw [zero_smul, add_zero, add_smul, ← add_assoc]
    exact hξe
  · exact main a b hab ha hb x y hξe

/-! ### Sums over tuples -/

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

lemma sum4 {ι : Type} [Fintype ι] (F : (Fin 4 → ι) → ℝ) :
    ∑ g, F g = ∑ w, ∑ x, ∑ y, ∑ z, F ![w, x, y, z] := by
  let e : (ι × ι × ι × ι) ≃ (Fin 4 → ι) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma rot {ι : Type} [Fintype ι] (G : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ a, ∑ b, G a b c := by
  rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
    (s' := fun _ => Finset.univ) (by simp)]
  calc ∑ b, ∑ a, ∑ c, G a b c = ∑ b, ∑ c, ∑ a, G a b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, G a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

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

lemma pull4 {ι : Type} [Fintype ι] (o : ι) (G : ι → ι → ι → ι → ℝ)
    (h : ∀ w x y z, w ≠ o → x ≠ o → y ≠ o → z ≠ o → G w x y z = 0)
    (h1 : ∀ y z, G o o y z = 0) (h2 : ∀ x z, G o x o z = 0) (h3 : ∀ x y, G o x y o = 0)
    (h4 : ∀ w z, G w o o z = 0) (h5 : ∀ w y, G w o y o = 0) (h6 : ∀ w x, G w x o o = 0) :
    ∑ w, ∑ x, ∑ y, ∑ z, G w x y z =
      ∑ j, ∑ k, ∑ l, (G o j k l + G j o k l + G k l o j + G k l j o) := by
  classical
  have e : ∀ w x y z, G w x y z = (if w = o then G w x y z else 0) +
      (if x = o then G w x y z else 0) + (if y = o then G w x y z else 0) +
      (if z = o then G w x y z else 0) := by
    intro w x y z
    by_cases hw : w = o <;> by_cases hx : x = o <;> by_cases hy : y = o <;> by_cases hz : z = o <;>
      simp [hw, hx, hy, hz, h, h1, h2, h3, h4, h5, h6]
  have p1 : (∑ w, ∑ x, ∑ y, ∑ z, if w = o then G w x y z else 0) = ∑ j, ∑ k, ∑ l, G o j k l := by
    rw [Finset.sum_eq_single o]
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ o) hb
  have p2 : (∑ w, ∑ x, ∑ y, ∑ z, if x = o then G w x y z else 0) = ∑ j, ∑ k, ∑ l, G j o k l := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single o]
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ o) hb
  have p3 : (∑ w, ∑ x, ∑ y, ∑ z, if y = o then G w x y z else 0) = ∑ j, ∑ k, ∑ l, G k l o j := by
    rw [← rot fun k l j => G k l o j]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single o]
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (Finset.mem_univ o) hb
  have p4 : (∑ w, ∑ x, ∑ y, ∑ z, if z = o then G w x y z else 0) = ∑ j, ∑ k, ∑ l, G k l j o := by
    rw [← rot fun k l j => G k l j o]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    simp
  calc ∑ w, ∑ x, ∑ y, ∑ z, G w x y z = ∑ w, ∑ x, ∑ y, ∑ z, ((if w = o then G w x y z else 0) +
      (if x = o then G w x y z else 0) + (if y = o then G w x y z else 0) +
      (if z = o then G w x y z else 0)) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => e w x y z
    _ = _ := by simp only [Finset.sum_add_distrib, p1, p2, p3, p4]

/-! ### The wall equations -/

section
variable {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4) (o : ι) (A B : ι → ι → ℝ)

private noncomputable def TT (j k l : ι) : ℝ := |(rows u ![k, l, o, j]).det|
private noncomputable def EE (j k l : ι) : ℝ :=
  vsign u ξ ![k, l, o, j] 0 * vsign u ξ ![k, l, o, j] 1
private def aa (k : ι) : ℝ := A o k + A k o

lemma TT_eq (j k l : ι) : TT u o j k l = |(Matrix.of ![u o, u j, u k, u l]).det| := by
  unfold TT
  rw [rows4, vec_a (u o) (u j) (u k) (u l), abs_perm]

lemma TT_o (k l : ι) : TT u o o k l = 0 := by
  unfold TT
  rw [Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl, abs_zero]

lemma TT_s1 (i j k : ι) : TT u o i j k = TT u o j i k := by
  rw [TT_eq, TT_eq, vec_d (u i) (u k) (u o) (u j), abs_perm]

lemma TT_s2 (i j k : ι) : TT u o i j k = TT u o i k j := by
  rw [TT_eq, TT_eq, vec_c (u j) (u k) (u o) (u i), abs_perm]

/-- One wall that contains u o. -/
lemma star_fiber (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (hξ : generic u ξ) (hw : wallZero u A B)
    (ν₀ : Space 4) (hν₀ : ∀ j, j ≠ o → dot ν₀ (u j) = 0) (ho : dot ν₀ (u o) ≠ 0)
    (hB1 : ∀ j, B o j = 0) (hB2 : ∀ j, B j o = 0) (ν : Space 4) (hν : ν ≠ 0) (j : ι)
    (hj : dot ν (u j) ≠ 0) (hzo : dot ν (u o) = 0) (k₀ : ι) (hk₀ : k₀ ≠ o)
    (hz₀ : dot ν (u k₀) = 0) :
    ∑ k, ∑ l, (if dot ν (u k) = 0 ∧ dot ν (u l) = 0 then
      TT u o j k l * (aa o A k + A k l + EE u ξ o j k l * B k l) else 0) = 0 := by
  classical
  have h := wall_apply u hind hsp ξ hξ A B hw ν hν j hj (by
    intro a _
    by_cases ha : a = o
    · exact ⟨k₀, by rw [ha]; exact hk₀, hz₀⟩
    · exact ⟨o, Ne.symm ha, hzo⟩)
  set η := ξ - (dot ν ξ / dot ν (u j)) • u j with hη
  unfold wallSum at h
  rw [sum3] at h
  have hrow : ∀ x y z, wallRows u ![x, y, z] ν = Matrix.of ![u x, u y, u z, ν] := fun _ _ _ => rfl
  rw [pull3 o (fun x y z => if ∀ p, dot ν (u (![x, y, z] p)) = 0 then
      |(wallRows u ![x, y, z] ν).det| * (A (![x, y, z] 0) (![x, y, z] 1) +
        wallSign u ![x, y, z] ν η 0 * wallSign u ![x, y, z] ν η 1 *
          B (![x, y, z] 0) (![x, y, z] 1)) else 0)] at h
  rotate_left
  · intro x y z hx hy hz
    split_ifs with hp
    swap
    · rfl
    have : (wallRows u ![x, y, z] ν).det = 0 := by
      rw [hrow]
      refine det_orth _ (ν₀ - (dot ν ν₀ / dot ν ν) • ν) ?_ ?_
      · intro h0
        have h1 : ν₀ = (dot ν ν₀ / dot ν ν) • ν := sub_eq_zero.1 h0
        apply ho
        have : ∀ (r : ℝ) (v w : Space 4), dot (r • v) w = r * dot v w := fun r v w => by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, this, hzo, mul_zero]
      · have hd : ∀ (r : ℝ) (v w x : Space 4), dot (v - r • w) x = dot v x - r * dot w x :=
          fun r v w x => by
            simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        have hcomm : dot ν₀ ν = dot ν ν₀ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        intro i
        rw [hd]
        fin_cases i
        · show dot ν₀ (u x) - _ * dot ν (u x) = 0
          rw [hν₀ x hx, show dot ν (u x) = 0 from hp 0]; ring
        · show dot ν₀ (u y) - _ * dot ν (u y) = 0
          rw [hν₀ y hy, show dot ν (u y) = 0 from hp 1]; ring
        · show dot ν₀ (u z) - _ * dot ν (u z) = 0
          rw [hν₀ z hz, show dot ν (u z) = 0 from hp 2]; ring
        · show dot ν₀ ν - _ * dot ν ν = 0
          rw [hcomm, div_mul_cancel₀ _ (dot_self_pos hν).ne', sub_self]
    rw [this, abs_zero, zero_mul]
  · intro z
    have : (wallRows u ![o, o, z] ν).det = 0 :=
      Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
    simp [this]
  · intro z
    have : (wallRows u ![o, z, o] ν).det = 0 :=
      Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
    simp [this]
  · intro z
    have : (wallRows u ![z, o, o] ν).det = 0 :=
      Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl
    simp [this]
  have hall : ∀ x y z, (∀ p, dot ν (u (![x, y, z] p)) = 0) ↔
      (dot ν (u x) = 0 ∧ dot ν (u y) = 0 ∧ dot ν (u z) = 0) := by
    intro x y z
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h p => by fin_cases p; exacts [h.1, h.2.1, h.2.2]⟩
  have hνν := dot_self_pos hν
  have key : ∀ k l, |dot ν (u j)| * (((if ∀ p, dot ν (u (![o, k, l] p)) = 0 then
      |(wallRows u ![o, k, l] ν).det| * (A (![o, k, l] 0) (![o, k, l] 1) +
        wallSign u ![o, k, l] ν η 0 * wallSign u ![o, k, l] ν η 1 *
          B (![o, k, l] 0) (![o, k, l] 1)) else 0) +
      (if ∀ p, dot ν (u (![k, o, l] p)) = 0 then
      |(wallRows u ![k, o, l] ν).det| * (A (![k, o, l] 0) (![k, o, l] 1) +
        wallSign u ![k, o, l] ν η 0 * wallSign u ![k, o, l] ν η 1 *
          B (![k, o, l] 0) (![k, o, l] 1)) else 0) +
      (if ∀ p, dot ν (u (![k, l, o] p)) = 0 then
      |(wallRows u ![k, l, o] ν).det| * (A (![k, l, o] 0) (![k, l, o] 1) +
        wallSign u ![k, l, o] ν η 0 * wallSign u ![k, l, o] ν η 1 *
          B (![k, l, o] 0) (![k, l, o] 1)) else 0))) =
      dot ν ν * (if dot ν (u k) = 0 ∧ dot ν (u l) = 0 then
        TT u o j k l * (aa o A k + A k l + EE u ξ o j k l * B k l) else 0) := by
    intro k l
    simp only [hall, hzo, true_and, and_true]
    by_cases hkl : dot ν (u k) = 0 ∧ dot ν (u l) = 0
    swap
    · simp [hkl]
    rw [if_pos hkl, if_pos hkl, if_pos hkl, if_pos hkl]
    have d1 : |(wallRows u ![o, k, l] ν).det| = |(wallRows u ![k, l, o] ν).det| := by
      rw [hrow, hrow, vec_e (u o) ν (u k) (u l), abs_perm]
    have d2 : |(wallRows u ![k, o, l] ν).det| = |(wallRows u ![k, l, o] ν).det| := by
      rw [hrow, hrow, vec_d (u o) ν (u k) (u l), abs_perm]
    have d3 : TT u o j k l * dot ν ν = |dot ν (u j)| * |(wallRows u ![k, l, o] ν).det| := by
      have := det_proj (u k) (u l) (u o) ν (u j) hν hkl.1 hkl.2 hzo
      unfold TT
      rw [rows4, hrow, ← abs_mul, ← this, abs_mul, abs_of_pos hνν]
    rw [d1, d2]
    show |dot ν (u j)| * (|(wallRows u ![k, l, o] ν).det| * (A o k + _ * B o k) +
      |(wallRows u ![k, l, o] ν).det| * (A k o + _ * B k o) +
      |(wallRows u ![k, l, o] ν).det| * (A k l + wallSign u ![k, l, o] ν η 0 *
        wallSign u ![k, l, o] ν η 1 * B k l)) = _
    rw [hB1, hB2]
    by_cases hT : TT u o j k l = 0
    · rw [hT, zero_mul] at d3
      rw [hT]
      linear_combination (-(A o k + A k o + A k l + wallSign u ![k, l, o] ν η 0 *
        wallSign u ![k, l, o] ν η 1 * B k l)) * d3
    have hD : (rows u ![k, l, o, j]).det ≠ 0 := abs_ne_zero.1 hT
    have hp : ∀ p, dot ν (u (![k, l, o] p)) = 0 := (hall k l o).2 ⟨hkl.1, hkl.2, hzo⟩
    have s0 : vsign u ξ ![k, l, o, j] 0 = wallSign u ![k, l, o] ν η 0 :=
      sign_agree u ξ ν ![k, l, o] j hp hj hν hD 0
    have s1 : vsign u ξ ![k, l, o, j] 1 = wallSign u ![k, l, o] ν η 1 :=
      sign_agree u ξ ν ![k, l, o] j hp hj hν hD 1
    unfold EE aa
    rw [s0, s1]
    linear_combination (-(A o k + A k o + A k l + wallSign u ![k, l, o] ν η 0 *
        wallSign u ![k, l, o] ν η 1 * B k l)) * d3
  have h2 := congrArg (fun t => |dot ν (u j)| * t) h
  simp only [Finset.mul_sum, mul_zero] at h2
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => key k l] at h2
  simp only [← Finset.mul_sum] at h2
  exact (mul_eq_zero.1 h2).resolve_left hνν.ne'

lemma star (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (hξ : generic u ξ) (hw : wallZero u A B)
    (ν₀ : Space 4) (hν₀ : ∀ j, j ≠ o → dot ν₀ (u j) = 0) (ho : dot ν₀ (u o) ≠ 0)
    (hB1 : ∀ j, B o j = 0) (hB2 : ∀ j, B j o = 0) (j : ι) :
    ∑ k, ∑ l, TT u o j k l * (aa o A k + A k l + EE u ξ o j k l * B k l) = 0 := by
  classical
  let F : ι × ι → ℝ := fun p =>
    TT u o j p.1 p.2 * (aa o A p.1 + A p.1 p.2 + EE u ξ o j p.1 p.2 * B p.1 p.2)
  let K : ι × ι → Finset ι := fun p =>
    Finset.univ.filter fun i => (rows u ![p.1, p.2, o, i]).det = 0
  have e1 : ∑ k, ∑ l, TT u o j k l * (aa o A k + A k l + EE u ξ o j k l * B k l) = ∑ p, F p :=
    (Fintype.sum_prod_type F).symm
  rw [e1, ← Finset.sum_fiberwise Finset.univ K F]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hex : ∃ p, K p = s ∧ TT u o j p.1 p.2 ≠ 0
  swap
  · push Not at hex
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [F]
    rw [hex p (Finset.mem_filter.1 hp).2, zero_mul]
  obtain ⟨⟨k₀, l₀⟩, hK, hT⟩ := hex
  have hD : (rows u ![k₀, l₀, o, j]).det ≠ 0 := abs_ne_zero.1 hT
  set ν := normal (u k₀) (u l₀) (u o) with hνd
  have hdot : ∀ i, dot ν (u i) = (rows u ![k₀, l₀, o, i]).det := fun i => by
    rw [hνd, dot_normal, rows4]
  have hj : dot ν (u j) ≠ 0 := by rw [hdot]; exact hD
  have hν : ν ≠ 0 := fun h => hj (by rw [h]; exact dot_zero_left _)
  have hzk : dot ν (u k₀) = 0 := by
    rw [hdot]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
  have hzo : dot ν (u o) = 0 := by
    rw [hdot]; exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
  have hk₀ : k₀ ≠ o := by
    intro h
    apply hD
    rw [h]
    exact Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
  have hmem : ∀ i, i ∈ s ↔ dot ν (u i) = 0 := by
    intro i
    rw [← hK, hdot]
    simp [K]
  have hfib := star_fiber u ξ o A B hind hsp hξ hw ν₀ hν₀ ho hB1 hB2 ν hν j hj hzo k₀ hk₀ hzk
  rw [← Fintype.sum_prod_type (f := fun p : ι × ι => if dot ν (u p.1) = 0 ∧ dot ν (u p.2) = 0 then
    F p else 0)] at hfib
  rw [Finset.sum_filter]
  refine Eq.trans ?_ hfib
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨k, l⟩ := p
  by_cases hT' : TT u o j k l = 0
  · have : F (k, l) = 0 := by simp only [F]; rw [hT', zero_mul]
    rw [this, ite_self, ite_self]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have h' : ∀ i, (rows u ![k, l, o, i]).det = 0 → dot ν (u i) = 0 := by
      intro i hi
      rw [← hmem, ← h]
      simp [K, hi]
    exact ⟨h' k (Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl),
      h' l (Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl)⟩
  · have hpr : ∀ i, (rows u ![k, l, o, i]).det * dot ν ν =
        dot ν (u i) * (Matrix.of ![u k, u l, u o, ν]).det := fun i => by
      rw [rows4]; exact det_proj _ _ _ _ _ hν h.1 h.2 hzo
    have hW : (Matrix.of ![u k, u l, u o, ν]).det ≠ 0 := by
      intro h0
      have := hpr j
      rw [h0, mul_zero] at this
      exact mul_ne_zero (abs_ne_zero.1 hT') (dot_self_pos hν).ne' this
    ext i
    rw [hmem]
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have := hpr i
      rw [hi, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hW
    · intro hi
      have := hpr i
      rw [hi, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (dot_self_pos hν).ne'

/-- The wall that contains all members except u o. -/
lemma big_wall (hc : 6 ≤ Fintype.card ι) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (hξ : generic u ξ) (hw : wallZero u A B)
    (ν : Space 4) (hz : ∀ j, j ≠ o → dot ν (u j) = 0) (ho : dot ν (u o) ≠ 0) (hν : ν ≠ 0) :
    ∑ j, ∑ k, ∑ l, TT u o j k l * (A k l + EE u ξ o j k l * B k l) = 0 := by
  classical
  have h := wall_apply u hind hsp ξ hξ A B hw ν hν o ho (by
    intro a _
    have : ∃ b, b ∉ ({a, o} : Finset ι) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset ι) ⊆ {a, o})
      have h2 := Finset.card_le_two (a := a) (b := o)
      rw [Finset.card_univ] at h1
      omega
    obtain ⟨b, hb⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact ⟨b, hb.1, hz b hb.2⟩)
  set η := ξ - (dot ν ξ / dot ν (u o)) • u o with hη
  unfold wallSum at h
  rw [sum3, rot] at h
  have hνν := dot_self_pos hν
  have key : ∀ j k l, |dot ν (u o)| * (if ∀ p, dot ν (u (![k, l, j] p)) = 0 then
      |(wallRows u ![k, l, j] ν).det| * (A (![k, l, j] 0) (![k, l, j] 1) +
        wallSign u ![k, l, j] ν η 0 * wallSign u ![k, l, j] ν η 1 *
          B (![k, l, j] 0) (![k, l, j] 1)) else 0) =
      dot ν ν * (TT u o j k l * (A k l + EE u ξ o j k l * B k l)) := by
    intro j k l
    have hTT : TT u o j k l = |(rows u ![k, l, j, o]).det| := by
      unfold TT
      rw [rows4, rows4, vec_c (u o) (u j) (u k) (u l), abs_perm]
    split_ifs with hp
    swap
    · have : TT u o j k l = 0 := by
        by_contra hT
        apply hp
        have hD : (rows u ![k, l, j, o]).det ≠ 0 := abs_ne_zero.1 (hTT ▸ hT)
        intro p
        fin_cases p
        · refine hz k fun h => hD ?_
          rw [h]; exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
        · refine hz l fun h => hD ?_
          rw [h]; exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
        · refine hz j fun h => hD ?_
          rw [h]; exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
      rw [this]; ring
    have d3 : TT u o j k l * dot ν ν = |dot ν (u o)| * |(wallRows u ![k, l, j] ν).det| := by
      have := det_proj (u k) (u l) (u j) ν (u o) hν (hp 0) (hp 1) (hp 2)
      rw [hTT, rows4, show wallRows u ![k, l, j] ν = Matrix.of ![u k, u l, u j, ν] from rfl,
        ← abs_mul, ← this, abs_mul, abs_of_pos hνν]
    show |dot ν (u o)| * (|(wallRows u ![k, l, j] ν).det| * (A k l +
      wallSign u ![k, l, j] ν η 0 * wallSign u ![k, l, j] ν η 1 * B k l)) = _
    by_cases hT : TT u o j k l = 0
    · rw [hT, zero_mul] at d3
      rw [hT]
      linear_combination (-(A k l + wallSign u ![k, l, j] ν η 0 *
        wallSign u ![k, l, j] ν η 1 * B k l)) * d3
    have hD : (rows u ![k, l, j, o]).det ≠ 0 := abs_ne_zero.1 (hTT ▸ hT)
    have s0 : vsign u ξ ![k, l, j, o] 0 = wallSign u ![k, l, j] ν η 0 :=
      sign_agree u ξ ν ![k, l, j] o hp ho hν hD 0
    have s1 : vsign u ξ ![k, l, j, o] 1 = wallSign u ![k, l, j] ν η 1 :=
      sign_agree u ξ ν ![k, l, j] o hp ho hν hD 1
    rw [vec_c o j k l, vsign_perm] at s0 s1
    change vsign u ξ ![k, l, o, j] 0 = _ at s0
    change vsign u ξ ![k, l, o, j] 1 = _ at s1
    unfold EE
    rw [s0, s1]
    linear_combination (-(A k l + wallSign u ![k, l, j] ν η 0 *
        wallSign u ![k, l, j] ν η 1 * B k l)) * d3
  have h2 := congrArg (fun t => |dot ν (u o)| * t) h
  simp only [Finset.mul_sum, mul_zero] at h2
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => key j k l] at h2
  simp only [← Finset.mul_sum] at h2
  exact (mul_eq_zero.1 h2).resolve_left hνν.ne'

/-- The Hodge value as a sum over triples. -/
lemma hodge_triples (ν : Space 4) (hz : ∀ j, j ≠ o → dot ν (u j) = 0) (hν : ν ≠ 0)
    (hB1 : ∀ j, B o j = 0) (hB2 : ∀ j, B j o = 0) :
    matHodge u ξ A B = ∑ j, ∑ k, ∑ l,
      2 * (TT u o j k l * (aa o A j * (A k l + EE u ξ o j k l * B k l))) := by
  unfold matHodge
  have hrep : ∀ (f : Fin 4 → ι) (p q : Fin 4), p ≠ q → f p = f q → (rows u f).det = 0 :=
    fun f p q hpq h => Matrix.det_zero_of_row_eq hpq (by show u (f p) = u (f q); rw [h])
  rw [sum4, pull4 o]
  rotate_left
  · intro w x y z hw hx hy hz'
    have : (rows u ![w, x, y, z]).det = 0 := by
      refine det_orth _ ν hν fun i => ?_
      fin_cases i
      · exact hz w hw
      · exact hz x hx
      · exact hz y hy
      · exact hz z hz'
    rw [this, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 0 1 (by decide) rfl, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 0 2 (by decide) rfl, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 0 3 (by decide) rfl, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 1 2 (by decide) rfl, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 1 3 (by decide) rfl, abs_zero, zero_mul]
  · intro y z; rw [hrep _ 2 3 (by decide) rfl, abs_zero, zero_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have da : |(rows u ![o, j, k, l]).det| = TT u o j k l := by rw [TT_eq, rows4]
  have db : |(rows u ![j, o, k, l]).det| = TT u o j k l := by
    unfold TT; rw [rows4, rows4, vec_b (u o) (u j) (u k) (u l), abs_perm]
  have dc : |(rows u ![k, l, j, o]).det| = TT u o j k l := by
    unfold TT; rw [rows4, rows4, vec_c (u o) (u j) (u k) (u l), abs_perm]
  have a2 : vsign u ξ ![o, j, k, l] 2 = vsign u ξ ![k, l, o, j] 0 := by
    rw [vec_a o j k l, vsign_perm]; rfl
  have a3 : vsign u ξ ![o, j, k, l] 3 = vsign u ξ ![k, l, o, j] 1 := by
    rw [vec_a o j k l, vsign_perm]; rfl
  have b2 : vsign u ξ ![j, o, k, l] 2 = vsign u ξ ![k, l, o, j] 0 := by
    rw [vec_b o j k l, vsign_perm]; rfl
  have b3 : vsign u ξ ![j, o, k, l] 3 = vsign u ξ ![k, l, o, j] 1 := by
    rw [vec_b o j k l, vsign_perm]; rfl
  have c0 : vsign u ξ ![k, l, j, o] 0 = vsign u ξ ![k, l, o, j] 0 := by
    rw [vec_c o j k l, vsign_perm]; rfl
  have c1 : vsign u ξ ![k, l, j, o] 1 = vsign u ξ ![k, l, o, j] 1 := by
    rw [vec_c o j k l, vsign_perm]; rfl
  rw [da, db, dc, a2, a3, b2, b3, c0, c1]
  show TT u o j k l * ((A o j + _ * B o j) * (A k l + _ * B k l)) +
    TT u o j k l * ((A j o + _ * B j o) * (A k l + _ * B k l)) +
    TT u o j k l * ((A k l + _ * B k l) * (A o j + _ * B o j)) +
    TT u o j k l * ((A k l + _ * B k l) * (A j o + _ * B j o)) = _
  rw [hB1, hB2]
  unfold EE aa
  ring

lemma TT_loc (i : ι) (x : ι → ℝ) :
    (∑ j, ∑ k, TT u o i j k * x j * x k) * (∑ j, ∑ k, TT u o i j k) ≤
      (∑ j, ∑ k, TT u o i j k * x j) ^ 2 := by
  by_cases hex : ∃ d e, TT u o i d e ≠ 0
  · obtain ⟨d, e, hde⟩ := hex
    rw [TT_eq] at hde
    refine reverse_cs (TT u o i) (fun j k => abs_nonneg _) (fun j k => TT_s2 u o i j k)
      (fun j => |(Matrix.of ![u o, u i, u j, u d]).det|) (fun x hx => ?_) x
    simp only [TT_eq]
    exact plane_neg (fun j k => (Matrix.of ![u o, u i, u j, u k]).det)
      (fun j => (Matrix.of ![u o, u i, u j, u d]).det)
      (fun j => (Matrix.of ![u o, u i, u j, u e]).det) _ (abs_ne_zero.1 hde)
      (fun j k => pluecker _ _ _ _ _ _) x hx
  · push Not at hex
    simp [hex]

end

lemma core (ι : Type) [Fintype ι] (hc : 6 ≤ Fintype.card ι)
    (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤)
    (hco : ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0)
    (ξ : Space 4) (hξ : generic u ξ)
    (A B : ι → ι → ℝ) (hr : ∀ i, ∑ j, B i j • u j = 0) (hcol : ∀ j, ∑ i, B i j • u i = 0)
    (hw : wallZero u A B) : 0 ≤ matHodge u ξ A B := by
  classical
  obtain ⟨o, ν, hν, hz⟩ := hco
  have ho : dot ν (u o) ≠ 0 := by
    intro h
    have h0 : dotL ν = 0 := by
      refine LinearMap.ext_on_range hsp fun i => ?_
      by_cases hi : i = o
      · rw [hi]; exact h
      · exact hz i hi
    exact (dot_self_pos hν).ne' (LinearMap.congr_fun h0 ν)
  have dep : ∀ c : ι → ℝ, ∑ i, c i • u i = 0 → c o = 0 := by
    intro c hc
    have h := congrArg (dotL ν) hc
    rw [map_sum, map_zero, Finset.sum_eq_single o] at h
    · rw [map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right ho
    · intro b _ hb
      rw [map_smul, smul_eq_mul]
      change _ * dot ν (u b) = 0
      rw [hz b hb, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ o) hb
  have hB1 : ∀ j, B o j = 0 := fun j => dep (fun i => B i j) (hcol j)
  have hB2 : ∀ i, B i o = 0 := fun i => dep (fun j => B i j) (hr i)
  have hst := star u ξ o A B hind hsp hξ hw ν hz ho hB1 hB2
  have hbig := big_wall u ξ o A B hc hind hsp hξ hw ν hz ho hν
  have hsplit : ∀ j, ∑ k, ∑ l, TT u o j k l * (A k l + EE u ξ o j k l * B k l) =
      -∑ k, ∑ l, TT u o j k l * aa o A k := by
    intro j
    rw [eq_neg_iff_add_eq_zero, ← hst j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have ha : ∑ i, ∑ j, ∑ k, TT u o i j k * aa o A i = 0 := by
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_neg_distrib, neg_eq_zero,
      Finset.sum_comm] at hbig
    rw [← hbig]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by rw [TT_s1]
  have haf := af (TT u o) (fun i j k => abs_nonneg _) (TT_s1 u o) (TT_s2 u o) (TT_loc u o) (by
    intro i j hij hi hj
    have hio : i ≠ o := by
      rintro rfl
      exact hi (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => TT_o u _ a b)
    have hjo : j ≠ o := by
      rintro rfl
      exact hj (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => TT_o u _ a b)
    obtain ⟨d, hd⟩ := ext4 u hsp ν o i j ho (hz i hio) (hz j hjo) (hind i j hij)
    refine ⟨d, ?_⟩
    rw [TT_eq, ← rows4]
    exact abs_ne_zero.2 hd) (aa o A) ha
  rw [hodge_triples u ξ o A B ν hz hν hB1 hB2]
  have hfin : ∑ j, ∑ k, ∑ l, 2 * (TT u o j k l * (aa o A j * (A k l + EE u ξ o j k l * B k l))) =
      -2 * ∑ j, ∑ k, ∑ l, TT u o j k l * aa o A j * aa o A k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ k, ∑ l, 2 * (TT u o j k l * (aa o A j * (A k l + EE u ξ o j k l * B k l))) =
        2 * aa o A j * ∑ k, ∑ l, TT u o j k l * (A k l + EE u ξ o j k l * B k l) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = -2 * ∑ k, ∑ l, TT u o j k l * aa o A j * aa o A k := by
          rw [hsplit j]
          simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hfin]
  linarith

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro ι _ hc u hind hsp hco ξ hξ A B hr hcol hw
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.core ι hc u hind hsp hco ξ hξ A B hr hcol hw
