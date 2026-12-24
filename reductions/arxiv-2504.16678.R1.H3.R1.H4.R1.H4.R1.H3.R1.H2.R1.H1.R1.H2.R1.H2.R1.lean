import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The matrix form of the Hodge-Riemann inequality for 6 or more vectors in dimension 4.

-- Credit: @bigdegenenergy

The uniform case (all quadruples of distinct members are independent) is proved here: the wall
equations force the class to be zero. Two cases remain.
* H1: all members except one lie in one hyperplane.
* H2: no hyperplane contains all members except one, and some quadruple of distinct members is
  linearly dependent.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

/-- All members of the family except one lie in one hyperplane. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i, ∑ j, B i j • u j = 0) → (∀ j, ∑ i, B i j • u i = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-- No hyperplane contains all members except one, and four distinct members are dependent. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (¬ ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    (∃ f : Fin 4 → ι, Function.Injective f ∧ (rows u f).det = 0) →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i, ∑ j, B i j • u j = 0) → (∀ j, ∑ i, B i j • u i = 0) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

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

lemma wallSign_eq {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) (c : Fin 3 → ℝ)
    (p : Fin 3) (hD : (wallRows u g ν).det ≠ 0) (hc : c p = 1 ∨ c p = -1) :
    wallSign u g ν (∑ q, c q • u (g q)) p.castSucc = c p := by
  unfold wallSign
  rw [det_wall_sum]
  have h := mul_self_pos.2 hD
  rcases hc with h1 | h1 <;> rw [h1]
  · rw [one_mul]; exact Real.sign_of_pos h
  · exact Real.sign_of_neg (by linarith)

/-- A permutation of the first three rows. -/
private def lift (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.lastCases (Fin.last 3) fun p => (σ p).castSucc
  invFun := Fin.lastCases (Fin.last 3) fun p => (σ.symm p).castSucc
  left_inv i := by
    refine Fin.lastCases ?_ (fun p => ?_) i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  right_inv i := by
    refine Fin.lastCases ?_ (fun p => ?_) i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Equiv.apply_symm_apply]

lemma sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma det_lift {ι : Type} (u : ι → Space 4) (e : Fin 3 → ι) (ν : Space 4)
    (σ : Equiv.Perm (Fin 3)) :
    |(wallRows u (e ∘ σ) ν).det| = |(wallRows u e ν).det| := by
  have h : wallRows u (e ∘ σ) ν = (wallRows u e ν).submatrix (lift σ) id := by
    ext i j
    refine Fin.lastCases ?_ (fun p => ?_) i
    · have : lift σ (Fin.last 3) = Fin.last 3 :=
        Fin.lastCases_last (motive := fun _ => Fin 4)
      rw [Matrix.submatrix_apply, this, wr_last, wr_last]; rfl
    · have : lift σ p.castSucc = (σ p).castSucc :=
        Fin.lastCases_castSucc (motive := fun _ => Fin 4) p
      rw [Matrix.submatrix_apply, this, wr_cast, wr_cast]; rfl
  rw [h, Matrix.det_permute, abs_mul]
  rcases sign_real (lift σ) with h | h <;> rw [h] <;> simp

lemma perm_sum (F : Fin 3 → Fin 3 → ℝ) : ∑ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) =
    F 0 1 + F 1 0 + F 0 2 + F 2 0 + F 1 2 + F 2 1 := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  show F 0 1 + (F 1 0 + (F 2 1 + (F 0 2 + (F 1 2 + F 2 0)))) = _
  ring

/-- The wall sum on a wall that contains exactly three members. -/
lemma wall_three {ι : Type} [Fintype ι] (u : ι → Space 4) (e : Fin 3 → ι)
    (he : Function.Injective e) (ν : Space 4) (h0 : ∀ p, dot ν (u (e p)) = 0)
    (hD : (wallRows u e ν).det ≠ 0) (hcl : ∀ l, dot ν (u l) = 0 → ∃ p, e p = l)
    (s : Fin 3 → ℝ) (hs : ∀ p, s p = 1 ∨ s p = -1) (A B : ι → ι → ℝ) :
    wallSum u ν (∑ q, s q • u (e q)) A B = |(wallRows u e ν).det| *
      ∑ σ : Equiv.Perm (Fin 3), (fun a b => A (e a) (e b) + s a * s b * B (e a) (e b))
        (σ 0) (σ 1) := by
  classical
  unfold wallSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin 3) => e ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _ τ _ h
    exact Equiv.ext fun p => he (congrFun h p)
  · intro σ _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro g _ hg
    split_ifs with hz
    swap
    · rfl
    choose h hh using fun p => hcl _ (hz p)
    by_cases hi : Function.Injective h
    · exact absurd ⟨Equiv.ofBijective h (Finite.injective_iff_bijective.1 hi),
        Finset.mem_coe.2 (Finset.mem_univ _), funext hh⟩ hg
    · have : ∃ p q, h p = h q ∧ p ≠ q := by
        unfold Function.Injective at hi
        push Not at hi
        exact hi
      obtain ⟨p, q, hpq, hne⟩ := this
      have hd : (wallRows u g ν).det = 0 := by
        refine Matrix.det_zero_of_row_eq (i := p.castSucc) (j := q.castSucc)
          (fun h => hne (Fin.castSucc_injective _ h)) ?_
        rw [wr_cast, wr_cast, ← hh p, ← hh q, hpq]
      rw [hd, abs_zero, zero_mul]
  · intro σ _
    have hD' : (wallRows u (e ∘ σ) ν).det ≠ 0 := by
      rw [← abs_ne_zero, det_lift, abs_ne_zero]; exact hD
    have hη : ∑ q, s q • u (e q) = ∑ q, (s ∘ σ) q • u ((e ∘ σ) q) :=
      (Equiv.sum_comp σ fun q => s q • u (e q)).symm
    have e0 := wallSign_eq u (e ∘ σ) ν (s ∘ σ) 0 hD' (hs _)
    have e1 := wallSign_eq u (e ∘ σ) ν (s ∘ σ) 1 hD' (hs _)
    rw [← hη] at e0 e1
    change wallSign u (e ∘ σ) ν _ 0 = _ at e0
    change wallSign u (e ∘ σ) ν _ 1 = _ at e1
    show _ = if ∀ p, dot ν (u ((e ∘ σ) p)) = 0 then _ else _
    rw [if_pos (show ∀ p, dot ν (u ((e ∘ σ) p)) = 0 from fun p => h0 (σ p)), e0, e1, det_lift]
    rfl

lemma eta_generic {ι : Type} (u : ι → Space 4) (e : Fin 3 → ι) (ν : Space 4)
    (hD : (wallRows u e ν).det ≠ 0) (s : Fin 3 → ℝ) (hs : ∀ p, s p = 1 ∨ s p = -1) (p q : Fin 3) :
    ∑ q, s q • u (e q) ∉ Submodule.span ℝ {u (e p), u (e q)} := by
  intro hm
  obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ q :=
    (show ∀ p q : Fin 3, ∃ r : Fin 3, r ≠ p ∧ r ≠ q by decide) p q
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hm
  have key : ∀ t : Fin 3, r ≠ t → ((wallRows u e ν).updateRow r.castSucc (u (e t))).det = 0 := by
    intro t ht
    have hne : r.castSucc ≠ t.castSucc := fun h => ht (Fin.castSucc_injective _ h)
    refine Matrix.det_zero_of_row_eq hne ?_
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm, wr_cast]
  have h1 := det_wall_sum u e ν s r
  rw [← hab, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    key p hrp, key q hrq] at h1
  have hs0 : s r ≠ 0 := by rcases hs r with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero hs0 hD (by rw [← h1]; simp)

/-- The wall equations of a triple in a uniform family. -/
lemma triangle {ι : Type} [Fintype ι] (hc : 6 ≤ Fintype.card ι) (u : ι → Space 4)
    (hun : ∀ f : Fin 4 → ι, Function.Injective f → (rows u f).det ≠ 0) (A B : ι → ι → ℝ)
    (hw : wallZero u A B) (e : Fin 3 → ι) (he : Function.Injective e) :
    (A (e 0) (e 1) + A (e 1) (e 0)) + (A (e 0) (e 2) + A (e 2) (e 0)) +
      (A (e 1) (e 2) + A (e 2) (e 1)) = 0 ∧ B (e 0) (e 1) + B (e 1) (e 0) = 0 := by
  classical
  have hsn : ∀ l, (∀ p, e p ≠ l) →
      dot (normal (u (e 0)) (u (e 1)) (u (e 2))) (u l) ≠ 0 := by
    intro l hl
    rw [dot_normal]
    have h := hun ![e 0, e 1, e 2, l] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢
      all_goals first
        | exact absurd (he hab) (by decide)
        | exact absurd hab (hl _)
        | exact absurd hab.symm (hl _))
    have h2 : rows u ![e 0, e 1, e 2, l] = Matrix.of ![u (e 0), u (e 1), u (e 2), u l] := by
      ext i j
      fin_cases i <;> rfl
    rwa [h2] at h
  set ν := normal (u (e 0)) (u (e 1)) (u (e 2)) with hν
  obtain ⟨l, hl⟩ : ∃ l, ∀ p, e p ≠ l := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective e hcon
    rw [Fintype.card_fin] at this
    omega
  have hν0 : ν ≠ 0 := by
    intro h
    exact hsn l hl (by rw [h]; exact dot_zero_left _)
  have hD : (wallRows u e ν).det ≠ 0 := by
    have : (wallRows u e ν).det = dot ν ν := by
      rw [hν, dot_normal]; rfl
    rw [this]
    exact (dot_self_pos hν0).ne'
  have h0 : ∀ p, dot ν (u (e p)) = 0 := by
    intro p
    rw [hν, dot_normal]
    fin_cases p
    · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
    · exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
  have hcl : ∀ l, dot ν (u l) = 0 → ∃ p, e p = l := by
    intro l hl
    by_contra hcon
    push Not at hcon
    exact hsn l hcon hl
  have key : ∀ s : Fin 3 → ℝ, (∀ p, s p = 1 ∨ s p = -1) →
      (A (e 0) (e 1) + s 0 * s 1 * B (e 0) (e 1)) + (A (e 1) (e 0) + s 1 * s 0 * B (e 1) (e 0)) +
      (A (e 0) (e 2) + s 0 * s 2 * B (e 0) (e 2)) + (A (e 2) (e 0) + s 2 * s 0 * B (e 2) (e 0)) +
      (A (e 1) (e 2) + s 1 * s 2 * B (e 1) (e 2)) +
        (A (e 2) (e 1) + s 2 * s 1 * B (e 2) (e 1)) = 0 := by
    intro s hs
    have h := hw ν hν0 (∑ q, s q • u (e q)) (by
      have : ∀ v w : Space 4, dot ν (v + w) = dot ν v + dot ν w := fun v w => by
        simp [dot, mul_add, Finset.sum_add_distrib]
      have h2 : ∀ (r : ℝ) (v : Space 4), dot ν (r • v) = r * dot ν v := fun r v => by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Fin.sum_univ_three, this, this, h2, h2, h2, h0, h0, h0]; ring) (by
      intro i j hi hj
      obtain ⟨p, rfl⟩ := hcl i hi
      obtain ⟨q, rfl⟩ := hcl j hj
      exact eta_generic u e ν hD s hs p q)
    rw [wall_three u e he ν h0 hD hcl s hs] at h
    have h' := (mul_eq_zero.1 h).resolve_left (abs_ne_zero.2 hD)
    exact (perm_sum fun a b => A (e a) (e b) + s a * s b * B (e a) (e b)).symm.trans h'
  have k1 := key ![1, 1, 1] (by intro p; fin_cases p <;> simp)
  have k2 := key ![1, 1, -1] (by intro p; fin_cases p <;> simp)
  have k3 := key ![1, -1, 1] (by intro p; fin_cases p <;> simp)
  have k4 := key ![-1, 1, 1] (by intro p; fin_cases p <;> simp)
  simp at k1 k2 k3 k4
  constructor <;> linarith

lemma exists_new {ι : Type} [Fintype ι] (l : List ι) (h : l.length < Fintype.card ι) :
    ∃ x, x ∉ l := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ : Finset ι) ⊆ l.toFinset := fun x _ => List.mem_toFinset.2 (hcon x)
  have := (Finset.card_le_card h1).trans (List.toFinset_card_le l)
  rw [Finset.card_univ] at this
  omega

lemma vec3_inj {ι : Type} {i j k : ι} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- In a uniform family the symmetric parts of A and B are zero off the diagonal. -/
lemma uniform_zero {ι : Type} [Fintype ι] (hc : 6 ≤ Fintype.card ι) (u : ι → Space 4)
    (hun : ∀ f : Fin 4 → ι, Function.Injective f → (rows u f).det ≠ 0) (A B : ι → ι → ℝ)
    (hw : wallZero u A B) (i j : ι) (hij : i ≠ j) :
    A i j + A j i = 0 ∧ B i j + B j i = 0 := by
  have T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (A i j + A j i) + (A i k + A k i) + (A j k + A k j) = 0 ∧ B i j + B j i = 0 :=
    fun i j k h1 h2 h3 => triangle hc u hun A B hw ![i, j, k] (vec3_inj h1 h2 h3)
  obtain ⟨k, hk⟩ := exists_new [i, j] (by simp; omega)
  obtain ⟨l, hl⟩ := exists_new [i, j, k] (by simp; omega)
  obtain ⟨m, hm⟩ := exists_new [i, j, k, l] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk hl hm
  obtain ⟨ki, kj⟩ := hk
  obtain ⟨li, lj, lk⟩ := hl
  obtain ⟨mi, mj, mk, ml⟩ := hm
  refine ⟨?_, (T i j k hij (Ne.symm ki) (Ne.symm kj)).2⟩
  have t1 := (T i j k hij (Ne.symm ki) (Ne.symm kj)).1
  have t2 := (T i j l hij (Ne.symm li) (Ne.symm lj)).1
  have t3 := (T i j m hij (Ne.symm mi) (Ne.symm mj)).1
  have t4 := (T i k l (Ne.symm ki) (Ne.symm li) (Ne.symm lk)).1
  have t5 := (T i k m (Ne.symm ki) (Ne.symm mi) (Ne.symm mk)).1
  have t6 := (T i l m (Ne.symm li) (Ne.symm mi) (Ne.symm ml)).1
  have t7 := (T j k l (Ne.symm kj) (Ne.symm lj) (Ne.symm lk)).1
  have t8 := (T j k m (Ne.symm kj) (Ne.symm mj) (Ne.symm mk)).1
  have t9 := (T j l m (Ne.symm lj) (Ne.symm mj) (Ne.symm ml)).1
  have t10 := (T k l m (Ne.symm lk) (Ne.symm mk) (Ne.symm ml)).1
  linarith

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

lemma uniform_hodge {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4) (A B : ι → ι → ℝ)
    (h : ∀ i j, i ≠ j → A i j + A j i = 0 ∧ B i j + B j i = 0) : matHodge u ξ A B = 0 := by
  classical
  unfold matHodge
  set t : (Fin 4 → ι) → ℝ := fun f => |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3))) with ht
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have h1 : ∑ f, t (f ∘ σ) = ∑ f, t f :=
    Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl ι)) t
  have h2 : ∀ f, t f + t (f ∘ σ) = 0 := by
    intro f
    have hd : |(rows u (f ∘ σ)).det| = |(rows u f).det| := by
      have : rows u (f ∘ σ) = (rows u f).submatrix σ id := rfl
      rw [this, Matrix.det_permute, abs_mul]
      rcases sign_real σ with h | h <;> rw [h] <;> simp
    have s0 : σ 0 = 1 := by decide
    have s1 : σ 1 = 0 := by decide
    have s2 : σ 2 = 2 := by decide
    have s3 : σ 3 = 3 := by decide
    simp only [ht, hd, vsign_perm, Function.comp_apply, s0, s1, s2, s3]
    by_cases hf : f 0 = f 1
    · have : (rows u f).det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
        (by show u (f 0) = u (f 1); rw [hf])
      rw [this]; simp
    · obtain ⟨ha, hb⟩ := h _ _ hf
      linear_combination |(rows u f).det| *
        (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3)) *
        (ha + vsign u ξ f 0 * vsign u ξ f 1 * hb)
  have h3 : ∑ f, (t f + t (f ∘ σ)) = 0 := Finset.sum_eq_zero fun f _ => h2 f
  rw [Finset.sum_add_distrib, h1] at h3
  linarith

lemma core (h1 : H1) (h2 : H2) (ι : Type) [Fintype ι] (hc : 6 ≤ Fintype.card ι)
    (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (ξ : Space 4) (hξ : generic u ξ)
    (A B : ι → ι → ℝ) (hr : ∀ i, ∑ j, B i j • u j = 0) (hcol : ∀ j, ∑ i, B i j • u i = 0)
    (hw : wallZero u A B) : 0 ≤ matHodge u ξ A B := by
  by_cases ho : ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0
  · exact h1 ι hc u hind hsp ho ξ hξ A B hr hcol hw
  by_cases hf : ∃ f : Fin 4 → ι, Function.Injective f ∧ (rows u f).det = 0
  · exact h2 ι hc u hind hsp ho hf ξ hξ A B hr hcol hw
  push Not at hf
  exact (uniform_hodge u ξ A B fun i j hij => uniform_zero hc u hf A B hw i j hij).ge

theorem main : H1 → H2 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 ι _ hc u hind hsp ξ hξ A B hr hcol hw
  exact core h1 h2 ι hc u hind hsp ξ hξ A B hr hcol hw

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
