import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The Hodge-Riemann inequality in dimension 4 when the members are not covered by a plane and a
hyperplane: even classes in scalar form, and classes with an odd part outside the thin walls.

-- Credit: @bigdegenenergy

* H1 (even classes, B = 0): the wall equations are summed over all hyperplanes. The result is one
  scalar equation for each vector z. The Hodge value has no signs. So the statement contains no
  generic point, no wall and no sign.
* H2 (B is not zero): the rows of B are linear dependences and the equations of the thin walls
  remove B on every pair in a thin wall. So B is nonzero at a pair of different members that is in
  no thin wall.
Neither case is proved here. Both are still instances of Conjecture 1.8 in degree 2.
-/

namespace OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

/-- The hyperplane orthogonal to ν is spanned by the members e 0, e 1, e 2, and it contains no
other member. -/
private def thinWall {ι : Type} (u : ι → Space 4) (e : Fin 3 → ι) (ν : Space 4) : Prop :=
  (wallRows u e ν).det ≠ 0 ∧ (∀ p, dot ν (u (e p)) = 0) ∧ ∀ l, dot ν (u l) = 0 → ∃ p, e p = l

/-- The equations of the thin walls have a nonzero solution. -/
private def flexible {ι : Type} (u : ι → Space 4) : Prop :=
  ∃ C : ι → ι → ℝ, (∀ i j, C i j = C j i) ∧ (∀ i, C i i = 0) ∧
    (∀ (e : Fin 3 → ι) (ν : Space 4), thinWall u e ν →
      C (e 0) (e 1) + C (e 0) (e 2) + C (e 1) (e 2) = 0) ∧ ∃ i j, C i j ≠ 0

/-- The members lie in the union of a plane and a hyperplane. The rows of m are linear coordinates;
m 2 and m 3 vanish on the plane, m 0 vanishes on the hyperplane. -/
private def planeAndHyperplane {ι : Type} (u : ι → Space 4) : Prop :=
  ∃ (S : ι → Prop) (m : Fin 4 → Space 4), (Matrix.of m).det ≠ 0 ∧
    (∀ i, S i → dot (m 2) (u i) = 0 ∧ dot (m 3) (u i) = 0) ∧
    ∀ i, ¬ S i → dot (m 0) (u i) = 0

/-- Even classes. The class is nonzero, and its product with the mass 1 pairs to zero with every
vector z. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (¬ ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    ¬ twoPlanes u → flexible u →
    ¬ planeAndHyperplane u →
    ∀ A : ι → ι → ℝ, (∀ i j, A i j = A j i) → (∀ i, A i i = 0) → (∃ i j, A i j ≠ 0) →
      (∀ z : Space 4, ∑ g : Fin 3 → ι,
        |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) = 0) →
      0 ≤ ∑ f : Fin 4 → ι, |(Matrix.of fun i => u (f i)).det| * (A (f 0) (f 1) * A (f 2) (f 3))

/-- Classes with an odd part. The matrix B is nonzero at a pair that is in no thin wall. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 6 ≤ Fintype.card ι → ∀ (u : ι → Space 4),
    (∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) → Submodule.span ℝ (Set.range u) = ⊤ →
    (¬ ∃ (o : ι) (ν : Space 4), ν ≠ 0 ∧ ∀ j, j ≠ o → dot ν (u j) = 0) →
    ¬ twoPlanes u → flexible u →
    ¬ planeAndHyperplane u →
    ∀ ξ : Space 4, generic u ξ → ∀ A B : ι → ι → ℝ,
      (∀ i j, A i j = A j i) → (∀ i j, B i j = B j i) → (∀ i, A i i = 0) →
      (∀ i, ∑ j, B i j • u j = 0) →
      (∃ i j, i ≠ j ∧ B i j ≠ 0 ∧ ∀ (e : Fin 3 → ι) (ν : Space 4), thinWall u e ν →
        ¬ ((∃ p, e p = i) ∧ ∃ q, e q = j)) →
      wallZero u A B → 0 ≤ matHodge u ξ A B

/-! ### The equations of the thin walls -/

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

/-- The equations of a thin wall. -/
lemma triangle {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ)
    (hw : wallZero u A B) (e : Fin 3 → ι) (ν : Space 4) (ht : thinWall u e ν) :
    (A (e 0) (e 1) + A (e 1) (e 0)) + (A (e 0) (e 2) + A (e 2) (e 0)) +
      (A (e 1) (e 2) + A (e 2) (e 1)) = 0 ∧ B (e 0) (e 1) + B (e 1) (e 0) = 0 ∧
      B (e 0) (e 2) + B (e 2) (e 0) = 0 ∧ B (e 1) (e 2) + B (e 2) (e 1) = 0 := by
  classical
  obtain ⟨hD, h0, hcl⟩ := ht
  have he : Function.Injective e := by
    intro p q hpq
    by_contra hne
    refine hD (Matrix.det_zero_of_row_eq (i := p.castSucc) (j := q.castSucc)
      (fun h => hne (Fin.castSucc_injective _ h)) ?_)
    rw [wr_cast, wr_cast, hpq]
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hD (Matrix.det_eq_zero_of_row_eq_zero (Fin.last 3) fun j => by rw [wr_last]; rfl)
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
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The scalar form of the wall equations -/

lemma dot_pos (ν : Space 4) (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

private noncomputable def dotL (ν : Space 4) : Space 4 →ₗ[ℝ] ℝ where
  toFun x := dot ν x
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma exists_eta {ι : Type} [Fintype ι] (u : ι → Space 4) (ν : Space 4) :
    ∃ η, dot ν η = 0 ∧ ∀ i j, η ∉ Submodule.span ℝ {u i, u j} := by
  classical
  set U := LinearMap.ker (dotL ν) with hU
  have hfin : 3 ≤ Module.finrank ℝ U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (dotL ν)
    have h2 : Module.finrank ℝ (LinearMap.range (dotL ν)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (dotL ν))
      rwa [Module.finrank_self] at this
    rw [Module.finrank_fin_fun, ← hU] at h1
    omega
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ p : ι × ι, (((Submodule.span ℝ {u p.1, u p.2}).comap U.subtype : Submodule ℝ U) :
      Set U) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, j, h⟩ := hcon x.1 (LinearMap.mem_ker.1 x.2)
    exact Set.mem_iUnion.2 ⟨(i, j), h⟩
  obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  have hle : U ≤ Submodule.span ℝ {u p.1, u p.2} := by
    intro x hx
    have : (⟨x, hx⟩ : U) ∈ (Submodule.span ℝ {u p.1, u p.2}).comap U.subtype := by
      rw [hp]; trivial
    exact this
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({u p.1, u p.2} : Set (Space 4))) ≤ 2 := by
    have h3 := finrank_span_finset_le_card (R := ℝ) ({u p.1, u p.2} : Finset (Space 4))
    have h4 : ((({u p.1, u p.2} : Finset (Space 4))) : Set (Space 4)) = {u p.1, u p.2} := by simp
    unfold Set.finrank at h3
    rw [h4] at h3
    exact h3.trans Finset.card_le_two
  omega

open Classical in
lemma even_wall {ι : Type} [Fintype ι] (u : ι → Space 4) (A : ι → ι → ℝ)
    (hw : wallZero u A (fun _ _ => 0)) (ν : Space 4) (hν : ν ≠ 0) :
    ∑ g : Fin 3 → ι, (if ∀ p, dot ν (u (g p)) = 0 then
      |(Matrix.of ![u (g 0), u (g 1), u (g 2), ν]).det| * A (g 0) (g 1) else 0) = 0 := by
  obtain ⟨η, h0, h1⟩ := exists_eta u ν
  have h := hw ν hν η h0 fun i j _ _ => h1 i j
  unfold wallSum at h
  simp only [mul_zero, add_zero] at h
  exact h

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

/-- The product of the class with the mass 1 pairs to zero with every vector. -/
lemma scalar_wall {ι : Type} [Fintype ι] (u : ι → Space 4) (A : ι → ι → ℝ)
    (hw : wallZero u A (fun _ _ => 0)) (z : Space 4) :
    ∑ g : Fin 3 → ι, |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) = 0 := by
  classical
  set d : (Fin 3 → ι) → ℝ := fun g => (Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det with hd
  set f : (Fin 3 → ι) → Space 4 := fun g => (d g)⁻¹ • normal (u (g 0)) (u (g 1)) (u (g 2)) with hf
  have dsm : ∀ (r : ℝ) (v w : Space 4), dot (r • v) w = r * dot v w := fun r v w => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have fz : ∀ g, d g ≠ 0 → dot (f g) z = 1 := fun g h => by
    simp only [hf]
    rw [dsm, dot_normal]; exact inv_mul_cancel₀ h
  have fu : ∀ g p, dot (f g) (u (g p)) = 0 := by
    intro g p
    simp only [hf]
    rw [dsm, dot_normal]
    have : (Matrix.of ![u (g 0), u (g 1), u (g 2), u (g p)]).det = 0 := by
      fin_cases p
      · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
    rw [this, mul_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f)
    (fun g hg => Finset.mem_image_of_mem f hg)]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨g₀, -, hg₀⟩ := Finset.mem_image.1 hν
  by_cases h0 : d g₀ = 0
  · have hν0 : ν = 0 := by rw [← hg₀]; simp only [hf]; rw [h0, inv_zero, zero_smul]
    refine Finset.sum_eq_zero fun g hg => ?_
    have h1 : f g = 0 := (Finset.mem_filter.1 hg).2.trans hν0
    have h2 : d g = 0 := by
      by_contra h
      have := fz g h
      rw [h1] at this
      simp [dot] at this
    change |d g| * _ = 0
    rw [h2, abs_zero, zero_mul]
  have hz : dot ν z = 1 := by rw [← hg₀]; exact fz g₀ h0
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp [dot] at hz
  have hp := dot_pos ν hν0
  have hE := even_wall u A hw ν hν0
  have : ∑ g with f g = ν, |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) =
      (∑ g : Fin 3 → ι, (if ∀ p, dot ν (u (g p)) = 0 then
        |(Matrix.of ![u (g 0), u (g 1), u (g 2), ν]).det| * A (g 0) (g 1) else 0)) / dot ν ν := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hc : ∀ p, dot ν (u (g p)) = 0
    · rw [if_pos hc]
      have h1 := det_comp _ _ _ z ν hν0 (hc 0) (hc 1) (hc 2)
      rw [hz, one_mul] at h1
      by_cases hg : f g = ν
      · rw [if_pos hg, ← h1, abs_mul, abs_of_pos hp]
        field_simp
      · rw [if_neg hg]
        have h2 : d g = 0 := by
          by_contra h
          refine hg (sub_eq_zero.1 ?_)
          have dsub : ∀ w : Space 4, dot (f g - ν) w = dot (f g) w - dot ν w := fun w => by
            simp [dot, sub_mul, Finset.sum_sub_distrib]
          exact det_ker _ _ _ z _ h (by rw [dsub, fu g 0, hc 0, sub_zero])
            (by rw [dsub, fu g 1, hc 1, sub_zero]) (by rw [dsub, fu g 2, hc 2, sub_zero])
            (by rw [dsub, fz g h, hz, sub_self])
        have h3 : (Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det = 0 := h2
        rw [← h1, h3]; simp
    · rw [if_neg hc, if_neg, zero_div]
      intro hg
      exact hc fun p => by rw [← hg]; exact fu g p
  rw [this, hE, zero_div]

/-! ### The two cases -/

/-- A nonzero B has a nonzero entry at a pair of different members that is in no thin wall. -/
lemma odd_pair {ι : Type} [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (hc : 6 ≤ Fintype.card ι)
    (A B : ι → ι → ℝ) (sB : ∀ i j, B i j = B j i) (hr : ∀ i, ∑ j, B i j • u j = 0)
    (hw : wallZero u A B) (hB : ∃ i j, B i j ≠ 0) :
    ∃ i j, i ≠ j ∧ B i j ≠ 0 ∧ ∀ (e : Fin 3 → ι) (ν : Space 4), thinWall u e ν →
      ¬ ((∃ p, e p = i) ∧ ∃ q, e q = j) := by
  classical
  have h1 : ∃ i j, i ≠ j ∧ B i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij⟩ := hB
    have e : i = j := by
      by_contra h
      exact hij (hcon i j h)
    subst e
    have h := hr i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hcon i j (Ne.symm hj), zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    obtain ⟨k, hk⟩ : ∃ k, k ≠ i := by
      have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne i
    have h0 : u i ≠ 0 := (hind i k (Ne.symm hk)).ne_zero 0
    exact (smul_ne_zero hij h0) h
  obtain ⟨i, j, hij, hb⟩ := h1
  refine ⟨i, j, hij, hb, ?_⟩
  rintro e ν ht ⟨⟨p, rfl⟩, q, rfl⟩
  obtain ⟨-, k1, k2, k3⟩ := triangle u A B hw e ν ht
  rw [sB (e 1) (e 0)] at k1
  rw [sB (e 2) (e 0)] at k2
  rw [sB (e 2) (e 1)] at k3
  have z1 : B (e 0) (e 1) = 0 := by linarith
  have z2 : B (e 0) (e 2) = 0 := by linarith
  have z3 : B (e 1) (e 2) = 0 := by linarith
  have w1 : B (e 1) (e 0) = 0 := (sB _ _).trans z1
  have w2 : B (e 2) (e 0) = 0 := (sB _ _).trans z2
  have w3 : B (e 2) (e 1) = 0 := (sB _ _).trans z3
  fin_cases p <;> fin_cases q <;> first
    | exact hij rfl
    | exact hb z1
    | exact hb z2
    | exact hb z3
    | exact hb w1
    | exact hb w2
    | exact hb w3

theorem main : H1 → H2 → OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ι _ hc u hind hsp ho hp hx hq ξ hξ A B sA sB dA hr hw
  by_cases hB : ∃ i j, B i j ≠ 0
  · exact h2 ι hc u hind hsp ho hp hx hq ξ hξ A B sA sB dA hr (odd_pair u hind hc A B sB hr hw hB) hw
  · push Not at hB
    have eB : B = fun _ _ => 0 := funext fun i => funext fun j => hB i j
    subst eB
    have goal : 0 ≤ ∑ f : Fin 4 → ι,
        |(Matrix.of fun i => u (f i)).det| * (A (f 0) (f 1) * A (f 2) (f 3)) := by
      by_cases hA : ∃ i j, A i j ≠ 0
      · exact h1 ι hc u hind hsp ho hp hx hq A sA dA hA (scalar_wall u A hw)
      · push Not at hA
        refine (Finset.sum_eq_zero fun f _ => ?_).ge
        rw [hA, zero_mul, mul_zero]
    refine goal.trans_eq (Finset.sum_congr rfl fun f _ => ?_)
    simp only [mul_zero, add_zero]
    rfl

end OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
