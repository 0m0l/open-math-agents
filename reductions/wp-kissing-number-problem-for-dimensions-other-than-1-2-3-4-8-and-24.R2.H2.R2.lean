import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2

/-!
In an odd code, choosing a farthest neighbor at every point cannot
pair up all the points. Take a chain p, q, r of three distinct points
obtained by two successive choices. If p has no inner product below
-1/2, its antipode can be adjoined and all remaining points lie in
the common belt. Otherwise write -s for the inner product of p and q.
The vector p + r has norm at most √3 and its inner product with q
is at most -2s. Hence the second projection has squared pivot at
least 1/4, even when the code contains antipodal pairs elsewhere.

Both residual problems use only scalar inequalities and vectors
in lower dimension. In the second one the marked row is the second
farthest-neighbor choice. Its height at p is at least 2s² - 1.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open scoped InnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A belt of width one on the unit sphere, with both poles omitted. -/
def H1 : Prop :=
  ∀ d n : ℕ, (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (t : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin (d + 1))),
    (∀ i, |t i| ≤ 1/2 ∧ t i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    ∀ i j, i ≠ j → t i * t j + ⟪z i, z j⟫_ℝ ≤ 1/2

/-- Two axial coordinates, with the second measured in the unnormalized
projection of q. The marked row minimizes the inner product with q. -/
def H2 : Prop :=
  ∀ d n : ℕ, (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125) →
  ¬ ∃ (s : ℝ) (u v : Fin n → ℝ) (z : Fin n → EuclideanSpace ℝ (Fin d)),
    1/2 < s ∧ 4*s^2 ≤ 3 ∧
    (∀ i, -s ≤ u i ∧ u i ≤ 1/2 ∧ (1-s^2)*v i - s*u i ≤ 1/2 ∧
      u i ^ 2 + (1-s^2)*v i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → u i * u j + (1-s^2)*v i*v j + ⟪z i, z j⟫_ℝ ≤ 1/2) ∧
    ∃ k, 2*s^2 - 1 ≤ u k ∧ (1-s^2)*v k - s*u k ≤ -s ∧
      ∀ i, (1-s^2)*v k - s*u k ≤ (1-s^2)*v i - s*u i

lemma nonreciprocal_choice {m : ℕ} (odd : ¬ 2 ∣ m) (f : Fin m → Fin m)
    (hf : ∀ i, f i ≠ i) : ∃ i, f (f i) ≠ i := by
  by_contra! h
  let e : Equiv.Perm (Fin m) := ⟨f, f, h, h⟩
  have he : e ^ (2 ^ 1 : ℕ) = 1 := by
    rw [pow_one, pow_two]
    apply Equiv.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime
    (by simpa only [Fintype.card_fin] using odd) he
  exact hf i hi

private lemma splitAxis {d : ℕ} (a : E (d+1)) (ha : 0 < ⟪a,a⟫_ℝ) :
    ∃ (t : E (d+1) → ℝ) (P : E (d+1) → E d),
      (∀ x, ⟪a,x⟫_ℝ = ⟪a,a⟫_ℝ * t x) ∧
      ∀ x y, ⟪x,y⟫_ℝ = ⟪a,a⟫_ℝ * t x * t y + ⟪P x,P y⟫_ℝ := by
  have an : a ≠ 0 := by intro h; simp [h] at ha
  let : Fact (Module.finrank ℝ (E (d+1)) = d+1) := ⟨finrank_euclideanSpace_fin⟩
  let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d an).repr
  let t (x : E (d+1)) := ⟪a,x⟫_ℝ / ⟪a,a⟫_ℝ
  have ht (x) : ⟪a,x⟫_ℝ = ⟪a,a⟫_ℝ * t x := (mul_div_cancel₀ _ ha.ne').symm
  let w (x : E (d+1)) : (ℝ ∙ a)ᗮ :=
    ⟨x - t x • a, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right, real_inner_smul_right, mul_comm, ← ht, sub_self])⟩
  refine ⟨t, fun x => B (w x), ht, fun x y => ?_⟩
  rw [B.inner_map_map, Submodule.coe_inner]
  change ⟪x,y⟫_ℝ = _ + ⟪x - t x • a, y - t y • a⟫_ℝ
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm a x, ht x, ht y]
  ring

private lemma pivot {d : ℕ} (p q r : E d) (s : ℝ)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hr : ⟪r,r⟫_ℝ = 1)
    (hpq : ⟪p,q⟫_ℝ = -s) (hqr : ⟪q,r⟫_ℝ ≤ -s)
    (hpr : ⟪p,r⟫_ℝ ≤ 1/2) (hs : 1/2 < s) :
    4*s^2 ≤ 3 ∧ 2*s^2 - 1 ≤ ⟪p,r⟫_ℝ := by
  have h := real_inner_self_nonneg (x := p + r + (2*s) • q)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p q, real_inner_comm p r,
    real_inner_comm q r, hp, hq, hr, hpq] at h
  have lo : 2*s^2 - 1 ≤ ⟪p,r⟫_ℝ := by
    nlinarith only [h, mul_le_mul_of_nonneg_left hqr (show 0 ≤ s by linarith)]
  exact ⟨by linarith, lo⟩

private lemma exclude {d n : ℕ} (h₁ : H1) (h₂ : H2)
    (size : (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125))
    (odd : ¬ 2 ∣ n+2) (x : Fin (n+2) → E (d+2))
    (diag : ∀ i, ⟪x i,x i⟫_ℝ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 1/2) : False := by
  classical
  have far (i : Fin (n+2)) : ∃ j, j ≠ i ∧ ∀ k, ⟪x i,x j⟫_ℝ ≤ ⟪x i,x k⟫_ℝ := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => ⟪x i,x j⟫_ℝ) Finset.univ_nonempty
    refine ⟨j, ?_, fun k => hj k (Finset.mem_univ _)⟩
    intro e
    have hv := hj (i.succAbove 0) (Finset.mem_univ _)
    rw [e, diag] at hv
    linarith [sep i _ (Fin.ne_succAbove i 0)]
  choose f hf using far
  obtain ⟨p, hpr⟩ := nonreciprocal_choice odd f (fun i => (hf i).1)
  let q := f p
  let r := f q
  let s := -⟪x p,x q⟫_ℝ
  have hq : q ≠ p := (hf p).1
  have hr : r ≠ q := (hf q).1
  have hpq : ⟪x p,x q⟫_ℝ = -s := (neg_neg _).symm
  have hqr : ⟪x q,x r⟫_ℝ ≤ -s := by
    rw [← hpq, real_inner_comm (x q) (x p)]
    exact (hf q).2 p
  obtain ⟨t,P,ht,hP⟩ := splitAxis (d := d+1) (x p) (by rw [diag]; norm_num)
  simp only [diag, one_mul] at ht hP
  have low (i) : -s ≤ t (x i) := by
    rw [← ht, ← hpq]
    exact (hf p).2 i
  have high (i) (hi : p ≠ i) : t (x i) ≤ 1/2 := by
    rw [← ht]
    exact sep p i hi
  by_cases hs : s ≤ 1/2
  · apply h₁ d n size
    let a := Fin.succAboveEmb p
    refine ⟨fun i => t (x (a i)), fun i => P (x (a i)), fun i => ?_, ?_⟩
    · refine ⟨abs_le.mpr ⟨(neg_le_neg hs).trans (low _), high _ (Fin.ne_succAbove p i)⟩, ?_⟩
      rw [sq, ← real_inner_self_eq_norm_sq, ← hP, diag]
    · intro i j hij
      dsimp only
      rw [← hP]
      exact sep _ _ (a.injective.ne hij)
  have big := lt_of_not_ge hs
  obtain ⟨bound, mark⟩ := pivot _ _ _ s (diag p) (diag q) (diag r)
    hpq hqr (sep p r (Ne.symm hpr)) big
  have tq : t (x q) = -s := (ht _).symm.trans hpq
  have normQ : ⟪P (x q), P (x q)⟫_ℝ = 1-s^2 := by
    have h := hP (x q) (x q)
    rw [diag, tq] at h
    nlinarith
  obtain ⟨w,Z,hw,hZ⟩ := splitAxis (d := d) (P (x q)) (by rw [normQ]; linarith)
  rw [normQ] at hw hZ
  let b (i) := w (P (x i))
  let z (i) := Z (P (x i))
  have row (i) : ⟪x q,x i⟫_ℝ = (1-s^2)*b i - s*t (x i) := by
    rw [hP, tq, hw]
    dsimp only [b]
    ring
  have gram (i j) : ⟪x i,x j⟫_ℝ =
      t (x i)*t (x j) + (1-s^2)*b i*b j + ⟪z i,z j⟫_ℝ := by
    rw [hP, hZ, add_assoc]
  obtain ⟨q',eq⟩ := Fin.exists_succAbove_eq hq
  let a : Fin n ↪ Fin (n+2) := (Fin.succAboveEmb q').trans (Fin.succAboveEmb p)
  have pa (i) : p ≠ a i := Fin.ne_succAbove _ _
  have qa (i) : q ≠ a i := fun e =>
    Fin.ne_succAbove q' i (Fin.succAbove_right_injective (eq.trans e))
  obtain ⟨r',er⟩ := Fin.exists_succAbove_eq (show r ≠ p from hpr)
  have hne : r' ≠ q' := fun e => hr (er.symm.trans ((congrArg p.succAbove e).trans eq))
  obtain ⟨k,ek⟩ := Fin.exists_succAbove_eq hne
  have ak : a k = r := (congrArg p.succAbove ek).trans er
  apply h₂ d n size
  refine ⟨s, fun i => t (x (a i)), fun i => b (a i), fun i => z (a i),
    big, bound, ?_, ?_, k, ?_⟩
  · intro i
    refine ⟨low _, high _ (pa i), (row _).symm.le.trans (sep q _ (qa i)), ?_⟩
    have g := gram (a i) (a i)
    rw [diag, real_inner_self_eq_norm_sq] at g
    dsimp only
    nlinarith only [g]
  · intro i j hij
    dsimp only
    rw [← gram]
    exact sep _ _ (a.injective.ne hij)
  · dsimp only
    rw [ak, ← row, ← ht]
    refine ⟨mark, hqr, fun i => ?_⟩
    rw [← row]
    exact (hf q).2 (a i)

private lemma upper (h₁ : H1) (h₂ : H2) (d n : ℕ)
    (size : (d = 3 ∧ n = 39) ∨ (d = 4 ∧ n = 71) ∨ (d = 5 ∧ n = 125))
    (odd : ¬ 2 ∣ n+2) : kissingNumber (d+2) ≤ n+1 := by
  unfold kissingNumber
  apply csSup_le
  · exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  rintro m ⟨c, norm, sep⟩
  by_contra! hm
  let e := Fin.castLEEmb (show n+2 ≤ m by omega)
  let x (i : Fin (n+2)) := (1/2 : ℝ) • c (e i)
  apply exclude h₁ h₂ size odd x
  · intro i
    norm_num [real_inner_self_eq_norm_sq, x, norm_smul, norm]
  · intro i j hij
    have h := sep _ _ (e.injective.ne hij)
    rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
      norm_sub_sq_real, norm, norm] at h
    dsimp only [x]
    rw [real_inner_smul_left, real_inner_smul_right]
    linarith

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2.H2 := by
  intro h₁ h₂
  exact ⟨upper h₁ h₂ 3 39 (by decide) (by decide),
    upper h₁ h₂ 4 71 (by decide) (by decide),
    upper h₁ h₂ 5 125 (by decide) (by decide)⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R2
