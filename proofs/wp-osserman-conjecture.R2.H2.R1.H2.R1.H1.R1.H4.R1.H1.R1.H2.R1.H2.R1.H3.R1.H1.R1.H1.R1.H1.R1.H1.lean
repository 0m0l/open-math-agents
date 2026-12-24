import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
Two points: an invertible matrix is joined to a diagonal sign matrix by a path (transvections). Where the
two sign matrices differ, one more dimension with the opposite sign is added, and a rotation joins the two.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1
namespace Bz
open Matrix
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sgn_sq (D : ι → ℝ) (h : ∀ i, D i = 1 ∨ D i = -1) : diagonal D * diagonal D = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  rcases h i with h | h <;> rw [h] <;> norm_num

/-- an invertible real matrix is a sign matrix up to a path -/
lemma pathD (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ∃ (D : ι → ℝ) (γ : ℝ → Matrix ι ι ℝ), (∀ i, D i = 1 ∨ D i = -1) ∧ Continuous γ ∧ (∀ t, IsUnit (γ t).det) ∧ γ 0 = 1 ∧
      M = γ 1 * diagonal D := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M : Matrix ι ι ℝ => ∃ (D : ι → ℝ) (γ : ℝ → Matrix ι ι ℝ),
    (∀ i, D i = 1 ∨ D i = -1) ∧ Continuous γ ∧ (∀ t, IsUnit (γ t).det) ∧ γ 0 = 1 ∧ M = γ 1 * diagonal D) M hM ?_ ?_ ?_
  · intro d hd
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hd
    refine ⟨fun i => if 0 < d i then 1 else -1, fun t => diagonal fun i => Real.exp (t * Real.log |d i|), fun i => ?_, ?_, fun t => ?_, ?_, ?_⟩
    · beta_reduce; split_ifs <;> simp
    · exact Continuous.matrix_diagonal (continuous_pi fun i => Real.continuous_exp.comp (continuous_id.mul continuous_const))
    · rw [det_diagonal]
      exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (Real.exp_pos _).ne')
    · simp
    · rw [diagonal_mul_diagonal]
      congr 1; funext i
      have h := hd i (Finset.mem_univ i)
      rw [one_mul, Real.exp_log (abs_pos.2 h)]
      split_ifs with h1
      · rw [abs_of_pos h1, mul_one]
      · rw [abs_of_nonpos (not_lt.1 h1)]; ring
  · intro t
    refine ⟨fun _ => 1, fun s => transvection t.i t.j (s * t.c), fun _ => Or.inl rfl, ?_, fun s => ?_, ?_, ?_⟩
    · have : (fun s : ℝ => transvection t.i t.j (s * t.c)) = fun s => 1 + s • single t.i t.j t.c := by
        funext s; simp [transvection, smul_single]
      rw [this]
      exact continuous_const.add (continuous_id.smul continuous_const)
    · rw [det_transvection_of_ne _ _ t.hij]; exact isUnit_one
    · simp
    · simp [TransvectionStruct.toMatrix]
  · rintro A B _ _ ⟨D, γ, hD, cγ, uγ, γ0, rfl⟩ ⟨D', γ', hD', cγ', uγ', γ0', rfl⟩
    refine ⟨fun i => D i * D' i, fun t => γ t * (diagonal D * γ' t * diagonal D), fun i => ?_, ?_, fun t => ?_, ?_, ?_⟩
    · rcases hD i with h | h <;> rcases hD' i with h' | h' <;> simp [h, h']
    · exact cγ.matrix_mul ((continuous_const.matrix_mul cγ').matrix_mul continuous_const)
    · have h1 := congrArg det (sgn_sq D hD)
      rw [det_mul, det_one] at h1
      rw [det_mul, det_mul, det_mul]
      exact (uγ t).mul (((IsUnit.of_mul_eq_one _ h1).mul (uγ' t)).mul (IsUnit.of_mul_eq_one _ h1))
    · beta_reduce
      rw [γ0, γ0', mul_one, one_mul, sgn_sq D hD]
    · beta_reduce
      rw [← diagonal_mul_diagonal]
      calc _ = γ 1 * (diagonal D * γ' 1) * diagonal D' := by simp only [mul_assoc]
        _ = γ 1 * (diagonal D * γ' 1) * (diagonal D * diagonal D) * diagonal D' := by rw [sgn_sq D hD, mul_one]
        _ = _ := by simp only [mul_assoc]

theorem base (P : ℝ → Matrix ι ι ℝ) (h1 : IsUnit (P 1).det) (h2 : IsUnit (P (-1)).det) :
    ∃ (d : ℕ) (E : Matrix (Fin d) (Fin d) ℝ) (W : ℝ → Matrix (ι ⊕ Fin d) (ι ⊕ Fin d) ℝ), E * Eᵀ = 1 ∧ Eᵀ * E = 1 ∧ Continuous W ∧
      (∀ y, y * y ≤ 1 → IsUnit (W y).det) ∧ W 1 = fromBlocks (P 1) 0 0 E ∧ W (-1) = fromBlocks (P (-1)) 0 0 (-E) := by
  classical
  obtain ⟨p, γ, hp, cγ, uγ, γ0, e1⟩ := pathD (P 1) h1.ne_zero
  obtain ⟨q, γ', hq, cγ', uγ', γ0', e2⟩ := pathD (P (-1)) h2.ne_zero
  let δ := {i : ι // p i ≠ q i}
  let f : Fin (Fintype.card δ) ≃ δ := (Fintype.equivFin δ).symm
  let s : ℝ → ℝ := fun y => Real.sqrt (1 - y * y)
  have cs : Continuous s := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.mul continuous_id))
  have hs : ∀ y, y * y ≤ 1 → s y * s y = 1 - y * y := fun y hy => Real.mul_self_sqrt (by linarith)
  have pp : ∀ i, p i * p i = 1 := fun i => by rcases hp i with h | h <;> rw [h] <;> norm_num
  have pq : ∀ i, p i ≠ q i → q i = -p i := fun i h => by
    rcases hp i with h1 | h1 <;> rcases hq i with h2 | h2 <;> rw [h1, h2] at h ⊢ <;> first | exact absurd rfl h | norm_num
  let S : Matrix ι (Fin (Fintype.card δ)) ℝ := Matrix.of fun i j => if i = (f j).val then p i else 0
  let V : ℝ → Matrix (ι ⊕ Fin (Fintype.card δ)) (ι ⊕ Fin (Fintype.card δ)) ℝ := fun y =>
    fromBlocks (diagonal fun i => if p i = q i then p i else p i * y) (s y • S) (s y • Sᵀ) (diagonal fun j => -(p (f j).val * y))
  have cV : Continuous V := by
    refine Continuous.matrix_fromBlocks ?_ (cs.smul continuous_const) (cs.smul continuous_const) ?_
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      split_ifs
      · exact continuous_const
      · exact continuous_const.mul continuous_id
    · exact Continuous.matrix_diagonal (continuous_pi fun i => (continuous_const.mul continuous_id).neg)
  have S1 : S * Sᵀ = diagonal fun i => if p i = q i then 0 else 1 := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp f.symm]
    simp only [S, transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply, diagonal_apply]
    by_cases hi : p i = q i
    · have : ∀ x : δ, i ≠ x.val := fun x h => x.property (h ▸ hi)
      simp [hi, this]
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : δ)]
      · by_cases hij : i = j
        · subst hij; simp [hi, pp]
        · simp [hij, Ne.symm hij]
      · intro x _ hx
        rw [if_neg fun h => hx (Subtype.ext h.symm), zero_mul]
      · simp
  have S2 : Sᵀ * S = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [S, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f i).val (fun x _ hx => by rw [if_neg hx, zero_mul]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp [pp]
    · have : (f i).val ≠ (f j).val := fun h => hij (f.injective (Subtype.ext h))
      simp [hij, this]
  have hV : ∀ y, y * y ≤ 1 → V y * V y = 1 := by
    intro y hy
    simp only [V, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs y hy, S1, S2, diagonal_mul_diagonal]
    rw [← fromBlocks_one]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul]
      have := pp i
      split_ifs <;> first | linear_combination this | linear_combination (y * y) * this | simp
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul, S, Matrix.of_apply, Matrix.zero_apply]
      by_cases h : i = (f j).val
      · subst h; simp [(f j).property]; ring
      · simp [h]
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul, S, Matrix.of_apply, transpose_apply, Matrix.zero_apply]
      by_cases h : j = (f i).val
      · subst h; simp [(f i).property]; ring
      · simp [h]
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul]
      have := pp (f i).val
      split_ifs
      · linear_combination (y * y) * this
      · simp
  let L : ℝ → Matrix (ι ⊕ Fin (Fintype.card δ)) (ι ⊕ Fin (Fintype.card δ)) ℝ := fun y =>
    fromBlocks (γ ((1 + y) / 2) * γ' ((1 - y) / 2)) 0 0 1
  have cL : Continuous L := by
    refine Continuous.matrix_fromBlocks ((cγ.comp ?_).matrix_mul (cγ'.comp ?_)) continuous_const continuous_const continuous_const <;> fun_prop
  refine ⟨Fintype.card δ, diagonal fun j => -p (f j).val, fun y => L y * V y, ?_, ?_, cL.matrix_mul cV, fun y hy => ?_, ?_, ?_⟩
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j; rw [neg_mul_neg, pp]
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j; rw [neg_mul_neg, pp]
  · have h3 := congrArg det (hV y hy)
    rw [det_mul, det_one] at h3
    rw [det_mul]
    refine IsUnit.mul ?_ (IsUnit.of_mul_eq_one _ h3)
    simp only [L, det_fromBlocks_zero₂₁, det_one, mul_one, det_mul]
    exact (uγ _).mul (uγ' _)
  · have e3 : s 1 = 0 := by simp [s]
    simp only [L, V, e3]
    norm_num
    rw [γ0', mul_one, ← fromBlocks_diagonal, fromBlocks_multiply, e1]
    simp
  · have e3 : s (-1) = 0 := by simp [s]
    have e4 : (fun i => if p i = q i then p i else -p i) = q := by
      funext i
      split_ifs with h
      · exact h
      · exact (pq i h).symm
    simp only [L, V, e3]
    norm_num
    rw [γ0, one_mul, ← fromBlocks_diagonal, fromBlocks_multiply, e2, e4]
    simp

theorem fin1 (M : Matrix ι ι ℝ) (c : (Fin 1 → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hu : ∀ a : {a : Fin 1 → ℝ // dotProduct a a = 1}, IsUnit (M + c a.val).det) :
    ∃ (d t : ℕ) (e : (Fin 1 → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (W : {x : Fin 1 → ℝ // dotProduct x x ≤ 1} → Matrix ((ι ⊕ Fin d) ⊕ Fin t) ((ι ⊕ Fin d) ⊕ Fin t) ℝ),
      (∀ a, e a * (e a)ᵀ = (dotProduct a a) • 1 ∧ (e a)ᵀ * e a = (dotProduct a a) • 1) ∧
      Continuous W ∧ (∀ x, IsUnit (W x).det) ∧
      ∀ (a : {a : Fin 1 → ℝ // dotProduct a a = 1}) (x : {x : Fin 1 → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
        W x = fromBlocks (fromBlocks (M + c a.val) 0 0 (e a.val)) 0 0 1 := by
  let u : Fin 1 → ℝ := fun _ => 1
  have hd : ∀ x : Fin 1 → ℝ, dotProduct x x = x 0 * x 0 := fun x => by simp [dotProduct]
  have hx : ∀ x : Fin 1 → ℝ, x = x 0 • u := fun x => by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp [u]
  have hc : ∀ x : Fin 1 → ℝ, c x = x 0 • c u := fun x => by conv_lhs => rw [hx x, map_smul]
  obtain ⟨d, E, W, h1, h2, cW, uW, W1, W2⟩ := base (fun y => M + y • c u)
    (by have := hu ⟨u, by simp [u, dotProduct]⟩; simpa using this)
    (by have := hu ⟨-u, by simp [u, dotProduct]⟩; simpa using this)
  let e : (Fin 1 → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun x => x 0 • E
      map_add' := fun x y => by rw [Pi.add_apply, add_smul]
      map_smul' := fun r x => by rw [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
  refine ⟨d, 0, e, fun x => fromBlocks (W (x.val 0)) 0 0 1, fun a => ?_, ?_, fun x => ?_, fun a x h => ?_⟩
  · change (a 0 • E) * (a 0 • E)ᵀ = _ ∧ (a 0 • E)ᵀ * (a 0 • E) = _
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h1, h2, smul_smul, hd]
    exact ⟨rfl, rfl⟩
  · exact (cW.comp ((continuous_apply 0).comp continuous_subtype_val)).matrix_fromBlocks continuous_const continuous_const continuous_const
  · rw [det_fromBlocks_zero₂₁, det_one, mul_one]
    exact uW _ (by rw [← hd]; exact x.property)
  · beta_reduce
    rw [h]
    have h3 := a.property
    rw [hd] at h3
    have h4 : e a.val = a.val 0 • E := rfl
    rw [h4, hc]
    rcases mul_self_eq_one_iff.1 h3 with h5 | h5
    · rw [h5, W1]; simp only [one_smul]
    · rw [h5, W2]; simp only [neg_smul, one_smul]
end
end Bz

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 :=
  fun _ _ _ M c _ hu => OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1.Bz.fin1 M c hu
