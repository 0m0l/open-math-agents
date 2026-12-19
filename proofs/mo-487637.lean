import OMAStatements.S_mo_487637
import Mathlib

/-!
Proof idea. Suppose `g` has no nontrivial fixed point and `A ↦ g A * A⁻¹` is onto. Then `g` sends no
nontrivial element to a conjugate of itself: if `g A = h * A * h⁻¹`, write `h = g C * C⁻¹`; then
`C⁻¹ * A * C` is fixed by `g`. In PSL₂(K), with `K` algebraically closed of characteristic `p`, every
element of order dividing `p` other than `1` is conjugate to the image `u` of `!![1, 1; 0, 1]`.
Since `g u` has order dividing `p`, it is a conjugate of `u`, a contradiction.
-/

namespace OMA.P_mo_487637


lemma twisted {G : Type*} [Group G] (g : G ≃* G) (hfix : ∀ A, g A = A → A = 1)
    (hsurj : ∀ B, ∃ A, g A * A⁻¹ = B) (A h : G) (hA : g A = h * A * h⁻¹) : A = 1 := by
  obtain ⟨C, hC⟩ := hsurj h
  have h1 : g (C⁻¹ * A * C) = C⁻¹ * A * C := by
    rw [map_mul, map_mul, map_inv, hA, ← hC]; group
  have h2 := hfix _ h1
  have : A = C * (C⁻¹ * A * C) * C⁻¹ := by group
  rw [this, h2]; group

lemma eigen {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (M : Matrix (Fin 2) (Fin 2) K) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) (r : K)
    (hr : r ^ 2 = 1) (hM : M ^ p = Matrix.scalar (Fin 2) r) :
    ∃ l : K, l ^ 2 = 1 ∧ l * (M 0 0 + M 1 1) = 2 := by
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X + 1) (by
      rw [show (Polynomial.X ^ 2 - Polynomial.C (M 0 0 + M 1 1) * Polynomial.X + 1 :
        Polynomial K).degree = 2 by compute_degree!]; decide)
  have hl' : l ^ 2 - (M 0 0 + M 1 1) * l + 1 = 0 := by simpa using hl
  obtain ⟨m, hm⟩ : ∃ m, m = M 0 0 + M 1 1 - l := ⟨_, rfl⟩
  have hsum : l + m = M 0 0 + M 1 1 := by rw [hm]; ring
  have hlm : l * m = 1 := by rw [hm]; linear_combination -hl'
  have key : ∀ x y : K, x * y = 1 → x + y = M 0 0 + M 1 1 → x ^ p = r →
      x ^ 2 = 1 ∧ x * (M 0 0 + M 1 1) = 2 := by
    intro x y hxy hxyt hx
    have h1 : (x ^ 2 - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm, pow_mul, hx, hr, sub_self]
    have h2 : x ^ 2 = 1 :=
      sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp h1)
    exact ⟨h2, by rw [← hxyt]; linear_combination h2 + hxy⟩
  have hCH : (M - Matrix.scalar (Fin 2) l) * (M - Matrix.scalar (Fin 2) m) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
    · linear_combination (-M 0 0) * hsum + hlm - hdet
    · linear_combination (-M 0 1) * hsum
    · linear_combination (-M 1 0) * hsum
    · linear_combination (-M 1 1) * hsum + hlm - hdet
  have hcl : Commute M (Matrix.scalar (Fin 2) l) := (Matrix.scalar_commute l (fun _ => Commute.all _ _) M).symm
  have hcm : Commute M (Matrix.scalar (Fin 2) m) := (Matrix.scalar_commute m (fun _ => Commute.all _ _) M).symm
  have hp1 : (M - Matrix.scalar (Fin 2) l) ^ p = Matrix.scalar (Fin 2) (r - l ^ p) := by
    rw [sub_pow_char_of_commute p hcl, hM, ← map_pow, ← map_sub]
  have hp2 : (M - Matrix.scalar (Fin 2) m) ^ p = Matrix.scalar (Fin 2) (r - m ^ p) := by
    rw [sub_pow_char_of_commute p hcm, hM, ← map_pow, ← map_sub]
  have hc : Commute (M - Matrix.scalar (Fin 2) l) (M - Matrix.scalar (Fin 2) m) :=
    ((Commute.refl M).sub_right hcm).sub_left (Matrix.scalar_commute l (fun _ => Commute.all _ _) _)
  have h0 : Matrix.scalar (Fin 2) ((r - l ^ p) * (r - m ^ p)) = 0 := by
    rw [map_mul, ← hp1, ← hp2, ← hc.mul_pow, hCH, zero_pow (Fact.out : p.Prime).ne_zero]
  have h00 : (r - l ^ p) * (r - m ^ p) = 0 := by
    have := congrFun (congrFun h0 0) 0
    simpa using this
  rcases mul_eq_zero.mp h00 with h | h
  · obtain ⟨a, b⟩ := key l m hlm hsum (sub_eq_zero.mp h).symm
    exact ⟨l, a, b⟩
  · obtain ⟨a, b⟩ := key m l (by rw [mul_comm]; exact hlm) (by rw [add_comm]; exact hsum)
      (sub_eq_zero.mp h).symm
    exact ⟨m, a, b⟩

/-- The image of this matrix is the unipotent element `u`. -/
def U (K : Type) [Field K] : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma conj_entries {K : Type} [Field K] (D : Matrix.SpecialLinearGroup (Fin 2) K) :
    ((D * U K * D⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1 - D 0 0 * D 1 0, D 0 0 ^ 2; -D 1 0 ^ 2, 1 + D 0 0 * D 1 0] := by
  have hdet : D 0 0 * D 1 1 - D 0 1 * D 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact D.2
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hdet

lemma conj {K : Type} [Field K] [IsAlgClosed K] (N : Matrix.SpecialLinearGroup (Fin 2) K)
    (htr : N 0 0 + N 1 1 = 2) (hne : N ≠ 1) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 2) K, D * U K * D⁻¹ = N := by
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact N.2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (N 0 1) two_pos
  obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (-N 1 0) two_pos
  have hsq : (x * y0) ^ 2 = (N 0 0 - 1) ^ 2 := by
    rw [mul_pow, hx, hy0]; linear_combination hdet - N 0 0 * htr
  obtain ⟨y, hy, hxy⟩ : ∃ y, y ^ 2 = -N 1 0 ∧ x * y = 1 - N 0 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨-y0, by rw [neg_sq, hy0], by rw [mul_neg, h]; ring⟩
    · exact ⟨y0, hy0, by rw [h]; ring⟩
  have key : ∀ D : Matrix.SpecialLinearGroup (Fin 2) K, D 0 0 = x → D 1 0 = y → D * U K * D⁻¹ = N := by
    intro D h0 h1
    ext i j
    rw [conj_entries, h0, h1]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -hxy
    · exact hx
    · linear_combination -hy
    · linear_combination hxy - htr
  by_cases hx0 : x = 0
  · have hy0' : y ≠ 0 := by
      rintro rfl
      apply hne
      have e1 : N 0 1 = 0 := by rw [← hx, hx0]; ring
      have e2 : N 1 0 = 0 := by linear_combination hy
      have e3 : N 0 0 = 1 := by linear_combination hxy
      have e4 : N 1 1 = 1 := by linear_combination htr - hxy
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, e4]
    refine ⟨⟨!![0, -y⁻¹; y, 0], ?_⟩, ?_⟩
    · simp [Matrix.det_fin_two, hy0']
    · exact key _ (by simp [hx0]) (by simp)
  · refine ⟨⟨!![x, 0; y, x⁻¹], ?_⟩, ?_⟩
    · simp [Matrix.det_fin_two, hx0]
    · exact key _ (by simp) (by simp)

end OMA.P_mo_487637

open OMA.P_mo_487637 in
theorem OMA.solution : type_of% @OMA.S_mo_487637.main := by
  intro K _ _ hchar ⟨g, hfix, hsurj⟩
  have : Fact (ringChar K).Prime :=
    ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar⟩
  set p := ringChar K
  set Z := Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)
  have hu : ((U K : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z) ≠ 1 := by
    intro h
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨r, _, hr⟩ := h
    have := congrFun (congrFun hr 0) 1
    simp [U] at this
  have hpow : ∀ n : ℕ, ((U K ^ n : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![1, (n : K); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hUp : U K ^ p = 1 := by
    ext i j
    rw [hpow, CharP.cast_eq_zero]
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (g (U K : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z))
  have hMp : M ^ p ∈ Z := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hM, ← map_pow, ← QuotientGroup.mk_pow,
      hUp, QuotientGroup.mk_one, map_one]
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hMp
  obtain ⟨r, hr, hrM⟩ := hMp
  simp only [Fintype.card_fin] at hr
  have hdetM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  obtain ⟨l, hl2, hlt⟩ := eigen p (M : Matrix (Fin 2) (Fin 2) K) hdetM r hr
    (by rw [← Matrix.SpecialLinearGroup.coe_pow, hrM])
  let L : Matrix.SpecialLinearGroup (Fin 2) K := ⟨Matrix.scalar (Fin 2) l, by simp [hl2]⟩
  have hLZ : L ∈ Z := Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨l, by simpa using hl2, rfl⟩
  have hNM : ((L * M : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z) =
      (M : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff L).mpr hLZ, one_mul]
  have hNne : L * M ≠ 1 := by
    intro h
    apply hu
    apply g.injective
    rw [map_one, ← hM, ← hNM, h, QuotientGroup.mk_one]
  have htrN : (L * M) 0 0 + (L * M) 1 1 = 2 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [L, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hlt
  obtain ⟨D, hD⟩ := conj (L * M) htrN hNne
  apply hu
  apply twisted g hfix hsurj _ (D : Matrix.SpecialLinearGroup (Fin 2) K ⧸ Z)
  rw [← hM, ← hNM, ← hD, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
