import OMAStatements.S_mo_38011
import Mathlib

open Matrix InnerProductSpace

namespace OMA.P38011

variable {n : ℕ}

/-- the anti-diagonal matrix -/
def J (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = Fin.rev j then 1 else 0

theorem J_mul (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : (J n * X) i j = X (Fin.rev i) j := by
  simp only [J, mul_apply, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro k _ hk
    rw [if_neg]
    intro h
    apply hk
    rw [h, Fin.rev_rev]
  · simp

theorem mul_J (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : (X * J n) i j = X i (Fin.rev j) := by
  simp only [J, mul_apply, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro k _ hk
    rw [if_neg hk]
  · simp

theorem J_J : J n * J n = 1 := by
  ext i j
  rw [J_mul]
  simp only [J, of_apply, one_apply, Fin.rev_inj]

theorem J_transpose : (J n)ᵀ = J n := by
  ext i j
  simp only [J, transpose_apply, of_apply]
  by_cases h : j = Fin.rev i
  · rw [if_pos h, if_pos (by rw [h, Fin.rev_rev])]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (by rw [h', Fin.rev_rev])

theorem J_conjTranspose : (J n)ᴴ = J n := by
  ext i j
  rw [conjTranspose_apply, ← transpose_apply (J n), J_transpose]
  simp only [J, of_apply]
  split_ifs <;> simp

theorem J_conj (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (J n * X * J n) i j = X (Fin.rev i) (Fin.rev j) := by
  rw [mul_J, J_mul]

def lin (n : ℕ) (a b : ℂ) : Matrix (Fin n) (Fin n) ℂ := a • (1 : Matrix (Fin n) (Fin n) ℂ) + b • J n

theorem lin_mul (a b c d : ℂ) : lin n a b * lin n c d = lin n (a * c + b * d) (a * d + b * c) := by
  simp only [lin, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, J_J, smul_smul]
  module

theorem lin_conjTranspose (a b : ℂ) : (lin n a b)ᴴ = lin n (star a) (star b) := by
  simp [lin, conjTranspose_add, conjTranspose_smul, J_conjTranspose]

theorem lin_transpose (a b : ℂ) : (lin n a b)ᵀ = lin n a b := by
  simp [lin, transpose_add, transpose_smul, J_transpose]

theorem lin_one : lin n 1 0 = 1 := by simp [lin]
theorem lin_J : lin n 0 1 = J n := by simp [lin]

/-- the unitary matrix with `Qᵀ * Q = J` -/
noncomputable def Q (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  lin n ((1 - Complex.I) / 2) ((1 - Complex.I) / 2 * Complex.I)

theorem Q_conjTranspose : (Q n)ᴴ = lin n ((1 + Complex.I) / 2) (-((1 + Complex.I) / 2 * Complex.I)) := by
  rw [Q, lin_conjTranspose]
  congr 1
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

theorem QH_Q : (Q n)ᴴ * Q n = 1 := by
  rw [Q_conjTranspose, Q, lin_mul, ← lin_one]
  congr 1
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring

theorem Q_QH : Q n * (Q n)ᴴ = 1 := by
  rw [Q_conjTranspose, Q, lin_mul, ← lin_one]
  congr 1
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring

theorem Q_Q : Q n * Q n = J n := by
  rw [Q, lin_mul, ← lin_J]
  congr 1
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring

theorem QH_J_QH : (Q n)ᴴ * J n * (Q n)ᴴ = 1 := by
  rw [Q_conjTranspose, ← lin_J, lin_mul, lin_mul, ← lin_one]
  congr 1
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring

theorem Q_transpose : (Q n)ᵀ = Q n := lin_transpose _ _

theorem QH_transpose : ((Q n)ᴴ)ᵀ = (Q n)ᴴ := by
  rw [Q_conjTranspose, lin_transpose]

def Upper (R : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j : Fin n, j < i → R i j = 0

theorem diag_mul (A B : Matrix (Fin n) (Fin n) ℂ) (hA : Upper A) (hB : Upper B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · simp

theorem upper_mul (A B : Matrix (Fin n) (Fin n) ℂ) (hA : Upper A) (hB : Upper B) :
    Upper (A * B) := by
  intro i j hji
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [hA i k hk, zero_mul]
  · push Not at hk
    rw [hB k j (lt_of_lt_of_le hji hk), mul_zero]

theorem upper_inv (A : Matrix (Fin n) (Fin n) ℂ) (hA : Upper A) : Upper A⁻¹ := by
  by_cases hd : IsUnit A.det
  · letI := invertibleOfIsUnitDet A hd
    have hb : A.BlockTriangular id := fun i j h => hA i j h
    exact fun i j h => blockTriangular_inv_of_blockTriangular hb h
  · rw [nonsing_inv_apply_not_isUnit A hd]
    intro i j _
    rfl

theorem det_unit (R : Matrix (Fin n) (Fin n) ℂ) (hR : OMA.S_mo_38011.IsUpperPosReal n R) :
    IsUnit R.det := by
  have hb : R.IsUpperTriangular := fun i j h => hR.1 i j h
  rw [det_of_isUpperTriangular hb, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  obtain ⟨r, hr, e⟩ := hR.2 i
  rw [e]
  exact_mod_cast hr.ne'

theorem qr_unique (U1 U2 R1 R2 : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U1 ∈ unitaryGroup (Fin n) ℂ) (hU2 : U2 ∈ unitaryGroup (Fin n) ℂ)
    (hR1 : OMA.S_mo_38011.IsUpperPosReal n R1) (hR2 : OMA.S_mo_38011.IsUpperPosReal n R2)
    (h : U1 * R1 = U2 * R2) : U1 = U2 ∧ R1 = R2 := by
  have hd1 : IsUnit R1.det := det_unit R1 hR1
  have hu1 : Upper R1 := hR1.1
  have hu2 : Upper R2 := hR2.1
  obtain ⟨M, hMdef⟩ : ∃ M, M = star U2 * U1 := ⟨_, rfl⟩
  have hM1 : M = R2 * R1⁻¹ := by
    have : star U2 * (U1 * R1) = R2 := by
      rw [h, ← Matrix.mul_assoc, (mem_unitaryGroup_iff').mp hU2, Matrix.one_mul]
    rw [← this, ← Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hd1, Matrix.mul_one,
      hMdef]
  have hMu : M ∈ unitaryGroup (Fin n) ℂ := hMdef ▸ mul_mem (Unitary.star_mem hU2) hU1
  have hMup : Upper M := hM1 ▸ upper_mul _ _ hu2 (upper_inv _ hu1)
  have hMinv : M⁻¹ = star M := inv_eq_left_inv ((mem_unitaryGroup_iff').mp hMu)
  have hMlow : Upper (star M) := hMinv ▸ upper_inv _ hMup
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · have := hMlow j i hl
      rw [star_apply] at this
      exact star_eq_zero.mp this
    · exact hMup i j hl
  have hdiag : ∀ i, M i i = 1 := by
    intro i
    obtain ⟨r1, hr1, e1⟩ := hR1.2 i
    obtain ⟨r2, hr2, e2⟩ := hR2.2 i
    have hinvd : R1⁻¹ i i * R1 i i = 1 := by
      rw [← diag_mul _ _ (upper_inv _ hu1) hu1, nonsing_inv_mul _ hd1, one_apply_eq]
    have hMi : M i i = ((r2 / r1 : ℝ) : ℂ) := by
      rw [hM1, diag_mul _ _ hu2 (upper_inv _ hu1), e2]
      rw [e1] at hinvd
      have : R1⁻¹ i i = (r1 : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hinvd
      rw [this]
      push_cast
      ring
    have hn : (star M * M) i i = 1 := by
      rw [(mem_unitaryGroup_iff').mp hMu, one_apply_eq]
    rw [mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hoff k i hk, mul_zero])
      (by simp)] at hn
    rw [star_apply, hMi, Complex.star_def, Complex.conj_ofReal] at hn
    have hpos : 0 < r2 / r1 := div_pos hr2 hr1
    have hr : (r2 / r1) * (r2 / r1) = (1 : ℝ) := by exact_mod_cast hn
    have h1 : r2 / r1 = 1 := by nlinarith
    rw [hMi, h1]
    simp
  have hM1' : M = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [hdiag, one_apply_eq]
    · rw [hoff i j hij, one_apply_ne hij]
  constructor
  · have : U2 * M = U1 := by
      rw [hMdef, ← Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hU2, Matrix.one_mul]
    rw [← this, hM1', Matrix.mul_one]
  · have : R2 = M * R1 := by
      rw [hM1, Matrix.mul_assoc, nonsing_inv_mul _ hd1, Matrix.mul_one]
    rw [this, hM1', Matrix.one_mul]

theorem qr_exists (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g.det) :
    ∃ U R : Matrix (Fin n) (Fin n) ℂ, U ∈ unitaryGroup (Fin n) ℂ ∧
      OMA.S_mo_38011.IsUpperPosReal n R ∧ g = U * R := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun j => WithLp.toLp 2 (g.col j)
  have hli : LinearIndependent ℂ f := by
    have h0 := linearIndependent_cols_of_det_ne_zero hg.ne_zero
    exact h0.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
      (LinearEquiv.ker _)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis hcard f
  have hne : ∀ k, gramSchmidtNormed ℂ f k ≠ 0 := by
    intro k h0
    have := gramSchmidtNormed_unit_length k hli
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hb : ∀ k, b k = gramSchmidtNormed ℂ f k := fun k =>
    gramSchmidtOrthonormalBasis_apply hcard (hne k)
  refine ⟨Matrix.of fun i k => b k i, Matrix.of fun k j => inner ℂ (b k) (f j), ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext k l
    rw [mul_apply, one_apply, ← orthonormal_iff_ite.mp b.orthonormal k l, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [star_apply, RCLike.inner_apply, mul_comm]
  · intro i j hji
    exact gramSchmidtOrthonormalBasis_inv_triangular hcard f hji
  · intro k
    refine ⟨‖gramSchmidt ℂ f k‖, norm_pos_iff.mpr (gramSchmidt_ne_zero k hli), ?_⟩
    simp only [of_apply]
    rw [hb k, gramSchmidtNormed, inner_smul_left]
    have hin : inner ℂ (gramSchmidt ℂ f k) (f k) = (‖gramSchmidt ℂ f k‖ : ℂ) ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℂ f k]
      rw [inner_add_right, inner_sum, inner_self_eq_norm_sq_to_K,
        Finset.sum_eq_zero (fun i hi => by
          rw [inner_smul_right, gramSchmidt_orthogonal ℂ f (ne_of_gt (Finset.mem_Iio.mp hi)),
            mul_zero]), add_zero]
      simp
    rw [hin]
    have hpos : (‖gramSchmidt ℂ f k‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.mpr (gramSchmidt_ne_zero k hli)).ne'
    simp only [map_inv₀, Complex.conj_ofReal, RCLike.conj_ofReal]
    have hne' : gramSchmidt ℂ f k ≠ 0 := gramSchmidt_ne_zero k hli
    rw [pow_two, ← mul_assoc]
    simp [hne']
  · ext i j
    have hs := b.sum_repr' (f j)
    have := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) hs
    simp only [f, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [mul_apply]
    simp only [of_apply, f]
    rw [show g i j = g.col j i from rfl, ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

noncomputable def theta (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  J n * (M⁻¹)ᵀ * J n

theorem theta_upper (R : Matrix (Fin n) (Fin n) ℂ) (hR : OMA.S_mo_38011.IsUpperPosReal n R) :
    OMA.S_mo_38011.IsUpperPosReal n (theta R) := by
  have hd := det_unit R hR
  have hu : Upper R := hR.1
  refine ⟨fun i j hji => ?_, fun i => ?_⟩
  · rw [theta, J_conj, transpose_apply]
    exact upper_inv R hu _ _ (Fin.rev_lt_rev.mpr hji)
  · rw [theta, J_conj, transpose_apply]
    obtain ⟨r, hr, e⟩ := hR.2 (Fin.rev i)
    have hinvd : R⁻¹ (Fin.rev i) (Fin.rev i) * R (Fin.rev i) (Fin.rev i) = 1 := by
      rw [← diag_mul _ _ (upper_inv _ hu) hu, nonsing_inv_mul _ hd, one_apply_eq]
    rw [e] at hinvd
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    rw [eq_inv_of_mul_eq_one_left hinvd]
    push_cast
    rfl

theorem star_theta (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    theta U = J n * (star U)ᵀ * J n := by
  rw [theta, inv_eq_left_inv ((mem_unitaryGroup_iff').mp hU)]

theorem theta_unitary (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    theta U ∈ unitaryGroup (Fin n) ℂ := by
  rw [star_theta U hU, mem_unitaryGroup_iff]
  have e1 : star (J n * (star U)ᵀ * J n) = J n * Uᵀ * J n := by
    rw [star_mul, star_mul, star_eq_conjTranspose, J_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [star_apply]
  rw [e1]
  have e2 : (star U)ᵀ * Uᵀ = 1 := by
    rw [← transpose_mul, (mem_unitaryGroup_iff).mp hU, transpose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J n) (J n), J_J, Matrix.one_mul, ← Matrix.mul_assoc (star U)ᵀ, e2,
    Matrix.one_mul, J_J]

theorem theta_mul (A B : Matrix (Fin n) (Fin n) ℂ) : theta (A * B) = theta A * theta B := by
  simp only [theta, Matrix.mul_inv_rev, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J n) (J n), J_J, Matrix.one_mul]

theorem theta_fix (h : Matrix (Fin n) (Fin n) ℂ) (hH : hᵀ * J n * h = J n) (hd : IsUnit h.det) :
    theta h = h := by
  have hdt : IsUnit hᵀ.det := by rwa [det_transpose]
  have e : (hᵀ)⁻¹ * J n = J n * h := by
    calc (hᵀ)⁻¹ * J n = (hᵀ)⁻¹ * (hᵀ * J n * h) := by rw [hH]
      _ = J n * h := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]
  rw [theta, transpose_nonsing_inv, Matrix.mul_assoc, e, ← Matrix.mul_assoc, J_J,
    Matrix.one_mul]

theorem H_of_fix (U : Matrix (Fin n) (Fin n) ℂ) (hU : theta U = U) (hd : IsUnit U.det) :
    Uᵀ * J n * U = J n := by
  calc Uᵀ * J n * U = Uᵀ * J n * theta U := by rw [hU]
    _ = J n := ?_
  rw [theta]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Uᵀ (J n) (J n), J_J, Matrix.mul_one, ← transpose_mul,
    nonsing_inv_mul _ hd, transpose_one, Matrix.one_mul]

/-- conjugation by the unitary `Q` -/
noncomputable def u0 (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨(Q n)ᴴ, Q n, QH_Q, Q_QH⟩

noncomputable def phi (n : ℕ) :
    OMA.S_mo_38011.ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (MulAut.conj (u0 n)).toMonoidHom.comp (OMA.S_mo_38011.ComplexOrthogonalGroup n).subtype

theorem phi_val (g : OMA.S_mo_38011.ComplexOrthogonalGroup n) :
    ((phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (Q n)ᴴ * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Q n := rfl

theorem cancel1 (A : Matrix (Fin n) (Fin n) ℂ) : Q n * ((Q n)ᴴ * A * Q n) * (Q n)ᴴ = A := by
  simp only [← Matrix.mul_assoc, Q_QH, Matrix.one_mul]
  rw [Matrix.mul_assoc, Q_QH, Matrix.mul_one]

theorem cancel2 (A : Matrix (Fin n) (Fin n) ℂ) : (Q n)ᴴ * (Q n * A * (Q n)ᴴ) * Q n = A := by
  simp only [← Matrix.mul_assoc, QH_Q, Matrix.one_mul]
  rw [Matrix.mul_assoc, QH_Q, Matrix.mul_one]

theorem phi_H (g : OMA.S_mo_38011.ComplexOrthogonalGroup n) :
    ((Q n)ᴴ * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Q n)ᵀ * J n *
      ((Q n)ᴴ * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * Q n) = J n := by
  have hg : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ * ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := g.2
  simp only [transpose_mul, Q_transpose, QH_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J n) (Q n)ᴴ, ← Matrix.mul_assoc (Q n)ᴴ (J n * (Q n)ᴴ),
    ← Matrix.mul_assoc (Q n)ᴴ (J n), QH_J_QH, Matrix.one_mul, ← Matrix.mul_assoc
    ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ, hg, Matrix.one_mul, Q_Q]

theorem preimage (M : Matrix (Fin n) (Fin n) ℂ) (hM : Mᵀ * J n * M = J n) (hd : IsUnit M.det) :
    ∃ u : OMA.S_mo_38011.ComplexOrthogonalGroup n,
      ((phi n u : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = M := by
  have cm : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      (Q n * A * (Q n)ᴴ) * (Q n * B * (Q n)ᴴ) = Q n * (A * B) * (Q n)ᴴ := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q n)ᴴ (Q n), QH_Q, Matrix.one_mul]
  let u : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    ⟨Q n * M * (Q n)ᴴ, Q n * M⁻¹ * (Q n)ᴴ,
      by rw [cm, mul_nonsing_inv _ hd, Matrix.mul_one, Q_QH],
      by rw [cm, nonsing_inv_mul _ hd, Matrix.mul_one, Q_QH]⟩
  have hu : u ∈ OMA.S_mo_38011.ComplexOrthogonalGroup n := by
    show (Q n * M * (Q n)ᴴ)ᵀ * (Q n * M * (Q n)ᴴ) = 1
    simp only [transpose_mul, Q_transpose, QH_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q n) (Q n), Q_Q, ← Matrix.mul_assoc (J n) M,
      ← Matrix.mul_assoc Mᵀ (J n * M), ← Matrix.mul_assoc Mᵀ (J n), hM,
      ← Matrix.mul_assoc, QH_J_QH]
  exact ⟨⟨u, hu⟩, by rw [phi_val]; exact cancel2 M⟩

end OMA.P38011

open OMA.P38011 in
theorem OMA.solution : type_of% @OMA.S_mo_38011.main := by
  intro n
  refine ⟨n, phi n, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Units.ext
    have h' := congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      Q n * (x : Matrix (Fin n) (Fin n) ℂ) * (Q n)ᴴ) hab
    simp only [phi_val, cancel1] at h'
    exact h'
  · simp only [phi_val]
    exact (continuous_const.mul (Units.continuous_val.comp continuous_subtype_val)).mul
      continuous_const
  · intro g
    have hdet : IsUnit (((phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    obtain ⟨U, R, hU, hR, hgUR⟩ := qr_exists _ hdet
    refine ⟨(U, R), ⟨hU, hR, hgUR⟩, ?_⟩
    rintro ⟨U', R'⟩ ⟨hU', hR', h'⟩
    obtain ⟨e1, e2⟩ := qr_unique U' U R' R hU' hU hR' hR (h'.symm.trans hgUR)
    simp only [e1, e2]
  · intro g U R hU hR hg
    have hdet : IsUnit (((phi n g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    have hH := phi_H g
    rw [← phi_val] at hH
    have hfix := theta_fix _ hH hdet
    rw [hg, theta_mul] at hfix
    obtain ⟨e1, e2⟩ := qr_unique U (theta U) R (theta R) hU (theta_unitary U hU) hR
      (theta_upper R hR) hfix.symm
    have hdU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp
      ⟨⟨U, star U, (mem_unitaryGroup_iff).mp hU, (mem_unitaryGroup_iff').mp hU⟩, rfl⟩
    have hdR : IsUnit R.det := det_unit R hR
    exact ⟨preimage U (H_of_fix U e1.symm hdU) hdU, preimage R (H_of_fix R e2.symm hdR) hdR⟩
