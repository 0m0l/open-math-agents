import OMAStatements.S_mo_401658
import Mathlib

-- Credit: @pankajarm

open Matrix ComplexOrder

namespace X102W7

variable {n : Type} [Fintype n] [DecidableEq n]

lemma trNN (W : Matrix n n ℂ) : 0 ≤ (Wᴴ * W).trace := by
  rw [← star_vec_dotProduct_vec]; exact dotProduct_star_self_nonneg _

lemma trZ {W : Matrix n n ℂ} (h : (Wᴴ * W).trace = 0) : W = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp h

lemma cm (B T : Matrix n n ℂ) (hT : Tᴴ = T) : (B * T)ᴴ * (B * T) = T * (Bᴴ * B) * T := by
  rw [conjTranspose_mul, hT]; simp only [mul_assoc]

lemma pw1 (X : Matrix n n ℂ) (m : ℕ) : X ^ (2 * m) = X ^ m * X ^ m := by
  rw [two_mul, pow_add]
lemma pw2 (X : Matrix n n ℂ) (m : ℕ) : X ^ (2 * m + 1) = X ^ m * X * X ^ m := by
  rw [show 2 * m + 1 = m + 1 + m by ring, pow_add, pow_succ]
lemma pw3 (X : Matrix n n ℂ) (m : ℕ) : X ^ (2 * m + 2) = X ^ m * X * X * X ^ m := by
  rw [show 2 * m + 2 = m + 1 + 1 + m by ring, pow_add, pow_succ, pow_succ]

section
variable (P Q : Matrix n n ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hP2 : P * P = P) (hQ2 : Q * Q = Q)
include hP hQ

lemma Tpow_herm (m : ℕ) : ((P * Q * P) ^ m)ᴴ = (P * Q * P) ^ m := by
  rw [conjTranspose_pow]; congr 1; simp [conjTranspose_mul, hP, hQ, mul_assoc]

include hP2 hQ2

lemma u_nonneg (k : ℕ) : 0 ≤ ((P * Q * P) ^ k).trace := by
  have hT : ∀ m : ℕ, ((P * Q * P) ^ m)ᴴ = (P * Q * P) ^ m := Tpow_herm P Q hP hQ
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have := trNN ((P * Q * P) ^ m)
    rwa [hT, ← pw1] at this
  · have := trNN (Q * P * (P * Q * P) ^ m)
    rw [cm _ _ (hT m)] at this
    rw [pw2]
    convert this using 3
    rw [conjTranspose_mul, hP, hQ]
    simp only [mul_assoc, ← mul_assoc Q Q, hQ2]

lemma u_step_even (m : ℕ) : ((P * Q * P) ^ (2 * m)).trace - ((P * Q * P) ^ (2 * m + 1)).trace =
    (((1 - P) * (P * Q * P) ^ m)ᴴ * ((1 - P) * (P * Q * P) ^ m)).trace +
    (((1 - Q) * P * (P * Q * P) ^ m)ᴴ * ((1 - Q) * P * (P * Q * P) ^ m)).trace := by
  have hT : ∀ m : ℕ, ((P * Q * P) ^ m)ᴴ = (P * Q * P) ^ m := Tpow_herm P Q hP hQ
  rw [← trace_sub, ← trace_add, cm _ _ (hT m), cm _ _ (hT m), pw1, pw2]
  congr 1
  have hP2' : ∀ Y : Matrix n n ℂ, P * (P * Y) = P * Y := fun Y => by rw [← mul_assoc, hP2]
  have hQ2' : ∀ Y : Matrix n n ℂ, Q * (Q * Y) = Q * Y := fun Y => by rw [← mul_assoc, hQ2]
  have key : (1 - P)ᴴ * (1 - P) + ((1 - Q) * P)ᴴ * ((1 - Q) * P) = 1 - P * Q * P := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, hQ, sub_mul, mul_sub,
      one_mul, mul_one, mul_assoc, hP2, hQ2, hP2', hQ2']
    abel
  set T := (P * Q * P) ^ m
  rw [← add_mul, ← mul_add, key]
  simp only [mul_sub, sub_mul, mul_one, mul_assoc]

lemma u_step_odd (m : ℕ) : ((P * Q * P) ^ (2 * m + 1)).trace - ((P * Q * P) ^ (2 * m + 2)).trace =
    (((1 - P) * Q * P * (P * Q * P) ^ m)ᴴ * ((1 - P) * Q * P * (P * Q * P) ^ m)).trace := by
  have hT : ∀ m : ℕ, ((P * Q * P) ^ m)ᴴ = (P * Q * P) ^ m := Tpow_herm P Q hP hQ
  rw [← trace_sub, cm _ _ (hT m), pw2, pw3]
  congr 1
  have hP2' : ∀ Y : Matrix n n ℂ, P * (P * Y) = P * Y := fun Y => by rw [← mul_assoc, hP2]
  have hQ2' : ∀ Y : Matrix n n ℂ, Q * (Q * Y) = Q * Y := fun Y => by rw [← mul_assoc, hQ2]
  have key : ((1 - P) * Q * P)ᴴ * ((1 - P) * Q * P) = P * Q * P - P * Q * P * (P * Q * P) := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, hQ, sub_mul, mul_sub,
      one_mul, mul_one, mul_assoc, hP2, hQ2, hP2', hQ2']
    abel
  rw [key]
  simp only [mul_sub, sub_mul, mul_assoc]

lemma YT_zero (i : ℕ) (h : ((P * Q * P) ^ (i + 1)).trace = ((P * Q * P) ^ i).trace) :
    ∃ m, (1 - P) * Q * P * (P * Q * P) ^ m = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · refine ⟨m, ?_⟩
    have e := u_step_even P Q hP hQ hP2 hQ2 m
    rw [h, sub_self] at e
    have h1 := trNN ((1 - P) * (P * Q * P) ^ m)
    have h2 := trNN ((1 - Q) * P * (P * Q * P) ^ m)
    have h3 : (((1 - Q) * P * (P * Q * P) ^ m)ᴴ * ((1 - Q) * P * (P * Q * P) ^ m)).trace = 0 :=
      le_antisymm (by
        have hb : (((1 - Q) * P * (P * Q * P) ^ m)ᴴ * ((1 - Q) * P * (P * Q * P) ^ m)).trace =
          -(((1 - P) * (P * Q * P) ^ m)ᴴ * ((1 - P) * (P * Q * P) ^ m)).trace := by
          linear_combination -e
        rw [hb]; exact neg_nonpos.mpr h1) h2
    have h4 := trZ h3
    have h5 : Q * P * (P * Q * P) ^ m = P * (P * Q * P) ^ m := by
      rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h4; exact h4.symm
    rw [show (1 - P) * Q * P * (P * Q * P) ^ m = (1 - P) * (Q * P * (P * Q * P) ^ m) by
      simp only [mul_assoc], h5, ← mul_assoc, sub_mul, one_mul, hP2, sub_self, zero_mul]
  · refine ⟨m, ?_⟩
    have e := u_step_odd P Q hP hQ hP2 hQ2 m
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, h, sub_self] at e
    exact trZ e.symm

lemma comm_of_eq (i : ℕ) (h : ((P * Q * P) ^ (i + 1)).trace = ((P * Q * P) ^ i).trace) :
    P * Q = Q * P := by
  have hT : ∀ m : ℕ, ((P * Q * P) ^ m)ᴴ = (P * Q * P) ^ m := Tpow_herm P Q hP hQ
  set T := P * Q * P with hTdef
  set Y := (1 - P) * Q * P with hY
  have hP2' : ∀ Z : Matrix n n ℂ, P * (P * Z) = P * Z := fun Z => by rw [← mul_assoc, hP2]
  have hQ2' : ∀ Z : Matrix n n ℂ, Q * (Q * Z) = Q * Z := fun Z => by rw [← mul_assoc, hQ2]
  have key : Yᴴ * Y = T - T * T := by
    simp only [hY, hTdef, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hP, hQ, sub_mul,
      mul_sub, one_mul, mul_one, mul_assoc, hP2, hQ2, hP2', hQ2']
    abel
  obtain ⟨m, hm⟩ := YT_zero P Q hP hQ hP2 hQ2 i h
  have desc : ∀ m, Y * T ^ (m + 2) = 0 → Y * T ^ (m + 1) = 0 := by
    intro m hm
    apply trZ
    rw [cm _ _ (hT _), mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← pow_add,
      show m + 1 + (m + 1) = m + 2 + m by ring, pow_add, ← mul_assoc Y, hm, zero_mul, mul_zero,
      trace_zero]
  have hm' : Y * T ^ m = 0 := hm
  clear hm
  have hY1 : Y * T = 0 := by
    induction m with
    | zero => rw [pow_zero, mul_one] at hm'; rw [hm', zero_mul]
    | succ k ih =>
      rcases k with _ | k
      · simpa using hm'
      · exact ih (desc k hm')
  have hZ : T - T * T = 0 := by
    have hZT : (T - T * T) * T = 0 := by rw [← key, mul_assoc, hY1, mul_zero]
    have hZh : (T - T * T)ᴴ = T - T * T := by
      rw [← key, conjTranspose_mul, conjTranspose_conjTranspose]
    apply trZ
    rw [hZh, show (T - T * T) * (T - T * T) = (T - T * T) * T - ((T - T * T) * T) * T by
      noncomm_ring, hZT, zero_mul, sub_zero, trace_zero]
  have hY0 : Y = 0 := trZ (by rw [key, hZ, trace_zero])
  have h1 : Q * P = P * Q * P := by
    rw [hY, sub_mul, sub_mul, one_mul, sub_eq_zero] at hY0; exact hY0
  have h2 : P * Q = P * Q * P := by
    have := congrArg conjTranspose h1
    simpa [conjTranspose_mul, hP, hQ, mul_assoc] using this
  rw [h2, h1]

end

lemma ctr_eq {K : Type} [Field K] (φ : K →+* ℂ) (M : Matrix n n K) :
    φ (M.trace) = (φ.mapMatrix M).trace := by
  simp [Matrix.trace, map_sum]

lemma cnorm_le {z : ℂ} {N : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ (N : ℂ)) : ‖z‖ ≤ N := by
  rw [Complex.le_def] at h0 h1
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im] at h0 h1
  have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0.2.symm])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h1.1

theorem comm_K {K : Type} [Field K] [NumberField K] (E F : Matrix n n K) (hE2 : E * E = E)
    (hF2 : F * F = F)
    (hH : ∀ φ : K →+* ℂ, (φ.mapMatrix E)ᴴ = φ.mapMatrix E ∧ (φ.mapMatrix F)ᴴ = φ.mapMatrix F)
    (D : ℤ) (hD : D ≠ 0) (hint : ∀ k : ℕ, IsIntegral ℤ ((D : K) * ((E * F * E) ^ k).trace)) :
    E * F = F * E := by
  have hu : ∀ φ : K →+* ℂ, ∀ k, φ (((E * F * E) ^ k).trace) =
      ((φ.mapMatrix E * φ.mapMatrix F * φ.mapMatrix E) ^ k).trace := by
    intro φ k; rw [ctr_eq]; simp [map_pow, map_mul]
  have hanti : ∀ φ : K →+* ℂ, Antitone fun k =>
      ((φ.mapMatrix E * φ.mapMatrix F * φ.mapMatrix E) ^ k).trace := by
    intro φ
    obtain ⟨h1, h2⟩ := hH φ
    have e1 : φ.mapMatrix E * φ.mapMatrix E = φ.mapMatrix E := by rw [← map_mul, hE2]
    have e2 : φ.mapMatrix F * φ.mapMatrix F = φ.mapMatrix F := by rw [← map_mul, hF2]
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := u_step_even _ _ h1 h2 e1 e2 m
      rw [← sub_nonneg, this]
      exact add_nonneg (trNN _) (trNN _)
    · have := u_step_odd _ _ h1 h2 e1 e2 m
      rw [← sub_nonneg, show 2 * m + 1 + 1 = 2 * m + 2 by ring, this]
      exact trNN _
  set c : ℕ → K := fun k => (D : K) * ((E * F * E) ^ k).trace with hc
  have hfin := NumberField.Embeddings.finite_of_norm_le K ℂ (|(D : ℝ)| * Fintype.card n)
  obtain ⟨i, j, hij, hcij⟩ := hfin.exists_lt_map_eq_of_forall_mem (f := c) (fun k => by
    refine ⟨hint k, fun φ => ?_⟩
    obtain ⟨h1, h2⟩ := hH φ
    have e1 : φ.mapMatrix E * φ.mapMatrix E = φ.mapMatrix E := by rw [← map_mul, hE2]
    have e2 : φ.mapMatrix F * φ.mapMatrix F = φ.mapMatrix F := by rw [← map_mul, hF2]
    simp only [hc, map_mul, map_intCast, hu, norm_mul, Complex.norm_intCast]
    gcongr
    apply cnorm_le (u_nonneg _ _ h1 h2 e1 e2 k)
    have := hanti φ (Nat.zero_le k)
    simpa using this)
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hDK : (D : K) ≠ 0 := by exact_mod_cast hD
  have hij' : ((E * F * E) ^ i).trace = ((E * F * E) ^ j).trace :=
    mul_left_cancel₀ hDK hcij
  have hs := congrArg σ hij'
  rw [hu, hu] at hs
  obtain ⟨h1, h2⟩ := hH σ
  have e1 : σ.mapMatrix E * σ.mapMatrix E = σ.mapMatrix E := by rw [← map_mul, hE2]
  have e2 : σ.mapMatrix F * σ.mapMatrix F = σ.mapMatrix F := by rw [← map_mul, hF2]
  have hA := hanti σ (Nat.succ_le_of_lt hij)
  have hB := hanti σ (Nat.le_succ i)
  simp only at hA hB
  rw [← hs] at hA
  have heq := le_antisymm hB hA
  have hPQ := comm_of_eq _ _ h1 h2 e1 e2 i heq
  rw [← map_mul, ← map_mul] at hPQ
  ext a b
  have := congrFun (congrFun hPQ a) b
  simpa using σ.injective this

end X102W7

namespace X102W7B
open MonoidAlgebra OMA.S_mo_401658

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {K : Type} [Field K] [CharZero K]

def regHom : G →* Matrix G G K where
  toFun g := Matrix.of fun a b => if a = g * b then 1 else 0
  map_one' := by ext a b; simp [Matrix.one_apply]
  map_mul' g h := by
    ext a b
    simp [Matrix.mul_apply, mul_assoc]

noncomputable def reg : MonoidAlgebra K G →ₐ[K] Matrix G G K := MonoidAlgebra.lift K (Matrix G G K) G regHom

lemma reg_apply (x : MonoidAlgebra K G) (a b : G) : reg x a b = x.coeff (a * b⁻¹) := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    simp only [reg, lift_of, regHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, eq_mul_inv_iff_mul_eq, eq_comm]
  | add x y hx hy => simp [hx, hy, coeff_add]
  | smul r x hx => simp [hx, coeff_smul_apply]

lemma reg_injective : Function.Injective (reg : MonoidAlgebra K G → Matrix G G K) := by
  intro x y h
  rw [← coeff_inj]; ext g
  have := congrFun (congrFun h g) 1
  simpa [reg_apply] using this

section chars
variable (H : Subgroup G) [Fintype H]

noncomputable def toU (ψ : AddChar (Additive H) ℂ) : H →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun h => ψ (Additive.ofMul h)
      map_one' := by simp
      map_mul' := fun a b => by rw [ofMul_mul, AddChar.map_add_eq_mul] }

variable {H} (σ : K →+* ℂ) (hχ : ∀ (χ : H →* ℂˣ) (a : H), (χ a : ℂ) ∈ Set.range σ)

noncomputable def chi (ψ : AddChar (Additive H) ℂ) (h : H) : K := (hχ (toU H ψ) h).choose

lemma chi_spec (ψ : AddChar (Additive H) ℂ) (h : H) : σ (chi σ hχ ψ h) = ψ (Additive.ofMul h) := by
  show σ (hχ (toU H ψ) h).choose = _
  rw [(hχ (toU H ψ) h).choose_spec]; simp [toU]

noncomputable def chiH (ψ : AddChar (Additive H) ℂ) : H →* K where
  toFun := chi σ hχ ψ
  map_one' := σ.injective (by simp [chi_spec])
  map_mul' a b := σ.injective (by simp [chi_spec, ofMul_mul, AddChar.map_add_eq_mul])

lemma chiH_apply (ψ : AddChar (Additive H) ℂ) (h : H) : chiH σ hχ ψ h = chi σ hχ ψ h := rfl

lemma chi_mul_inv (ψ : AddChar (Additive H) ℂ) (a : H) : chi σ hχ ψ a * chi σ hχ ψ a⁻¹ = 1 := by
  rw [← chiH_apply, ← chiH_apply, ← map_mul, mul_inv_cancel, map_one]

lemma chi_mul (ψ : AddChar (Additive H) ℂ) (a b : H) :
    chi σ hχ ψ (a * b) = chi σ hχ ψ a * chi σ hχ ψ b := by
  rw [← chiH_apply, map_mul]; rfl

noncomputable def cf (ψ : AddChar (Additive H) ℂ) (h : H) : K :=
  (Fintype.card H : K)⁻¹ * chi σ hχ ψ h⁻¹

noncomputable def idem (ψ : AddChar (Additive H) ℂ) : MonoidAlgebra K G :=
  ∑ h : H, single (h : G) (cf σ hχ ψ h)

lemma single_mul_idem (ψ : AddChar (Additive H) ℂ) (a : H) :
    single (a : G) 1 * idem σ hχ ψ = chi σ hχ ψ a • idem σ hχ ψ := by
  simp only [idem, Finset.mul_sum, single_mul_single, one_mul, Finset.smul_sum, smul_single']
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, cf, _root_.mul_inv_rev, chi_mul]
  congr 1
  linear_combination (-((Fintype.card H : K)⁻¹ * chi σ hχ ψ h⁻¹)) * chi_mul_inv σ hχ ψ a

lemma idem_mul_single (ψ : AddChar (Additive H) ℂ) (a : H) :
    idem σ hχ ψ * single (a : G) 1 = chi σ hχ ψ a • idem σ hχ ψ := by
  simp only [idem, Finset.sum_mul, single_mul_single, mul_one, Finset.smul_sum, smul_single']
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, cf, _root_.mul_inv_rev, chi_mul]
  congr 1
  linear_combination (-((Fintype.card H : K)⁻¹ * chi σ hχ ψ h⁻¹)) * chi_mul_inv σ hχ ψ a

lemma mem_lemma (ψ : AddChar (Additive H) ℂ) (x : MonoidAlgebra K G)
    (hx : x ∈ subgroupSubalgebra K H) :
    ∃ c : K, idem σ hχ ψ * x = c • idem σ hχ ψ ∧ x * idem σ hχ ψ = c • idem σ hχ ψ := by
  obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.mp hx
  clear hx
  induction y using MonoidAlgebra.induction_on with
  | of m =>
    refine ⟨chi σ hχ ψ m, ?_, ?_⟩
    · have := idem_mul_single σ hχ ψ m
      convert this using 2
      simp [MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.of_apply]
    · have := single_mul_idem σ hχ ψ m
      convert this using 2
      simp [MonoidAlgebra.mapDomainAlgHom, MonoidAlgebra.of_apply]
  | add x y hx hy =>
    obtain ⟨c1, h1, h1'⟩ := hx
    obtain ⟨c2, h2, h2'⟩ := hy
    exact ⟨c1 + c2, by rw [map_add, mul_add, h1, h2, add_smul],
      by rw [map_add, add_mul, h1', h2', add_smul]⟩
  | smul r x hx =>
    obtain ⟨c, h1, h1'⟩ := hx
    exact ⟨r * c, by rw [map_smul, mul_smul_comm, h1, smul_smul],
      by rw [map_smul, smul_mul_assoc, h1', smul_smul]⟩

lemma idem_idem (ψ : AddChar (Additive H) ℂ) : idem σ hχ ψ * idem σ hχ ψ = idem σ hχ ψ := by
  have e1 : idem σ hχ ψ = ∑ h : H, cf σ hχ ψ h • single (h : G) 1 := by
    simp only [idem, smul_single', mul_one]
  conv_lhs => arg 1; rw [e1]
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc, single_mul_idem, smul_smul, ← Finset.sum_smul]
  have : ∑ h : H, cf σ hχ ψ h * chi σ hχ ψ h = 1 := by
    simp only [cf]
    have : ∀ h : H, (Fintype.card H : K)⁻¹ * chi σ hχ ψ h⁻¹ * chi σ hχ ψ h =
        (Fintype.card H : K)⁻¹ := by
      intro h; rw [mul_assoc, ← chi_mul, inv_mul_cancel, ← chiH_apply, map_one, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [this, one_smul]

lemma idem_coeff_mem (ψ : AddChar (Additive H) ℂ) (h : H) :
    (idem σ hχ ψ).coeff h = cf σ hχ ψ h := by
  simp only [idem, coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single h]
  · simp
  · intro b _ hb; rw [if_neg]; intro h'; exact hb (Subtype.ext h')
  · simp

lemma idem_coeff_nmem (ψ : AddChar (Additive H) ℂ) (g : G) (hg : g ∉ H) :
    (idem σ hχ ψ).coeff g = 0 := by
  simp only [idem, coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [if_neg]; rintro rfl; exact hg b.2

lemma idem_ne (ψ : AddChar (Additive H) ℂ) : idem σ hχ ψ ≠ 0 := by
  intro h
  have := idem_coeff_mem σ hχ ψ 1
  rw [h] at this
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, cf, inv_one] at this
  have h1 : chi σ hχ ψ 1 = 1 := by
    rw [← chiH_apply]; simp
  rw [h1, mul_one, eq_comm, inv_eq_zero] at this
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') this

lemma idem_mem (ψ : AddChar (Additive H) ℂ) : idem σ hχ ψ ∈ subgroupSubalgebra K H := by
  refine Subalgebra.mem_map.mpr ⟨∑ h : H, single h (cf σ hχ ψ h), trivial, ?_⟩
  simp [idem, map_sum, MonoidAlgebra.mapDomainAlgHom]

lemma idem_prim (ψ : AddChar (Additive H) ℂ) :
    idem σ hχ ψ ∈ primitiveIdempotents K H := by
  refine ⟨⟨idem σ hχ ψ, idem_mem σ hχ ψ⟩, ⟨fun h => idem_ne σ hχ ψ (congrArg Subtype.val h),
    Subtype.ext (idem_idem σ hχ ψ), ?_⟩, rfl⟩
  intro e1 e2 h1 h2 h12 h21 hs
  have hs' : idem σ hχ ψ = (e1 : MonoidAlgebra K G) + e2 := congrArg Subtype.val hs
  have h1' : (e1 : MonoidAlgebra K G) * e1 = e1 := congrArg Subtype.val h1
  have h21' : (e2 : MonoidAlgebra K G) * e1 = 0 := congrArg Subtype.val h21
  obtain ⟨c, hc, -⟩ := mem_lemma σ hχ ψ (e1 : MonoidAlgebra K G) e1.2
  have k1 : idem σ hχ ψ * e1 = e1 := by rw [hs', add_mul, h1', h21', add_zero]
  rw [k1] at hc
  rw [hc, smul_mul_smul_comm, idem_idem] at h1'
  have h3 : (c * c - c) • idem σ hχ ψ = 0 := by rw [sub_smul, h1', sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [← h4]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases this with rfl | rfl
    · left; apply Subtype.ext; rw [hc, zero_smul]; rfl
    · right; apply Subtype.ext
      have : (e2 : MonoidAlgebra K G) = idem σ hχ ψ - e1 := by rw [hs', add_sub_cancel_left]
      rw [this, hc, one_smul, sub_self]; rfl
  · exact absurd h4 (idem_ne σ hχ ψ)

lemma span_single (hH : ∀ a b : H, a * b = b * a) (a : H) :
    letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hH }
    single (a : G) (1 : K) = ∑ ψ : AddChar (Additive H) ℂ, chi σ hχ ψ a • idem σ hχ ψ := by
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hH }
  have hs : ∀ h : H, ∑ ψ : AddChar (Additive H) ℂ, chi σ hχ ψ h =
      if h = 1 then (Fintype.card H : K) else 0 := by
    intro h; apply σ.injective
    simp only [map_sum, chi_spec]
    rw [AddChar.sum_apply_eq_ite]
    by_cases h1 : h = 1
    · subst h1; simp
    · rw [if_neg, if_neg h1, map_zero]; simpa using h1
  simp only [idem, Finset.smul_sum, smul_single']
  rw [Finset.sum_comm]
  have hterm : ∀ h : H, ∑ ψ : AddChar (Additive H) ℂ, single (h : G) (chi σ hχ ψ a * cf σ hχ ψ h)
      = if a = h then single (h : G) (1 : K) else 0 := by
    intro h
    have := map_sum (singleAddHom (R := K) (h : G)) (fun ψ => chi σ hχ ψ a * cf σ hχ ψ h)
      Finset.univ
    simp only [singleAddHom_apply] at this
    rw [← this]
    have e : ∑ ψ : AddChar (Additive H) ℂ, chi σ hχ ψ a * cf σ hχ ψ h =
        (Fintype.card H : K)⁻¹ * ∑ ψ : AddChar (Additive H) ℂ, chi σ hχ ψ (a * h⁻¹) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [cf, chi_mul]; ring
    rw [e, hs]
    by_cases hah : a = h
    · subst hah; simp
    · rw [if_neg (fun h' => hah (mul_inv_eq_one.mp h')), if_neg hah, mul_zero, MonoidAlgebra.single_zero]
  simp only [hterm]
  rw [Finset.sum_ite_eq]; simp

lemma chi_pow_card (ψ : AddChar (Additive H) ℂ) (x : H) : chi σ hχ ψ x ^ Fintype.card H = 1 := by
  rw [← chiH_apply, ← map_pow, pow_card_eq_one, map_one]

lemma herm (ψ : AddChar (Additive H) ℂ) (φ : K →+* ℂ) :
    (φ.mapMatrix (reg (idem σ hχ ψ)))ᴴ = φ.mapMatrix (reg (idem σ hχ ψ)) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, reg_apply]
  have hg : b * a⁻¹ = (a * b⁻¹)⁻¹ := by simp [_root_.mul_inv_rev]
  rw [hg]
  generalize a * b⁻¹ = g
  by_cases hgH : g ∈ H
  · set x : H := ⟨g, hgH⟩
    have e1 : g = (x : G) := rfl
    have e2 : g⁻¹ = ((x⁻¹ : H) : G) := rfl
    rw [e2, e1, idem_coeff_mem, idem_coeff_mem, cf, cf, inv_inv, map_mul, map_mul, star_mul',
      map_inv₀, map_natCast, star_inv₀, star_natCast]
    congr 1
    have hz : ‖φ (chi σ hχ ψ x)‖ = 1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card H)
      · rw [← map_pow, chi_pow_card, map_one]
      · exact Fintype.card_pos.ne'
    rw [Complex.star_def, ← Complex.inv_eq_conj hz]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, chi_mul_inv, map_one]
  · have hgi : g⁻¹ ∉ H := fun h => hgH (by simpa using H.inv_mem h)
    rw [idem_coeff_nmem _ _ _ _ hgH, idem_coeff_nmem _ _ _ _ hgi]; simp

end chars

open NumberField in
lemma integ {K : Type} [Field K] [NumberField K] (S : Set (MonoidAlgebra K G))
    (hfin : Module.Finite (𝓞 K) (Algebra.adjoin (𝓞 K) S))
    (L : MonoidAlgebra K G →ₗ[K] K) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ r ∈ Algebra.adjoin (𝓞 K) S, IsIntegral ℤ ((D : K) * L r) := by
  classical
  obtain ⟨s, hs⟩ := hfin.fg_top
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (L := K)
    (Finset.image (fun r : Algebra.adjoin (𝓞 K) S => L (r : MonoidAlgebra K G)) s)
  refine ⟨y, hy0, fun r hr => ?_⟩
  have hr' : (⟨r, hr⟩ : Algebra.adjoin (𝓞 K) S) ∈ Submodule.span (𝓞 K) (s : Set _) := by
    rw [hs]; trivial
  have key : ∀ z ∈ Submodule.span (𝓞 K) (s : Set (Algebra.adjoin (𝓞 K) S)),
      IsIntegral ℤ ((y : K) * L (z : MonoidAlgebra K G)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have := hy (L z) (Finset.mem_image_of_mem
        (fun r : Algebra.adjoin (𝓞 K) S => L (r : MonoidAlgebra K G)) hz)
      rwa [zsmul_eq_mul] at this
    | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : K))
    | add x z _ _ hx hz => simpa [mul_add] using hx.add hz
    | smul a z _ hz =>
      have e : ((a • z : Algebra.adjoin (𝓞 K) S) : MonoidAlgebra K G) =
          (a : K) • (z : MonoidAlgebra K G) := by
        rw [Subalgebra.coe_smul]; exact (algebraMap_smul K a (z : MonoidAlgebra K G)).symm
      rw [e, map_smul, smul_eq_mul, mul_left_comm]
      exact (NumberField.RingOfIntegers.isIntegral_coe a).mul hz
  exact key _ hr'

end X102W7B

open X102W7B NumberField OMA.S_mo_401658 in
theorem OMA.solution : type_of% @OMA.S_mo_401658.main := by
  intro G _ _ A B hA hB K _ _ hχA hχB hfin a ha b hb
  classical
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have hχA' : ∀ (χ : A →* ℂˣ) (x : A), (χ x : ℂ) ∈ Set.range σ := fun χ x => hχA σ χ x
  have hχB' : ∀ (χ : B →* ℂˣ) (x : B), (χ x : ℂ) ∈ Set.range σ := fun χ x => hχB σ χ x
  have hA' : ∀ x y : A, x * y = y * x := fun x y => Subtype.ext (hA x x.2 y y.2)
  have hB' : ∀ x y : B, x * y = y * x := fun x y => Subtype.ext (hB x x.2 y y.2)
  obtain ⟨D, hD, hDint⟩ := integ _ hfin
    ((Matrix.traceLinearMap G K K).comp (reg : MonoidAlgebra K G →ₐ[K] Matrix G G K).toLinearMap)
  have key : ∀ e f : MonoidAlgebra K G,
      e ∈ primitiveIdempotents K A ∪ primitiveIdempotents K B →
      f ∈ primitiveIdempotents K A ∪ primitiveIdempotents K B →
      (∀ φ : K →+* ℂ, (φ.mapMatrix (reg e))ᴴ = φ.mapMatrix (reg e)) →
      (∀ φ : K →+* ℂ, (φ.mapMatrix (reg f))ᴴ = φ.mapMatrix (reg f)) →
      e * e = e → f * f = f → e * f = f * e := by
    intro e f he hf hhe hhf he2 hf2
    have := X102W7.comm_K (reg e) (reg f) (by rw [← map_mul, he2]) (by rw [← map_mul, hf2])
      (fun φ => ⟨hhe φ, hhf φ⟩) D hD (fun k => by
        have := hDint ((e * f * e) ^ k) (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ (Algebra.subset_adjoin he) (Algebra.subset_adjoin hf))
          (Algebra.subset_adjoin he)) k)
        simpa [map_pow, map_mul] using this)
    apply reg_injective
    rw [map_mul, map_mul, this]
  have hcomm : ∀ (ψ : AddChar (Additive A) ℂ) (ψ' : AddChar (Additive B) ℂ),
      idem σ hχA' ψ * idem σ hχB' ψ' = idem σ hχB' ψ' * idem σ hχA' ψ := fun ψ ψ' =>
    key _ _ (Or.inl (idem_prim σ hχA' ψ)) (Or.inr (idem_prim σ hχB' ψ')) (herm σ hχA' ψ)
      (herm σ hχB' ψ') (idem_idem σ hχA' ψ) (idem_idem σ hχB' ψ')
  have h1 := span_single σ hχA' hA' ⟨a, ha⟩
  have h2 := span_single σ hχB' hB' ⟨b, hb⟩
  have hc : Commute (MonoidAlgebra.single a (1 : K)) (MonoidAlgebra.single b (1 : K)) := by
    rw [show a = ((⟨a, ha⟩ : A) : G) from rfl, show b = ((⟨b, hb⟩ : B) : G) from rfl, h1, h2]
    exact Commute.sum_left _ _ _ fun ψ _ => Commute.sum_right _ _ _ fun ψ' _ =>
      ((show Commute _ _ from hcomm ψ ψ').smul_left _).smul_right _
  have := hc.eq
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at this
  exact MonoidAlgebra.single_left_injective one_ne_zero this
