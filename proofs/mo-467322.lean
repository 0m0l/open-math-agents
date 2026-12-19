
import OMAStatements.S_mo_467322
import Mathlib
open Polynomial
open scoped commutatorElement

namespace OMA.Aux467322
open OMA.S_mo_467322

noncomputable instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

noncomputable def eZ (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := (Y 0 1 + Y 1 0) / 3
noncomputable def fZ (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := (Y 1 1 - Y 0 0) / 3

noncomputable def good (Y : Matrix (Fin 2) (Fin 2) ℤ) : Prop := 3 * eZ Y = Y 0 1 + Y 1 0 ∧ 3 * fZ Y = Y 1 1 - Y 0 0

noncomputable def mat {S : Type*} [CommRing S] (ι : S) (Y : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) S :=
  !![(Y 0 0 : S) + (Y 0 1 : S) * ι, 3 * (Y 0 1 : S); (eZ Y : S) + (fZ Y : S) * ι, (Y 1 1 : S) - (Y 0 1 : S) * ι]

theorem eZ_mul (Y Y' : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) (hY' : good Y') :
    eZ (Y * Y') = eZ Y * Y' 0 0 - fZ Y * Y' 0 1 + Y 1 1 * eZ Y' + Y 0 1 * fZ Y' := by
  have h : (Y * Y') 0 1 + (Y * Y') 1 0 =
      3 * (eZ Y * Y' 0 0 - fZ Y * Y' 0 1 + Y 1 1 * eZ Y' + Y 0 1 * fZ Y') := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(Y' 0 0)) * hY.1 + (Y' 0 1) * hY.2 - (Y 1 1) * hY'.1 - (Y 0 1) * hY'.2
  rw [eZ, h, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem fZ_mul (Y Y' : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) (hY' : good Y') :
    fZ (Y * Y') = eZ Y * Y' 0 1 + fZ Y * Y' 0 0 + Y 1 1 * fZ Y' - Y 0 1 * eZ Y' := by
  have h : (Y * Y') 1 1 - (Y * Y') 0 0 =
      3 * (eZ Y * Y' 0 1 + fZ Y * Y' 0 0 + Y 1 1 * fZ Y' - Y 0 1 * eZ Y') := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(Y' 0 1)) * hY.1 - (Y' 0 0) * hY.2 - (Y 1 1) * hY'.2 + (Y 0 1) * hY'.1
  rw [fZ, h, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem good_mul (Y Y' : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) (hY' : good Y') : good (Y * Y') := by
  constructor
  · rw [eZ_mul Y Y' hY hY']
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Y' 0 0) * hY.1 - (Y' 0 1) * hY.2 + (Y 1 1) * hY'.1 + (Y 0 1) * hY'.2
  · rw [fZ_mul Y Y' hY hY']
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Y' 0 1) * hY.1 + (Y' 0 0) * hY.2 + (Y 1 1) * hY'.2 - (Y 0 1) * hY'.1

theorem good_cast {S : Type*} [CommRing S] (Y : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) :
    (3 : S) * (eZ Y : S) = (Y 0 1 : S) + (Y 1 0 : S) ∧ (3 : S) * (fZ Y : S) = (Y 1 1 : S) - (Y 0 0 : S) := by
  constructor
  · exact_mod_cast congrArg (Int.cast : ℤ → S) hY.1
  · exact_mod_cast congrArg (Int.cast : ℤ → S) hY.2

theorem mat_mul {S : Type*} [CommRing S] (ι : S) (hι : ι * ι = -1) (Y Y' : Matrix (Fin 2) (Fin 2) ℤ)
    (hY : good Y) (hY' : good Y') : mat ι (Y * Y') = mat ι Y * mat ι Y' := by
  obtain ⟨E1, F1⟩ := good_cast (S := S) Y hY
  obtain ⟨E2, F2⟩ := good_cast (S := S) Y' hY'
  have he := eZ_mul Y Y' hY hY'
  have hf := fZ_mul Y Y' hY hY'
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Int.cast_add, Int.cast_mul]
    linear_combination (-((Y 0 1 : S) * (Y' 0 1 : S))) * hι - (Y 0 1 : S) * E2 - (Y 0 1 : S) * ι * F2
  · simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Int.cast_add, Int.cast_mul]
    ring
  · simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Int.cast_add, Int.cast_mul, he, hf, Int.cast_sub]
    linear_combination ((Y 0 1 : S) * (fZ Y' : S) - (fZ Y : S) * (Y' 0 1 : S)) * hι
  · simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Int.cast_add, Int.cast_mul]
    linear_combination (-(Y' 0 1 : S)) * E1 - ((Y 0 1 : S) * (Y' 0 1 : S)) * hι - (Y' 0 1 : S) * ι * F1

theorem mat_det {S : Type*} [CommRing S] (ι : S) (hι : ι * ι = -1) (Y : Matrix (Fin 2) (Fin 2) ℤ)
    (hY : good Y) (hdet : Y.det = 1) : (mat ι Y).det = 1 := by
  obtain ⟨E1, F1⟩ := good_cast (S := S) Y hY
  rw [Matrix.det_fin_two] at hdet
  have hd : (Y 0 0 : S) * (Y 1 1 : S) - (Y 0 1 : S) * (Y 1 0 : S) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → S) hdet
  rw [mat, Matrix.det_fin_two_of]
  linear_combination hd - ((Y 0 1 : S) * (Y 0 1 : S)) * hι - (Y 0 1 : S) * E1 - (Y 0 1 : S) * ι * F1

theorem mat_map {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (ι : S) (Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (mat ι Y).map φ = mat (φ ι) Y := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [mat, map_ofNat]

theorem mat_conj {S : Type*} [CommRing S] (ι : S) (Y : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) :
    mat (-ι) Y * !![3, 0; 2 * ι, 3] = !![3, 0; 2 * ι, 3] * mat ι Y := by
  obtain ⟨E1, F1⟩ := good_cast (S := S) Y hY
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · ring
  · ring
  · linear_combination (-2 * ι) * F1
  · ring

noncomputable def A5 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 4; 0, 1], by decide⟩
noncomputable def B5 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨!![1, 0; 4, 1], by decide⟩

theorem relA : (B5 * A5 * B5 * B5) * (A5 * A5) = A5 * (A5 * A5) * (B5 * A5 * B5 * B5) := by decide
theorem relB : (A5 * A5 * B5 * A5) * (B5 * B5) = B5 * (B5 * B5) * (A5 * A5 * B5 * A5) := by decide

theorem comm_of_rel {G : Type*} [Group G] (x P Q : G) (h : P * Q = x * Q * P) : ⁅P, Q⁆ = x := by
  rw [commutatorElement_def, h]; group

theorem not_solvable_of_image {Γ Q : Type*} [Group Γ] [Group Q] (ρ : Γ →* Q) (S : Subgroup Q)
    (hS : S ≤ ⁅S, S⁆) (hr : S ≤ ρ.range) (hne : S ≠ ⊥) : ¬ Group.IsSolvable Γ := by
  intro hsol
  obtain ⟨n, hn⟩ := hsol.solvable
  have key : ∀ k, S ≤ (derivedSeries Γ k).map ρ := by
    intro k
    induction k with
    | zero => rw [derivedSeries_zero, ← MonoidHom.range_eq_map]; exact hr
    | succ k ih =>
      rw [derivedSeries_succ, Subgroup.map_commutator]
      exact hS.trans (Subgroup.commutator_mono ih ih)
  have := key n
  rw [hn, Subgroup.map_bot] at this
  exact hne (le_bot_iff.mp this)

theorem S5_perfect : Subgroup.closure {A5, B5} ≤ ⁅Subgroup.closure {A5, B5}, Subgroup.closure {A5, B5}⁆ := by
  rw [Subgroup.closure_le]
  have hA : A5 ∈ Subgroup.closure {A5, B5} := Subgroup.subset_closure (by simp)
  have hB : B5 ∈ Subgroup.closure {A5, B5} := Subgroup.subset_closure (by simp)
  intro x hx
  rcases hx with rfl | hx
  · have := Subgroup.commutator_mem_commutator (mul_mem (mul_mem (mul_mem hB hA) hB) hB) (mul_mem hA hA)
    rwa [comm_of_rel _ _ _ relA] at this
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have := Subgroup.commutator_mem_commutator (mul_mem (mul_mem (mul_mem hA hA) hB) hA) (mul_mem hB hB)
    rwa [comm_of_rel _ _ _ relB] at this

theorem S5_ne : Subgroup.closure {A5, B5} ≠ ⊥ := by
  intro h
  have hA : A5 ∈ Subgroup.closure {A5, B5} := Subgroup.subset_closure (by simp)
  rw [h, Subgroup.mem_bot] at hA
  exact absurd hA (by decide)

section core
variable {L : Type*} [Field L] [Algebra ℚ_[3] L]

noncomputable def alg3 (L : Type*) [Field L] [Algebra ℚ_[3] L] : Algebra ℤ_[3] L :=
  ((algebraMap ℚ_[3] L).comp PadicInt.Coe.ringHom).toAlgebra

theorem mem_R (x : L) : x ∈ ringOfIntegers 3 L ↔ @IsIntegral ℤ_[3] L _ _ (alg3 L) x := Iff.rfl

theorem tower : @IsScalarTower ℤ_[3] ℚ_[3] L _ _ (alg3 L).toSMul := by
  letI := alg3 L
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem algebraMap_mem (z : ℤ_[3]) : algebraMap ℚ_[3] L z ∈ ringOfIntegers 3 L := by
  letI := alg3 L
  exact isIntegral_algebraMap (x := z)

theorem int_of_fixed_aux (q : ℚ_[3]) (hq : algebraMap ℚ_[3] L q ∈ ringOfIntegers 3 L) :
    ∃ z : ℤ_[3], (z : ℚ_[3]) = q := by
  letI := alg3 L
  haveI := tower (L := L)
  rw [mem_R] at hq
  have h2 : IsIntegral ℤ_[3] q := (isIntegral_algebraMap_iff (algebraMap ℚ_[3] L).injective).mp hq
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨z, hz⟩

theorem map_mem (σ : L ≃ₐ[ℚ_[3]] L) (x : L) (hx : x ∈ ringOfIntegers 3 L) :
    σ x ∈ ringOfIntegers 3 L := by
  letI := alg3 L
  haveI := tower (L := L)
  rw [mem_R] at hx ⊢
  exact hx.map (σ.toAlgHom.restrictScalars ℤ_[3])

variable (σ : L ≃ₐ[ℚ_[3]] L)

theorem int_of_fixed (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (x : L) (hx : x ∈ ringOfIntegers 3 L) (hσ : σ x = x) :
    ∃ z : ℤ_[3], algebraMap ℚ_[3] L z = x := by
  obtain ⟨q, rfl⟩ := hfix x hσ
  obtain ⟨z, rfl⟩ := int_of_fixed_aux q hx
  exact ⟨z, rfl⟩

theorem three_mem_jac (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) :
    (3 : ringOfIntegers 3 L) ∈ Ring.jacobson (ringOfIntegers 3 L) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hyR : (y : L) ∈ ringOfIntegers 3 L := y.2
  have hσy := map_mem σ _ hyR
  set x : L := (y : L) * 3 + 1 with hxdef
  have c3R : ((3 : ringOfIntegers 3 L) : L) = 3 := map_ofNat (ringOfIntegers 3 L).subtype 3
  have hxR : x ∈ ringOfIntegers 3 L := by
    have := (y * 3 + 1 : ringOfIntegers 3 L).2
    simpa [x, c3R] using this
  obtain ⟨t1, ht1⟩ := int_of_fixed σ hfix hinv ((y : L) + σ y)
    (Subring.add_mem _ hyR hσy) (by simp [hinv, add_comm])
  obtain ⟨t2, ht2⟩ := int_of_fixed σ hfix hinv ((y : L) * σ y)
    (Subring.mul_mem _ hyR hσy) (by simp [hinv, mul_comm])
  set z0 : ℤ_[3] := 1 + 3 * t1 + 9 * t2
  have hz0 : IsUnit z0 := by
    have : z0 = 1 - (-(3 * (t1 + 3 * t2))) := by simp only [z0]; ring
    rw [this]
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    rw [PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]
    exact Dvd.dvd.neg_right (dvd_mul_right _ _)
  have c3 : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := map_ofNat PadicInt.Coe.ringHom 3
  have c9 : ((9 : ℤ_[3]) : ℚ_[3]) = 9 := map_ofNat PadicInt.Coe.ringHom 9
  have hn : x * σ x = algebraMap ℚ_[3] L z0 := by
    have e1 : ((z0 : ℤ_[3]) : ℚ_[3]) = 1 + 3 * (t1 : ℚ_[3]) + 9 * (t2 : ℚ_[3]) := by
      simp only [z0, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one, c3, c9]
    rw [e1]
    simp only [map_add, map_mul, map_one, map_ofNat, x]
    rw [ht1, ht2]; ring
  obtain ⟨u, hu⟩ := hz0
  set w : L := algebraMap ℚ_[3] L ((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) with hw
  have hinvR : w ∈ ringOfIntegers 3 L := algebraMap_mem _
  have hσxR : σ x ∈ ringOfIntegers 3 L := map_mem σ _ hxR
  refine ⟨⟨σ x * w, Subring.mul_mem _ hσxR hinvR⟩, ?_⟩
  rw [Ideal.mem_bot]
  apply Subtype.ext
  have h1 : ((u : ℤ_[3]) : ℚ_[3]) * (((u⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) : ℚ_[3]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  have h2 : algebraMap ℚ_[3] L (u : ℤ_[3]) * w = 1 := by
    rw [hw, ← map_mul, h1, map_one]
  rw [hu] at h2
  push_cast
  rw [c3R]
  linear_combination w * hn + h2 - (w * σ x) * hxdef

end core
section Hpart
variable {R : Type*} [CommRing R] (m : Ideal R)

theorem pow_expand (Y : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    ∃ P : Matrix (Fin 2) (Fin 2) R, (1 + Y) ^ k = 1 + (k : R) • Y + Y * Y * P := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P + (k : R) • 1 + P * Y, ?_⟩
    rw [pow_succ, hP]
    simp only [Nat.cast_succ, add_smul, one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    abel

theorem kernel_step (Y : Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hk : IsUnit (k : R))
    (hY : (1 + Y) ^ k = 1) (j : ℕ) (hj : 1 ≤ j) (h : ∀ a b, Y a b ∈ m ^ j) :
    ∀ a b, Y a b ∈ m ^ (j + 1) := by
  obtain ⟨P, hP⟩ := pow_expand Y k
  rw [hY] at hP
  have hkY : (k : R) • Y = -(Y * Y * P) := by
    have h2 : (k : R) • Y = ((1 : Matrix (Fin 2) (Fin 2) R) + (k : R) • Y + Y * Y * P) - 1 - Y * Y * P := by abel
    rw [h2, ← hP]; abel
  intro a b
  have hYY : ∀ c d, (Y * Y * P) c d ∈ m ^ (j + 1) := by
    intro c d
    have hle : m ^ (j + j) ≤ m ^ (j + 1) := Ideal.pow_le_pow_right (by omega)
    apply hle
    rw [pow_add]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine Ideal.add_mem _ ?_ ?_ <;>
    · apply Ideal.mul_mem_right
      refine Ideal.add_mem _ ?_ ?_ <;> exact Ideal.mul_mem_mul (h _ _) (h _ _)
  have e := congrArg (fun M => M a b) hkY
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at e
  obtain ⟨u, hu⟩ := hk
  have : Y a b = (↑u⁻¹ : R) * ((k : R) * Y a b) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this, e]
  exact Ideal.mul_mem_left _ _ (neg_mem (hYY a b))

theorem kernel_lemma (hint : ∀ x : R, (∀ j, x ∈ m ^ j) → x = 0)
    (Y : Matrix (Fin 2) (Fin 2) R) (k : ℕ) (hk : IsUnit (k : R))
    (hY : (1 + Y) ^ k = 1) (h : ∀ a b, Y a b ∈ m) : Y = 0 := by
  have hall : ∀ j, ∀ a b, Y a b ∈ m ^ (j + 1) := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih => exact kernel_step m Y k hk hY (j + 1) (by omega) ih
  ext a b
  apply hint
  intro j
  exact Ideal.pow_le_pow_right (Nat.le_succ j) (hall j a b)

theorem H_comm (hint : ∀ x : R, (∀ j, x ∈ m ^ j) → x = 0) (h3 : (3 : R) ∈ m)
    (hunit : ∀ k : ℕ, Nat.Coprime k 3 → IsUnit (k : R))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) R)) [Finite H]
    (hcop : Nat.Coprime (Nat.card H) 3)
    (h01 : ∀ h ∈ H, (h : Matrix (Fin 2) (Fin 2) R) 0 1 ∈ m) : IsMulCommutative H := by
  have hm00 : ∀ g ∈ H, ∀ g' ∈ H, Ideal.Quotient.mk m (((g * g' : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 0 0) = Ideal.Quotient.mk m ((g : Matrix (Fin 2) (Fin 2) R) 0 0) *
      Ideal.Quotient.mk m ((g' : Matrix (Fin 2) (Fin 2) R) 0 0) := by
    intro g hg g' _
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (h01 g hg), zero_mul, add_zero]
  have hm11 : ∀ g ∈ H, ∀ g' ∈ H, Ideal.Quotient.mk m (((g * g' : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 1) = Ideal.Quotient.mk m ((g : Matrix (Fin 2) (Fin 2) R) 1 1) *
      Ideal.Quotient.mk m ((g' : Matrix (Fin 2) (Fin 2) R) 1 1) := by
    intro g _ g' hg'
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (h01 g' hg'), mul_zero, zero_add]
  refine ⟨⟨fun a b => ?_⟩⟩
  set c : H := a * b * a⁻¹ * b⁻¹ with hc
  have hcH : ((c : Matrix.GeneralLinearGroup (Fin 2) R)) = (a : Matrix.GeneralLinearGroup (Fin 2) R) * b *
      (a : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ * (b : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ := by
    simp [hc]
  have hinv00 : ∀ g ∈ H, Ideal.Quotient.mk m ((g : Matrix (Fin 2) (Fin 2) R) 0 0) *
      Ideal.Quotient.mk m (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0) = 1 := by
    intro g hg
    rw [← hm00 g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel]; simp
  have hinv11 : ∀ g ∈ H, Ideal.Quotient.mk m ((g : Matrix (Fin 2) (Fin 2) R) 1 1) *
      Ideal.Quotient.mk m (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1) = 1 := by
    intro g hg
    rw [← hm11 g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel]; simp
  have ha := a.2; have hb := b.2
  have hai := H.inv_mem a.2; have hbi := H.inv_mem b.2
  have hab := H.mul_mem ha hb
  have haba := H.mul_mem hab hai
  have c00 : Ideal.Quotient.mk m (((c : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0) = 1 := by
    rw [hcH, hm00 _ haba _ hbi, hm00 _ hab _ hai, hm00 _ ha _ hb]
    linear_combination (Ideal.Quotient.mk m (((b : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0) *
      Ideal.Quotient.mk m ((((b : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0)) * hinv00 _ ha + hinv00 _ hb
  have c11 : Ideal.Quotient.mk m (((c : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1) = 1 := by
    rw [hcH, hm11 _ haba _ hbi, hm11 _ hab _ hai, hm11 _ ha _ hb]
    linear_combination (Ideal.Quotient.mk m (((b : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1) *
      Ideal.Quotient.mk m ((((b : Matrix.GeneralLinearGroup (Fin 2) R)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 1 1)) * hinv11 _ ha + hinv11 _ hb
  set Y : Matrix (Fin 2) (Fin 2) R := ((c : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) - 1
    with hY
  have Y00 : Y 0 0 ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [Y, c00]
  have Y11 : Y 1 1 ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [Y, c11]
  have Y01 : Y 0 1 ∈ m := by simpa [Y] using h01 _ c.2
  have YY : ∀ a b, (Y * Y) a b ∈ m := by
    intro a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ Y00) (Ideal.mul_mem_right _ _ Y01)
    · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ Y00) (Ideal.mul_mem_right _ _ Y01)
    · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ Y00) (Ideal.mul_mem_right _ _ Y11)
    · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ Y01) (Ideal.mul_mem_left _ _ Y11)
  set D : Matrix (Fin 2) (Fin 2) R := (((c ^ 3 : H) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) - 1 with hD
  have hDe : D = (3 : R) • Y + (3 : R) • (Y * Y) + Y * Y * Y := by
    have : (((c ^ 3 : H) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = (1 + Y) ^ 3 := by
      simp [Y, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    rw [hD, this]
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.one_mul]
    module
  have hDm : ∀ a b, D a b ∈ m := by
    intro a b
    rw [hDe]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h3) (Ideal.mul_mem_right _ _ h3)) ?_
    simp only [Matrix.mul_apply (M := Y * Y), Fin.sum_univ_two]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (YY _ _)) (Ideal.mul_mem_right _ _ (YY _ _))
  have hk : Nat.Coprime (orderOf c) 3 := Nat.Coprime.coprime_dvd_left (orderOf_dvd_natCard c) hcop
  have hpow : (1 + D) ^ (orderOf c) = 1 := by
    have : 1 + D = (((c ^ 3 : H) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by rw [hD]; abel
    rw [this, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, ← pow_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]
    rfl
  have hD0 := kernel_lemma m hint D (orderOf c) (hunit _ hk) hpow hDm
  have hc3 : c ^ 3 = 1 := by
    apply Subtype.ext; apply Units.ext
    have : (((c ^ 3 : H) : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      have := congrArg (· + 1) hD0; simpa [hD] using this
    simpa using this
  have hdvd : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc3
  have h1 : orderOf c = 1 := Nat.Coprime.eq_one_of_dvd hk hdvd
  have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
  rw [hc] at hc1
  have := congrArg (· * b * a) hc1
  simp only [one_mul, inv_mul_cancel_right] at this
  simpa [mul_assoc] using this

end Hpart
theorem a01_mem {R : Type*} [CommRing R] (m : Ideal R) (hm : m.IsRadical)
    (A B : Matrix (Fin 2) (Fin 2) R) (hAB : A * B = 1) (hW : B 0 1 * A 0 1 ∈ m) : A 0 1 ∈ m := by
  apply hm
  refine ⟨2, ?_⟩
  have e01 := congrArg (fun M => M 0 1) hAB
  have e11 := congrArg (fun M => M 1 1) hAB
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e11
  have : A 0 1 ^ 2 = (A 1 0 * A 0 1 - A 1 1 * A 0 0) * (B 0 1 * A 0 1) := by
    linear_combination (-(A 0 1 ^ 2)) * e11 + (A 1 1 * A 0 1) * e01
  rw [this]; exact Ideal.mul_mem_left _ _ hW

theorem w01_mem {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (m : Ideal R) (σR : R →+* R)
    (iR half : R) (hhalf : 2 * half = 1) (hii : iR * iR = -1) (h3 : (3 : R) ∈ m)
    (A B : Matrix (Fin 2) (Fin 2) R) (N : ℕ) (hBA : B * A = 1)
    (hG : ((B * !![1, 0; 3 ^ N, 1] * A).map σR) * !![3, 0; 2 * iR, 3] =
      !![3, 0; 2 * iR, 3] * (B * !![1, 0; 3 ^ N, 1] * A)) :
    B 0 1 * A 0 1 ∈ m := by
  have e1 := congrArg (fun M => M 0 1) hG
  have e0 := congrArg (fun M => M 0 0) hG
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at e1 e0
  have h3N : (3 : R) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show (3:ℕ) ≠ 0 by norm_num))
  have h3' : (3 : R) ≠ 0 := by exact_mod_cast (show (3:ℕ) ≠ 0 by norm_num)
  have b00 := congrArg (fun M => M 0 0) hBA
  have b01 := congrArg (fun M => M 0 1) hBA
  simp [Matrix.mul_apply, Fin.sum_univ_two] at b00 b01
  have s00 := congrArg σR b00
  have s01 := congrArg σR b01
  simp only [map_add, map_mul, map_one, map_zero] at s00 s01
  have hσ3 : σR 3 = 3 := map_ofNat σR 3
  rw [hσ3] at e0 e1
  have hσ1 : σR (B 0 1) * σR (A 0 1) = B 0 1 * A 0 1 := by
    have : (3 : R) * 3 ^ N * (σR (B 0 1) * σR (A 0 1) - B 0 1 * A 0 1) = 0 := by
      linear_combination e1 - 3 * s01 + 3 * b01
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero h3' h3N)
    · exact sub_eq_zero.mp h
  have hkey : (3 : R) ^ N * (2 * iR * (B 0 1 * A 0 1) - 3 * (B 0 1 * A 0 0 - σR (B 0 1) * σR (A 0 0))) = 0 := by
    linear_combination e0 - 2 * iR * 3 ^ N * hσ1 - 3 * s00 - 2 * iR * s01 + 3 * b00
  have hk2 : 2 * iR * (B 0 1 * A 0 1) = 3 * (B 0 1 * A 0 0 - σR (B 0 1) * σR (A 0 0)) := by
    rcases mul_eq_zero.mp hkey with h | h
    · exact absurd h h3N
    · exact sub_eq_zero.mp h
  have : B 0 1 * A 0 1 = 3 * ((B 0 1 * A 0 0 - σR (B 0 1) * σR (A 0 0)) * (-iR * half)) := by
    linear_combination (-iR * half) * hk2 + (2 * half * (B 0 1 * A 0 1)) * hii - (B 0 1 * A 0 1) * hhalf
  rw [this]; exact Ideal.mul_mem_right _ _ h3

section assembly
variable {L : Type*} [Field L] [Algebra ℚ_[3] L] (σ : L ≃ₐ[ℚ_[3]] L)

theorem hunit_R (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) : ∀ k : ℕ, Nat.Coprime k 3 → IsUnit (k : ringOfIntegers 3 L) := by
  intro k hk
  have h3 := three_mem_jac σ hfix hinv
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at h3
  have hb : (Nat.gcd k 3 : ℤ) = k * Nat.gcdA k 3 + 3 * Nat.gcdB k 3 := Nat.gcd_eq_gcd_ab k 3
  rw [hk] at hb
  obtain ⟨z, hz⟩ := h3 (-(Nat.gcdB k 3 : ringOfIntegers 3 L))
  rw [Ideal.mem_bot] at hz
  have hb' : (1 : ringOfIntegers 3 L) = k * Nat.gcdA k 3 + 3 * Nat.gcdB k 3 := by
    have := congrArg (Int.cast : ℤ → ringOfIntegers 3 L) hb
    push_cast at this
    exact this
  have : (k : ringOfIntegers 3 L) * ((Nat.gcdA k 3 : ringOfIntegers 3 L) * z) = 1 := by
    linear_combination hz - z * hb'
  exact ⟨⟨_, _, this, by rw [mul_comm]; exact this⟩, rfl⟩

noncomputable def sigR : ringOfIntegers 3 L →+* ringOfIntegers 3 L where
  toFun x := ⟨σ x, map_mem σ x x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem sigR_coe (x : ringOfIntegers 3 L) : ((sigR σ x : ringOfIntegers 3 L) : L) = σ x := rfl

noncomputable def zR : ℤ_[3] →+* ringOfIntegers 3 L :=
  ((algebraMap ℚ_[3] L).comp PadicInt.Coe.ringHom).codRestrict (ringOfIntegers 3 L)
    (fun z => algebraMap_mem z)

theorem zR_coe (z : ℤ_[3]) : ((zR z : ringOfIntegers 3 L) : L) = algebraMap ℚ_[3] L z := rfl

theorem sigR_mem_jac (hinv : ∀ x : L, σ (σ x) = x) (x : ringOfIntegers 3 L) (hx : x ∈ Ring.jacobson (ringOfIntegers 3 L)) :
    sigR σ x ∈ Ring.jacobson (ringOfIntegers 3 L) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx ⊢
  intro y
  have := (hx (sigR σ y)).map (sigR σ)
  convert this using 1
  apply Subtype.ext
  simp [sigR_coe, hinv]

theorem not_unit_jac {R : Type*} [CommRing R] [Nontrivial R] (x : R) (hx : x ∈ Ring.jacobson R) :
    ¬ IsUnit x := by
  rintro ⟨u, rfl⟩
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot] at hx
  have := hx (-(↑u⁻¹ : R))
  simp at this

theorem jac_fixed (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (x : ringOfIntegers 3 L) (hx : x ∈ Ring.jacobson (ringOfIntegers 3 L))
    (hσ : σ x = x) : ∃ t : ℤ_[3], (x : L) = 3 * algebraMap ℚ_[3] L t := by
  obtain ⟨z, hz⟩ := int_of_fixed σ hfix hinv x x.2 hσ
  have hzx : zR z = x := Subtype.ext hz
  have hd : (3 : ℤ_[3]) ∣ z := by
    have h1 : z ∈ nonunits ℤ_[3] := by
      rw [mem_nonunits_iff]
      intro hu
      exact not_unit_jac x hx (hzx ▸ hu.map (zR (L := L)))
    rw [PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd] at h1
    exact_mod_cast h1
  obtain ⟨t, rfl⟩ := hd
  refine ⟨t, ?_⟩
  rw [← hz, PadicInt.coe_mul, map_mul]
  congr 1
  rw [show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from map_ofNat PadicInt.Coe.ringHom 3, map_ofNat]

theorem sq_three (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (x : ringOfIntegers 3 L) (hx : x ∈ Ring.jacobson (ringOfIntegers 3 L)) :
    ∃ y : ringOfIntegers 3 L, x * x = 3 * y := by
  have hs := sigR_mem_jac σ hinv x hx
  obtain ⟨t, ht⟩ := jac_fixed σ hfix hinv (x + sigR σ x) (Ideal.add_mem _ hx hs)
    (by simp [sigR_coe, hinv, add_comm])
  obtain ⟨n, hn⟩ := jac_fixed σ hfix hinv (x * sigR σ x) (Ideal.mul_mem_right _ _ hx)
    (by simp [sigR_coe, hinv, mul_comm])
  refine ⟨zR t * x - zR n, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_add, AddSubgroupClass.coe_sub, sigR_coe, zR_coe] at ht hn ⊢
  have c3R : ((3 : ringOfIntegers 3 L) : L) = 3 := map_ofNat (ringOfIntegers 3 L).subtype 3
  rw [c3R]
  linear_combination (x : L) * ht - hn

theorem jac_sq_le (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) :
    Ring.jacobson (ringOfIntegers 3 L) ^ 2 ≤ Ideal.span {(3 : ringOfIntegers 3 L)} := by
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_span_singleton]
  obtain ⟨a, ha⟩ := sq_three σ hfix hinv (x + y) (Ideal.add_mem _ hx hy)
  obtain ⟨b, hb⟩ := sq_three σ hfix hinv x hx
  obtain ⟨c, hc⟩ := sq_three σ hfix hinv y hy
  obtain ⟨u, hu⟩ := hunit_R σ hfix hinv 2 (by norm_num)
  refine ⟨(↑u⁻¹ : ringOfIntegers 3 L) * (a - b - c), ?_⟩
  have h2 : ((u : ringOfIntegers 3 L)) * ↑u⁻¹ = 1 := Units.mul_inv u
  rw [hu] at h2
  push_cast at h2
  linear_combination (-(x * y)) * h2 + (↑u⁻¹ : ringOfIntegers 3 L) * (ha - hb - hc)

theorem padic_eq_zero (n : ℤ_[3]) (h : ∀ j : ℕ, (3 : ℤ_[3]) ^ j ∣ n) : n = 0 := by
  rw [← PadicInt.ext_of_toZModPow]
  intro j
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact_mod_cast h j

theorem hint_R (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) : ∀ x : ringOfIntegers 3 L,
    (∀ j, x ∈ (Ring.jacobson (ringOfIntegers 3 L)) ^ j) → x = 0 := by
  intro x hx
  obtain ⟨n, hn⟩ := int_of_fixed σ hfix hinv ((x : L) * σ x) (Subring.mul_mem _ x.2 (map_mem σ _ x.2))
    (by simp [hinv, mul_comm])
  have hdiv : ∀ j : ℕ, (3 : ℤ_[3]) ^ j ∣ n := by
    intro j
    have h1 : x ∈ Ideal.span {(3 : ringOfIntegers 3 L)} ^ j :=
      Ideal.pow_right_mono (jac_sq_le σ hfix hinv) j (by rw [← pow_mul]; exact hx (2 * j))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨y, rfl⟩ := h1
    obtain ⟨k, hk⟩ := int_of_fixed σ hfix hinv ((y : L) * σ y) (Subring.mul_mem _ y.2 (map_mem σ _ y.2))
      (by simp [hinv, mul_comm])
    have c3R : ((3 : ringOfIntegers 3 L) : L) = 3 := map_ofNat (ringOfIntegers 3 L).subtype 3
    have e : algebraMap ℚ_[3] L (n : ℚ_[3]) = algebraMap ℚ_[3] L (((3 : ℤ_[3]) ^ j * 3 ^ j * k : ℤ_[3]) : ℚ_[3]) := by
      rw [hn]
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, map_mul, map_pow, hk,
        show ((3 : ℤ_[3]) : ℚ_[3]) = 3 from map_ofNat PadicInt.Coe.ringHom 3, map_ofNat]
      push_cast
      rw [c3R]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    have e2 := Subtype.coe_injective ((algebraMap ℚ_[3] L).injective e)
    rw [e2, mul_assoc]
    exact dvd_mul_right _ _
  have hn0 := padic_eq_zero n hdiv
  rw [hn0, PadicInt.coe_zero, map_zero] at hn
  have : (x : L) = 0 ∨ σ x = 0 := mul_eq_zero.mp hn.symm
  apply Subtype.ext
  rcases this with h | h
  · exact h
  · simpa using h

end assembly

section Gpart
variable {L : Type*} [Field L] [Algebra ℚ_[3] L]

noncomputable abbrev RL (L : Type*) [Field L] [Algebra ℚ_[3] L] : Type _ := ↥(ringOfIntegers 3 L)

theorem i_int (i : L) (hi : i * i = -1) : i ∈ ringOfIntegers 3 L := by
  rw [mem_R]
  letI := alg3 L
  refine ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by norm_num), ?_⟩
  simp only [eval₂_add, eval₂_X_pow, eval₂_C, map_one, eval₂_one]
  linear_combination hi

noncomputable def iR (i : L) (hi : i * i = -1) : RL L := ⟨i, i_int i hi⟩

theorem iR_sq (i : L) (hi : i * i = -1) : iR i hi * iR i hi = -1 := Subtype.ext (by simp [iR, hi])

theorem sigR_iR (σ : L ≃ₐ[ℚ_[3]] L) (i : L) (hi : i * i = -1) (hσi : σ i = -i) :
    sigR σ (iR i hi) = -iR i hi := Subtype.ext (by simp [sigR_coe, iR, hσi])

noncomputable def Cm (i : L) (hi : i * i = -1) : Matrix (Fin 2) (Fin 2) (RL L) := !![3, 0; 2 * iR i hi, 3]

theorem charZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L).injective

noncomputable instance charZeroR : CharZero (RL L) := by
  haveI := charZeroL (L := L)
  refine ⟨fun a b h => ?_⟩
  have := congrArg (fun x : RL L => (x : L)) h
  simp only [SubringClass.coe_natCast] at this
  exact_mod_cast this

variable (σ : L ≃ₐ[ℚ_[3]] L) (i : L) (hi : i * i = -1)

noncomputable def Gs : Subgroup (firstCongruence (Ring.jacobson (RL L))) where
  carrier := {X | ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)).map
    (sigR σ) * Cm i hi = Cm i hi * ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L))}
  mul_mem' := by
    intro X Y hX hY
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hX hY ⊢
    rw [Matrix.map_mul, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  one_mem' := by
    simp only [Set.mem_setOf_eq, OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
  inv_mem' := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    have hAB : ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) *
        (((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    have hBA : (((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L)) *
        ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    calc _ = (((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L)).map (sigR σ) * Cm i hi *
          (((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) *
          (((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L))) := by rw [hAB, Matrix.mul_one]
      _ = ((((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L)) *
          ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L))).map (sigR σ) *
          Cm i hi * (((X⁻¹ : firstCongruence (Ring.jacobson (RL L))) : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
          Matrix (Fin 2) (Fin 2) (RL L)) := by
        rw [Matrix.map_mul, Matrix.mul_assoc _ (Matrix.map _ _), hX]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hBA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

section top

theorem Gs_closed (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) :
    letI : TopologicalSpace (RL L) := (Ring.jacobson (RL L)).adicTopology
    IsClosed ((Gs σ i hi : Subgroup (firstCongruence (Ring.jacobson (RL L)))) :
      Set (firstCongruence (Ring.jacobson (RL L)))) := by
  letI : TopologicalSpace (RL L) := (Ring.jacobson (RL L)).adicTopology
  haveI : NonarchimedeanRing (RL L) := Ideal.nonarchimedean _
  haveI : T2Space (RL L) := by
    apply IsTopologicalAddGroup.t2Space_of_zero_sep
    intro x hx
    have : ∃ j, x ∉ (Ring.jacobson (RL L)) ^ j := by
      by_contra hc
      exact hx (hint_R σ hfix hinv x (fun j => by_contra (fun hj => hc ⟨j, hj⟩)))
    obtain ⟨j, hj⟩ := this
    exact ⟨_, (Ideal.hasBasis_nhds_zero_adic _).mem_of_mem (i := j) trivial, hj⟩
  have hσc : Continuous (sigR σ) := by
    apply continuous_of_continuousAt_zero (sigR σ)
    rw [ContinuousAt, map_zero]
    rw [(Ideal.hasBasis_nhds_zero_adic _).tendsto_iff (Ideal.hasBasis_nhds_zero_adic _)]
    intro n _
    refine ⟨n, trivial, fun x hx => ?_⟩
    have hle : (Ring.jacobson (RL L)).map (sigR σ) ≤ Ring.jacobson (RL L) := by
      rw [Ideal.map_le_iff_le_comap]; intro y hy; exact sigR_mem_jac σ hinv y hy
    have := Ideal.mem_map_of_mem (sigR σ) hx
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hle n this
  have hcv : Continuous (fun X : firstCongruence (Ring.jacobson (RL L)) =>
      ((X : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L))) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact isClosed_eq ((hcv.matrix_map hσc).matrix_mul continuous_const) (continuous_const.matrix_mul hcv)

end top
end Gpart

section phipart
variable {L : Type*} [Field L] [Algebra ℚ_[3] L] (σ : L ≃ₐ[ℚ_[3]] L)

theorem mem_fc {R : Type*} [CommRing R] (m : Ideal R) (X : Matrix.SpecialLinearGroup (Fin 2) R)
    (h : ∀ a b, (X : Matrix (Fin 2) (Fin 2) R) a b - (1 : Matrix (Fin 2) (Fin 2) R) a b ∈ m) :
    X ∈ firstCongruence m := by
  rw [firstCongruence, MonoidHom.mem_ker]
  ext a b
  have := Ideal.Quotient.eq.mpr (h a b)
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one]
  rw [this]
  fin_cases a <;> fin_cases b <;> simp

theorem gamma_entries (Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hY : Y ∈ CongruenceSubgroup.Gamma 9) :
    ∃ k00 k01 k10 k11 : ℤ, (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 + 9 * k00 ∧
      (Y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 9 * k01 ∧
      (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 9 * k10 ∧ (Y : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 + 9 * k11 := by
  rw [CongruenceSubgroup.Gamma_mem] at hY
  obtain ⟨h00, h01, h10, h11⟩ := hY
  have e00 := (ZMod.intCast_eq_intCast_iff_dvd_sub ((Y : Matrix (Fin 2) (Fin 2) ℤ) 0 0) 1 9).mp
    (by rw [h00, Int.cast_one])
  have e11 := (ZMod.intCast_eq_intCast_iff_dvd_sub ((Y : Matrix (Fin 2) (Fin 2) ℤ) 1 1) 1 9).mp
    (by rw [h11, Int.cast_one])
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h01 h10
  obtain ⟨k00, hk00⟩ := e00
  obtain ⟨k01, hk01⟩ := h01
  obtain ⟨k10, hk10⟩ := h10
  obtain ⟨k11, hk11⟩ := e11
  push_cast at hk00 hk01 hk10 hk11
  exact ⟨-k00, k01, k10, -k11, by omega, by omega, by omega, by omega⟩

theorem good_of_gamma (Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hY : Y ∈ CongruenceSubgroup.Gamma 9) :
    good (Y : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨k00, k01, k10, k11, h00, h01, h10, h11⟩ := gamma_entries Y hY
  unfold good eZ fZ
  rw [h00, h01, h10, h11]
  constructor <;> omega

theorem phi_memK (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hY : Y ∈ CongruenceSubgroup.Gamma 9)
    (hdet : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)).det = 1) :
    (⟨mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ), hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) (RL L)) ∈
      firstCongruence (Ring.jacobson (RL L)) := by
  have h3 := three_mem_jac σ hfix hinv
  obtain ⟨k00, k01, k10, k11, h00, h01, h10, h11⟩ := gamma_entries Y hY
  have he : eZ (Y : Matrix (Fin 2) (Fin 2) ℤ) = 3 * (k01 + k10) := by unfold eZ; rw [h01, h10]; omega
  have hf : fZ (Y : Matrix (Fin 2) (Fin 2) ℤ) = 3 * (k11 - k00) := by unfold fZ; rw [h00, h11]; omega
  have m00 : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 0 ∈
      Ring.jacobson (RL L) := by
    have : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 0 =
        3 * (3 * (k00 : RL L) + 3 * (k01 : RL L) * iR i hi) := by
      simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, h00, h01]
      push_cast; ring
    rw [this]; exact Ideal.mul_mem_right _ _ h3
  have m01 : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 1 ∈
      Ring.jacobson (RL L) := by
    have : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 1 =
        3 * ((Y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : RL L) := by
      simp [mat]
    rw [this]; exact Ideal.mul_mem_right _ _ h3
  have m10 : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 0 ∈
      Ring.jacobson (RL L) := by
    have : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 0 =
        3 * (((k01 + k10 : ℤ) : RL L) + ((k11 - k00 : ℤ) : RL L) * iR i hi) := by
      simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, he, hf]
      simp
      ring
    rw [this]; exact Ideal.mul_mem_right _ _ h3
  have m11 : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 1 ∈
      Ring.jacobson (RL L) := by
    have : (mat (iR i hi) (Y : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 1 =
        3 * (3 * (k11 : RL L) - 3 * (k01 : RL L) * iR i hi) := by
      simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.one_apply_eq, h11, h01]
      push_cast; ring
    rw [this]; exact Ideal.mul_mem_right _ _ h3
  apply mem_fc
  intro a b
  fin_cases a <;> fin_cases b
  exacts [m00, m01, m10, m11]

theorem phi_memG (i : L) (hi : i * i = -1) (hσi : σ i = -i) (Y : Matrix (Fin 2) (Fin 2) ℤ) (hY : good Y) :
    (mat (iR i hi) Y).map (sigR σ) * Cm i hi = Cm i hi * mat (iR i hi) Y := by
  rw [mat_map, sigR_iR σ i hi hσi]
  exact mat_conj (iR i hi) Y hY

noncomputable def phi (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (hσi : σ i = -i) : CongruenceSubgroup.Gamma 9 →* Gs σ i hi where
  toFun Y := ⟨⟨⟨mat (iR i hi) ((Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ),
      mat_det _ (iR_sq i hi) _ (good_of_gamma _ Y.2) (Y : Matrix.SpecialLinearGroup (Fin 2) ℤ).2⟩,
      phi_memK σ hfix hinv i hi _ Y.2 _⟩,
      phi_memG σ i hi hσi _ (good_of_gamma _ Y.2)⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    show mat (iR i hi) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mat, eZ, fZ]
  map_mul' Y Y' := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    show mat (iR i hi) (((Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((Y' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) =
      mat (iR i hi) ((Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      mat (iR i hi) ((Y' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    exact mat_mul _ (iR_sq i hi) _ _ (good_of_gamma _ Y.2) (good_of_gamma _ Y'.2)

theorem phi_coe (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (hσi : σ i = -i) (Y : CongruenceSubgroup.Gamma 9) :
    ((((phi σ hfix hinv i hi hσi Y : Gs σ i hi) : firstCongruence (Ring.jacobson (RL L))) :
      Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) =
      mat (iR i hi) ((Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := rfl

theorem phi_injective (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (hσi : σ i = -i) : Function.Injective (phi σ hfix hinv i hi hσi) := by
  rw [injective_iff_map_eq_one]
  intro Y hY
  have hm := congrArg (fun Z : Gs σ i hi => (((Z : firstCongruence (Ring.jacobson (RL L))) :
      Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L))) hY
  simp only [phi_coe] at hm
  have hg := good_of_gamma _ Y.2
  set M := ((Y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) with hM
  have e00 := congrArg (fun Z => Z 0 0) hm
  have e01 := congrArg (fun Z => Z 0 1) hm
  have e10 := congrArg (fun Z => Z 1 0) hm
  have e11 := congrArg (fun Z => Z 1 1) hm
  simp [mat] at e00 e01 e10 e11
  have hb : M 0 1 = 0 := by exact_mod_cast e01
  rw [hb] at e00 e11
  simp at e00 e11
  have ha : M 0 0 = 1 := by exact_mod_cast e00
  have hd : M 1 1 = 1 := by exact_mod_cast e11
  have hf : fZ M = 0 := by unfold fZ; rw [ha, hd]; rfl
  rw [hf] at e10
  simp at e10
  have he : eZ M = 0 := by exact_mod_cast e10
  have hc : M 1 0 = 0 := by have := hg.1; rw [he, hb] at this; omega
  apply Subtype.ext; apply Subtype.ext
  show M = 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ha, hb, hc, hd]

noncomputable def Y9u : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 9; 0, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩
noncomputable def Y9l : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 9, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem Y9u_mem : Y9u ∈ CongruenceSubgroup.Gamma 9 := by
  rw [CongruenceSubgroup.Gamma_mem]; simp [Y9u]; decide
theorem Y9l_mem : Y9l ∈ CongruenceSubgroup.Gamma 9 := by
  rw [CongruenceSubgroup.Gamma_mem]; simp [Y9l]; decide

noncomputable def rho : CongruenceSubgroup.Gamma 9 →* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 5))).comp (CongruenceSubgroup.Gamma 9).subtype

theorem rho_range : Subgroup.closure {A5, B5} ≤ rho.range := by
  rw [Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | hx
  · refine ⟨⟨Y9u, Y9u_mem⟩, ?_⟩
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rho, Y9u, A5] <;> decide
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨Y9l, Y9l_mem⟩, ?_⟩
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [rho, Y9l, B5] <;> decide

theorem Gs_not_solvable (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (hσi : σ i = -i) : ¬ Group.IsSolvable (Gs σ i hi) := by
  intro hs
  have : Group.IsSolvable (CongruenceSubgroup.Gamma 9) :=
    Group.isSolvable_of_isSolvable_injective (phi_injective σ hfix hinv i hi hσi)
  exact not_solvable_of_image rho _ S5_perfect rho_range S5_ne this

end phipart

section keypart
variable {L : Type*} [Field L] [Algebra ℚ_[3] L] (σ : L ≃ₐ[ℚ_[3]] L)

noncomputable def Mn (n : ℕ) : Matrix (Fin 2) (Fin 2) (RL L) := !![1, 0; 3 ^ (n + 1), 1]

theorem Mn_det (n : ℕ) : (Mn (L := L) n).det = 1 := by rw [Mn, Matrix.det_fin_two_of]; ring

theorem Mn_memK (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (n : ℕ) : (⟨Mn n, Mn_det n⟩ : Matrix.SpecialLinearGroup (Fin 2) (RL L)) ∈
    firstCongruence (Ring.jacobson (RL L)) := by
  have h3 := three_mem_jac σ hfix hinv
  have h3n : (3 : RL L) ^ (n + 1) ∈ Ring.jacobson (RL L) := Ideal.pow_mem_of_mem _ h3 _ (Nat.succ_pos n)
  have m00 : (Mn (L := L) n) 0 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 0 ∈ Ring.jacobson (RL L) := by
    simp [Mn]
  have m01 : (Mn (L := L) n) 0 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 1 ∈ Ring.jacobson (RL L) := by
    simp [Mn]
  have m10 : (Mn (L := L) n) 1 0 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 0 ∈ Ring.jacobson (RL L) := by
    simpa [Mn] using h3n
  have m11 : (Mn (L := L) n) 1 1 - (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 1 ∈ Ring.jacobson (RL L) := by
    simp [Mn]
  apply mem_fc
  intro a b
  fin_cases a <;> fin_cases b
  exacts [m00, m01, m10, m11]

theorem Mn_memG (i : L) (hi : i * i = -1) (n : ℕ) : (Mn (L := L) n).map (sigR σ) * Cm i hi = Cm i hi * Mn n := by
  have : (Mn (L := L) n).map (sigR σ) = Mn n := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Mn, map_ofNat]
  rw [this]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Mn, Cm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def seqG (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (n : ℕ) : Gs σ i hi := ⟨⟨⟨Mn n, Mn_det n⟩, Mn_memK σ hfix hinv n⟩, Mn_memG σ i hi n⟩

theorem seqG_tendsto (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) :
    letI : TopologicalSpace (RL L) := (Ring.jacobson (RL L)).adicTopology
    Filter.Tendsto (seqG σ hfix hinv i hi) Filter.atTop (nhds 1) := by
  letI : TopologicalSpace (RL L) := (Ring.jacobson (RL L)).adicTopology
  have h3 := three_mem_jac σ hfix hinv
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  show Filter.Tendsto (fun n => Mn (L := L) n) Filter.atTop (nhds 1)
  have t00 : Filter.Tendsto (fun n => Mn (L := L) n 0 0) Filter.atTop
      (nhds ((1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 0)) := by
    simpa [Mn] using tendsto_const_nhds
  have t01 : Filter.Tendsto (fun n => Mn (L := L) n 0 1) Filter.atTop
      (nhds ((1 : Matrix (Fin 2) (Fin 2) (RL L)) 0 1)) := by
    simpa [Mn] using tendsto_const_nhds
  have t11 : Filter.Tendsto (fun n => Mn (L := L) n 1 1) Filter.atTop
      (nhds ((1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 1)) := by
    simpa [Mn] using tendsto_const_nhds
  have t10 : Filter.Tendsto (fun n => Mn (L := L) n 1 0) Filter.atTop
      (nhds ((1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 0)) := by
    have e1 : (fun n => Mn (L := L) n 1 0) = fun n => (3 : RL L) ^ (n + 1) := by
      funext n; simp [Mn]
    have e2 : (1 : Matrix (Fin 2) (Fin 2) (RL L)) 1 0 = 0 := by simp
    rw [e1, e2, (Ideal.hasBasis_nhds_zero_adic _).tendsto_right_iff]
    intro k _
    rw [Filter.eventually_atTop]
    refine ⟨k, fun n hn => ?_⟩
    exact Ideal.pow_le_pow_right (by omega : k ≤ n + 1) (Ideal.pow_mem_pow h3 (n + 1))
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  fin_cases a <;> fin_cases b
  exacts [t00, t01, t10, t11]

theorem key (hfix : ∀ x : L, σ x = x → ∃ q : ℚ_[3], algebraMap ℚ_[3] L q = x) (hinv : ∀ x : L, σ (σ x) = x) (i : L) (hi : i * i = -1) (hσi : σ i = -i) : ¬ (let R := ↥(ringOfIntegers 3 L)
      let m : Ideal R := Ring.jacobson R
      letI : TopologicalSpace R := m.adicTopology
      let K := firstCongruence m
      ∀ G : Subgroup K,
        (IsClosed (G : Set K) → (¬ Group.IsSolvable G) →
          let embed : K →* Matrix.GeneralLinearGroup (Fin 2) R :=
            Matrix.SpecialLinearGroup.toGL.comp K.subtype
          ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) R),
            Finite H ∧ Nat.Coprime (Nat.card H) 3 ∧ (¬ IsMulCommutative H) ∧
              IsOpen (↑((conjugateIntersection (G.map embed) H).comap
                (embed.comp G.subtype)) : Set G))) := by
  intro h
  letI : TopologicalSpace (RL L) := (Ring.jacobson (RL L)).adicTopology
  obtain ⟨H, hfin, hcop, hnc, hopen⟩ := h (Gs σ i hi) (Gs_closed σ i hi hfix hinv)
    (Gs_not_solvable σ hfix hinv i hi hσi)
  apply hnc
  haveI := hfin
  have hev := (seqG_tendsto σ hfix hinv i hi).eventually_mem (hopen.mem_nhds (Subgroup.one_mem _))
  obtain ⟨n, hn⟩ := hev.exists
  rw [SetLike.mem_coe, Subgroup.mem_comap, conjugateIntersection, Subgroup.mem_iInf] at hn
  have h3 := three_mem_jac σ hfix hinv
  have hrad : (Ring.jacobson (RL L)).IsRadical := by
    rw [← Ideal.jacobson_bot]; exact Ideal.isRadical_jacobson ⊥
  obtain ⟨u, hu⟩ := hunit_R σ hfix hinv 2 (by norm_num)
  have hhalf : (2 : RL L) * ↑u⁻¹ = 1 := by
    have := Units.mul_inv u
    rw [hu] at this
    exact_mod_cast this
  refine H_comm (Ring.jacobson (RL L)) (hint_R σ hfix hinv) h3 (hunit_R σ hfix hinv) H hcop ?_
  intro hh hhH
  obtain ⟨x, hx, hconj⟩ := Subgroup.mem_map.mp (hn ⟨hh, hhH⟩)
  obtain ⟨g, hgG, rfl⟩ := Subgroup.mem_map.mp hx
  have hg1 := congrArg (fun z => (hh : Matrix.GeneralLinearGroup (Fin 2) (RL L))⁻¹ * z * hh) hconj
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hg1
  rw [show ∀ z : Matrix.GeneralLinearGroup (Fin 2) (RL L), (hh : Matrix.GeneralLinearGroup (Fin 2) (RL L))⁻¹ *
    ((hh : Matrix.GeneralLinearGroup (Fin 2) (RL L)) * z * (hh : Matrix.GeneralLinearGroup (Fin 2) (RL L))⁻¹) *
      hh = z from fun z => by group] at hg1
  have hg2 : ((g : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) =
      ((hh⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)) * Mn n *
      (hh : Matrix (Fin 2) (Fin 2) (RL L)) := by
    have := congrArg Units.val hg1
    rw [Units.val_mul, Units.val_mul] at this
    exact this
  have hGc : ((g : Matrix.SpecialLinearGroup (Fin 2) (RL L)) : Matrix (Fin 2) (Fin 2) (RL L)).map
      (sigR σ) * Cm i hi = Cm i hi * ((g : Matrix.SpecialLinearGroup (Fin 2) (RL L)) :
        Matrix (Fin 2) (Fin 2) (RL L)) := hgG
  rw [hg2] at hGc
  have hW := w01_mem (Ring.jacobson (RL L)) (sigR σ) (iR i hi) (↑u⁻¹) hhalf (iR_sq i hi) h3
    (hh : Matrix (Fin 2) (Fin 2) (RL L)) ((hh⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (RL L)) :
      Matrix (Fin 2) (Fin 2) (RL L)) (n + 1) (Units.inv_mul hh) hGc
  exact a01_mem (Ring.jacobson (RL L)) hrad _ _ (Units.mul_inv hh) hW

end keypart

noncomputable abbrev fpol : ℚ_[3][X] := X ^ 2 + C 1

theorem fpol_natDegree : fpol.natDegree = 2 := natDegree_X_pow_add_C

theorem fpol_ne : fpol ≠ 0 := by
  intro h
  have := fpol_natDegree
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

theorem no_sqrt_neg_one (x : ℚ_[3]) : x ^ 2 + 1 ≠ 0 := by
  intro hx
  have hn : ‖x‖ ^ 2 = 1 := by
    rw [← norm_pow, show x ^ 2 = -1 by linear_combination hx, norm_neg, norm_one]
  have hle : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  set z : ℤ_[3] := ⟨x, hle⟩
  have hz : z ^ 2 + 1 = 0 := by
    apply Subtype.ext
    simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero]
    exact hx
  have h3 := congrArg (PadicInt.toZMod (p := 3)) hz
  rw [map_add, map_pow, map_one, map_zero] at h3
  generalize PadicInt.toZMod z = w at h3
  revert h3
  fin_cases w <;> decide

theorem fpol_irr : Irreducible fpol := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [fpol_natDegree]; decide
  · intro x hx
    apply no_sqrt_neg_one x
    simpa [fpol, IsRoot] using hx

noncomputable instance fpol_fact : Fact (Irreducible fpol) := ⟨fpol_irr⟩

noncomputable abbrev F3 := AdjoinRoot fpol

theorem root_sq : AdjoinRoot.root fpol * AdjoinRoot.root fpol = -1 := by
  have h := AdjoinRoot.eval₂_root fpol
  simp only [fpol, eval₂_add, eval₂_X_pow, eval₂_C, map_one, eval₂_one] at h
  linear_combination h

noncomputable def tau : F3 →ₐ[ℚ_[3]] F3 :=
  AdjoinRoot.liftAlgHom fpol (Algebra.ofId ℚ_[3] F3) (-AdjoinRoot.root fpol) (by
    simp only [fpol, eval₂_add, eval₂_X_pow, eval₂_C, map_one, eval₂_one]
    linear_combination root_sq)

theorem tau_root : tau (AdjoinRoot.root fpol) = -AdjoinRoot.root fpol :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem tau_tau : tau.comp tau = AlgHom.id ℚ_[3] F3 := by
  apply AdjoinRoot.algHom_ext
  simp [tau_root]

noncomputable def sig0 : F3 ≃ₐ[ℚ_[3]] F3 := AlgEquiv.ofAlgHom tau tau tau_tau tau_tau

theorem sig0_apply (x : F3) : sig0 x = tau x := rfl

theorem sig0_inv (x : F3) : sig0 (sig0 x) = x := by
  rw [sig0_apply, sig0_apply, ← AlgHom.comp_apply, tau_tau, AlgHom.id_apply]

theorem F3_decomp (x : F3) : ∃ a b : ℚ_[3], x = algebraMap ℚ_[3] F3 a + algebraMap ℚ_[3] F3 b * AdjoinRoot.root fpol := by
  obtain ⟨g, hg, rfl⟩ := (AdjoinRoot.powerBasis fpol_ne).exists_eq_aeval x
  rw [AdjoinRoot.powerBasis_dim, fpol_natDegree] at hg
  rw [eq_X_add_C_of_natDegree_le_one (show g.natDegree ≤ 1 by omega)]
  refine ⟨g.coeff 0, g.coeff 1, ?_⟩
  simp [AdjoinRoot.powerBasis_gen]
  ring

theorem sig0_fix (x : F3) (hx : sig0 x = x) : ∃ q : ℚ_[3], algebraMap ℚ_[3] F3 q = x := by
  obtain ⟨a, b, rfl⟩ := F3_decomp x
  refine ⟨a, ?_⟩
  rw [sig0_apply, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, tau_root] at hx
  have h2 : algebraMap ℚ_[3] F3 (2 * b) * AdjoinRoot.root fpol = 0 := by
    rw [map_mul, map_ofNat]; linear_combination -hx
  have hr : AdjoinRoot.root fpol ≠ 0 := by
    intro h; have := root_sq; rw [h, zero_mul] at this; exact absurd this.symm (by norm_num)
  have hb : b = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · have := (algebraMap ℚ_[3] F3).injective (h.trans (map_zero _).symm)
      linear_combination this / 2
    · exact absurd h hr
  rw [hb, map_zero, zero_mul, add_zero]

noncomputable instance F3_finite : Module.Finite ℚ_[3] F3 := (AdjoinRoot.powerBasis fpol_ne).finite

universe u

noncomputable abbrev LL : Type u := ULift.{u} F3

noncomputable instance LL_finite : Module.Finite ℚ_[3] LL.{u} :=
  Module.Finite.equiv (ULift.algEquiv.{0, 0, u} (R := ℚ_[3]) (A := F3)).symm.toLinearEquiv

noncomputable def eL : LL.{u} ≃ₐ[ℚ_[3]] F3 := ULift.algEquiv

noncomputable def sigL : LL.{u} ≃ₐ[ℚ_[3]] LL.{u} := eL.trans (sig0.trans eL.symm)

theorem sigL_apply (x : LL.{u}) : sigL x = eL.symm (sig0 (eL x)) := rfl

theorem sigL_inv (x : LL.{u}) : sigL (sigL x) = x := by
  simp [sigL_apply, sig0_inv]

theorem sigL_fix (x : LL.{u}) (hx : sigL x = x) : ∃ q : ℚ_[3], algebraMap ℚ_[3] LL.{u} q = x := by
  rw [sigL_apply, AlgEquiv.symm_apply_eq] at hx
  obtain ⟨q, hq⟩ := sig0_fix _ hx
  refine ⟨q, ?_⟩
  apply eL.injective
  rw [AlgEquiv.commutes, hq]

noncomputable def iL : LL.{u} := eL.symm (AdjoinRoot.root fpol)

theorem iL_sq : iL.{u} * iL.{u} = -1 := by
  apply eL.injective
  simp [iL, root_sq]

theorem sigL_i : sigL iL.{u} = -iL.{u} := by
  simp [sigL_apply, iL, sig0_apply, tau_root]

end OMA.Aux467322

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467322.main) := by
  intro h
  exact OMA.Aux467322.key OMA.Aux467322.sigL OMA.Aux467322.sigL_fix OMA.Aux467322.sigL_inv
    OMA.Aux467322.iL OMA.Aux467322.iL_sq OMA.Aux467322.sigL_i (h 3 ⟨1, by norm_num⟩ OMA.Aux467322.LL)
