import OMAStatements.S_mo_501818
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.BigOperators

open OMA.S_mo_501818 Matrix Finset MulOpposite

namespace OMA.P_mo_501818

theorem twisted {A : Type*} [Ring A] (α β : A ≃+* A) :
    twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have hf (a : A) : f a = a * f 1 := by simpa using hl a 1
    obtain ⟨b, hb⟩ := f.surjective 1
    have hbu : b * f 1 = 1 := (hf b).symm.trans hb
    have hub : f 1 * b = 1 := f.injective (by rw [hf, mul_assoc, hbu, mul_one])
    refine ⟨⟨f 1, b, hub, hbu⟩, fun a => ?_⟩
    have h := hr 1 (α.symm a)
    rw [one_mul, RingEquiv.apply_symm_apply, hf a] at h
    change β (α.symm a) = b * a * f 1
    calc
      β (α.symm a) = b * (f 1 * β (α.symm a)) := by rw [← mul_assoc, hbu, one_mul]
      _ = b * a * f 1 := by rw [← h, mul_assoc]
  · rintro ⟨u, hu⟩
    refine ⟨(u.mulRightLinearEquiv ℕ).toAddEquiv, ?_, ?_⟩
    · intro a x
      change a * x * (u : A) = a * (x * (u : A))
      exact mul_assoc ..
    · intro x b
      have h := hu (α b)
      simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at h
      change x * α b * (u : A) = x * (u : A) * β b
      simp [h, mul_assoc]

theorem matrix_center {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (∀ B, A * B = B * A) ↔ ∃! c : R, A = c • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro h
    have hm : A ∈ Set.center (Matrix (Fin n) (Fin n) R) :=
      Semigroup.mem_center_iff.mpr fun B => (h B).symm
    rw [Matrix.center_eq_range] at hm
    obtain ⟨c, rfl⟩ := hm
    refine ⟨c, ?_, fun d hd => ?_⟩
    · change scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) R)
      rw [smul_one_eq_diagonal, scalar_apply]
    · let i : Fin n := ⟨0, by omega⟩
      have he := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i i) hd
      simpa [smul_one_eq_diagonal, scalar_apply] using he.symm
  · rintro ⟨c, rfl, _⟩ B
    have hm : Matrix.scalar (Fin n) c ∈ Set.center (Matrix (Fin n) (Fin n) R) := by
      rw [Matrix.center_eq_range]
      exact ⟨c, rfl⟩
    rw [smul_one_eq_diagonal, ← scalar_apply]
    exact (Semigroup.mem_center_iff.mp hm B).symm

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}

abbrev Mat (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R
abbrev E (R : Type*) [One R] [Zero R] {n : ℕ} (i j : Fin n) : Mat R n := single i j 1
abbrev S (n : ℕ) (r : R) : Mat R n := r • 1

theorem e_mul (i j k l : Fin n) :
    E R i j * E R k l = if j = k then E R i l else 0 := by
  split_ifs with h
  · subst k
    simp [E]
  · exact single_mul_single_of_ne (c := (1 : R)) i j k h 1

theorem scalar_mul_e (r : R) (i j : Fin n) :
    S n r * E R i j = single i j r := by
  simp [S, E, smul_mul_assoc, smul_single]

theorem e_mul_scalar (r : R) (i j : Fin n) :
    E R i j * S n r = single i j r := by
  simp [S, E, mul_smul_comm, smul_single]

theorem mul_e (A : Mat R n) (k j : Fin n) :
    A * E R k j = ∑ i, E R i j * S n (A i k) := by
  ext a b
  simp only [e_mul_scalar, Matrix.sum_apply, E]
  by_cases hb : b = j
  · subst b
    rw [mul_single_apply_same, mul_one]
    simp [Matrix.single]
  · rw [mul_single_apply_of_ne (c := (1 : R)) k j a b hb A]
    simp [Matrix.single, Ne.symm hb]

theorem e_mul_mat (A : Mat R n) (i k : Fin n) :
    E R i k * A = ∑ j, E R i j * S n (A k j) := by
  ext a b
  simp only [e_mul_scalar, Matrix.sum_apply, E]
  by_cases ha : a = i
  · subst a
    rw [single_mul_apply_same, one_mul]
    simp [Matrix.single]
  · rw [single_mul_apply_of_ne (c := (1 : R)) i k a b ha A]
    simp [Matrix.single, Ne.symm ha]

variable [Module (Mat R n) M] [Module (Mat R n)ᵐᵒᵖ M]
variable [SMulCommClass (Mat R n) (Mat R n)ᵐᵒᵖ M]

theorem extract_central
    (hc : ∀ (r : R) (m : M), S n r • m = op (S n r) • m)
    (x : M) (i j : Fin n) (A : Mat R n) :
    A • moritaExtract (R := R) x i j = op A • moritaExtract (R := R) x i j := by
  let z := moritaExtract (R := R) x i j
  change A • z = op A • z
  have he (a b : Fin n) : E R a b • z = op (E R a b) • z := by
    dsimp [z, moritaExtract]
    simp only [smul_sum, ← mul_smul, ← smul_comm (E R _ _), ← op_mul, e_mul]
    simp [ite_smul, apply_ite, eq_comm (a := b)]
  have hs (r : R) (a b : Fin n) : single a b r • z = op (single a b r) • z := by
    rw [← scalar_mul_e r, mul_smul, he, smul_comm (S n r), hc r z, ← mul_smul, ← op_mul]
  rw [matrix_eq_sum_single A]
  simp only [sum_smul, op_sum, hs]

theorem build_extract (x : M) : moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  unfold moritaBuild moritaExtract
  change (∑ i, ∑ j, E R i j • ∑ k, E R k i • (op (E R j k) • x)) = x
  simp only [smul_sum, ← mul_smul, e_mul, ite_smul, zero_smul, Fintype.sum_ite_eq]
  simp_rw [← smul_sum]
  rw [← sum_smul, sum_single_one, one_smul (Mat R n)]
  rw [← sum_smul, ← op_sum, sum_single_one, op_one, one_smul (Mat R n)ᵐᵒᵖ]

theorem extract_build (Y : Mat M n)
    (hy : ∀ (i j : Fin n) (A : Mat R n), A • Y i j = op A • Y i j) :
    moritaExtract (R := R) (moritaBuild (R := R) Y) = Y := by
  ext i j
  change (∑ k, E R k i • (op (E R j k) • ∑ a, ∑ b, E R a b • Y a b)) = Y i j
  have he (k a b : Fin n) :
      E R k i • (op (E R j k) • (E R a b • Y a b)) =
        if b = j then (if a = i then E R k k • Y i j else 0) else 0 := by
    rw [← smul_comm (E R a b), ← hy, ← mul_smul, ← mul_smul]
    by_cases ha : i = a <;> by_cases hb : b = j <;>
      simp [ha, hb, e_mul, eq_comm (a := a)]
  simp only [smul_sum, he, Fintype.sum_ite_eq']
  rw [← sum_smul, sum_single_one, one_smul]

theorem build_left (Y : Mat M n) (A : Mat R n) :
    A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k, S n (A i k) • Y k j) := by
  unfold moritaBuild
  simp only [smul_sum, ← mul_smul, mul_e A, sum_smul]
  rw [Finset.sum_comm (f := fun k j => ∑ i, (E R i j * S n (A i k)) • Y k j),
    Finset.sum_comm (f := fun i j => ∑ k, (E R i j * S n (A i k)) • Y k j)]
  exact sum_congr rfl fun j _ => Finset.sum_comm

theorem build_right (Y : Mat M n)
    (hy : ∀ (i j : Fin n) (A : Mat R n), A • Y i j = op A • Y i j) (A : Mat R n) :
    op A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k, S n (A k j) • Y i k) := by
  unfold moritaBuild
  simp only [smul_sum, ← smul_comm (E R _ _), ← hy, ← mul_smul, e_mul_mat A, sum_smul]
  exact sum_congr rfl fun i _ => Finset.sum_comm

end
end OMA.P_mo_501818

open OMA.P_mo_501818

theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨?_, @matrix_center, ?_⟩
  · intro A _
    refine ⟨twisted, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro α
      have h : (RingEquiv.refl A).symm.trans α = α := RingEquiv.ext fun _ => rfl
      rw [← h]
      exact twisted (RingEquiv.refl A) α
    · exact ⟨1, by simp⟩
    · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u * v, fun a => ?_⟩
      simp [RingEquiv.trans_apply, hu, hv, mul_assoc]
    · rintro α ⟨u, hu⟩
      refine ⟨u⁻¹, fun a => ?_⟩
      have h := hu (α.symm a)
      rw [RingEquiv.apply_symm_apply] at h
      change α.symm a = (u : A) * a * (↑u⁻¹ : A)
      conv_rhs => rw [h]
      simp [mul_assoc]
    · rintro α γ ⟨u, hu⟩
      refine ⟨Units.map α.toMonoidHom u, fun a => ?_⟩
      simp [RingEquiv.trans_apply, hu, map_mul]
    · intro α z hz a
      simpa only [map_mul, RingEquiv.apply_symm_apply] using congrArg α (hz (α.symm a))
    · rintro γ ⟨u, hu⟩ z hz
      rw [hu, mul_assoc, hz (u : A), ← mul_assoc, Units.inv_mul, one_mul]
  · intro R M _ _ n _ _ _ hc
    exact ⟨extract_central hc, build_extract, fun Y hy =>
      ⟨extract_build Y hy, build_left Y, build_right Y hy⟩⟩
