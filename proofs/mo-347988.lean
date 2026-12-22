import OMAStatements.S_mo_347988
import Mathlib
open OMA.S_mo_347988 MvPolynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_347988.main := by
  classical
  intro F _ _ _ d hd b hs
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let n := normForm F b
  let M (v : Fin d → ℚ) : Matrix (Fin d) (Fin d) ℚ := fun i j => ∑ k, b.repr (b k * b j) i * v k
  have hmap (v : Fin d → ℚ) : eval v n = Matrix.det (M v) := by
    let P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℚ) := fun i j => ∑ k, C (b.repr (b k * b j) i) * X k
    change (eval v) P.det = _
    refine (RingHom.map_det (eval v) P).trans (congrArg Matrix.det ?_)
    ext i j
    change (eval v) (∑ k, C (b.repr (b k * b j) i) * X k) = _
    simp [M]
  have hm0 : M (fun _ => 0) = 0 := by ext; simp [M]
  have h0 : eval (fun _ => 0) n = 0 := by rw [hmap, hm0, Matrix.det_zero]
  have hm1 : M (fun k => b.repr 1 k) = 1 := by
    ext i j
    have h := congrArg (fun z : F => b.repr (z * b j) i) (b.sum_repr 1)
    simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, one_mul, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa only [M, Matrix.one_apply, mul_comm, eq_comm] using h
  have h1 : eval (fun k => b.repr 1 k) n = 1 := by rw [hmap, hm1, Matrix.det_one]
  have hn : n ≠ 0 := fun h => by simp [h] at h1
  let A := Localization.Away n
  have hu : IsUnit (algebraMap _ A n) := IsLocalization.Away.algebraMap_isUnit n
  obtain ⟨u, eu⟩ := hu
  obtain ⟨q, hq⟩ := hs (↑(u⁻¹) : A)
  have hinj := IsLocalization.injective A (show Submonoid.powers n ≤ nonZeroDivisors _ from powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  have he : n * q = 1 := by
    apply hinj
    rw [map_mul, map_one, hq, ← eu]
    simp
  have h := congrArg (eval (fun _ => 0)) he
  rw [map_mul, h0, zero_mul, map_one] at h
  exact zero_ne_one h
