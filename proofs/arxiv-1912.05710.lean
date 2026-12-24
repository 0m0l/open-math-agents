import OMAStatements.S_arxiv_1912_05710
import Mathlib

open OMA.S_arxiv_1912_05710 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  set D := Matrix.diagonal d
  have hA' : D * A.transpose = A * D := by simpa [D, Matrix.transpose_mul] using hA.eq
  have hB' : D * B.transpose = B * D := by simpa [D, Matrix.transpose_mul] using hB.eq
  have key : ∀ z, normalized A z * D * (normalized B z).transpose -
      normalized B z * D * (normalized A z).transpose = (A * B - B * A) * D := by
    intro z
    simp only [normalized, S_arxiv_1912_05710.interior, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA', hB']
    abel
  have hU : IsUnit D := Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (hd i).ne'.isUnit)
  constructor
  · rintro ⟨h, hdisj⟩
    refine ⟨sub_eq_zero.1 (hU.mul_left_eq_zero.1 ?_), hdisj⟩
    rw [← key 1, h 1 one_ne_zero, sub_self]
  · rintro ⟨h, hdisj⟩
    exact ⟨fun z _ => by rw [← sub_eq_zero, key, h, sub_self, zero_mul], hdisj⟩
