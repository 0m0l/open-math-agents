import OMAStatements.S_mo_297472
import Mathlib

open scoped Padic
open Algebra

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_297472.main := by
  intro p hp E _ _ _ _ O _ _ _ _ _ b hb x n u h
  let q : ℤ_[p] := (p : ℤ_[p]) ^ n
  let A := adjoin ℤ_[p] ({(x : O)} : Set O)
  let I : Ideal ℤ_[p] := Ideal.span {q}
  let f := I.mkQ.comp (b.coord 1)
  have dec (z : O) : algebraMap ℤ_[p] O (b.repr z 0) + b.repr z 1 • b 1 = z := by
    simpa [Fin.sum_univ_two, hb, smul_def] using b.sum_repr z
  have ca (a : ℤ_[p]) : b.coord 1 (algebraMap ℤ_[p] O a) = 0 := by
    rw [algebraMap_eq_smul_one, map_smul, ← hb]; simp [Module.Basis.coord_apply]
  have ck (z : O) : z ∈ f.ker ↔ q ∣ b.coord 1 z := by
    change Submodule.Quotient.mk (b.coord 1 z) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]; exact Ideal.mem_span_singleton
  let S : Subalgebra ℤ_[p] O := {
    carrier := {z | ∃ (a : ℤ_[p]) (w : O), z = algebraMap ℤ_[p] O a + q • w}
    algebraMap_mem' := fun a => ⟨a, 0, by simp⟩
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    add_mem' := fun ⟨a, w, ha⟩ ⟨d, v, hd⟩ => ⟨a + d, w + v, by rw [ha, hd]; simp [smul_add]; ring⟩
    mul_mem' := fun ⟨a, w, ha⟩ ⟨d, v, hd⟩ =>
      ⟨a * d, algebraMap ℤ_[p] O a * v + w * algebraMap ℤ_[p] O d + q • (w * v), by rw [ha, hd]; simp [smul_def]; ring⟩ }
  have leS : A ≤ S := adjoin_le fun z (hz : z = (x : O)) =>
    ⟨b.repr x 0, (u : ℤ_[p]) • b 1, by simpa [hz, h, q, mul_smul] using (dec x).symm⟩
  have hm : b.repr (x : O) 1 • b 1 ∈ A := by
    rw [eq_sub_of_add_eq' (dec x)]; exact A.sub_mem (subset_adjoin rfl) (A.algebraMap_mem _)
  have he : A.toSubmodule = f.ker := Submodule.ext fun z =>
    ⟨fun hz => let ⟨a, w, hw⟩ := leS hz; (ck z).2 (by rw [hw, map_add, ca, zero_add, map_smul]; exact dvd_mul_right _ _),
     fun hz => by
      obtain ⟨v, hv⟩ := (ck z).1 hz
      have hh := A.smul_mem hm (v * (↑u⁻¹ : ℤ_[p]))
      rw [smul_smul, h, show v * (↑u⁻¹ : ℤ_[p]) * ((p : ℤ_[p]) ^ n * ↑u) = q * v by
        rw [show v * (↑u⁻¹ : ℤ_[p]) * ((p : ℤ_[p]) ^ n * ↑u) = q * v * ((↑u⁻¹ : ℤ_[p]) * ↑u) by dsimp [q]; ring]; simp,
        ← (hv : b.repr z 1 = q * v)] at hh
      rw [← dec z]; exact A.add_mem (A.algebraMap_mem _) hh⟩
  have sur : Function.Surjective f := fun t => let ⟨a, ha⟩ := I.mkQ_surjective t
    ⟨a • b 1, by change I.mkQ (b.coord 1 (a • b 1)) = t; rw [map_smul, show b.coord 1 (b 1) = 1 by simp [Module.Basis.coord_apply], smul_eq_mul, mul_one]; exact ha⟩
  change Module.length ℤ_[p] (O ⧸ A.toSubmodule) = _
  rw [he, (f.quotKerEquivOfSurjective sur).length_eq,
    show I = IsLocalRing.maximalIdeal ℤ_[p] ^ n by rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ℤ_[p] n
