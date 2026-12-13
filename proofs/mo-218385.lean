import OMAStatements.S_mo_218385
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_218385

theorem OMA.solution : type_of% @OMA.S_mo_218385.main := by
  intro A B C _ _ _ _ _ _ τA τB τC ιA ιB hA hB hc hOne hTrace hPosA hPosB
  have liftUnitary (y : B) (hy : IsTraceZeroUnitary τB y) :
      IsTraceZeroUnitary τC (ιB y) := by
    rcases hy with ⟨hyL, hyR, hyTrace⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hB, ← map_mul, hyL, map_one]
    · rw [← hB, ← map_mul, hyR, map_one]
    · have h := hTrace 1 y
      simpa [hOne, hyTrace] using h
  have normComm (a : A) (b y : B) :
      l2Norm τC ((ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b)) =
        l2Norm τA a * l2Norm τB (b * y - y * b) := by
    let d := b * y - y * b
    have hComm : (ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b) =
        ιA a * ιB d := by
      dsimp [d]
      rw [map_sub, map_mul, map_mul, mul_sub, mul_assoc,
        ← mul_assoc (ιB y), ← hc a y, mul_assoc]
    have hSquare : star (ιA a * ιB d) * (ιA a * ιB d) =
        ιA (star a * a) * ιB (star d * d) := by
      rw [star_mul, ← hA, ← hB, map_mul, map_mul]
      calc
        (ιB (star d) * ιA (star a)) * (ιA a * ιB d) =
            ιB (star d) * ((ιA (star a) * ιA a) * ιB d) := by
              simp only [mul_assoc]
        _ = (ιA (star a) * ιA a) * (ιB (star d) * ιB d) := by
              rw [← mul_assoc, ← map_mul ιA, ← hc, mul_assoc]
    change _ = l2Norm τA a * l2Norm τB d
    rw [hComm]
    unfold l2Norm
    rw [hSquare, hTrace, Complex.mul_re, (hPosA a).2, zero_mul, sub_zero,
      Real.sqrt_mul (hPosA a).1]
  refine ⟨fun y hy => ⟨liftUnitary y hy, fun a => hc a y, fun a b => normComm a b y⟩, ?_⟩
  intro hGamma n a b ε hε
  let K := 1 + ∑ i : Fin n, l2Norm τA (a i)
  have hK : 0 < K :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨y, hy, hSum⟩ := hGamma n b (ε / K) (div_pos hε hK)
  refine ⟨ιB y, liftUnitary y hy, ?_⟩
  simp only [normComm]
  calc
    (∑ i : Fin n, l2Norm τA (a i) * l2Norm τB (b i * y - y * b i)) ≤
        ∑ i : Fin n, K * l2Norm τB (b i * y - y * b i) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      calc
        l2Norm τA (a i) ≤ ∑ j : Fin n, l2Norm τA (a j) :=
          Finset.single_le_sum (f := fun j => l2Norm τA (a j))
            (fun j _ => Real.sqrt_nonneg (τA (star (a j) * a j)).re) hi
        _ ≤ K := le_add_of_nonneg_left zero_le_one
    _ = K * ∑ i : Fin n, l2Norm τB (b i * y - y * b i) := (Finset.mul_sum ..).symm
    _ < ε := (lt_div_iff₀' hK).mp hSum
