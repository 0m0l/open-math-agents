import OMAStatements.S_mo_333340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333340.main := by
  intro w2 A0 A1 h2 w3 B0 B1 B2 h3
  refine ⟨?_, by decide, by decide, by decide, ?_, by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, Matrix.ext (by decide), by decide, by decide, ?_, by decide, by decide, ?_⟩
  · intro u v
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [A0, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · ext i; fin_cases i <;> simp [A1, w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · have e : h2 = ![![0, 1], ![-1, 1]] := Matrix.ext (by decide)
      rw [e]
      simp [w2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · intro k hk hk6
    interval_cases k <;> decide
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [B0, w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · ext i; fin_cases i <;> simp [B1, w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · ext i; fin_cases i <;> simp [B2, w3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · intro k hk hk4
    interval_cases k <;> decide
  · intro M _ a b c hab hbc hac d3 d4
    have r1 : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
      simp only [← mul_assoc]; rw [hab]
    have r2 : ∀ x, b * (c * (b * x)) = c * (b * (c * x)) := fun x => by
      simp only [← mul_assoc]; rw [hbc]
    have r3 : ∀ x, c * (a * x) = a * (c * x) := fun x => by
      simp only [← mul_assoc]; rw [hac]
    have s1 : a * (b * a) = b * (a * b) := by simpa only [mul_assoc] using hab
    have s2 : b * (c * b) = c * (b * c) := by simpa only [mul_assoc] using hbc
    have s3 : c * a = a * c := hac.symm
    have e3 : (a * b) ^ 3 = d3 * d3 := by
      simp only [d3, pow_succ, pow_zero, one_mul, mul_assoc]
      rw [← s1]
    have p : d3 * a = b * d3 := by
      simp only [d3, mul_assoc]
      rw [← r1 a]
    have q : d3 * b = a * d3 := by
      simp only [d3, mul_assoc]
      rw [← s1]
    have da : d4 * a = c * d4 := by
      have : c * d4 = d4 * a := by
        simp only [d4, mul_assoc]
        rw [r3, ← r2, ← r1]
      exact this.symm
    have db : d4 * b = b * d4 := by
      have : b * d4 = d4 * b := by
        simp only [d4, mul_assoc]
        rw [← r1, r3, ← s1]
        rw [r3 (a * (b * a)), r3 (b * a)]
      exact this.symm
    have dc : d4 * c = a * d4 := by
      have h1 : a * d4 = a * (b * (a * (c * (b * (c * a))))) := by
        simp only [d4, mul_assoc]
        rw [r3, r1, ← r2]
      have h2' : d4 * c = a * (b * (a * (c * (b * (c * a))))) := by
        simp only [d4, mul_assoc]
        rw [← s3, r3]
      rw [h1, h2']
    have X2 : (a*b*c) * (a*b*c) = (a*b*a) * (c*b*c) := by
      simp only [mul_assoc]
      rw [r3]
    have X3 : (a*b*c) * ((a*b*c) * (a*b*c)) = (a*b*a) * d4 := by
      rw [X2]
      have : (a*b*c) * ((a*b*a) * (c*b*c)) = d4 * c * b * c := by
        simp only [d4, mul_assoc]
      rw [this, dc, mul_assoc a d4 b, db, ← mul_assoc a b d4, mul_assoc (a*b) d4 c, dc]
      simp only [mul_assoc]
    have e4 : (a * b * c) ^ 4 = d4 * d4 := by
      have : (a * b * c) ^ 4 = (a*b*c) * ((a*b*c) * ((a*b*c) * (a*b*c))) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this, X3]
      simp only [d4, mul_assoc]
    have key : ∀ x y z : M, z * x = y * z → z * y = x * z → Commute (z * z) x := by
      intro x y z h h'
      show z * z * x = x * (z * z)
      rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]
    refine ⟨e3, ?_, ?_, e4, ?_, ?_, ?_⟩
    · rw [e3]; exact key a b d3 p q
    · rw [e3]; exact key b a d3 q p
    · rw [e4]; exact key a c d4 da dc
    · rw [e4]; exact key b b d4 db db
    · rw [e4]; exact key c a d4 dc da
