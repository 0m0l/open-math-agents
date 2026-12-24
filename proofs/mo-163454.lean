import OMAStatements.S_mo_163454
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_163454

theorem natSmul_eq' {A : Type} [AddCommGroup A] (n : Nat) (x : A) : natSmul n x = n • x := by
  induction n with
  | zero => simp [natSmul]
  | succ n ih => rw [natSmul, ih, succ_nsmul]

theorem part1' :
    (matDet matS = 1 ∧ matDet matT = 1 ∧ matDet matU = 1 ∧
      matPow matS 4 = matOne ∧ matPow matU 6 = matOne ∧
      matPow matS 2 = matNegOne ∧ matPow matU 3 = matNegOne ∧
      matPow matS 2 ≠ matOne ∧ matPow matU 2 ≠ matOne ∧ matPow matU 3 ≠ matOne) := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl,
    fun h => absurd (congrArg Mat2Z.a h) (by decide),
    fun h => absurd (congrArg Mat2Z.a h) (by decide),
    fun h => absurd (congrArg Mat2Z.a h) (by decide)⟩

theorem part2a' {A : Type} [AddCommGroup A] :
      (∀ s u : A, IsSL2AbHom s u →
        natSmul 12 (u - s) = 0 ∧ s = -natSmul 3 (u - s) ∧ u = -natSmul 2 (u - s)) ∧
      (∀ g : A, natSmul 12 g = 0 →
        IsSL2AbHom (-natSmul 3 g) (-natSmul 2 g) ∧
        (-natSmul 2 g) - (-natSmul 3 g) = g) := by
  simp only [IsSL2AbHom, natSmul_eq']
  refine ⟨fun s u ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun g hg => ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [smul_sub]
    have e1 : (12:ℕ) • u = (2:ℕ) • ((6:ℕ) • u) := by rw [← mul_nsmul']
    have e2 : (12:ℕ) • s = (3:ℕ) • ((4:ℕ) • s) := by rw [← mul_nsmul']
    rw [e1, e2, h1, h2]; simp
  · rw [smul_sub, ← h3]; abel
  · rw [smul_sub, h3]; abel
  · rw [smul_neg, ← mul_nsmul']; simpa using hg
  · rw [smul_neg, ← mul_nsmul']; simpa using hg
  · rw [smul_neg, smul_neg, ← mul_nsmul', ← mul_nsmul']
  · abel

theorem solution' : type_of% @OMA.S_mo_163454.main := by
  refine ⟨part1', fun {A} _ => part2a', ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s u ⟨h1, h2, h3⟩; omega
  · decide
  · decide
  · decide
  · decide
  · intro A _ t
    simp only [natSmul_eq']
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have : (30:ℕ) • t = (3:ℕ) • ((10:ℕ) • t) := by rw [← mul_nsmul']
      rw [this, h, smul_zero]
  · intro m hm
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rcases mul_eq_zero.mp hx with h | h
      · omega
      · exact h
    · refine ⟨⟨(x % m).toNat, ?_⟩, ⟨x / m, ?_⟩, ?_⟩
      · have := Int.emod_lt_of_pos x (by omega : (0:ℤ) < m)
        have := Int.emod_nonneg x (by omega : (m:ℤ) ≠ 0)
        omega
      · have := Int.emod_nonneg x (by omega : (m:ℤ) ≠ 0)
        simp only [Int.toNat_of_nonneg this]
        have := Int.mul_ediv_add_emod x m
        omega
      · rintro ⟨r, hr⟩ ⟨q, hq⟩
        apply Fin.ext
        simp only
        have hr' : (r:ℤ) < m := by exact_mod_cast hr
        have h0 : (0:ℤ) ≤ r := by positivity
        have : x % m = r := by
          rw [hq, add_comm, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt h0 hr'
        rw [this]; simp

end OMA.S_mo_163454

theorem OMA.solution : type_of% @OMA.S_mo_163454.main := OMA.S_mo_163454.solution'
