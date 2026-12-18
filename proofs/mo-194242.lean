import OMAStatements.S_mo_194242
import Mathlib

-- MathOverflow 194242, abx's comment for f(x) = x². F(e1, e2) = (2a², a⁴) forces e2² = a⁴, so
-- e2 = ±a²; then e1² = 2a² + 2e2 is 4a² (e1 = ±2a) or 0 (e1 = 0). Distinctness uses 2a ≠ 0.

namespace OMA.Proof_mo_194242

open OMA.S_mo_194242

theorem main_proof : ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
    (∀ x1 x2 : k, F (x1 + x2, x1 * x2) = (x1 ^ 2 + x2 ^ 2, x1 ^ 2 * x2 ^ 2)) ∧
    ∀ a : k, a ≠ 0 →
      {e : k × k | F e = (2 * a ^ 2, a ^ 4)} = {(2 * a, a ^ 2), (-2 * a, a ^ 2), (0, -a ^ 2)} ∧
      (2 * a, a ^ 2) ≠ (-2 * a, a ^ 2) ∧ (2 * a, a ^ 2) ≠ (0, -a ^ 2) ∧
      (-2 * a, a ^ 2) ≠ (0, -a ^ 2) := by
  intro k _ h2
  refine ⟨fun x1 x2 => ?_, fun a ha => ?_⟩
  · simp only [F, Prod.mk.injEq]
    constructor <;> ring
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨e1, e2⟩
    simp only [F, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h3⟩
      have hq : (e2 - a ^ 2) * (e2 + a ^ 2) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp hq with he | he
      · have he2 : e2 = a ^ 2 := by linear_combination he
        have hq1 : (e1 - 2 * a) * (e1 + 2 * a) = 0 := by linear_combination h1 + 2 * he2
        rcases mul_eq_zero.mp hq1 with h | h
        · left; exact ⟨by linear_combination h, he2⟩
        · right; left; exact ⟨by linear_combination h, he2⟩
      · have he2 : e2 = -a ^ 2 := by linear_combination he
        have hq1 : e1 ^ 2 = 0 := by linear_combination h1 + 2 * he2
        right; right
        exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp hq1, he2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring
  · intro h
    have h1 := congrArg Prod.fst h
    simp only at h1
    apply h2a
    have : 2 * (2 * a) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left h2
  · intro h
    exact h2a (congrArg Prod.fst h)
  · intro h
    apply h2a
    have h1 := congrArg Prod.fst h
    simp only at h1
    linear_combination -h1

end OMA.Proof_mo_194242

open OMA.Proof_mo_194242 in
theorem OMA.solution : type_of% @OMA.S_mo_194242.main := main_proof
