import OMAStatements.S_mo_261452
import Mathlib

open OMA.S_mo_261452

namespace OMA.P261452

abbrev G := PresentedGroup rels

def a : G := PresentedGroup.of 0
def b : G := PresentedGroup.of 1

lemma ha : a * a = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 0 ^ 2) (by simp [rels])
  simpa [a, PresentedGroup.of, sq] using this

lemma hb : b * (b * b) = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 1 ^ 3) (by simp [rels])
  simpa [b, PresentedGroup.of, pow_succ, mul_assoc] using this

lemma hab : a * (b * (a * (b * (a * b)))) = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels)
    (x := (FreeGroup.of 0 * FreeGroup.of 1) ^ 3) (by simp [rels])
  simpa [a, b, PresentedGroup.of, pow_succ, mul_assoc] using this

lemma r1 (X : G) : a * (a * X) = X := by rw [← mul_assoc, ha, one_mul]
lemma r2 (X : G) : b * (b * (b * X)) = X := by
  calc b * (b * (b * X)) = (b * (b * b)) * X := by simp [mul_assoc]
    _ = X := by rw [hb, one_mul]

lemma binv : b⁻¹ = b * b := by
  rw [inv_eq_iff_mul_eq_one]
  calc b * b * b = b * (b * b) := by rw [mul_assoc]
    _ = 1 := hb

lemma ainv : a⁻¹ = a := by
  rw [inv_eq_iff_mul_eq_one, ha]

/-- a b a = b^2 a b^2. -/
lemma r3 (X : G) : a * (b * (a * X)) = b * (b * (a * (b * (b * X)))) := by
  have h : a * (b * a) = b⁻¹ * a⁻¹ * b⁻¹ := by
    have h1 : a * (b * a) * (b * (a * b)) = 1 := by
      simpa [mul_assoc] using hab
    have := eq_inv_of_mul_eq_one_left h1
    rw [this, mul_inv_rev, mul_inv_rev, mul_assoc]
  rw [ainv, binv] at h
  calc a * (b * (a * X)) = (a * (b * a)) * X := by simp [mul_assoc]
    _ = _ := by rw [h]; simp [mul_assoc]

/-- a b^2 a = b a b. -/
lemma r4 (X : G) : a * (b * (b * (a * X))) = b * (a * (b * X)) := by
  have h' : (b * (a * b)) * (a * (b * a)) = 1 := by
    calc (b * (a * b)) * (a * (b * a)) = a⁻¹ * (a * (b * (a * (b * (a * b))))) * a := by group
      _ = 1 := by rw [hab]; group
  have h : b * (a * b) = a * (b * b) * a := by
    rw [eq_inv_of_mul_eq_one_left h', mul_inv_rev, mul_inv_rev, ainv, binv, mul_assoc]
  calc a * (b * (b * (a * X))) = (a * (b * b) * a) * X := by simp [mul_assoc]
    _ = _ := by rw [← h]; simp [mul_assoc]

lemma r3' : a * (b * a) = b * (b * (a * (b * b))) := by
  simpa using r3 1

lemma r4' : a * (b * (b * a)) = b * (a * b) := by
  simpa using r4 1

/-- The twelve normal forms b^i and b^i a b^j. -/
def f : Fin 3 × Option (Fin 3) → G
  | (i, none) => b ^ (i : ℕ)
  | (i, some j) => b ^ (i : ℕ) * a * b ^ (j : ℕ)

def nA : Fin 3 × Option (Fin 3) → Fin 3 × Option (Fin 3)
  | (i, none) => (i, some 0)
  | (i, some 0) => (i, none)
  | (i, some 1) => (i + 2, some 2)
  | (i, some 2) => (i + 1, some 1)

def nB : Fin 3 × Option (Fin 3) → Fin 3 × Option (Fin 3)
  | (i, none) => (i + 1, none)
  | (i, some j) => (i, some (j + 1))

lemma fA (x : Fin 3 × Option (Fin 3)) : f x * a = f (nA x) := by
  rcases x with ⟨i, _ | j⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp [f, nA, pow_succ, mul_assoc, r1, r2, r3, r4, r3', r4', ha, hb]

lemma fB (x : Fin 3 × Option (Fin 3)) : f x * b = f (nB x) := by
  rcases x with ⟨i, _ | j⟩ <;> fin_cases i <;> (try fin_cases j) <;>
    simp [f, nB, pow_succ, mul_assoc, r1, r2, r3, r4, r3', r4', ha, hb]

lemma surj (g : G) : ∃ x, f x = g := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
  suffices H : ∀ x, ∃ y, f x * PresentedGroup.mk rels w = f y by
    obtain ⟨y, hy⟩ := H (0, none)
    exact ⟨y, by rw [← hy]; simp [f]⟩
  induction w using FreeGroup.induction_on with
  | C1 => exact fun x => ⟨x, by simp⟩
  | of i =>
    intro x
    fin_cases i
    · exact ⟨nA x, fA x⟩
    · exact ⟨nB x, fB x⟩
  | inv_of i _ =>
    intro x
    fin_cases i
    · refine ⟨nA x, ?_⟩
      rw [map_inv]; change f x * a⁻¹ = _; rw [ainv, fA]
    · refine ⟨nB (nB x), ?_⟩
      rw [map_inv]; change f x * b⁻¹ = _; rw [binv, ← mul_assoc, fB, fB]
  | mul u v hu hv =>
    intro x
    obtain ⟨y, hy⟩ := hu x
    obtain ⟨z, hz⟩ := hv y
    exact ⟨z, by rw [map_mul, ← mul_assoc, hy, hz]⟩

instance : Finite G := Finite.of_surjective f fun g => surj g

end OMA.P261452

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261452.main) := by
  rintro ⟨x, y, hinj⟩
  have : Finite (FreeGroup (Fin 2)) := Finite.of_injective _ hinj
  exact not_finite (FreeGroup (Fin 2))
