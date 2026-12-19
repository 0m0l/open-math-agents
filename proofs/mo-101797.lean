import OMAStatements.S_mo_101797
import Mathlib

namespace OMA.H_mo_101797

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem even_mul (b : A) (t : B) (ht : t ^ 2 = algebraMap A B b) (k : ℕ) (x y : A) :
    t ^ (2 * k) * (algebraMap A B x + t * algebraMap A B y) =
      algebraMap A B (b ^ k * x) + t * algebraMap A B (b ^ k * y) := by
  rw [pow_mul, ht, ← map_pow, map_mul, map_mul]
  ring

theorem odd_mul (b : A) (t : B) (ht : t ^ 2 = algebraMap A B b) (k : ℕ) (x y : A) :
    t ^ (2 * k + 1) * (algebraMap A B x + t * algebraMap A B y) =
      algebraMap A B (b ^ (k + 1) * y) + t * algebraMap A B (b ^ k * x) := by
  have h1 : t ^ (2 * k + 1) * (algebraMap A B x + t * algebraMap A B y) =
      (t ^ 2) ^ k * (t * algebraMap A B x + t ^ 2 * algebraMap A B y) := by ring
  rw [h1, ht, ← map_pow, map_mul, map_mul, pow_succ, map_mul]
  ring

theorem one_index (b : A) (t : B) (e : (A × A) ≃ B)
    (he : ∀ p : A × A, e p = algebraMap A B p.1 + t * algebraMap A B p.2)
    (ht : t ^ 2 = algebraMap A B b) (i : ℕ) (c : A × A) :
    (∃ a : B, t ^ i * a = e c) ↔
      (b ^ ((i + 1) / 2) ∣ c.1 ∧ b ^ (i / 2) ∣ c.2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : 2 * k / 2 = k := by omega
    rw [h1, h2]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective a
      rw [he, even_mul b t ht, ← he (b ^ k * x, b ^ k * y)] at ha
      have := e.injective ha
      rw [← this]
      exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨e (u, v), ?_⟩
      rw [he, even_mul b t ht, ← he (b ^ k * u, b ^ k * v), ← hu, ← hv]
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective a
      rw [he, odd_mul b t ht, ← he (b ^ (k + 1) * y, b ^ k * x)] at ha
      have := e.injective ha
      rw [← this]
      exact ⟨⟨y, rfl⟩, ⟨x, rfl⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨e (v, u), ?_⟩
      rw [he, odd_mul b t ht, ← he (b ^ (k + 1) * u, b ^ k * v), ← hu, ← hv]

end OMA.H_mo_101797

theorem OMA.solution : type_of% @OMA.S_mo_101797.main := by
  intro A B _ _ _ b t e he ht m c
  constructor
  · rintro ⟨a, ha⟩ i
    exact (OMA.H_mo_101797.one_index b t e he ht i (c i)).1 ⟨a i, ha i⟩
  · intro h
    have := fun i : Fin (m + 1) => (OMA.H_mo_101797.one_index b t e he ht i (c i)).2 (h i)
    choose a ha using this
    exact ⟨a, ha⟩
