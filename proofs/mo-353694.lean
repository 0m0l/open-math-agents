import OMAStatements.S_mo_353694
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  intro A ι _ e p o
  classical
  have k i j : e i * e j = if i = j then e i else 0 := by grind [(p i).1]
  refine ⟨fun ⟨⟨l, _⟩, r, _⟩ a => ?_, fun H => ⟨⟨fun a => ?_, fun s f a b j c => ?_⟩, fun a => ?_, fun s f a b j c => ?_⟩⟩
  · have ⟨s, f, b, c⟩ := l a
    have ⟨t, g, d, u⟩ := r a
    choose! b m using b
    choose! d n using d
    rw [sum_congr rfl m] at c
    rw [sum_congr rfl n] at u
    exact ⟨s ∪ t, by rw [← u]; simp +contextual [mul_sum, sum_mul, ← mul_assoc, k], by rw [← c]; simp +contextual [mul_sum, sum_mul, mul_assoc, k]⟩
  · have ⟨s, h, g⟩ := H a
    exact ⟨s, (a * e ·), fun i _ => ⟨a, rfl⟩, by rw [← mul_sum, g]⟩
  · choose! d n using a
    rw [sum_congr rfl n] at b
    simpa [sum_mul, mul_assoc, k, c, n j c] using congrArg (· * e j) b
  · have ⟨s, h, g⟩ := H a
    exact ⟨s, (e · * a), fun i _ => ⟨a, rfl⟩, by rw [← sum_mul, h]⟩
  · choose! d n using a
    rw [sum_congr rfl n] at b
    simpa [mul_sum, ← mul_assoc, k, c, n j c] using congrArg (e j * ·) b
