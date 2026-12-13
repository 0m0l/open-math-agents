import OMAStatements.S_mo_322231
import Mathlib

namespace OMA.X_mo_322231
open OMA.S_mo_322231

theorem sq_mod5 (x : ℤ) : (x ^ 2 % 5 = 0 ∧ 5 ∣ x) ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h <;> simp [h]
  exact Int.dvd_of_emod_eq_zero h

theorem fin2 (n : ℕ) : (R2 n).Finite := by
  apply (Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n) |>.subset
  rintro ⟨x, y⟩ h
  simp only [R2, Set.mem_setOf_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1),
    sq_nonneg (y - 1), sq_nonneg (y + 1)]

theorem fin25 (n : ℕ) : (R25 n).Finite := by
  apply (Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n) |>.subset
  rintro ⟨x, y⟩ h
  simp only [R25, Set.mem_setOf_eq] at h
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1),
    sq_nonneg (y - 1), sq_nonneg (y + 1)]

theorem inj5 : Function.Injective (fun p : ℤ × ℤ => (p.1, 5 * p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  ext <;> simp <;> omega

theorem inj5' : Function.Injective (fun p : ℤ × ℤ => (5 * p.2, p.1)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  ext <;> simp <;> omega

theorem inj5'' : Function.Injective (fun p : ℤ × ℤ => (5 * p.1, p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  ext <;> simp <;> omega

end OMA.X_mo_322231

open OMA.X_mo_322231 OMA.S_mo_322231 in
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨fin25 n, fin2 n, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hsplit : R2 n = ((fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' R25 n) ∪
        ((fun p : ℤ × ℤ => (5 * p.2, p.1)) '' R25 n) := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        rcases sq_mod5 x with ⟨hx, ⟨a, rfl⟩⟩ | hx | hx <;>
          rcases sq_mod5 y with ⟨hy, ⟨b, rfl⟩⟩ | hy | hy
        · exfalso
          have : (5 * a) ^ 2 + (5 * b) ^ 2 = 25 * (a ^ 2 + b ^ 2) := by ring
          omega
        · right; exact ⟨y, a, by rw [← h]; ring, rfl, rfl⟩
        · right; exact ⟨y, a, by rw [← h]; ring, rfl, rfl⟩
        · left; exact ⟨x, b, by rw [← h]; ring, rfl, rfl⟩
        · exfalso; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
        · exfalso; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
        · left; exact ⟨x, b, by rw [← h]; ring, rfl, rfl⟩
        · exfalso; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
        · exfalso; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
      · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
        · rw [← h]; ring
        · rw [← h]; ring
    have hdisj : Disjoint ((fun p : ℤ × ℤ => (p.1, 5 * p.2)) '' R25 n)
        ((fun p : ℤ × ℤ => (5 * p.2, p.1)) '' R25 n) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨a, b⟩, h1, rfl⟩ ⟨⟨c, d⟩, h2, he⟩
      simp only [R25, Set.mem_setOf_eq, Prod.mk.injEq] at h1 h2 he
      obtain ⟨rfl, rfl⟩ := he
      have : (5 * d) ^ 2 + 25 * (5 * b) ^ 2 = 25 * (d ^ 2 + 25 * b ^ 2) := by ring
      omega
    rw [hsplit, Set.ncard_union_eq hdisj ((fin25 n).image _) ((fin25 n).image _),
      Set.ncard_image_of_injective _ inj5, Set.ncard_image_of_injective _ inj5']
    ring
  · intro hn
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    rcases sq_mod5 x with ⟨hx, _⟩ | hx | hx <;> (generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega)
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    rcases sq_mod5 x with ⟨hx, ⟨a, rfl⟩⟩ | hx | hx
    · apply h25
      have : (5 * a) ^ 2 + 25 * y ^ 2 = 25 * (a ^ 2 + y ^ 2) := by ring
      rw [this] at h
      exact Int.natCast_dvd_natCast.mp ⟨_, h.symm⟩
    · generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
    · generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
  · rintro ⟨m, rfl⟩
    have hm : 25 * m / 25 = m := by omega
    rw [hm]
    have : R25 (25 * m) = (fun p : ℤ × ℤ => (5 * p.1, p.2)) '' R2 m := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_setOf_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        rcases sq_mod5 x with ⟨hx, ⟨a, rfl⟩⟩ | hx | hx
        · refine ⟨a, y, ?_, rfl, rfl⟩
          push_cast at h
          nlinarith
        · exfalso; push_cast at h; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
        · exfalso; push_cast at h; generalize x ^ 2 = X at *; generalize y ^ 2 = Y at *; omega
      · rintro ⟨a, b, h, rfl, rfl⟩
        push_cast
        rw [← h]; ring
    rw [this, Set.ncard_image_of_injective _ inj5'']
