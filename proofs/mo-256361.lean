import OMAStatements.S_mo_256361
-- Upstream: lefttosolve statements/mo-256361.lean (declaration OMA.S_mo_256361.main)
-- Credit: @TataSatyaPratheek
-- Idea: in R[y][x] over a domain, x is prime and does not divide y, so the Koszul complex of (y, x) is exact;
-- the augmentation is the double constant coefficient, and its kernel is (y, x) by division by x then by y.

namespace OMA.Sol256361
open Polynomial OMA.S_mo_256361

theorem X_dvd_of_dvd_CX_mul {R : Type} [CommRing R] [IsDomain R] {a : S R}
    (h : (X : S R) ∣ C X * a) : (X : S R) ∣ a := by
  rcases (prime_X (R := R[X])).dvd_or_dvd h with h1 | h1
  · exfalso
    rw [X_dvd_iff, coeff_C_zero] at h1
    exact X_ne_zero h1
  · exact h1

end OMA.Sol256361

open Polynomial OMA.S_mo_256361 in
theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  have hX : (X : S R) ≠ 0 := X_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨C (C r), by simp [diag]⟩
  · intro f
    constructor
    · intro hf
      set g := f.coeff 0 with hg
      have hg0 : g.coeff 0 = 0 := hf
      refine ⟨C (divX g), divX f, ?_⟩
      have e1 := X_mul_divX_add f
      have e2 := X_mul_divX_add g
      rw [hg0, map_zero, add_zero] at e2
      simp only [u, v]
      rw [← C_mul, e2]
      linear_combination -e1
    · rintro ⟨a, b, rfl⟩
      simp [diag, u, v, coeff_C_mul]
  · intro a b
    constructor
    · intro h
      have hd : (X : S R) ∣ C X * a := ⟨-b, by simp only [u, v] at h; linear_combination h⟩
      obtain ⟨t, rfl⟩ := OMA.Sol256361.X_dvd_of_dvd_CX_mul hd
      refine ⟨-t, by simp only [v]; ring, ?_⟩
      have : (X : S R) * (C X * t + b) = 0 := by simp only [u, v] at h; linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hX
      · simp only [u]; linear_combination h1
    · rintro ⟨t, rfl, rfl⟩
      simp only [u, v]; ring
  · intro t t' h
    simp only [Prod.mk.injEq, u, v] at h
    have : (X : S R) * (t - t') = 0 := by linear_combination -h.1
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hX
    · exact sub_eq_zero.mp h1
  · intro a b
    constructor
    · intro h
      have hd : (X : S R) ∣ C X * b := ⟨a, by simp only [u, v] at h; linear_combination h⟩
      obtain ⟨t, rfl⟩ := OMA.Sol256361.X_dvd_of_dvd_CX_mul hd
      refine ⟨t, ?_, rfl⟩
      have : (X : S R) * (C X * t - a) = 0 := by simp only [u, v] at h; linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hX
      · simp only [u]; linear_combination -h1
    · rintro ⟨t, rfl, rfl⟩
      simp only [u, v]; ring
  · rintro ⟨e⟩
    have hsub : ∀ t : {t : S R // u * t = 0 ∧ v * t = 0}, t = ⟨0, by simp⟩ := by
      rintro ⟨t, -, ht⟩
      simp only [v] at ht
      rcases mul_eq_zero.mp ht with h1 | h1
      · exact absurd h1 hX
      · exact Subtype.ext h1
    have : e 0 = e 1 := by rw [hsub (e 0), hsub (e 1)]
    exact zero_ne_one (e.injective this)
