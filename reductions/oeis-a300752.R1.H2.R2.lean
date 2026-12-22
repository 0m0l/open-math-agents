import OMAReductions.R_oeis_a300752_R1
import Mathlib

/- Descent by 16 and two orthogonal changes of coordinates.
Machiavelo, Reis and Tsopanidis (arXiv:2005.13526, p. 2) suggest trying
x = 3t² or y = t². Include 100 among the exceptions since we require
a positive linear square. All exceptional witnesses below use square z.

Both changes of coordinates give s = u² - 3t². For the remaining pair
(a,z) use s = ba + 5z and e = 5a - bz, with b = 3 or 1. In the central
region 5|e| ≤ bs either sign gives nonnegative coordinates and H1 picks
an integral lift. Only the outer region needs a prescribed residue. -/

namespace OMA.R_oeis_a300752_R1_H2_R2

private theorem lift34 (signs : ∀ p c s d : ℤ, Prime p → ¬ 2 ∣ p → 2 * p ∣ c ^ 2 + 1 →
    2 * p ∣ s ^ 2 + d ^ 2 → 2 * p ∣ d - c * s ∨ 2 * p ∣ d + c * s) (n s t u d w : ℕ) (hu : 0 < u)
    (hs : s + 3 * t ^ 2 = u ^ 2)
    (hn : 34 * n = 34 * (9 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2)
    (bound : 3 * d ≤ 5 * s)
    (edge : 3 * s < 5 * d → (34 : ℤ) ∣ (d : ℤ) - 13 * s) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧
      (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  have div : (34 : ℤ) ∣ (s : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
    exact_mod_cast (show 34 ∣ s ^ 2 + d ^ 2 from by omega)
  obtain ⟨e, he, lo, hi, res⟩ : ∃ e : ℤ, e ^ 2 = (d : ℤ) ^ 2 ∧
      0 ≤ 3 * (s : ℤ) + 5 * e ∧ 0 ≤ 5 * (s : ℤ) - 3 * e ∧
      34 ∣ e - 13 * (s : ℤ) := by
    by_cases h : 3 * s < 5 * d
    · exact ⟨d, rfl, by omega, by omega, edge h⟩
    rcases signs 17 13 s d (by norm_num) (by decide) (by decide) div with hp | hm
    · exact ⟨d, rfl, by omega, by omega, hp⟩
    · exact ⟨-(d : ℤ), by ring, by omega, by omega, by omega⟩
  let y := (3 * (s : ℤ) + 5 * e).toNat / 34
  let z := (5 * (s : ℤ) - 3 * e).toNat / 34
  have ha : 34 * (y : ℤ) = 3 * (s : ℤ) + 5 * e := by unfold y; omega
  have hz : 34 * (z : ℤ) = 5 * (s : ℤ) - 3 * e := by unfold z; omega
  have norm : 34 ^ 2 * ((y : ℤ) ^ 2 + (z : ℤ) ^ 2) =
      34 * ((s : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
    rw [mul_add, ← mul_pow, ← mul_pow, ha, hz, ← he]
    ring
  have eq : 34 * (y ^ 2 + z ^ 2) = s ^ 2 + d ^ 2 := by
    exact_mod_cast (show 34 * ((y : ℤ) ^ 2 + (z : ℤ) ^ 2) =
      (s : ℤ) ^ 2 + (d : ℤ) ^ 2 from by linarith only [norm])
  have lin : 3 * y + 5 * z = s := by omega
  have pos : 0 < u ^ 2 := by positivity
  refine ⟨3 * t ^ 2, y, z, w, ?_, by omega, ⟨u, ?_⟩, Or.inl ⟨3 * t, by ring⟩⟩
  · nlinarith only [eq, hn]
  · rw [← pow_two]
    omega

private theorem lift26 (signs : ∀ p c s d : ℤ, Prime p → ¬ 2 ∣ p → 2 * p ∣ c ^ 2 + 1 →
    2 * p ∣ s ^ 2 + d ^ 2 → 2 * p ∣ d - c * s ∨ 2 * p ∣ d + c * s) (n s t u d w : ℕ) (hu : 0 < u)
    (hs : s + 3 * t ^ 2 = u ^ 2)
    (hn : 26 * n = 26 * (1 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2)
    (bound : 1 * d ≤ 5 * s)
    (edge : 1 * s < 5 * d → (26 : ℤ) ∣ (d : ℤ) - 5 * s) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧
      (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  have div : (26 : ℤ) ∣ (s : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
    exact_mod_cast (show 26 ∣ s ^ 2 + d ^ 2 from by omega)
  obtain ⟨e, he, lo, hi, res⟩ : ∃ e : ℤ, e ^ 2 = (d : ℤ) ^ 2 ∧
      0 ≤ 1 * (s : ℤ) + 5 * e ∧ 0 ≤ 5 * (s : ℤ) - 1 * e ∧
      26 ∣ e - 5 * (s : ℤ) := by
    by_cases h : 1 * s < 5 * d
    · exact ⟨d, rfl, by omega, by omega, edge h⟩
    rcases signs 13 5 s d (by norm_num) (by decide) (by decide) div with hp | hm
    · exact ⟨d, rfl, by omega, by omega, hp⟩
    · exact ⟨-(d : ℤ), by ring, by omega, by omega, by omega⟩
  let x := (1 * (s : ℤ) + 5 * e).toNat / 26
  let z := (5 * (s : ℤ) - 1 * e).toNat / 26
  have ha : 26 * (x : ℤ) = 1 * (s : ℤ) + 5 * e := by unfold x; omega
  have hz : 26 * (z : ℤ) = 5 * (s : ℤ) - 1 * e := by unfold z; omega
  have norm : 26 ^ 2 * ((x : ℤ) ^ 2 + (z : ℤ) ^ 2) =
      26 * ((s : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
    rw [mul_add, ← mul_pow, ← mul_pow, ha, hz, ← he]
    ring
  have eq : 26 * (x ^ 2 + z ^ 2) = s ^ 2 + d ^ 2 := by
    exact_mod_cast (show 26 * ((x : ℤ) ^ 2 + (z : ℤ) ^ 2) =
      (s : ℤ) ^ 2 + (d : ℤ) ^ 2 from by linarith only [norm])
  have lin : 1 * x + 5 * z = s := by omega
  have pos : 0 < u ^ 2 := by positivity
  refine ⟨x, t ^ 2, z, w, ?_, by omega, ⟨u, ?_⟩, Or.inr (Or.inl ⟨t, by ring⟩)⟩
  · nlinarith only [eq, hn]
  · rw [← pow_two]
    omega

private theorem exceptional (n : ℕ) (h : n = 31 ∨ n = 43 ∨ n = 100 ∨ n = 111 ∨ n = 151 ∨ n = 168 ∨ n = 200 ∨ n = 248 ∨ n = 263 ∨ n = 319 ∨ n = 456 ∨ n = 479 ∨ n = 871 ∨ n = 1752 ∨ n = 1864 ∨ n = 3544) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧
      (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 2, 1, 1, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨1, 5, 4, 1, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
  · exact ⟨5, 5, 1, 7, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨5, 2, 1, 9, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨5, 2, 1, 11, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨10, 2, 0, 8, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
  · exact ⟨6, 10, 0, 8, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
  · exact ⟨10, 2, 0, 12, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
  · exact ⟨13, 2, 9, 3, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
  · exact ⟨5, 2, 1, 17, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨14, 10, 4, 12, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
  · exact ⟨13, 2, 9, 15, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
  · exact ⟨5, 2, 1, 29, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
  · exact ⟨26, 6, 4, 32, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
  · exact ⟨38, 2, 4, 20, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
  · exact ⟨14, 34, 16, 44, by decide, by decide, ⟨14, by decide⟩, Or.inr (Or.inr ⟨4, by decide⟩)⟩

def H1 : Prop :=
  ∀ p c s d : ℤ, Prime p → ¬ 2 ∣ p → 2 * p ∣ c ^ 2 + 1 →
    2 * p ∣ s ^ 2 + d ^ 2 → 2 * p ∣ d - c * s ∨ 2 * p ∣ d + c * s

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 16 ∣ n →
    ¬ (n = 31 ∨ n = 43 ∨ n = 100 ∨ n = 111 ∨ n = 151 ∨ n = 168 ∨ n = 200 ∨ n = 248 ∨ n = 263 ∨ n = 319 ∨ n = 456 ∨ n = 479 ∨ n = 871 ∨ n = 1752 ∨ n = 1864 ∨ n = 3544) →
    ∃ s t u d w : ℕ, 0 < u ∧ s + 3 * t ^ 2 = u ^ 2 ∧
      ((34 * n = 34 * (9 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        3 * d ≤ 5 * s ∧ (3 * s < 5 * d → (34 : ℤ) ∣ (d : ℤ) - 13 * s)) ∨
       (26 * n = 26 * (1 * t ^ 4 + w ^ 2) + s ^ 2 + d ^ 2 ∧
        1 * d ≤ 5 * s ∧ (1 * s < 5 * d → (26 : ℤ) ∣ (d : ℤ) - 5 * s)))

theorem main : H1 → H2 → OMA.R_oeis_a300752_R1.H2 := by
  intro signs cover
  suffices all : ∀ n : ℕ, 0 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧
      (IsSquare (3 * x) ∨ IsSquare y ∨ IsSquare z) from
    fun n _ hn => all n hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h16 : 16 ∣ n
    · obtain ⟨m, rfl⟩ := h16
      obtain ⟨x, y, z, w, heq, hpos, ⟨u, hu⟩, extra⟩ := ih m (by omega) (by omega)
      refine ⟨4*x, 4*y, 4*z, 4*w, ?_, by omega, ⟨2*u, ?_⟩, ?_⟩
      · rw [← heq]
        ring
      · nlinarith only [hu]
      · rcases extra with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨2*a, by nlinarith only [ha]⟩
        · exact Or.inr (Or.inl ⟨2*a, by rw [ha]; ring⟩)
        · exact Or.inr (Or.inr ⟨2*a, by rw [ha]; ring⟩)
    by_cases h : n = 31 ∨ n = 43 ∨ n = 100 ∨ n = 111 ∨ n = 151 ∨ n = 168 ∨ n = 200 ∨ n = 248 ∨ n = 263 ∨ n = 319 ∨ n = 456 ∨ n = 479 ∨ n = 871 ∨ n = 1752 ∨ n = 1864 ∨ n = 3544
    · exact exceptional n h
    obtain ⟨s, t, u, d, w, hu, hs, hnorm⟩ := cover n hn h16 h
    rcases hnorm with ⟨he, hb, hr⟩ | ⟨he, hb, hr⟩
    · exact lift34 signs n s t u d w hu hs he hb hr
    · exact lift26 signs n s t u d w hu hs he hb hr

end OMA.R_oeis_a300752_R1_H2_R2
