import OMAStatements.S_mo_265689
import Mathlib

namespace OMA.P_mo_265689
open OMA.S_mo_265689

theorem sumFin_eq : ∀ (n : Nat) (f : Fin n → Int), sumFin n f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq n, Fin.sum_univ_castSucc]

theorem scale_iff {n : Nat} (m : Int) (F : Fin n → Fin n → Int) :
    (∃ Ψ : Fin n → Fin n → Int, matScale m Ψ = F) ↔ (∀ i j : Fin n, m ∣ F i j) := by
  constructor
  · rintro ⟨Ψ, rfl⟩ i j
    exact ⟨Ψ i j, rfl⟩
  · intro h
    refine ⟨fun i j => F i j / m, ?_⟩
    funext i j
    simp only [matScale]
    exact Int.mul_ediv_cancel' (h i j)

theorem matVec_single {n : Nat} (F : Fin n → Fin n → Int) (i j : Fin n) :
    matVec F (Pi.single j 1) i = F i j := by
  simp only [matVec, sumFin_eq]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem mat2_ext {A B : Mat2} (h1 : A.a11 = B.a11) (h2 : A.a12 = B.a12) (h3 : A.a21 = B.a21)
    (h4 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp_all

end OMA.P_mo_265689

open OMA.S_mo_265689 OMA.P_mo_265689 in
/-- Entrywise divisibility via basis vectors and coprime products; Frobenius parts by ring after expanding m²·(Ψ² - t'Ψ + q'). -/
theorem OMA.solution : type_of% @OMA.S_mo_265689.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m F _
    refine ⟨?_, scale_iff _ F⟩
    rw [scale_iff]
    constructor
    · intro h v i
      simp only [matVec, sumFin_eq]
      exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (h i j) _
    · intro h i j
      have := h (Pi.single j 1) i
      rwa [matVec_single] at this
  · intro n m1 m2 F _ _ hc
    simp only [scale_iff]
    constructor
    · intro h
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · exact dvd_trans ⟨(m2 : Int), by push_cast; ring⟩ (h i j)
      · exact dvd_trans ⟨(m1 : Int), by push_cast; ring⟩ (h i j)
    · rintro ⟨h1, h2⟩ i j
      have hc' : IsCoprime (m1 : Int) (m2 : Int) := Nat.isCoprime_iff_coprime.mpr hc
      push_cast
      exact hc'.mul_dvd (h1 i j) (h2 i j)
  · intro P t q h
    obtain ⟨p1, p2, p3, p4⟩ := P
    simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-1 : Int) * e1
      · linear_combination (-1 : Int) * e2
      · linear_combination (-1 : Int) * e3
      · linear_combination (-1 : Int) * e4
    · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-1 : Int) * e1
      · linear_combination (-1 : Int) * e2
      · linear_combination (-1 : Int) * e3
      · linear_combination (-1 : Int) * e4
    · intro a m t' q' Ψ hm ht hq hΨ
      obtain ⟨s1, s2, s3, s4⟩ := Ψ
      simp only [Mat2.sub, Mat2.smul, Mat2.one, Mat2.mk.injEq] at hΨ
      obtain ⟨f1, f2, f3, f4⟩ := hΨ
      obtain rfl : p1 = m * s1 + a := by linarith
      obtain rfl : p2 = m * s2 := by linarith
      obtain rfl : p3 = m * s3 := by linarith
      obtain rfl : p4 = m * s4 + a := by linarith
      obtain rfl : t = m * t' + 2 * a := by linarith
      obtain rfl : q = m * m * q' - a * a + (m * t' + 2 * a) * a := by linarith
      have hm2 : m * m ≠ 0 := by positivity
      simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ hm2
      · linear_combination e1
      · linear_combination e2
      · linear_combination e3
      · linear_combination e4
  · refine ⟨by simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, frobE1],
      by simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, frobE2],
      ⟨⟨0, -1, 1, 0⟩, by simp [Mat2.sub, Mat2.smul, Mat2.one, frobE1],
        by simp [Mat2.mul, Mat2.smul, Mat2.one]⟩, ?_⟩
    rintro ⟨⟨s1, s2, s3, s4⟩, h⟩
    simp only [Mat2.smul, Mat2.sub, frobE2, Mat2.one, Mat2.mk.injEq] at h
    omega
