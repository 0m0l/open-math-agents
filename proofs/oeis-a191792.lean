import OMAStatements.S_oeis_a191792
import Mathlib

namespace A191792
noncomputable section
open PowerSeries OMA.S_oeis_a191792

theorem ec (n : ℕ) : coeff n excSeries = (excursions n).length := by simp [excSeries, wordSeries]

theorem pc (n : ℕ) : coeff n prefixSeries = (prefixes n).length := by simp [prefixSeries, wordSeries]

theorem jc (n : ℕ) (l r : ℕ → List Word) (j : Word → Word → Word) :
    ((joinWords n (fun i => l i) (fun i => r i) j).length : ℚ) = coeff n (wordSeries l * wordSeries r) := by
  have : (joinWords n (fun i => l i) (fun i => r i) j).length = ∑ i : Fin (n+1), (l i).length * (r (n-i)).length := by
    simp [joinWords, List.length_flatMap, Fin.sum_univ_def, List.product]
  rw [this, Nat.cast_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  simp [wordSeries]

theorem lc (n : ℕ) : ((longTail n fun i => excursions i).length : ℚ) = coeff n ((excSeries-1)*excSeries) := by
  refine (jc n (fun i => if i = 0 then [] else excursions i) excursions _).trans ?_
  congr 2; ext (_|n)
  · have : excursions 0 = [[]] := by rw [excursions]; rfl
    rw [map_sub, ec, this]; simp [wordSeries]
  · simp [wordSeries, ec]

theorem he : excSeries = (1+X^2) + X^2*(excSeries-1)*(1+X^2)*excSeries := by
  calc _ = (1+X^2) + X^2*((excSeries-1)*excSeries) + X^4*((excSeries-1)*excSeries) := by
        ext n
        simp only [map_add, coeff_X_pow_mul', coeff_one, coeff_X_pow, ec]
        rw [excursions]
        simp only [List.length_append, Nat.cast_add]
        split_ifs <;> simp_all [lc]
    _ = _ := by ring

theorem hp : prefixSeries = excSeries + X*excSeries*prefixSeries := by
  ext (_|n) <;> rw [mul_assoc, map_add, pc, ec, prefixes] <;> simp only [List.length_append, Nat.cast_add]
  · simp [coeff_zero_X_mul]
  · simp only [dif_pos (Nat.le_add_left 1 n), Nat.add_one_sub_one, coeff_succ_X_mul]
    congr 1
    exact jc n excursions prefixes _

abbrev D := derivative ℚ

theorem fo {f : ℚ⟦X⟧} (A B S : Polynomial ℚ) (ha : A ≠ 0) (hs : S ≠ 0) (h : A * D f + B * f = S) : DFinite f := by
  have hd := congrArg D h
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_coe] at hd
  refine ⟨2, ![S * B.derivative - S.derivative * B, S * (A.derivative + B) - S.derivative * A, S * A], mul_ne_zero hs ha, ?_⟩
  simp [Fin.sum_univ_succ]
  linear_combination (S : ℚ⟦X⟧) * hd - (S.derivative : ℚ⟦X⟧) * h

variable {C G : ℚ⟦X⟧} (hC : C = (1+X^2) + X^2*(C-1)*(1+X^2)*C) (hG : G = C + X*C*G)
include hC hG

theorem ode : X*(1-2*X^2-5*X^4-2*X^6+X^8)*D G + (1-2*X-2*X^2-4*X^3-5*X^4+4*X^5-2*X^6+2*X^7+X^8)*G
    = 1+2*X^2-2*X^4-X^6 := by
  let B : ℚ⟦X⟧ := 1-2*X+X^2-2*X^3+X^4
  let E := B+4*X*(1+X^2)
  let Y := 1+2*X*G
  let t := 1+X*G
  have hQ : B * Y^2 = E := by
    linear_combination 4*X*(t^2*hC + (t - X^2*(1+X^2)*(C*t+G-t))*hG)
  have hd : D B*Y^2 + 2*B*Y*D Y = D E := by
    have hh := congrArg D hQ
    simp only [Derivation.leibniz, smul_eq_mul, derivative_pow] at hh
    norm_num at hh
    linear_combination hh
  have hl : 2*B*E*D Y = (B*D E-D B*E)*Y := by
    linear_combination B*Y*hd - (D B*Y+2*B*D Y)*hQ
  have h₂ : D 2 = 0 := D.map_natCast 2
  have h₄ : D 4 = 0 := D.map_natCast 4
  have hdB : D B = -2+2*X-6*X^2+4*X^3 := by
    simp [B, Derivation.leibniz, h₂]; ring
  have hdE : D E = D B + 4 + 12*X^2 := by
    simp only [E]; simp [Derivation.leibniz, h₄]; ring
  have hdY : D Y = 2*G + 2*X*D G := by
    simp [Y, Derivation.leibniz, h₂]; ring
  rw [hdY,hdE,hdB] at hl
  apply mul_left_cancel₀ (a := (4:ℚ⟦X⟧)) fun h => by have := congrArg constantCoeff h; rw [map_ofNat, map_zero] at this; norm_num at this
  linear_combination hl

theorem rec (n : ℕ) (hn : 8 ≤ n) :
    ((n:ℚ)+1)*coeff n G - 2*coeff (n-1) G + 2*(1-n)*coeff (n-2) G
      - 4*coeff (n-3) G + 5*(3-n)*coeff (n-4) G + 4*coeff (n-5) G
      + 2*(5-n)*coeff (n-6) G + 2*coeff (n-7) G + (n-7:ℚ)*coeff (n-8) G = 0 := by
  let H := X * D G
  have hE (k : ℕ) : coeff k H = k * coeff k G := by
    cases k <;> simp [H, coeff_succ_X_mul, coeff_derivative, mul_comm]
  have h :
      (H - (2:ℕ) • (X^2*H) - (5:ℕ) • (X^4*H) - (2:ℕ) • (X^6*H) + X^8*H) +
      (G - (2:ℕ) • (X^1*G) - (2:ℕ) • (X^2*G) - (4:ℕ) • (X^3*G) - (5:ℕ) • (X^4*G)
       + (4:ℕ) • (X^5*G) - (2:ℕ) • (X^6*G) + (2:ℕ) • (X^7*G) + X^8*G)
       = 1 + (2:ℕ) • X^2 - (2:ℕ) • X^4 - X^6 := by
    simp only [H, nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination ode hC hG
  have hc := congrArg (coeff n) h
  simp (disch := omega) only [map_add, map_sub, map_nsmul, coeff_X_pow_mul', if_pos,
    hE, coeff_one, coeff_X_pow, if_neg, Nat.cast_ofNat, Nat.cast_sub] at hc
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hc
  linear_combination hc

theorem df : DFinite G := by
  let z := (Polynomial.X : Polynomial ℚ)
  refine fo (z*(1-2*z^2-5*z^4-2*z^6+z^8)) (1-2*z-2*z^2-4*z^3-5*z^4+4*z^5-2*z^6+2*z^7+z^8)
    (1+2*z^2-2*z^4-z^6) (fun h => ?_) (fun h => ?_) ?_
  · have := congrArg (Polynomial.eval 1) h; norm_num [z] at this
  · have := congrArg (Polynomial.eval 0) h; norm_num [z] at this
  · have c (n : ℕ) [n.AtLeastTwo] : ((OfNat.ofNat n : Polynomial ℚ) : ℚ⟦X⟧) = OfNat.ofNat n :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) n
    simpa [z, c] using ode hC hG

end
end A191792

open A191792 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191792.main :=
  ⟨df he hp, fun n hn => by simpa only [pc, OMA.S_oeis_a191792.a] using rec he hp n hn⟩
