import OMAReductions.R_oeis_a002893_R1

/-! For the degrees 2 · 5^r and 2 · 7^r, the binomial coefficients modulo
the square of the prime determine irreducibility. A shifted linear polynomial
detects the obstruction at 5, and an irreducible quadratic detects it at 7. -/

open Polynomial
namespace OMA.R_oeis_a002893_R1_H2_R3

/-- Three coefficients survive reduction modulo the square of the prime. -/
def H1 : Prop :=
  ∀ p a : ℕ, (p = 5 ∨ p = 7) → ∀ F : ℤ[X],
    (∀ k : ℕ, F.coeff k = ((((2*p^a).choose k)^2 * (2*k).choose k : ℕ) : ℤ)) →
    F.map (Int.castRingHom (ZMod (p^2))) = 1 + 8*X^(p^a) + 6*X^(2*p^a)

/-- The remaining degrees with at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ a : ℕ, n ≠ 2*5^(a+1)) → (∀ a : ℕ, n ≠ 2*7^(a+1)) →
    Irreducible (OMA.S_oeis_a002893.g n)

open Polynomial
namespace SunFive

private theorem five_reduce (a : ℕ) (F : ℤ[X])
    (h : F.map (Int.castRingHom (ZMod 25)) =
      1 + 8*X^(5^a) + 6*X^(2*5^a)) :
    F.map (algebraMap ℤ (ZMod 5)) =
      C (6 : ZMod 5) * ((X - C (1 : ℤ)).map (algebraMap ℤ (ZMod 5)))^(2*5^a) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let r : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) _
  have hr := congrArg (Polynomial.map r) h
  have he : r.comp (Int.castRingHom (ZMod 25)) = algebraMap ℤ (ZMod 5) := Subsingleton.elim _ _
  simp only [Polynomial.map_map,he,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat] at hr
  rw [hr, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_one, map_one]
  rw [Nat.mul_comm 2]
  simp only [pow_mul,sub_pow_char_pow,one_pow]
  have h6 : C (6 : ZMod 5) = (1 : (ZMod 5)[X]) := by
    rw [show (6 : ZMod 5) = 1 by decide, map_one]
  rw [h6,one_mul]
  have h8 : (8 : (ZMod 5)[X]) = -2 := by
    change C (8 : ZMod 5) = -C (2 : ZMod 5)
    rw [←map_neg,show (8 : ZMod 5) = -2 by decide]
  have h6' : (6 : (ZMod 5)[X]) = 1 := by
    change C (6 : ZMod 5) = 1
    exact h6
  rw [h8,h6',one_mul]
  ring

/-- A uniform Eisenstein criterion for all doubled powers of five in Sun's family. -/
theorem sun_five_tower (a : ℕ)
    (lift25 : ∀ F : ℤ[X],
      (∀ k : ℕ, F.coeff k = ((((2*5^a).choose k)^2 * (2*k).choose k : ℕ) : ℤ)) →
      F.map (Int.castRingHom (ZMod 25)) = 1 + 8*X^(5^a) + 6*X^(2*5^a)) :
    Irreducible (∑ k ∈ Finset.range (2*5^a+1),
      C ((((2*5^a).choose k)^2 * (2*k).choose k : ℕ) : ℚ)*X^k) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let m := 5^a
  let n := 2*m
  let b (k : ℕ) := n.choose k ^ 2 * (2*k).choose k
  let F : ℤ[X] := ∑ k ∈ Finset.range (n+1), C (b k : ℤ)*X^k
  have hcoeff (k : ℕ) : F.coeff k = (b k : ℤ) := by
    by_cases hk : k ≤ n
    · simp [F,Polynomial.finsetSum_coeff, coeff_X_pow,hk]
    · have hzero : b k = 0 := by simp [b,Nat.choose_eq_zero_of_lt (by omega : n < k)]
      simp [F,Polynomial.finsetSum_coeff, coeff_X_pow,hk,hzero]
  have h25 := lift25 F hcoeff
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 0 < n := by dsimp [n]; omega
  have hbn : 0 < b n := by
    simp only [b,Nat.choose_self,one_pow,one_mul]
    exact Nat.choose_pos (by omega)
  have hdeg : F.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      simp [hcoeff,b,Nat.choose_eq_zero_of_lt hj]
    · rw [hcoeff]; exact_mod_cast hbn.ne'
  have hlead : F.leadingCoeff = (b n : ℤ) := by rw [←coeff_natDegree,hdeg,hcoeff]
  have hprim : F.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c hc
    apply isUnit_iff_dvd_one.mpr
    simpa [hcoeff,b] using (C_dvd_iff_dvd_coeff _ _).mp hc 0
  have he : m ≠ n := by dsimp [n]; omega
  have htop : ((b n : ℕ) : ZMod 25) = 6 := by
    have h := congrArg (fun P : (ZMod 25)[X] => P.coeff n) h25
    change ((F.map (Int.castRingHom (ZMod 25))).coeff n) =
      ((1 : (ZMod 25)[X]) + 8*X^m+6*X^n).coeff n at h
    simpa [hcoeff,coeff_one, hn.ne', he, he.symm] using h
  have hb5 : ((b n : ℕ) : ZMod 5) = 6 := by
    calc
      _ = ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) (b n : ZMod 25) := (map_natCast _ _).symm
      _ = _ := by rw [htop]; decide
  have hmap : F.map (Int.castRingHom ℚ) = ∑ k ∈ Finset.range (n+1), C (b k : ℚ)*X^k := by
    simp [F,Polynomial.map_sum]
  change Irreducible (∑ k ∈ Finset.range (n+1), C (b k : ℚ)*X^k)
  rw [←hmap]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  apply generalizedEisenstein (K := ZMod 5) (q := X-C (1 : ℤ)) (p := n)
    (by simpa using irreducible_X_sub_C (1 : ZMod 5)) (monic_X_sub_C _) hprim (hdeg ▸ hn)
  · change (F.leadingCoeff : ZMod 5) ≠ 0
    rw [hlead,Int.cast_natCast,hb5]; decide
  · change F.map (algebraMap ℤ (ZMod 5)) = C (F.leadingCoeff : ZMod 5)*_
    rw [hlead,Int.cast_natCast,hb5]
    exact five_reduce a F h25
  · rw [modByMonic_X_sub_C_eq_C_eval,map_C,ne_eq,C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
    change F.eval 1 ∉ RingHom.ker (Int.castRingHom (ZMod 5)) ^ 2
    rw [ZMod.ker_intCastRingHom,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    intro hd
    have hz : ((F.eval 1 : ℤ) : ZMod 25) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast hd)
    have hev := eval_map_apply (p := F) (Int.castRingHom (ZMod 25)) (1 : ℤ)
    rw [h25] at hev
    have hnz : (15 : ZMod 25) ≠ 0 := by decide
    apply hnz
    calc
      (15 : ZMod 25) = 1+8+6 := by decide
      _ = 0 := by simpa [hz] using hev

end SunFive

open Polynomial

namespace Sun2893

theorem sun_quadratic_monic :
    (X^2-C 15*X-C 8 : ℤ[X]).Monic := by monicity!

theorem sun_quadratic_irreducible :
    Irreducible ((X^2 - C 15*X - C 8 : ℤ[X]).map (algebraMap ℤ (ZMod 7))) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, map_ofNat, Polynomial.map_ofNat]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X^2-15*X-8 : (ZMod 7)[X]).natDegree = 2 := by compute_degree!
    rw [hd]
    decide
  · intro x
    change (X^2-C 15*X-C 8 : (ZMod 7)[X]).eval x ≠ 0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, map_ofNat, Polynomial.eval_ofNat]
    exact (by decide : ∀ x : ZMod 7, x^2 - 15*x - 8 ≠ 0) x

end Sun2893

open Polynomial

namespace Sun2893

private theorem quad_obstruction (a : ℕ) :
    let z : QuadraticAlgebra (ZMod 49) 8 15 := ⟨0, 1⟩
    1 + 8*z^(7^(a+1)) + 6*(z^(7^(a+1)))^2 ≠ 0 := by
  let z : QuadraticAlgebra (ZMod 49) 8 15 := ⟨0, 1⟩
  let v : QuadraticAlgebra (ZMod 49) 8 15 := ⟨22, 48⟩
  let w : QuadraticAlgebra (ZMod 49) 8 15 := ⟨7, 1⟩
  have h₀ : z^7 = v := by decide
  have h₁ : v^7 = w := by decide
  have h₂ : w^7 = v := by decide
  have hv : 1 + 8*v + 6*v^2 ≠ 0 := by decide
  have hw : 1 + 8*w + 6*w^2 ≠ 0 := by decide
  have h : ∀ j : ℕ, z^(7^(j+1)) = v ∨ z^(7^(j+1)) = w := by
    intro j
    induction j with
    | zero => exact Or.inl (by simpa using h₀)
    | succ j ih =>
      rw [pow_succ (7 : ℕ) (j+1), pow_mul]
      rcases ih with h | h
      · exact Or.inr (h ▸ h₁)
      · exact Or.inl (h ▸ h₂)
  change 1 + 8*z^(7^(a+1)) + 6*(z^(7^(a+1)))^2 ≠ 0
  rcases h a with h | h
  · rw [h]; exact hv
  · rw [h]; exact hw

/-- At the quadratic root modulo 49, the lifted quadratic never vanishes after
raising the root to a positive power of seven of the form 7^(a+1). -/
theorem sun_root_obstruction (a : ℕ) :
    let u := AdjoinRoot.root (X^2 - C 15*X - C 8 : (ZMod 49)[X])
    1 + 8*u^(7^(a+1)) + 6*(u^(7^(a+1)))^2 ≠ 0 := by
  let z : QuadraticAlgebra (ZMod 49) 8 15 := ⟨0, 1⟩
  let q : (ZMod 49)[X] := X^2-C 15*X-C 8
  let i := algebraMap (ZMod 49) (QuadraticAlgebra (ZMod 49) 8 15)
  have hq : q.eval₂ i z = 0 := by
    simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, map_ofNat, Polynomial.eval₂_ofNat]
    decide
  let lift := AdjoinRoot.lift i z hq
  have hu : lift (AdjoinRoot.root q) = z := AdjoinRoot.lift_root hq
  change 1 + 8*(AdjoinRoot.root q)^(7^(a+1)) + 6*((AdjoinRoot.root q)^(7^(a+1)))^2 ≠ 0
  intro hh
  have hz := congrArg lift hh
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] at hz
  change 1 + 8 * lift (AdjoinRoot.root q) ^ (7 ^ (a + 1)) +
    6 * (lift (AdjoinRoot.root q) ^ (7 ^ (a + 1))) ^ 2 = 0 at hz
  rw [hu] at hz
  exact quad_obstruction a hz

end Sun2893

open Polynomial
namespace Sun

private theorem q_remainder_obstruction (F : ℤ[X]) (hqmon : ((X^2 - C 15 * X - C 8 : ℤ[X])).Monic)
    (h : AdjoinRoot.mk (X^2 - C 15 * X - C 8 : (ZMod 49)[X]) (F.map (algebraMap ℤ (ZMod 49))) ≠ 0) :
    (F %ₘ (X^2 - C 15 * X - C 8 : ℤ[X])).map (Ideal.Quotient.mk ((RingHom.ker (algebraMap ℤ (ZMod 7)))^2)) ≠ 0 := by
  intro hbad
  have hmod : (F %ₘ (X^2 - C 15 * X - C 8 : ℤ[X])).map (algebraMap ℤ (ZMod 49)) = 0 := by
    ext i
    have hcoeff := congrArg (fun P => Polynomial.coeff P i) hbad
    simp only [coeff_map,coeff_zero,Ideal.Quotient.eq_zero_iff_mem] at hcoeff
    change (F %ₘ (X^2 - C 15 * X - C 8 : ℤ[X])).coeff i ∈ (RingHom.ker (Int.castRingHom (ZMod 7)))^2 at hcoeff
    rw [ZMod.ker_intCastRingHom,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hcoeff
    rw [coeff_map,coeff_zero]
    change ((F %ₘ (X^2 - C 15 * X - C 8 : ℤ[X])).coeff i : ZMod 49) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    exact_mod_cast hcoeff
  have hq : ((X^2 - C 15 * X - C 8 : ℤ[X])).map (algebraMap ℤ (ZMod 49)) = (X^2 - C 15 * X - C 8 : (ZMod 49)[X]) := by
    simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
    norm_num
  rw [Polynomial.map_modByMonic _ hqmon,hq] at hmod
  exact h (AdjoinRoot.mk_eq_zero.mpr
    ((Polynomial.modByMonic_eq_zero_iff_dvd (hq ▸ hqmon.map _)).mp hmod))

private theorem reduce_seven {a : ℕ} (F : ℤ[X])
    (h : F.map (algebraMap ℤ (ZMod 49)) = 1 + C 8 * X^(7^a) + C 6 * X^(2*(7^a))) :
    F.map (algebraMap ℤ (ZMod 7)) = C 6 * ((X^2 - C 15 * X - C 8 : ℤ[X])).map (algebraMap ℤ (ZMod 7)) ^ (7^a) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let r : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 49) _
  have hh := congrArg (Polynomial.map r) h
  have he : r.comp (algebraMap ℤ (ZMod 49)) = algebraMap ℤ (ZMod 7) := Subsingleton.elim _ _
  simp only [Polynomial.map_map,he,Polynomial.map_add,Polynomial.map_one,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X] at hh
  rw [hh]
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C]
  change 1 + C (r (8:ZMod 49)) * X^(7^a) + C (r (6:ZMod 49))*X^(2*7^a) =
    C (6:ZMod 7) * ((X^(2:ℕ) - C (15:ZMod 7)*X - C (8:ZMod 7)) ^ (7^a))
  rw [show r (8:ZMod 49) = 8 by exact map_ofNat r 8, show r (6:ZMod 49) = 6 by exact map_ofNat r 6]
  rw [sub_pow_char_pow,sub_pow_char_pow,mul_pow,←C_pow,←C_pow,ZMod.pow_card_pow,ZMod.pow_card_pow,←pow_mul]
  rw [mul_sub,mul_sub,←mul_assoc,←C_mul,←C_mul]
  have h1 : (6:ZMod 7)*15 = -8 := by decide
  have h2 : (6:ZMod 7)*8 = -1 := by decide
  rw [h1,h2,map_neg,map_neg,map_one]
  ring

private theorem input_coeff (R : Type*) [CommRing R] (b : ℕ → ℕ) (N j : ℕ) :
    (∑ k ∈ Finset.range (N+1), C (b k : R)*X^k).coeff j
      = if j ≤ N then (b j : R) else 0 := by
  simp [Polynomial.finsetSum_coeff,coeff_X_pow]

private theorem input_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), C (b j : R)*X^j).map φ =
      ∑ j ∈ Finset.range (n+1), C (b j : S)*X^j := by
  simp [Polynomial.map_sum]

set_option maxHeartbeats 900000 in
/-- A mod-49 sparse lift with a nonzero quadratic remainder is irreducible. -/
theorem sun_local_criterion {a : ℕ} (b : ℕ → ℕ) (h0 : b 0 = 1)
    (h49 : (∑ j ∈ Finset.range (2*7^a + 1), C (b j : ZMod 49) * X^j) =
      1 + C 8 * X^(7^a) + C 6 * X^(2*7^a))
    (hqmon : ((X^2 - C 15 * X - C 8 : ℤ[X])).Monic) (hqirr : Irreducible (((X^2 - C 15 * X - C 8 : ℤ[X])).map (algebraMap ℤ (ZMod 7))))
    (hobs : let u := AdjoinRoot.root (X^2 - C 15 * X - C 8 : (ZMod 49)[X])
      1 + 8*u^(7^a) + 6*(u^(7^a))^2 ≠ 0) :
    Irreducible (∑ j ∈ Finset.range (2*7^a + 1), C (b j : ℚ)*X^j) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let m := 7^a
  let N := 2*m
  let F := ∑ j ∈ Finset.range (N+1), C (b j : ℤ)*X^j
  have hm : 0 < m := pow_pos (by decide) _
  have hn : 0 < N := by dsimp [N]; omega
  have hbig : N ≠ m := by dsimp [N]; omega
  have hF49 : F.map (algebraMap ℤ (ZMod 49)) = 1 + C 8 * X^m + C 6 * X^N := by
    change (∑ j ∈ Finset.range (N+1), C (b j : ℤ)*X^j).map _ = _
    rw [input_map]
    exact h49
  have hbN : (b N : ZMod 49) = 6 := by
    have eq := congrArg (fun p : (ZMod 49)[X] => p.coeff N) h49
    change (∑ j ∈ Finset.range (N+1), C (b j : ZMod 49)*X^j).coeff N =
      ((1 : (ZMod 49)[X]) + C 8 * X^m + C 6 * X^N).coeff N at eq
    simpa only [input_coeff,if_pos le_rfl,coeff_add,coeff_one,if_neg hn.ne',
      coeff_C_mul_X_pow,if_neg hbig,if_pos (show True from trivial),if_true,if_pos rfl,zero_add] using eq
  have hb7 : (b N : ZMod 7) = 6 := by
    let r : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide : 7 ∣ 49) _
    simpa only [map_natCast,map_ofNat] using congrArg r hbN
  have hLeadNZ : b N ≠ 0 := by
    intro hz
    rw [hz] at hb7
    exact (by decide : (0:ZMod 7) ≠ 6) hb7
  have hdeg : F.natDegree = N := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp only [F,input_coeff,if_neg (Nat.not_le.mpr hk)]
    · simpa only [F,input_coeff,if_pos le_rfl,Int.natCast_ne_zero] using hLeadNZ
  have hlead : F.leadingCoeff = (b N : ℤ) := by
    rw [← coeff_natDegree, hdeg]; simp only [F,input_coeff,if_pos le_rfl]
  have hprim : F.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c hc
    apply isUnit_iff_dvd_one.mpr
    simpa [F,input_coeff,h0] using (C_dvd_iff_dvd_coeff _ _).mp hc 0
  have hmap : F.map (Int.castRingHom ℚ) = (∑ j ∈ Finset.range (N+1), C (b j : ℚ)*X^j) := by
    simp [F,Polynomial.map_sum]
  change Irreducible (∑ j ∈ Finset.range (N+1), C (b j : ℚ)*X^j)
  rw [←hmap]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  apply generalizedEisenstein (K := ZMod 7) (q := (X^2 - C 15 * X - C 8 : ℤ[X])) (p := m) hqirr hqmon hprim (hdeg ▸ hn)
  · change (F.leadingCoeff : ZMod 7) ≠ 0
    rw [hlead,Int.cast_natCast,hb7]
    decide
  · change F.map (algebraMap ℤ (ZMod 7)) = C (F.leadingCoeff : ZMod 7)*_
    rw [hlead,Int.cast_natCast,hb7]
    exact reduce_seven F hF49
  · apply q_remainder_obstruction F hqmon
    rw [hF49]
    simpa only [map_add,map_one,map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X,
      ←pow_mul, N, m, Nat.mul_comm 2, map_ofNat] using hobs

end Sun

open Polynomial
namespace Sun

/-- Every composite degree of the form 2 · 7^r, for r positive. -/
theorem sun_seven_tower_of_coeff (a : ℕ)
    (sparse : ∀ F : ℤ[X], (∀ k : ℕ, F.coeff k =
        ((((2*7^(a+1)).choose k)^2*(2*k).choose k : ℕ) : ℤ)) →
      F.map (Int.castRingHom (ZMod 49)) =
        1 + 8*X^(7^(a+1)) + 6*X^(2*7^(a+1))) :
    Irreducible (OMA.S_oeis_a002893.g (2*7^(a+1))) := by
  let N := 2*7^(a+1)
  let b (j : ℕ) := (N.choose j)^2 * (2*j).choose j
  let F := ∑ j ∈ Finset.range (N+1), C (b j : ℤ)*X^j
  have h0 : b 0 = 1 := by simp [b]
  have hc (j : ℕ) : F.coeff j = (b j : ℤ) := by
    have cp (c : ℕ → ℕ) :
        (∑ j ∈ Finset.range (N+1), C (c j : ℤ)*X^j).coeff j =
          if j ≤ N then (c j : ℤ) else 0 := by
      simp [Polynomial.finsetSum_coeff,coeff_X_pow]
    change (∑ j ∈ Finset.range (N+1), C (b j : ℤ)*X^j).coeff j = (b j : ℤ)
    rw [cp]
    by_cases hj : j ≤ N
    · simp [hj]
    · simp [hj,b,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]
  have H := sparse F hc
  change Irreducible (∑ j ∈ Finset.range (N+1), C (b j : ℚ)*X^j)
  apply sun_local_criterion (a:=a+1) b h0 _ Sun2893.sun_quadratic_monic
    Sun2893.sun_quadratic_irreducible (Sun2893.sun_root_obstruction a)
  have hmap : F.map (Int.castRingHom (ZMod 49)) =
      ∑ j ∈ Finset.range (N+1), C (b j : ZMod 49)*X^j := by
    simp [F,Polynomial.map_sum]
  rw [hmap] at H
  simpa only [map_ofNat] using H

end Sun

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1.H2 := by
  intro sparse rest n hn hnprime
  by_cases five : ∃ a : ℕ, n = 2*5^(a+1)
  · obtain ⟨a, rfl⟩ := five
    exact SunFive.sun_five_tower (a+1) (sparse 5 (a+1) (Or.inl rfl))
  by_cases seven : ∃ a : ℕ, n = 2*7^(a+1)
  · obtain ⟨a, rfl⟩ := seven
    exact Sun.sun_seven_tower_of_coeff a (sparse 7 (a+1) (Or.inr rfl))
  exact rest n hn hnprime (fun a ha => five ⟨a,ha⟩) (fun a ha => seven ⟨a,ha⟩)

end OMA.R_oeis_a002893_R1_H2_R3
