import OMAReductions.R_oeis_a005259_R2

-- Credit: @teamwong111
/-!
For n = 16·2^j the monic reciprocal F_n satisfies F_(2n)(X) ≡ F_n(X²) modulo 128.
This propagates the identity F_n ≡ G² + 8BG + 64C and the indices of the first
odd coefficients of B and C. At a root α, the 2-adic valuation of G(α) is
(52·2^j − 3)/(16·2^j). Its reduced denominator forces the full degree.
-/

namespace AperyDyadic

open Polynomial Finset OMA.S_oeis_a005259

noncomputable def reciprocal (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C (((n.choose k : ℤ)*((n+k).choose k : ℤ))^2) * X^(n-k)

theorem reciprocal_coeff (n k : ℕ) : (reciprocal n).coeff k =
    if k ≤ n then ((n.choose (n-k):ℤ)*((n+(n-k)).choose (n-k):ℤ))^2 else 0 := by
  simp only [reciprocal, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single (n-k)]
    · simp [Nat.sub_sub_self h]
    · intro j hj hne
      have := mem_range.mp hj
      simp [show k ≠ n-j by omega]
    · intro hmiss
      exact (hmiss (mem_range.mpr (by omega))).elim
  · apply sum_eq_zero
    intro j hj
    simp [show k ≠ n-j by omega]

theorem reciprocal_degree (n : ℕ) : (reciprocal n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [reciprocal_coeff, hk.not_ge]
  · simp [reciprocal_coeff]

theorem reciprocal_monic (n : ℕ) : (reciprocal n).Monic := by
  simp [Monic, leadingCoeff, reciprocal_degree, reciprocal_coeff]

private lemma apery_coeff (n k : ℕ) : (aperyPoly n).coeff k =
    (n.choose k:ℚ)^2*((n+k).choose k:ℚ)^2 := by
  simp only [aperyPoly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma apery_degree (n : ℕ) : (aperyPoly n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by simp [apery_coeff, Nat.choose_eq_zero_of_lt hk]
  · simp [apery_coeff, (Nat.choose_pos (show n ≤ n+n by omega)).ne']

lemma reciprocal_map_rat (n : ℕ) :
    (reciprocal n).map (Int.castRingHom ℚ) = (aperyPoly n).reverse := by
  ext k
  rw [coeff_map, coeff_reverse, apery_degree, apery_coeff, reciprocal_coeff]
  by_cases hk : k ≤ n
  · rw [if_pos hk, revAt_le hk]
    simp [mul_pow]
  · rw [if_neg hk, revAt_eq_self_of_lt (by omega)]
    simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

-- Reversing a factorization preserves irreducibility when the constant coefficient is nonzero.
-- This argument also appears in the upstream A005259.R1 reduction.
private lemma from_reverse {K : Type*} [Field K] {f : K[X]}
    (h : f.coeff 0 ≠ 0) (hirr : Irreducible f.reverse) : Irreducible f := by
  have dr (g : K[X]) (hg : g.coeff 0 ≠ 0) : g.reverse.natDegree = g.natDegree := by
    simp [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg)]
  have lift (g : K[X]) (hg : g.coeff 0 ≠ 0) (hu : IsUnit g.reverse) : IsUnit g := by
    apply Polynomial.isUnit_iff.mpr
    refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr hg, (eq_C_of_natDegree_eq_zero ?_).symm⟩
    rw [← dr g hg]
    exact natDegree_eq_zero_of_isUnit hu
  constructor
  · intro hu
    have df := (dr f h).trans (natDegree_eq_zero_of_isUnit hu)
    apply hirr.not_isUnit
    apply Polynomial.isUnit_iff.mpr
    refine ⟨_, isUnit_iff_ne_zero.mpr ?_, (eq_C_of_natDegree_eq_zero df).symm⟩
    rw [coeff_zero_reverse, leadingCoeff_ne_zero]
    rintro rfl
    simp at h
  · rintro g k rfl
    rw [reverse_mul_of_domain] at hirr
    have h' : g.coeff 0 * k.coeff 0 ≠ 0 := by simpa using h
    exact (hirr.isUnit_or_isUnit rfl).imp (lift _ (left_ne_zero_of_mul h')) (lift _ (right_ne_zero_of_mul h'))

lemma from_reciprocal (n : ℕ) (h : Irreducible ((reciprocal n).map (Int.castRingHom ℚ))) :
    Irreducible (aperyPoly n) :=
  from_reverse (by simp [apery_coeff]) (reciprocal_map_rat n ▸ h)

theorem reciprocal_root (n : ℕ) (hn : n ≠ 0) :
    ∃ a : PadicAlgCl 2, aeval a ((reciprocal n).map (Int.castRingHom ℚ)) = 0 ∧
      (reciprocal n).eval₂ (Int.castRingHom _) a = 0 := by
  let P := (reciprocal n).map (Int.castRingHom ℚ)
  have hdeg : P.natDegree = n := ((reciprocal_monic n).natDegree_map _).trans (reciprocal_degree n)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl 2) P (by
    intro h; apply hn; rw [← hdeg]; simp [natDegree, h])
  refine ⟨a, ha, ?_⟩
  change (aeval a) (reciprocal n) = 0
  change aeval a ((reciprocal n).map (algebraMap ℤ ℚ)) = 0 at ha
  rwa [aeval_map_algebraMap] at ha

end AperyDyadic


namespace AperyDyadic

open Polynomial Finset

private theorem choose_double_lift (n k s : ℕ) (hn : 2^s ∣ n) :
    (2:ℤ)^(s+1) ∣ ((2*n).choose (2*k) : ℤ) - (n.choose k : ℤ) := by
  let U : ℤ[X] := (X+1)^2
  let V : ℤ[X] := X^2+1
  have h : (2:ℤ[X]) ∣ U - V := ⟨X, by dsimp [U,V]; ring⟩
  have hab : U^(2^s)-V^(2^s) ∣ U^n-V^n := by
    obtain ⟨t, rfl⟩ := hn
    simpa only [pow_mul] using sub_dvd_pow_sub_pow (U^(2^s)) (V^(2^s)) t
  have d := (dvd_sub_pow_of_dvd_sub (p := 2) h s).trans hab
  obtain ⟨Q, hQ⟩ := d
  have e := congrArg (fun T : ℤ[X] => T.coeff (k*2)) hQ
  have hV : V ^ n = expand ℤ 2 ((X+1)^n) := by simp [V]
  change (U^n-V^n).coeff (k*2) = ((2:ℤ[X])^(s+1)*Q).coeff (k*2) at e
  rw [hV, show U^n = (X+1)^(2*n) by rw [pow_mul], coeff_sub,
    coeff_expand_mul (by decide : 0 < 2), coeff_X_add_one_pow, coeff_X_add_one_pow,
    ← C_ofNat 2, ← C_pow, coeff_C_mul] at e
  exact ⟨Q.coeff (k*2), by simpa [Nat.mul_comm k 2] using e⟩

private theorem index_dvd_choose (n k : ℕ) : n ∣ n.choose k * k := by
  obtain _ | n := n
  · cases k <;> simp [Nat.choose]
  obtain _ | k := k
  · simp
  rw [← Nat.add_one_mul_choose_eq]
  exact dvd_mul_right _ _

private theorem even_raw (n k : ℕ) (hk : 0 < k) :
    2 ∣ n.choose k * (n+k).choose k := by
  have h := Nat.choose_mul (n := n+k) (k := 2*k) (s := k) (by omega)
  simp only [Nat.add_sub_cancel, show 2*k-k=k by omega] at h
  rw [mul_comm, ← h]
  exact dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le hk) _

private theorem double_raw (n k : ℕ) (hn : 16 ∣ n) :
    (32:ℤ) ∣ ((2*n).choose (2*k):ℤ)*((2*n+2*k).choose (2*k):ℤ) -
      (n.choose k:ℤ)*((n+k).choose k:ℤ) := by
  let g := Nat.gcd 16 (n+k)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 4)).mp
    (show g ∣ 2^4 from Nat.gcd_dvd_left _ _)
  have hgs : 2^s ∣ n+k := hs ▸ Nat.gcd_dvd_right _ _
  have hm : 16 ∣ g * n.choose k := by
    apply Nat.dvd_gcd_mul_iff_dvd_mul.mpr
    rw [add_mul]
    exact dvd_add (dvd_mul_of_dvd_left hn _) (mul_comm k (n.choose k) ▸ hn.trans (index_dvd_choose n k))
  let B : ℤ := (2*(n+k)).choose (2*k)
  let b : ℤ := (n+k).choose k
  have h1 : (32:ℤ) ∣ ((2*n).choose (2*k):ℤ) - (n.choose k:ℤ) := choose_double_lift n k 4 hn
  have h2 : (2:ℤ)^(s+1) ∣ B-b := choose_double_lift (n+k) k s hgs
  obtain ⟨q,hq⟩ := h2
  have h16 : (16:ℤ) ∣ (g:ℤ)*(n.choose k:ℤ) := by exact_mod_cast hm
  obtain ⟨v,hv⟩ := h16
  have hg : (g:ℤ) = 2^s := by exact_mod_cast hs
  have hb : (32:ℤ) ∣ (n.choose k:ℤ)*(B-b) := by
    refine ⟨v*q, ?_⟩
    rw [hq, pow_succ, ← hg]
    linear_combination 2*q*hv
  rw [← Nat.mul_add]
  change 32 ∣ ((2*n).choose (2*k):ℤ)*B - (n.choose k:ℤ)*b
  have eqn : ((2*n).choose (2*k):ℤ)*B - (n.choose k:ℤ)*b =
      (((2*n).choose (2*k):ℤ)-(n.choose k:ℤ))*B + (n.choose k:ℤ)*(B-b) := by ring
  rw [eqn]
  exact dvd_add (dvd_mul_of_dvd_left h1 B) hb

private theorem double_square (n k : ℕ) (hn : 16 ∣ n) :
    (128:ℤ) ∣ (((2*n).choose (2*k):ℤ)*((2*n+2*k).choose (2*k):ℤ))^2 -
      ((n.choose k:ℤ)*((n+k).choose k:ℤ))^2 := by
  by_cases h0 : k = 0
  · simp [h0]
  let A : ℤ := ((2*n).choose (2*k):ℤ)*((2*n+2*k).choose (2*k):ℤ)
  let B : ℤ := (n.choose k:ℤ)*((n+k).choose k:ℤ)
  have he : (2:ℤ) ∣ B := by dsimp [B]; exact_mod_cast even_raw n k (Nat.pos_of_ne_zero h0)
  obtain ⟨v,hv⟩ := he
  have hd : (32:ℤ) ∣ A-B := double_raw n k hn
  obtain ⟨u,hu⟩ := hd
  change 128 ∣ A^2-B^2
  refine ⟨8*u^2+u*v, ?_⟩
  have e : A = B+32*u := by omega
  rw [e,hv]; ring

private theorem odd_square (n k : ℕ) (hn : 16 ∣ n) :
    (128:ℤ) ∣ (((2*n).choose (2*k+1):ℤ)*((2*n+(2*k+1)).choose (2*k+1):ℤ))^2 := by
  have h32 : 32 ∣ 2*n := by obtain ⟨t,rfl⟩ := hn; exact ⟨t,by ring⟩
  have hodd : Nat.Coprime 2 (2*k+1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hc : 32 ∣ (2*n).choose (2*k+1) := (hodd.pow_left 5).dvd_of_dvd_mul_right
    (h32.trans (index_dvd_choose (2*n) (2*k+1)))
  obtain ⟨t,ht⟩ := hc
  rw [ht]
  push_cast
  exact ⟨8*(t:ℤ)^2*((2*n+(2*k+1)).choose (2*k+1):ℤ)^2, by ring⟩

private theorem sum_even_terms {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (h : ∀ k, f (2*k+1) = 0) (n : ℕ) :
    ∑ k ∈ range (2*n+1), f k = ∑ k ∈ range (n+1), f (2*k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ, h, add_zero, ih,
      sum_range_succ (fun k => f (2*k))]
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    simp only [sum_range_succ]

theorem dilation (n : ℕ) (hn : 16 ∣ n) :
    (∑ k ∈ range (2*n+1), C ((((2*n).choose k : ℤ)*((2*n+k).choose k : ℤ))^2) * X^(2*n-k)).map
        (Int.castRingHom (ZMod 128)) =
    (expand ℤ 2 (∑ k ∈ range (n+1), C (((n.choose k : ℤ)*((n+k).choose k : ℤ))^2) * X^(n-k))).map
        (Int.castRingHom (ZMod 128)) := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, expand_C, map_pow, expand_X, ← pow_mul]
  rw [sum_even_terms]
  · apply sum_congr rfl
    intro k hk
    have eqn := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 128).mpr (double_square n k hn)
    have de : 2*n-2*k=2*(n-k) := (Nat.mul_sub 2 n k).symm
    rw [de]
    have ec := congrArg (C (R := ZMod 128)) eqn.symm
    simp only [Int.cast_pow, Int.cast_mul, map_mul, map_pow] at ec
    exact congrArg (fun v => v * X ^ (2*(n-k))) ec
  · intro k
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 128).mpr (odd_square n k hn)
    have ec := congrArg (C (R := ZMod 128)) hz
    simp only [Int.cast_pow, Int.cast_mul, map_mul, map_pow, map_zero] at ec
    simp only [Int.coe_castRingHom, ec, zero_mul]

end AperyDyadic


namespace AperyDyadic
open Polynomial

noncomputable abbrev red₂ (P : ℤ[X]) := P.map (Int.castRingHom (ZMod 2))
noncomputable abbrev red₁₂₈ (P : ℤ[X]) := P.map (Int.castRingHom (ZMod 128))

theorem red_expand (P : ℤ[X]) : red₂ (expand ℤ 2 P) = red₂ P ^ 2 := by
  have hF : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    fin_cases a <;> decide
  rw [red₂, map_expand]
  have h := map_frobenius_expand 2 (red₂ P)
  rw [hF, map_id] at h
  exact h

theorem step (F F' G B C : ℤ[X])
    (dilate : red₁₂₈ F' = red₁₂₈ (expand ℤ 2 F))
    (eqn : red₁₂₈ F = red₁₂₈ (G^2 + 8*B*G + 64*C))
    (hB : red₂ B ≠ 0) (hC : red₂ C ≠ 0) :
    ∃ G' B' C' : ℤ[X],
      red₁₂₈ F' = red₁₂₈ (G'^2 + 8*B'*G' + 64*C') ∧
      red₂ B' ≠ 0 ∧ red₂ C' ≠ 0 ∧
      (red₂ B').natTrailingDegree = 2*(red₂ B).natTrailingDegree ∧
      (red₂ C').natTrailingDegree = 2*(red₂ B).natTrailingDegree + (red₂ C).natTrailingDegree := by
  let e := expand ℤ 2
  refine ⟨e G + 8*C, e B - 2*C, e C - e B*C + C^2, ?_, ?_⟩
  · have hid : (e G + 8*C)^2 + 8*(e B - 2*C)*(e G + 8*C) +
        64*(e C - e B*C + C^2) = e (G^2+8*B*G+64*C) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hid, dilate]
    simpa only [red₁₂₈, e, map_expand] using congrArg (expand (ZMod 128) 2) eqn
  · have h2 : (2 : (ZMod 2)[X]) = 0 := by exact CharP.cast_eq_zero _ 2
    have hb : red₂ (e B - 2 * C) = red₂ B ^ 2 := by
      simp only [red₂, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, h2,
        zero_mul, sub_zero]
      exact red_expand B
    have hc : red₂ (e C - e B*C + C^2) = red₂ B ^ 2 * red₂ C := by
      change red₂ (expand ℤ 2 C - expand ℤ 2 B*C + C^2) = _
      simp only [red₂, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow]
      change red₂ (expand ℤ 2 C) - red₂ (expand ℤ 2 B)*red₂ C + red₂ C ^ 2 = _
      rw [red_expand, red_expand]
      linear_combination ((red₂ C)^2 - (red₂ B)^2*(red₂ C)) * h2
    rw [hb, hc]
    have hp := pow_ne_zero 2 hB
    refine ⟨hp, mul_ne_zero hp hC, ?_, ?_⟩
    · rw [pow_two, natTrailingDegree_mul hB hB]; omega
    · rw [natTrailingDegree_mul hp hC, pow_two, natTrailingDegree_mul hB hB]; omega

noncomputable def G₁₆ : ℤ[X] := 10 + 4*X^2 + 4*X^4 + 4*X^7 + X^8
noncomputable def B₁₆ : ℤ[X] := 4 + 4*X + 15*X^2 + 12*X^3 + X^4 + 8*X^5 + 10*X^6 + 15*X^7
noncomputable def C₁₆ : ℤ[X] := X + X^2 + X^3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem certificate_base : red₁₂₈ (reciprocal 16) = red₁₂₈ (G₁₆^2 + 8*B₁₆*G₁₆ + 64*C₁₆) := by
  let D : ℤ[X] := (2822637775332435)*X^0 + (180648817621276047)*X^1 + (2379122370467507801)*X^2 + (11283501849861701241)*X^3 + (23949769347049646947)*X^4 + (25337878427572524441)*X^5 + (14135492991087080102)*X^6 + (4267447467421531234)*X^7 + (699968070843816659)*X^8 + (61451243530870040)*X^9 + (2789119767818878)*X^10 + (61722205093453)*X^11 + (607463753201)*X^12 + (2300454447)*X^13 + (2633508)*X^14 + (577)*X^15
  have eqn : reciprocal 16 = G₁₆^2 + 8*B₁₆*G₁₆ + 64*C₁₆ + 128*D := by
    norm_num [reciprocal, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, Finset.sum_range_succ, G₁₆, B₁₆, C₁₆, D]
    ring
  have h128 : (128 : (ZMod 128)[X]) = 0 := CharP.cast_eq_zero _ 128
  rw [eqn]
  simp [red₁₂₈, h128]

theorem make_certificates (dilation : ∀ n : ℕ, 16 ∣ n → red₁₂₈ (reciprocal (2*n)) = red₁₂₈ (expand ℤ 2 (reciprocal n))) (j : ℕ) :
    ∃ G B C : ℤ[X], red₁₂₈ (reciprocal (16*2^j)) = red₁₂₈ (G^2 + 8*B*G + 64*C) ∧
      red₂ B ≠ 0 ∧ red₂ C ≠ 0 ∧ (red₂ B).natTrailingDegree = 2*2^j ∧
      (red₂ C).natTrailingDegree = 4*2^j-3 := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, Nat.reduceSub]
    have hB : (red₂ B₁₆).coeff 2 ≠ 0 := by norm_num [red₂, B₁₆, coeff_X_pow, coeff_X ] <;> decide
    have hC : (red₂ C₁₆).coeff 1 ≠ 0 := by norm_num [red₂, C₁₆, coeff_X_pow, coeff_X]
    have b := fun h => hB (congrArg (fun P : (ZMod 2)[X] => P.coeff 2) h |>.trans (coeff_zero 2))
    have c := fun h => hC (congrArg (fun P : (ZMod 2)[X] => P.coeff 1) h |>.trans (coeff_zero 1))
    refine ⟨G₁₆, B₁₆, C₁₆, certificate_base, b, c, (natTrailingDegree_le_of_ne_zero hB).antisymm (le_natTrailingDegree b ?_),
      (natTrailingDegree_le_of_ne_zero hC).antisymm (le_natTrailingDegree c ?_)⟩
    · intro k hk
      interval_cases k <;> norm_num [red₂, B₁₆, coeff_X_pow, coeff_X ] <;> decide
    · intro k hk
      interval_cases k <;> norm_num [red₂, C₁₆, coeff_X_pow, coeff_X]
  | succ j ih =>
    obtain ⟨G,B,C,eqn,hB,hC,db,dc⟩ := ih
    have dil := dilation (16*2^j) (dvd_mul_right _ _)
    obtain ⟨G',B',C',eqn',hB',hC',db',dc'⟩ := step _ _ G B C dil eqn hB hC
    refine ⟨G',B',C',?_,hB',hC',?_,?_⟩
    · simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using eqn'
    · rw [db', db, pow_succ]; omega
    · rw [dc', db, dc, pow_succ]
      have : 0 < 2^j := by positivity
      omega

theorem lift128 {F H : ℤ[X]} (hid : red₁₂₈ F = red₁₂₈ H) : ∃ D : ℤ[X], F = H + 128*D := by
  have hdiv : Polynomial.C (128 : ℤ) ∣ F-H := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h := congrArg (fun K : (ZMod 128)[X] => K.coeff i) hid
    change ((F.map _).coeff i) = ((H.map _).coeff i) at h
    rw [coeff_map, coeff_map] at h
    rw [coeff_sub]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 128).mp h.symm
  obtain ⟨D,hD⟩ := hdiv
  exact ⟨D, by convert! eq_add_of_sub_eq hD using 1 <;> simp [add_comm]⟩

theorem first_coefficients (dilation : ∀ n : ℕ, 16 ∣ n → red₁₂₈ (reciprocal (2*n)) = red₁₂₈ (expand ℤ 2 (reciprocal n))) (j : ℕ) :
    ∃ Q : ℤ[X], reciprocal (16*2^j) = X^(16*2^j) + 4*Q ∧ ¬(2:ℤ) ∣ Q.coeff 0 := by
  induction j with
  | zero =>
    obtain ⟨D, hD⟩ := lift128 certificate_base
    let L : ℤ[X] := 5 + 2*X^2 + 2*X^4 + 2*X^7
    have heq : G₁₆ = X^8+2*L := by dsimp [G₁₆, L]; ring
    let Q := X^8*L+L^2+2*B₁₆*G₁₆+16*C₁₆+32*D
    refine ⟨Q, ?_, ?_⟩
    · simp only [pow_zero, mul_one]
      rw [hD]; dsimp [Q]; rw [heq]; ring
    · change ¬(2:ℤ) ∣ Polynomial.constantCoeff Q
      simp [Q, L, G₁₆, B₁₆, C₁₆, pow_two, mul_coeff_zero] <;> omega
  | succ j ih =>
    obtain ⟨Q, hQ, odd⟩ := ih
    let n := 16*2^j
    have dil := dilation n (dvd_mul_right _ _)
    obtain ⟨D, hD⟩ := lift128 dil
    refine ⟨expand ℤ 2 Q + 32*D, ?_, ?_⟩
    · rw [show 16*2^(j+1)=2*n by dsimp [n]; rw [pow_succ]; omega, hD]
      change reciprocal n = _ at hQ
      rw [hQ]
      simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, ← pow_mul]
      ring
    · have : (expand ℤ 2 Q).coeff 0 = Q.coeff 0 := by simp [coeff_expand]
      change ¬(2:ℤ) ∣ Polynomial.constantCoeff (expand ℤ 2 Q + 32*D)
      change Polynomial.constantCoeff (expand ℤ 2 Q) = Q.coeff 0 at this
      simp only [map_add, map_mul, map_ofNat, this]
      omega

end AperyDyadic


namespace AperyDyadic
open Polynomial
open IsUltrametricDist

noncomputable abbrev evalA (a : PadicAlgCl 2) : ℤ[X] →+* PadicAlgCl 2 :=
  eval₂RingHom (Int.castRingHom _) a

lemma norm_two_alg : ‖(2 : PadicAlgCl 2)‖ = 1/2 := by
  change ‖(algebraMap ℚ_[2] (PadicAlgCl 2)) 2‖ = _
  rw [PadicAlgCl.norm_extends, show (2 : ℚ_[2]) = (2 : ℕ) by norm_num, Padic.norm_p]
  norm_num

lemma norm_int_alg_one {z : ℤ} (hz : ¬2 ∣ z) : ‖(z : PadicAlgCl 2)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[2] (PadicAlgCl 2)), PadicAlgCl.norm_extends]
  have h := Padic.norm_int_le_one (p := 2) z
  exact h.antisymm (le_of_not_gt fun eq => hz (by simpa using Padic.norm_intCast_lt_one_iff.mp eq))

lemma norm_poly_le {a : PadicAlgCl 2} (ha : ‖a‖ ≤ 1) (F : ℤ[X]) : ‖evalA a F‖ ≤ 1 := by
  change ‖F.eval₂ _ a‖ ≤ 1
  rw [eval₂_eq_sum, Polynomial.sum_def]
  apply norm_sum_le_of_forall_le_of_nonneg (by norm_num)
  intro i hi
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_intCast_le_one _ _) (by positivity) (pow_le_one₀ (norm_nonneg _) ha)

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl 2) {t : ℝ}
    (ht : 0<t) (h : ∀ i ∈ s, ‖f i‖ < t) : ‖∑ i ∈ s, f i‖ < t := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa using ht
  · exact (hne.norm_sum_le_sup'_norm f).trans_lt ((Finset.sup'_lt_iff _).mpr h)

lemma norm_eval_firstOdd {a : PadicAlgCl 2} {m d : ℕ} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1)
    (ha : ‖a‖^m = 1/2) (hd : d < m) (P : ℤ[X])
    (hp : ¬ (2:ℤ) ∣ P.coeff d) (low : ∀ i < d, (2:ℤ) ∣ P.coeff i) :
    ‖evalA a P‖ = ‖a‖^d := by
  classical
  let f := fun i : ℕ => (P.coeff i : PadicAlgCl 2) * a^i
  have hf : d ∈ P.support := by
    apply mem_support_iff.mpr
    intro h
    exact hp (h ▸ dvd_zero _)
  have main : ‖f d‖ = ‖a‖^d := by simp [f, norm_mul, norm_int_alg_one hp, norm_pow]
  have others : ‖∑ i ∈ P.support.erase d, f i‖ < ‖a‖^d := by
    apply norm_sum_lt _ _ (pow_pos ha0 _)
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    simp only [f, norm_mul, norm_pow]
    rcases lt_or_gt_of_ne hne with hlo | hhi
    · obtain ⟨v,hv⟩ := low i hlo
      rw [hv, Int.cast_mul, norm_mul, Int.cast_ofNat, norm_two_alg]
      calc
        1/2 * ‖(v : PadicAlgCl 2)‖ * ‖a‖^i ≤ 1/2 * 1 * 1 := by
          gcongr
          · exact norm_intCast_le_one _ _
          · exact pow_le_one₀ ha0.le ha1.le
        _ < ‖a‖^d := by simpa [← ha] using pow_lt_pow_right_of_lt_one₀ ha0 ha1 hd
    · calc
        ‖(P.coeff i : PadicAlgCl 2)‖ * ‖a‖^i ≤ 1 * ‖a‖^i := by gcongr; exact norm_intCast_le_one _ _
        _ < ‖a‖^d := by simpa using pow_lt_pow_right_of_lt_one₀ ha0 ha1 hhi
  change ‖P.eval₂ _ a‖ = _
  rw [eval₂_eq_sum, Polynomial.sum_def]
  change ‖∑ i ∈ P.support, f i‖ = _
  rw [← Finset.add_sum_erase _ _ hf, norm_add_eq_max_of_norm_ne_norm (by linarith), main, max_eq_left others.le]

lemma quadratic_norm (g b c e : PadicAlgCl 2) (heq : g^2+b*g+c+e=0)
    (hc : ‖b‖^2 < ‖c‖) (he : ‖e‖ < ‖c‖) : ‖g‖^2 = ‖c‖ := by
  have eq' : g^2+b*g = -(c+e) := by linear_combination heq
  have hnorm := congrArg norm eq'
  rw [norm_neg, norm_add_eq_max_of_norm_ne_norm he.ne', max_eq_left he.le] at hnorm
  by_cases hs : ‖g‖ ≤ ‖b‖
  · have hu := norm_add_le_max (g^2) (b*g)
    rw [hnorm, norm_pow, norm_mul] at hu
    have hbg : ‖b‖*‖g‖ ≤ ‖b‖^2 := by nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg b)]
    have hgg : ‖g‖^2 ≤ ‖b‖^2 := by gcongr
    exact False.elim (hc.not_ge (hu.trans (max_le hgg hbg)))
  · have hp : ‖b*g‖ < ‖g^2‖ := by
      rw [norm_mul, norm_pow, pow_two]
      exact mul_lt_mul_of_pos_right (lt_of_not_ge hs) (by linarith [norm_nonneg b])
    rwa [norm_add_eq_max_of_norm_ne_norm hp.ne', max_eq_left hp.le, norm_pow] at hnorm

lemma eval_first_mod_two {a : PadicAlgCl 2} {m d : ℕ} (ha0 : 0 < ‖a‖) (ha1 : ‖a‖ < 1)
    (ha : ‖a‖^m = 1/2) (hd : d < m) (P : ℤ[X])
    (hp : P.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (hdeg : (P.map (Int.castRingHom (ZMod 2))).natTrailingDegree = d) :
    ‖evalA a P‖ = ‖a‖^d := by
  apply norm_eval_firstOdd ha0 ha1 ha hd P
  · have h := coeff_natTrailingDegree_ne_zero.mpr hp
    rw [hdeg, coeff_map] at h
    exact fun hz => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz)
  · intro i hi
    have h := coeff_eq_zero_of_lt_natTrailingDegree (p:=P.map (Int.castRingHom (ZMod 2))) (hdeg ▸ hi)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h)

lemma certificate_norm (j : ℕ) (a : PadicAlgCl 2) (F G B C : ℤ[X])
    (hroot : evalA a F = 0) (ha : ‖a‖^(8*2^j) = 1/2)
    (hid : F.map (Int.castRingHom (ZMod 128)) = (G^2+8*B*G+64*C).map (Int.castRingHom (ZMod 128)))
    (hB : B.map (Int.castRingHom (ZMod 2)) ≠ 0) (hC : C.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (db : (B.map (Int.castRingHom (ZMod 2))).natTrailingDegree = 2*2^j)
    (dc : (C.map (Int.castRingHom (ZMod 2))).natTrailingDegree = 4*2^j-3) :
    ‖evalA a G‖^(16*2^j) = (1/2:ℝ)^(52*2^j-3) := by
  let u := 2^j
  have hu : 0 < u := by dsimp [u]; positivity
  change ‖a‖^(8*u) = 1/2 at ha
  have ma : 0 < 8*u := by omega
  have ha0 : 0 < ‖a‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg a), zero_pow ma.ne'] at ha
    norm_num at ha
  have ha1 : ‖a‖ < 1 := by
    by_contra! h
    have := one_le_pow₀ (n:=8*u) h
    linarith
  let K := G^2+8*B*G+64*C
  have hdiv : Polynomial.C (128 : ℤ) ∣ F-K := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h := congrArg (fun H : (ZMod 128)[X] => H.coeff i) hid
    change ((F.map _).coeff i) = ((K.map _).coeff i) at h
    rw [coeff_map, coeff_map] at h
    rw [coeff_sub]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 128).mp h.symm
  obtain ⟨D,hD⟩ := hdiv
  have eqD : F = K + 128*D := by
    convert! eq_add_of_sub_eq hD using 1 <;> simp [add_comm]
  let A := evalA a
  have he : A G^2 + (8*A B)*A G + 64*A C + 128*A D = 0 := by
    change A F = 0 at hroot
    rw [eqD] at hroot
    simpa only [K, map_add, map_mul, map_pow, map_ofNat] using hroot
  have nb := eval_first_mod_two ha0 ha1 ha (show 2*u < 8*u by omega) B hB db
  have nc := eval_first_mod_two ha0 ha1 ha (show 4*u-3 < 8*u by omega) C hC dc
  have two : ‖(2 : PadicAlgCl 2)‖ = ‖a‖^(8*u) := norm_two_alg.trans ha.symm
  have n8 : ‖(8 : PadicAlgCl 2)‖ = ‖a‖^(24*u) := by
    rw [show (8 : PadicAlgCl 2) = 2^3 by norm_num, norm_pow, two, ←pow_mul]; congr 1; omega
  have n64 : ‖(64 : PadicAlgCl 2)‖ = ‖a‖^(48*u) := by
    rw [show (64 : PadicAlgCl 2) = 2^6 by norm_num, norm_pow, two, ←pow_mul]; congr 1; omega
  have n128 : ‖(128 : PadicAlgCl 2)‖ = ‖a‖^(56*u) := by
    rw [show (128 : PadicAlgCl 2) = 2^7 by norm_num, norm_pow, two, ←pow_mul]; congr 1; omega
  have nB : ‖8*A B‖ = ‖a‖^(26*u) := by
    rw [norm_mul, n8, show ‖A B‖ = _ from nb, ←pow_add]; congr 1; omega
  have nC : ‖64*A C‖ = ‖a‖^(52*u-3) := by
    rw [norm_mul, n64, show ‖A C‖ = _ from nc, ←pow_add]; congr 1; omega
  have hC' : ‖8*A B‖^2 < ‖64*A C‖ := by
    rw [nB, nC, ←pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)
  have hE : ‖128*A D‖ < ‖64*A C‖ := by
    rw [norm_mul, n128, nC]
    calc
      _ ≤ ‖a‖^(56*u) * 1 := by gcongr; exact norm_poly_le ha1.le D
      _ < _ := by rw [mul_one]; exact pow_lt_pow_right_of_lt_one₀ ha0 ha1 (by omega)
  have hg := (quadratic_norm _ _ _ _ he hC' hE).trans nC
  change ‖A G‖^(16*u) = _
  rw [show 16*u=2*(8*u) by omega, pow_mul, hg, ←pow_mul, mul_comm (52*u-3), pow_mul, ha]

end AperyDyadic


open Polynomial IntermediateField

private theorem dyadic_degree_denominator (z : PadicAlgCl 2) (n t : ℕ)
    (hn : n ≠ 0) (hcop : n.Coprime t) (hz : ‖z‖^n = (1/2:ℝ)^t) :
    n ≤ (minpoly ℚ_[2] z).natDegree := by
  let d := (minpoly ℚ_[2] z).natDegree
  have hd : 0 < d := minpoly.natDegree_pos ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[2]) z).isIntegral)
  have hzn : z ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hn] at hz
    exact (ne_of_gt (pow_pos (by norm_num) t)) hz.symm
  let c := (minpoly ℚ_[2] z).coeff 0
  have hc : c ≠ 0 := minpoly.coeff_zero_ne_zero ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[2]) z).isIntegral) hzn
  have hspec := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[2] (PadicAlgCl 2) z
  change ‖z‖ = ‖c‖ ^ (1 / (d : ℝ)) at hspec
  rw [one_div, Real.eq_rpow_inv (norm_nonneg _) (norm_nonneg _) (by exact_mod_cast hd.ne'),
    Real.rpow_natCast] at hspec
  have hcval : ‖c‖ = (2:ℝ)^(-c.valuation) := by simpa using Padic.norm_eq_zpow_neg_valuation hc
  have hpow : ((2:ℝ)^(-c.valuation))^n = ((1/2:ℝ)^t)^d := by
    rw [← hcval, ← hspec, ← hz, ← pow_mul, ← pow_mul, mul_comm d n]
  have hw : (-c.valuation)*(n:ℤ) = -(t:ℤ)*(d:ℤ) := by
    apply (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp
    simpa [zpow_mul, zpow_neg, one_div] using hpow
  apply Nat.le_of_dvd hd
  apply hcop.dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  refine ⟨c.valuation, ?_⟩
  push_cast
  linarith only [hw]

theorem irreducible_of_dyadic_witness (P : ℚ[X]) (hP : P ≠ 0)
    (a : PadicAlgCl 2) (ha : aeval a P = 0) (G : ℤ[X]) (t : ℕ)
    (hn : P.natDegree ≠ 0) (hcop : P.natDegree.Coprime t)
    (hz : ‖G.eval₂ (Int.castRingHom _) a‖ ^ P.natDegree = (1/2:ℝ)^t) : Irreducible P := by
  let z := G.eval₂ (Int.castRingHom (PadicAlgCl 2)) a
  have hbound := dyadic_degree_denominator z P.natDegree t hn hcop hz
  let E := ℚ_[2]⟮a⟯
  let b : E := AdjoinSimple.gen ℚ_[2] a
  let y : E := (aeval b) G
  have hy : algebraMap E (PadicAlgCl 2) y = z := by
    dsimp only [y]
    rw [← aeval_algebraMap_apply]
    rfl
  let : FiniteDimensional ℚ_[2] E := IntermediateField.adjoin.finiteDimensional
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[2]) a).isIntegral)
  have hd : (minpoly ℚ_[2] z).natDegree ≤ (minpoly ℚ_[2] a).natDegree := by
    rw [← hy, minpoly.algebraMap_eq (algebraMap E (PadicAlgCl 2)).injective,
      ← IntermediateField.adjoin.finrank ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[2]) a).isIntegral)]
    exact minpoly.natDegree_le y
  have haQ : IsIntegral ℚ a := (show IsAlgebraic ℚ a from ⟨P,hP,ha⟩).isIntegral
  have hdiv : minpoly ℚ_[2] a ∣ (minpoly ℚ a).map (algebraMap ℚ ℚ_[2]) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hineq := natDegree_le_of_dvd hdiv
    (show (minpoly ℚ a).map (algebraMap ℚ ℚ_[2]) ≠ 0 by
      exact (minpoly.monic haQ).map _ |>.ne_zero)
  rw [natDegree_map] at hineq
  have hass := associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ a ha) hP
    (hbound.trans (hd.trans hineq))
  exact hass.irreducible_iff.mp (minpoly.irreducible haQ)

open Polynomial Finset IsUltrametricDist

theorem first_dyadic_root_norm (F : ℤ[X]) (m : ℕ) (hm : 0 < m)
    (hmn : F.Monic) (hd : F.natDegree = 2*m)
    (hfour : ∀ i, i < 2*m → (4:ℤ) ∣ F.coeff i)
    (hc : ∃ u : ℤ, F.coeff 0 = 4*u ∧ ¬(2:ℤ) ∣ u)
    (a : PadicAlgCl 2) (ha : F.eval₂ (Int.castRingHom _) a = 0) :
    ‖a‖^m = (1/2:ℝ) := by
  let K := PadicAlgCl 2
  have h2 : ‖(2 : K)‖ = 1/2 := by
    have e := PadicAlgCl.norm_extends 2 (2 : ℚ_[2])
    rw [map_ofNat] at e
    rw [e]
    simpa only [Nat.cast_ofNat, one_div] using (Padic.norm_p (p := 2))
  have h4 : ‖(4 : K)‖ = 1/4 := by
    rw [show (4:K) = 2^2 by norm_num, norm_pow, h2]
    norm_num
  let f (i : ℕ) : K := (F.coeff i : K)*a^i
  let S := Finset.range (2*m)
  have hS : S.Nonempty := ⟨0, by simp [S]; omega⟩
  have hcoeff (i) (hi : i ∈ S) : ‖(F.coeff i : K)‖ ≤ 1/4 := by
    obtain ⟨u, hu⟩ := hfour i (mem_range.mp hi)
    rw [hu, Int.cast_mul, Int.cast_ofNat, norm_mul, h4]
    linarith only [norm_intCast_le_one K u]
  have hlead : F.coeff (2*m) = 1 := hd ▸ hmn.coeff_natDegree
  have he : (∑ i ∈ S, f i) = -(a^(2*m)) := by
    rw [eval₂_eq_sum_range, hd, sum_range_succ, hlead] at ha
    simpa only [f, S, K, Int.coe_castRingHom, map_one, one_mul] using eq_neg_of_add_eq_zero_left ha
  have hsum : ‖∑ i ∈ S, f i‖ = ‖a‖^(2*m) := by rw [he, norm_neg, norm_pow]
  have hlt : ‖a‖ < 1 := by
    by_contra! hn
    obtain ⟨i, hi, h⟩ := exists_norm_finsetSum_le_of_nonempty hS f
    rw [hsum] at h
    have H : ‖f i‖ ≤ (1/4)*‖a‖^(2*m) := by
      rw [show ‖f i‖ = ‖(F.coeff i : K)‖*‖a‖^i by simp [f]]
      exact mul_le_mul (hcoeff i hi) (pow_le_pow_right₀ hn (mem_range.mp hi).le)
        (by positivity) (by norm_num)
    have hpos : 0 < ‖a‖^(2*m) := pow_pos (by linarith) _
    linarith
  obtain ⟨u, hu, hodd⟩ := hc
  have hu₀ : ‖(u : ℚ_[2])‖ = 1 := by
    apply le_antisymm (norm_intCast_le_one _ _)
    exact le_of_not_gt (fun h => hodd (Padic.norm_intCast_lt_one_iff.mp h))
  have hue : ‖(u : K)‖ = 1 := by
    simpa [K,hu₀] using PadicAlgCl.norm_extends 2 (u : ℚ_[2])
  have hf0 : ‖f 0‖ = 1/4 := by
    change ‖(F.coeff 0 : K)*a^0‖ = 1/4
    rw [pow_zero,mul_one,hu,Int.cast_mul,Int.cast_ofNat,norm_mul,h4,hue,mul_one]
  have hrest : ‖∑ i ∈ S.erase 0, f i‖ < 1/4 := by
    rcases (S.erase 0).eq_empty_or_nonempty with ht | ht
    · simp [ht]
    obtain ⟨i, hi, h⟩ := exists_norm_finsetSum_le_of_nonempty ht f
    refine h.trans_lt ?_
    rw [show ‖f i‖ = ‖(F.coeff i : K)‖*‖a‖^i by simp [f]]
    obtain ⟨hi0,hiS⟩ := mem_erase.mp hi
    calc
      _ ≤ (1/4)*‖a‖^i := mul_le_mul_of_nonneg_right (hcoeff i hiS) (by positivity)
      _ < (1/4)*1 := mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) hlt hi0) (by norm_num)
      _ = _ := mul_one _
  have hs : ‖∑ i ∈ S, f i‖ = 1/4 := by
    rw [← sum_erase_add S f (a := 0) (by simp [S]; omega)]
    have harch : IsNonarchimedean (NormedField.toMulRingNorm K) := PadicAlgCl.isNonarchimedean 2
    have aux := harch.add_eq_right_of_lt (x := ∑ i ∈ S.erase 0, f i) (y := f 0)
    exact (aux (by change _ < ‖f 0‖; rw [hf0]; exact hrest)).trans hf0
  rw [hsum, mul_comm 2 m, pow_mul] at hs
  nlinarith [pow_nonneg (norm_nonneg a) m]

namespace AperyDyadic
open Polynomial OMA.S_oeis_a005259

theorem irreducible_at_least_sixteen (j : ℕ) : Irreducible (aperyPoly (16*2^j)) := by
  let n := 16*2^j
  let m := 8*2^j
  let F := reciprocal n
  let P := F.map (Int.castRingHom ℚ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hnm : n = 2*m := by dsimp [m,n]; omega
  have hPmon : P.Monic := (reciprocal_monic n).map _
  have hPdeg : P.natDegree = n := ((reciprocal_monic n).natDegree_map _).trans (reciprocal_degree n)
  obtain ⟨a,hQ,hroot⟩ := reciprocal_root n hn.ne'
  obtain ⟨G,B,C,hcert,hB,hC,db,dc⟩ := make_certificates dilation j
  obtain ⟨L,hL,hl⟩ := first_coefficients dilation j
  change F = X^n+4*L at hL
  have lower (i : ℕ) (hi : i < 2*m) : (4:ℤ) ∣ F.coeff i := by
    rw [hL]
    simp [coeff_X_pow, show i ≠ n by omega]
  have hc : F.coeff 0 = 4*L.coeff 0 := by rw [hL]; simp [coeff_X_pow, hn.ne]
  have ha := first_dyadic_root_norm F m hm (reciprocal_monic n) ((reciprocal_degree n).trans hnm)
    lower ⟨L.coeff 0,hc,hl⟩ a hroot
  have hz := certificate_norm j a F G B C hroot ha hcert hB hC db dc
  apply from_reciprocal
  apply irreducible_of_dyadic_witness P hPmon.ne_zero a hQ G (52*2^j-3)
  · rw [hPdeg]; exact hn.ne'
  · rw [hPdeg, show n=2^(j+4) by dsimp [n]; rw [pow_add]; ring]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    have : 0 < 2^j := by positivity
    exact Nat.odd_iff.mpr (by omega)
  · rw [hPdeg]
    exact hz

end AperyDyadic

namespace AperyDyadic

open Polynomial Finset

private lemma small_norm (F G B C : ℤ[X]) (a : PadicAlgCl 2) (m s u d e : ℕ)
    (hm : 0 < m) (ha : ‖a‖^m = 1/2) (hroot : evalA a F = 0)
    (hF : F = G^2+2^s*B*G+2^u*C)
    (hB : ¬(2:ℤ) ∣ B.coeff d) (hBl : ∀ i < d, (2:ℤ) ∣ B.coeff i) (hd : d < m)
    (hC : ¬(2:ℤ) ∣ C.coeff e) (hCl : ∀ i < e, (2:ℤ) ∣ C.coeff i) (he : e < m)
    (w : m*u+e < (m*s+d)*2) :
    ‖evalA a G‖^(2*m) = (1/2:ℝ)^(m*u+e) := by
  have h0 : 0 < ‖a‖ := by
    by_contra! bad
    rw [le_antisymm bad (norm_nonneg _), zero_pow hm.ne'] at ha
    norm_num at ha
  have h1 : ‖a‖ < 1 := by
    by_contra! h
    have := one_le_pow₀ (n := m) h
    linarith
  have scale (s d : ℕ) (P : ℤ[X]) (hP : ‖evalA a P‖=‖a‖^d) :
      ‖(2:PadicAlgCl 2)^s*evalA a P‖=‖a‖^(m*s+d) := by
    rw [norm_mul, norm_pow, norm_two_alg, ← ha, ← pow_mul, hP, pow_add]
  have nb := scale s d B (norm_eval_firstOdd h0 h1 ha hd B hB hBl)
  have nc := scale u e C (norm_eval_firstOdd h0 h1 ha he C hC hCl)
  rw [hF] at hroot
  have hpoly : evalA a G^2 + (2^s * evalA a B)*evalA a G + 2^u*evalA a C + 0 = 0 := by
    simpa only [map_add, map_mul, map_pow, map_ofNat, add_zero] using hroot
  have hb : ‖(2 : PadicAlgCl 2)^s * evalA a B‖^2 < ‖(2 : PadicAlgCl 2)^u*evalA a C‖ := by
    rw [nb,nc, ← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ h0 h1 w
  have hc : ‖(0:PadicAlgCl 2)‖ < ‖(2:PadicAlgCl 2)^u * evalA a C‖ := by rw [nc,norm_zero]; positivity
  have z := (quadratic_norm _ _ _ _ hpoly hb hc).trans nc
  rw [pow_mul, z, ← pow_mul, mul_comm (m*u+e) m, pow_mul, ha]

theorem small_4 (a : PadicAlgCl 2) (ha : ‖a‖^2 = 1/2)
    (hr : evalA a (reciprocal 4) = 0) :
    ∃ G : ℤ[X], ‖evalA a G‖^4 = (1/2:ℝ)^9 := by
  let G : ℤ[X] := 2 + X^2
  let B : ℤ[X] := 506 + (25:ℤ[X])*X
  let C : ℤ[X] := -706 + (1175:ℤ[X])*X
  refine ⟨G, small_norm (reciprocal 4) G B C a 2 4 4 1 1 (by decide) ha hr ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) (by decide)⟩
  · norm_num [reciprocal, Finset.sum_range_succ, Nat.choose, G, B, C]
    ring
  · norm_num [B, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · intro i hi
    interval_cases i <;> norm_num [B, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · norm_num [C, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · intro i hi
    interval_cases i <;> norm_num [C, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]

theorem small_8 (a : PadicAlgCl 2) (ha : ‖a‖^4 = 1/2)
    (hr : evalA a (reciprocal 8) = 0) :
    ∃ G : ℤ[X], ‖evalA a G‖^8 = (1/2:ℝ)^23 := by
  let G : ℤ[X] := 2 + (4:ℤ[X])*X + (4:ℤ[X])*X^2 + X^4
  let B : ℤ[X] := 149281422 + (10669607:ℤ[X])*X + (198449:ℤ[X])*X^2 + (648:ℤ[X])*X^3
  let C : ℤ[X] := -69464558 + (-71797776:ℤ[X])*X + (60890966:ℤ[X])*X^2 + (151455781:ℤ[X])*X^3
  refine ⟨G, small_norm (reciprocal 8) G B C a 4 3 5 1 3 (by decide) ha hr ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) (by decide)⟩
  · norm_num [reciprocal, Finset.sum_range_succ, Nat.choose, G, B, C]
    ring
  · norm_num [B, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · intro i hi
    interval_cases i <;> norm_num [B, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · norm_num [C, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]
  · intro i hi
    interval_cases i <;> norm_num [C, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_X, coeff_X_pow, coeff_natCast_ite, ← C_ofNat, coeff_C, coeff_neg]

end AperyDyadic

namespace AperyDyadic
open Polynomial Finset OMA.S_oeis_a005259

theorem irreducible_4 : Irreducible (aperyPoly 4) := by
  let P := (reciprocal 4).map (Int.castRingHom ℚ)
  have hm : P.Monic := (reciprocal_monic 4).map _
  have hd : P.natDegree=4 := ((reciprocal_monic 4).natDegree_map _).trans (reciprocal_degree 4)
  obtain ⟨a,hrq,hr⟩ := reciprocal_root 4 (by decide)
  have ha := first_dyadic_root_norm (reciprocal 4) 2 (by decide) (reciprocal_monic _) (reciprocal_degree _)
    (by intro i hi; interval_cases i <;> norm_num [reciprocal_coeff, Nat.choose])
    ⟨1225,by norm_num [reciprocal_coeff, Nat.choose], by decide⟩ a hr
  obtain ⟨G,hG⟩ := small_4 a ha hr
  apply from_reciprocal
  apply irreducible_of_dyadic_witness P hm.ne_zero a hrq G 9
  · rw [hd]; decide
  · rw [hd]; decide
  · rw [hd]; exact hG

theorem irreducible_8 : Irreducible (aperyPoly 8) := by
  let P := (reciprocal 8).map (Int.castRingHom ℚ)
  have hm : P.Monic := (reciprocal_monic 8).map _
  have hd : P.natDegree=8 := ((reciprocal_monic 8).natDegree_map _).trans (reciprocal_degree 8)
  obtain ⟨a,hrq,hr⟩ := reciprocal_root 8 (by decide)
  have ha := first_dyadic_root_norm (reciprocal 8) 4 (by decide) (reciprocal_monic _) (reciprocal_degree _)
    (by intro i hi; interval_cases i <;> norm_num [reciprocal_coeff, Nat.choose])
    ⟨41409225,by norm_num [reciprocal_coeff, Nat.choose], by decide⟩ a hr
  obtain ⟨G,hG⟩ := small_8 a ha hr
  apply from_reciprocal
  apply irreducible_of_dyadic_witness P hm.ne_zero a hrq G 23
  · rw [hd]; decide
  · rw [hd]; decide
  · rw [hd]; exact hG

end AperyDyadic

namespace AperyDyadic
open Polynomial Finset OMA.S_oeis_a005259

lemma apery_two : Irreducible (aperyPoly 2) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have he : (aperyPoly 2).natDegree = 2 := by
      norm_num [aperyPoly, Finset.sum_range_succ, Nat.choose]
      compute_degree <;> norm_num
    simp [he]
  · intro x hx
    norm_num [Polynomial.IsRoot, aperyPoly, Finset.sum_range_succ, Nat.choose] at hx
    have hs : IsSquare (2 : ℚ) := ⟨3*x+3/2, by nlinarith⟩
    obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
    by_cases h : k ≤ 1
    · interval_cases k <;> norm_num at hk
    · nlinarith

theorem irreducible_dyadic (r : ℕ) : Irreducible (aperyPoly (2^(r+1))) := by
  rcases r with _ | r
  · exact apery_two
  rcases r with _ | r
  · exact irreducible_4
  rcases r with _ | r
  · exact irreducible_8
  change Irreducible (aperyPoly (2^(r+4)))
  rw [show (2:ℕ)^(r+4) = 16*2^r by rw [pow_add]; ring]
  exact irreducible_at_least_sixteen r

end AperyDyadic

theorem OMA.solution : OMA.R_oeis_a005259_R2.H1 := AperyDyadic.irreducible_dyadic
