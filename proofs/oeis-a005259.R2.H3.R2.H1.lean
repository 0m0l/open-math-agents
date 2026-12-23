import OMAReductions.R_oeis_a005259_R2_H3_R2

section

open Polynomial Finset
namespace AperyArithmetic

private theorem off_prime (p n i : ℕ) [Fact p.Prime] (hi : ¬p ∣ i) :
    p ∣ (p*n).choose i := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*n) (k:=i)
  have hz : (0:ℕ).choose (i%p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (by simpa [Nat.dvd_iff_mod_eq_zero] using hi))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [hz] using h

/-- Simultaneously multiplying the two entries of a binomial coefficient by
    a prime preserves it modulo the square of that prime. -/
theorem binomial_prime_square (p n k : ℕ) [hp : Fact p.Prime] :
    ((p*n).choose (p*k) : ZMod (p^2)) = (n.choose k : ZMod (p^2)) := by
  have hp0 := hp.out.pos
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (Nat.mul_pos hp0 (Nat.succ_pos k))]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      let t := p*(k+1)
      have ht : p ≤ t := by dsimp [t]; rw [Nat.mul_succ]; omega
      have hsum (i : ℕ) (hi : i ∈ range (t+1)) :
          ((p.choose i : ℕ) : ZMod (p^2)) * ((p*n).choose (t-i) : ZMod (p^2)) =
           (if i=0 then ((p*n).choose t : ZMod (p^2)) else 0) +
           (if i=p then ((p*n).choose (p*k) : ZMod (p^2)) else 0) := by
        by_cases hz : i=0
        · subst i; simp [Ne.symm hp0.ne']
        by_cases heq : i=p
        · subst i; simp [hp0.ne',t,Nat.mul_succ]
        simp only [if_neg hz, if_neg heq, add_zero]
        by_cases hgt : p < i
        · simp [Nat.choose_eq_zero_of_lt hgt]
        have ho : ¬p ∣ i := fun h => heq (le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))
        have hji : ¬p ∣ t-i := by
          intro h
          have hit : i ≤ t := by simpa using hi
          have hsumt : p ∣ i + (t-i) := by rw [Nat.add_sub_of_le hit]; exact dvd_mul_right ..
          exact ho ((Nat.dvd_add_iff_left h).mpr hsumt)
        have hdiv : p^2 ∣ p.choose i * (p*n).choose (t-i) := by
          rw [sq]
          exact Nat.mul_dvd_mul (by simpa using off_prime p 1 i ho) (off_prime p n (t-i) hji)
        exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr hdiv
      rw [Nat.mul_succ p n, add_comm (p*n) p, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      change (∑ i ∈ range (t+1), ((p.choose i * (p*n).choose (t-i) : ℕ) : ZMod (p^2))) = _
      simp only [Nat.cast_mul]
      rw [sum_congr rfl hsum, sum_add_distrib]
      simp [sum_ite_eq', mem_range, Nat.lt_succ_of_le ht, t, ih, Nat.choose_succ_succ]; ring

private theorem apery_coef_step {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((((p*n).choose (p*k) ^ 2 * (p*n+p*k).choose (p*k) ^ 2 : ℕ) : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  rw [← Nat.mul_add]
  push_cast
  rw [binomial_prime_square p n k, binomial_prime_square p (n+k) k]

private theorem apery_coef_pow_step {p : ℕ} [Fact p.Prime] (n k a : ℕ) :
    ((((p^a*n).choose (p^a*k) ^ 2 * (p^a*n+p^a*k).choose (p^a*k) ^ 2 : ℕ)
      : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]; rw [apery_coef_step, ih]

private theorem apery_coef_pow_off {p : ℕ} [Fact p.Prime] (n k a : ℕ) (hk : ¬p^a ∣ k) :
    ((((p^a*n).choose k ^ 2 * (p^a*n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) = 0 := by
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]
    by_cases h : p ∣ k
    · obtain ⟨j,rfl⟩ := h
      rw [apery_coef_step]
      apply ih
      exact fun hd => hk (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd)
    · obtain ⟨s,hs⟩ := off_prime p (p^a*n) k h
      apply (ZMod.natCast_eq_zero_iff ..).mpr
      rw [hs]
      exact ⟨s^2 * (p*(p^a*n)+k).choose k ^ 2, by ring⟩

/-- Scaling degree three by a prime power scales the exponents of the four
    surviving Apéry coefficients modulo the square of that prime. -/
theorem integral_tower (p a : ℕ) [hp : Fact p.Prime] (F : ℤ[X])
    (hc : ∀ k : ℕ, F.coeff k = ((((3*p^a).choose k)^2 * ((3*p^a+k).choose k)^2 : ℕ) : ℤ)) :
    F.map (Int.castRingHom (ZMod (p^2))) =
      1 + 144*X^(p^a) + 900*X^(2*p^a) + 400*X^(3*p^a) := by
  ext k
  rw [coeff_map, hc, eq_intCast]
  push_cast
  have h0 : 0 < p^a := pow_pos hp.out.pos _
  have hn : 3*p^a = p^a*3 := Nat.mul_comm _ _
  by_cases h : p^a ∣ k
  · obtain ⟨j,rfl⟩ := h
    have hdiag := apery_coef_pow_step (p:=p) 3 j a
    push_cast at hdiag
    rw [hn, hdiag]
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, hp.out.ne_zero, Ne.symm h0.ne']
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    · have ht : 3 < j.succ.succ.succ.succ := by omega
      have hb : p^a*3 < p^a*j.succ.succ.succ.succ := Nat.mul_lt_mul_of_pos_left ht h0
      have hk2 : p^a*(j+1+1+1+1) ≠ 2*p^a := by
        intro he
        change p^a*3 < p^a*(j+1+1+1+1) at hb
        rw [he] at hb
        omega
      simp [Nat.choose_eq_zero_of_lt ht, coeff_one, coeff_X_pow, hp.out.ne_zero, hk2]
  · have hz := apery_coef_pow_off (p:=p) 3 k a h
    push_cast at hz
    rw [hn, hz]
    have hk0 : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have hk1 : k ≠ p^a := by rintro rfl; exact h (dvd_refl _)
    have hk2 : k ≠ p^a*2 := by rintro rfl; exact h (dvd_mul_right ..)
    have hk3 : k ≠ p^a*3 := by rintro rfl; exact h (dvd_mul_right ..)
    simp [coeff_one, coeff_X_pow, hk0, hk1, hk2, hk3, mul_comm 2 (p^a)]

end AperyArithmetic

open Polynomial
open scoped BigOperators
namespace AperyPolynomial

noncomputable def ap (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k (((n.choose k : R)*((n+k).choose k : R))^2)

theorem ap_coeff {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ap R n).coeff k = (((n.choose k : R)*((n+k).choose k : R))^2) := by
  classical
  rw [ap,finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : k ≤ n
  · simp [h,Finset.mem_range]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]

theorem ap_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (ap R n).map f = ap S n := by
  ext k
  simp [coeff_map,ap_coeff]


theorem ap_three {R : Type*} [CommRing R] :
    ap R 3 = 1+144*X+900*X^2+400*X^3 := by
  norm_num [ap,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial,Nat.choose]

theorem ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c h
  apply isUnit_iff_dvd_one.mpr
  simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0

theorem ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ap_coeff,Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff]
    have h := Nat.choose_pos (show n≤n+n by omega)
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    exact pow_ne_zero _ (by exact_mod_cast h.ne')


theorem ap_coeff_int (n k : ℕ) :
    (ap ℤ n).coeff k = (((n.choose k)^2 * ((n+k).choose k)^2 : ℕ) : ℤ) := by
  simp [ap_coeff, mul_pow]


end AperyPolynomial

open Polynomial
open scoped BigOperators

namespace AperyPrime

open AperyPolynomial (ap ap_coeff ap_coeff_int ap_deg ap_primitive ap_map ap_three)

/-- The Apéry polynomial of degree three times a prime power is a cubic dilation modulo the square. -/
theorem ap_dilate (p r : ℕ) [Fact p.Prime] :
    ap (ZMod (p^2)) (3*p^r) = expand (ZMod (p^2)) (p^r) (ap (ZMod (p^2)) 3) := by
  have h := AperyArithmetic.integral_tower p r _ (ap_coeff_int (3*p^r))
  rw [ap_map] at h
  rw [h, ap_three]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, expand_X]
  rw [← pow_mul, ← pow_mul]
  congr 3 <;> ring

theorem ap_residue (p r : ℕ) [Fact p.Prime] :
    ap (ZMod p) (3*p^r) = ap (ZMod p) 3 ^ (p^r) := by
  let red := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have h := congrArg (Polynomial.map red) (ap_dilate p r)
  rw [ap_map, map_expand, ap_map] at h
  rw [h]
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← expand_expand, ZMod.expand_card, map_pow, ih, pow_mul]

end AperyPrime

end

section

namespace AperyNorm

theorem pow_prime_power_stabilizes {p : ℕ} [Fact p.Prime] (x : ZMod (p^2))
    (hx : IsUnit x) {a : ℕ} (ha : 0 < a) : x^(p^a) = x^p := by
  obtain ⟨u,rfl⟩ := hx
  have he := congrArg (fun t : (ZMod (p^2))ˣ => (t : ZMod (p^2))) (ZMod.pow_totient u)
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime) 1, pow_one] at he
  have hφ : (u : ZMod (p^2))^(p*(p-1)) = 1 := he
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hfix : ((u : ZMod (p^2))^p)^p = (u : ZMod (p^2))^p := by
    rw [←pow_mul, show p*p = p*(p-1)+p by
      rw [← Nat.mul_succ]; congr 1; omega, pow_add, hφ, one_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  clear ha
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ p (k+1),pow_mul,ih,hfix]

end AperyNorm

end

section

open Polynomial
namespace AperyPrimeSeed
open AperyPolynomial

/-- The initial cubic is irreducible, as detected by reduction at 11. -/
theorem base_three : Irreducible (OMA.S_oeis_a005259.aperyPoly 3) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let φ := Int.castRingHom (ZMod 11)
  have hdeg : (ap (ZMod 11) 3).natDegree = 3 := by
    rw [ap_three]
    compute_degree <;> decide
  have hIr : Irreducible ((ap ℤ 3).map φ) := by
    rw [ap_map]
    apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p := ap (ZMod 11) 3)
      (by rw [hdeg]; decide) (by rw [hdeg])).2
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro t ht
    have h := (mem_roots (show ap (ZMod 11) 3 ≠ 0 by
      intro hz; rw [hz,natDegree_zero] at hdeg; omega)).mp ht
    have test : ∀ x : ZMod 11, 1+144*x+900*x^2+400*x^3 ≠ 0 := by decide
    exact test t (by simpa [Polynomial.IsRoot, ap_three] using h)
  have hl : φ (ap ℤ 3).leadingCoeff ≠ 0 := by
    rw [← coeff_natDegree, ap_deg, ap_coeff]
    norm_num [φ, Nat.choose]
    decide
  have factor (g h : ℤ[X]) (eq : ap ℤ 3 = g*h) (hu : IsUnit (g.map φ)) : IsUnit g := by
    have hn := hl
    rw [eq, leadingCoeff_mul, map_mul] at hn
    have hgl : φ g.leadingCoeff ≠ 0 := left_ne_zero_of_mul hn
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_of_leadingCoeff_ne_zero φ hgl] at hd
    have hg := eq_C_of_natDegree_eq_zero hd
    have hconst := isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive 3) (g.coeff 0)
      (by rw [eq, ←hg]; exact dvd_mul_right _ _)
    rw [hg]
    exact hconst.map C
  have hZ : Irreducible (ap ℤ 3) := by
    refine ⟨fun u => hIr.not_isUnit (u.map (mapRingHom φ)), fun g h eq => ?_⟩
    have hh := hIr.isUnit_or_isUnit (by rw [eq,Polynomial.map_mul])
    exact hh.imp (factor g h eq) (factor h g (eq.trans (mul_comm _ _)))
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive 3)).mp hZ
  rw [ap_map] at hQ
  simpa only [OMA.S_oeis_a005259.aperyPoly, ap, C_mul_X_pow_eq_monomial, mul_pow] using hQ

end AperyPrimeSeed

end

section

open Polynomial
namespace AperyExtra

noncomputable def recip (n : ℕ) : ℤ[X] := (AperyPolynomial.ap ℤ n).reverse

theorem recip_monic (n : ℕ) : (recip n).Monic := by
  rw [Monic, recip, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero]
  · simp [AperyPolynomial.ap_coeff]
  · simp [AperyPolynomial.ap_coeff]

theorem recip_degree (n : ℕ) : (recip n).natDegree = n := by
  have hc : (AperyPolynomial.ap ℤ n).coeff 0 ≠ 0 := by simp [AperyPolynomial.ap_coeff]
  rw [recip, reverse_natDegree, AperyPolynomial.ap_deg,
    natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero]

theorem recip_coeff (n k : ℕ) (hk : k ≤ n) :
    (recip n).coeff k = (((n.choose (n-k)) * ((n+(n-k)).choose (n-k)) : ℕ) : ℤ)^2 := by
  rw [recip, coeff_reverse, AperyPolynomial.ap_deg, revAt_le hk, AperyPolynomial.ap_coeff]
  push_cast
  rfl

end AperyExtra

end

section

open Polynomial
namespace AperyExtra

private theorem order_not_lt {p s t : ℕ} [hp : Fact p.Prime] (g h : ℤ[X])
    (gs : ¬(p : ℤ) ∣ g.coeff s) (gl : ∀ i < s, (p : ℤ) ∣ g.coeff i)
    (hl : ∀ i < t, (p : ℤ) ∣ h.coeff i) (hc : ¬(p : ℤ)^2 ∣ h.coeff 0)
    (d : (p : ℤ)^2 ∣ (g*h).coeff s) : ¬s < t := by
  intro hst
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Nat.sub_self] at d
  have e : (p : ℤ)^2 ∣ ∑ i ∈ Finset.range s, g.coeff i * h.coeff (s-i) := by
    apply Finset.dvd_sum
    intro i hi
    rw [pow_two]
    exact mul_dvd_mul (gl i (Finset.mem_range.mp hi)) (hl _ (by omega))
  have hcop : IsCoprime ((p:ℤ)^2) (g.coeff s) :=
    ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr gs).pow_left
  exact hc (hcop.dvd_of_dvd_mul_left ((dvd_add_right e).mp d))

theorem equal_orders {p s t : ℕ} [Fact p.Prime] (g h : ℤ[X])
    (gs : ¬(p : ℤ) ∣ g.coeff s) (gl : ∀ i < s, (p : ℤ) ∣ g.coeff i)
    (ht : ¬(p : ℤ) ∣ h.coeff t) (hl : ∀ i < t, (p : ℤ) ∣ h.coeff i)
    (gc : ¬(p : ℤ)^2 ∣ g.coeff 0) (hc : ¬(p : ℤ)^2 ∣ h.coeff 0)
    (low : ∀ i < s+t, (p : ℤ)^2 ∣ (g*h).coeff i) : s=t := by
  have h₁ : ¬s<t := fun hst => order_not_lt g h gs gl hl hc (low s (by omega)) hst
  have h₂ : ¬t<s := fun hts => order_not_lt h g ht hl gl gc
    (by rw [mul_comm h g]; exact low t (by omega)) hts
  omega

theorem no_factor_of_low_divisibility {p m L : ℕ} [hp : Fact p.Prime] (hL : 2*m < L)
    (g h : ℤ[X]) (hm : (g*h).Monic)
    (dg : g.natDegree = m) (dh : h.natDegree = 2*m)
    (low : ∀ i < L, (p : ℤ)^2 ∣ (g*h).coeff i)
    (unit : ¬(p : ℤ)^3 ∣ (g*h).coeff 0) : False := by
  let φ := Int.castRingHom (ZMod p)
  let G := g.map φ
  let H := h.map φ
  let s := G.natTrailingDegree
  let t := H.natTrailingDegree
  have hnGH := (hm.map φ).ne_zero
  rw [Polynomial.map_mul] at hnGH
  have hnG : G ≠ 0 := left_ne_zero_of_mul hnGH
  have hnH : H ≠ 0 := right_ne_zero_of_mul hnGH
  have s_le : s ≤ m := ((natTrailingDegree_le_natDegree G).trans natDegree_map_le).trans_eq dg
  have t_le : t ≤ 2*m := ((natTrailingDegree_le_natDegree H).trans natDegree_map_le).trans_eq dh
  have hz (f : ℤ[X]) (i : ℕ) : (f.map φ).coeff i = 0 ↔ (p:ℤ) ∣ f.coeff i := by
    rw [coeff_map]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have sum_le : L ≤ s+t := by
    by_contra! contra
    have d := (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans (low _ contra)
    have hz' := (hz _ _).mpr d
    rw [Polynomial.map_mul] at hz'
    have nz := coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero hnG hnH)
    rw [natTrailingDegree_mul hnG hnH] at nz
    exact nz hz'
  have gl (i) (hi : i<s) : (p : ℤ) ∣ g.coeff i :=
    (hz _ _).mp (coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hl (i) (hi : i<t) : (p : ℤ) ∣ h.coeff i :=
    (hz _ _).mp (coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hc : ¬(p : ℤ)^2 ∣ h.coeff 0 := by
    intro hc
    apply unit
    rw [show (g*h).coeff 0 = g.coeff 0 * h.coeff 0 by simp [coeff_mul], pow_succ' _ 2]
    exact mul_dvd_mul (gl 0 (by omega)) hc
  exact order_not_lt g h (by
    intro hs
    exact (coeff_natTrailingDegree_ne_zero.mpr hnG) ((hz _ _).mpr hs)) gl hl hc
      (low s (by omega)) (by omega)

end AperyExtra

end

section

namespace AperyExtra

private theorem carry_one {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : k < p)
    (ht : p ≤ n+k) : ((n+k).choose k).factorization p = 1 := by
  have hn0 : n+k ≠ 0 := by have := hp.pos; omega
  have hmax : n+k < p^2 := by have := hp.two_le; nlinarith
  rw [Nat.factorization_choose' (b := 2) hp (Nat.log_lt_of_lt_pow hn0 hmax),
      show Finset.Ico 1 2 = {1} by decide]
  have h1 : p^1 ≤ k % p^1 + n % p^1 := by
    rw [pow_one, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn, Nat.add_comm k n]
    exact ht
  rw [Finset.filter_singleton, if_pos h1, Finset.card_singleton]

theorem recip_tail_dvd {p n i : ℕ} (hp : p.Prime) (hn : n < p) (hi : i ≤ n)
    (ht : p ≤ n+(n-i)) :
    (p : ℤ)^2 ∣ (((n.choose (n-i)) * ((n+(n-i)).choose (n-i)) : ℕ) : ℤ)^2 := by
  apply pow_dvd_pow_of_dvd
  apply Int.natCast_dvd_natCast.mpr
  apply dvd_mul_of_dvd_right _ _
  have hnz := (Nat.choose_pos (Nat.le_add_left (n-i) n)).ne'
  have H := carry_one hp hn (show n-i < p by omega) ht
  have hz : p^1 ∣ (n+(n-i)).choose (n-i) :=
    (hp.pow_dvd_iff_le_factorization hnz).mpr (by omega)
  simpa using hz

theorem recip_const_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (ht : p ≤ n+n) :
    ¬(p : ℤ)^3 ∣ (((n.choose n) * ((n+n).choose n) : ℕ) : ℤ)^2 := by
  simp only [Nat.choose_self, one_mul]
  intro hd
  have h : p^3 ∣ ((n+n).choose n)^2 := by exact_mod_cast hd
  have hnz := (Nat.choose_pos (Nat.le_add_left n n)).ne'
  have h' := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hnz)).mp h
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, carry_one hp hn hn ht] at h'
  omega

end AperyExtra

end

section

open Polynomial
namespace AperyExtra

theorem no_aux_factor {m q : ℕ} (hq : q.Prime) (h₁ : 3*m<q) (h₂ : q≤4*m)
    (g h : ℤ[X]) (dg : g.natDegree=m)
    (dh : h.natDegree=2*m) (hf : recip (3*m)=g*h) : False := by
  let : Fact q.Prime := ⟨hq⟩
  apply no_factor_of_low_divisibility (p := q) (L := 6*m-q+1) (by omega) g h
    (hf ▸ recip_monic _) dg dh
  · intro i hi
    rw [←hf, recip_coeff _ _ (by omega)]
    exact recip_tail_dvd hq h₁ (by omega) (by omega)
  · rw [←hf, recip_coeff _ _ (Nat.zero_le _), Nat.sub_zero]
    exact recip_const_not_dvd hq h₁ (by omega)

theorem no_forward_factor {m q : ℕ} (hq : q.Prime) (h₁ : 3*m<q) (h₂ : q≤4*m)
    (g h : ℤ[X]) (dg : g.natDegree=m) (dh : h.natDegree=2*m)
    (hf : AperyPolynomial.ap ℤ (3*m)=g*h) : False := by
  have hc : g.coeff 0 * h.coeff 0 = 1 := by
    have H := congrArg (fun u : ℤ[X] => u.coeff 0) hf
    simpa [AperyPolynomial.ap_coeff, coeff_mul] using H.symm
  have d (f : ℤ[X]) (h₀ : f.coeff 0 ≠ 0) : f.reverse.natDegree=f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h₀), Nat.sub_zero]
  apply no_aux_factor hq h₁ h₂ g.reverse h.reverse
    ((d _ (left_ne_zero_of_mul_eq_one hc)).trans dg)
    ((d _ (right_ne_zero_of_mul_eq_one hc)).trans dh)
  rw [recip,hf,reverse_mul_of_domain]

end AperyExtra

end

section

/- Source submitted to the Open Proof Network by ameghrao.
   https://openproofnetwork.org/nodes/erdos-849/variant-3969f1f7--h2--h1--h4--h2--h3--h2--h1/ -/
/- The large-x prime interval estimate below is adapted from the Open Proof Network
   Nagura formalization, graph erdos-849, node variant-3969f1f7--h2--h1--h4--h2--h3--h2--h1,
   commit 50616dbb71a6ab8e69efd6947c126a75482f20bc, attestation 002212.
   Open Proof Network Lean code is licensed under the Apache License, Version 2.0.
   This version specializes the interval to (3m, 4m) and replaces the finite range proof. -/
namespace AperyInterval
open Nat
private theorem cL (m : ℕ) : m + m / 30 ≤ (if 1 ≤ m then 1 else 0) + m / 2 + m / 3 + m / 5 := by
  have hk : ∀ r < 30, r ≤ (if 1 ≤ r then 1 else 0) + r / 2 + r / 3 + r / 5 := by decide
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 30 ∧ m = 30 * q + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have e2 : (30 * q + r) / 2 = 15 * q + r / 2 := by omega
  have e3 : (30 * q + r) / 3 = 10 * q + r / 3 := by omega
  have e5 : (30 * q + r) / 5 = 6 * q + r / 5 := by omega
  have e30 : (30 * q + r) / 30 = q := by omega
  have h := hk r hr
  rw [e2, e3, e5, e30]
  generalize r / 2 = a at *; generalize r / 3 = b at *; generalize r / 5 = c at *
  split_ifs at h ⊢ <;> omega

/-- `true` only if `f r` holds for every `r < n`. -/
private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

private theorem allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ r < n, f r = true := by
  intro n
  induction n with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact ih h.2 r hr
    · exact h.1

private theorem cU (m : ℕ) : (if 1 ≤ m then 1 else 0) + m / 2 + m / 3 + m / 5 + m / 7 + m / 42 + m / 210 ≤
    (if 6 ≤ m then 1 else 0) + m + m / 10 + m / 14 + m / 30 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 210 ∧ m = 210 * q + r :=
    ⟨m / 210, m % 210, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 210).symm⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [mul_zero, zero_add]
    simpa using allBelow_spec (fun r => decide ((if 1 ≤ r then 1 else 0) + r / 2 + r / 3 + r / 5 + r / 7
      + r / 42 + r / 210 ≤ (if 6 ≤ r then 1 else 0) + r + r / 10 + r / 14 + r / 30)) 210
      (by decide +kernel) r hr
  · have h : r / 2 + r / 3 + r / 5 + r / 7 + r / 42 + r / 210 ≤ r + r / 10 + r / 14 + r / 30 := by
      simpa using allBelow_spec (fun r => decide (r / 2 + r / 3 + r / 5 + r / 7 + r / 42 + r / 210
        ≤ r + r / 10 + r / 14 + r / 30)) 210 (by decide +kernel) r hr
    -- `(210 q + r) / d = r / d + (210 / d) q` for each divisor `d` of 210
    have dv : ∀ d k : ℕ, 0 < d → d * k = 210 → (210 * q + r) / d = r / d + k * q := fun d k hd hk => by
      rw [show 210 * q + r = r + d * (k * q) by rw [← mul_assoc, hk]; ring, Nat.add_mul_div_left _ _ hd]
    rw [if_pos (by omega), if_pos (by omega), dv 2 105 (by norm_num) (by norm_num),
      dv 3 70 (by norm_num) (by norm_num), dv 5 42 (by norm_num) (by norm_num),
      dv 7 30 (by norm_num) (by norm_num), dv 42 5 (by norm_num) (by norm_num),
      dv 210 1 (by norm_num) (by norm_num), dv 10 21 (by norm_num) (by norm_num),
      dv 14 15 (by norm_num) (by norm_num), dv 30 7 (by norm_num) (by norm_num)]
    linarith

private theorem count_pow_le {p m b : ℕ} (hp : 1 < p) (hb : Nat.log p m < b) :
    (∑ i ∈ Finset.Ico 1 b, if p ^ i ≤ m then 1 else 0) = Nat.log p m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.log_zero_right]
    exact Finset.sum_eq_zero fun i _ => if_neg (by have := Nat.pow_pos (n := i) (by omega : 0 < p); omega)
  · rw [Finset.sum_boole]
    have : (Finset.Ico 1 b).filter (fun i => p ^ i ≤ m) = Finset.Ico 1 (Nat.log p m + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; rw [← Nat.le_log_iff_pow_le hp hm.ne']; omega
    rw [this]; simp

private theorem fact_val {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) (d : ℕ) :
    (n / d)!.factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i / d := by
  rw [factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

private theorem lcm_val {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) (c : ℕ) (hc : 0 < c) :
    (lcmUpto (n / c)).factorization p = ∑ i ∈ Finset.Ico 1 b, if c ≤ n / p ^ i then 1 else 0 := by
  rw [factorization_lcmUpto _ hp,
    ← count_pow_le hp.one_lt (lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n c)) hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : 0 < p ^ i := Nat.pow_pos (n := i) hp.pos
  have e : p ^ i ≤ n / c ↔ c ≤ n / p ^ i := by
    rw [Nat.le_div_iff_mul_le hc, Nat.le_div_iff_mul_le h1, Nat.mul_comm]
  exact if_congr e rfl rfl

private theorem lcm_val1 {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    (lcmUpto n).factorization p = ∑ i ∈ Finset.Ico 1 b, if 1 ≤ n / p ^ i then 1 else 0 := by
  have := lcm_val hp hb 1 one_pos
  rwa [Nat.div_one] at this

private theorem lower_dvd (n : ℕ) : n ! * (n / 30)! ∣ lcmUpto n * ((n / 2)! * (n / 3)! * (n / 5)!) := by
  rw [← Nat.factorization_le_iff_dvd (by positivity)
    (Nat.mul_ne_zero (lcmUpto_ne_zero n) (by positivity))]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, lcmUpto_ne_zero,
      or_self, not_false_eq_true, Finsupp.add_apply]
    rw [factorization_factorial hp hb, lcm_val1 hp hb, fact_val hp hb, fact_val hp hb,
      fact_val hp hb, fact_val hp hb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := cL (n / p ^ i)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem upper_dvd (n : ℕ) :
    lcmUpto n * ((n / 2)! * (n / 3)! * (n / 5)! * (n / 7)! * (n / 42)! * (n / 210)!) ∣
      lcmUpto (n / 6) * (n ! * (n / 10)! * (n / 14)! * (n / 30)!) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (lcmUpto_ne_zero n) (by positivity))
    (Nat.mul_ne_zero (lcmUpto_ne_zero _) (by positivity))]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < Nat.log p n + 1 := Nat.lt_succ_self _
    simp only [Nat.factorization_mul, ne_eq, mul_eq_zero, Nat.factorial_ne_zero, lcmUpto_ne_zero,
      or_self, not_false_eq_true, Finsupp.add_apply]
    rw [factorization_factorial hp hb, lcm_val1 hp hb, lcm_val hp hb 6 (by norm_num),
      fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb, fact_val hp hb,
      fact_val hp hb, fact_val hp hb, fact_val hp hb]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := cU (n / p ^ i)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- `Real.log` of a natural number is monotone along divisibility into a positive number. -/
private theorem log_le_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : Real.log (a : ℝ) ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [CharP.cast_eq_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr (Nat.le_of_dvd hb h))

private theorem psi_lower (n : ℕ) :
    Real.log (n ! : ℝ) + Real.log ((n / 30)! : ℝ) - Real.log ((n / 2)! : ℝ) - Real.log ((n / 3)! : ℝ)
      - Real.log ((n / 5)! : ℝ) ≤ Chebyshev.psi n := by
  have h := log_le_of_dvd (Nat.mul_pos (lcmUpto_pos n) (by positivity)) (lower_dvd n)
  rw [Chebyshev.psi_eq_log_lcmUpto]
  push_cast at h
  have hf : ∀ k : ℕ, ((k ! : ℕ) : ℝ) ≠ 0 := fun k => by positivity
  have hl : ∀ k : ℕ, ((lcmUpto k : ℕ) : ℝ) ≠ 0 := fun k => by exact_mod_cast lcmUpto_ne_zero k
  repeat rw [Real.log_mul (by first | exact hl _ | positivity) (by first | exact hl _ | positivity)] at h
  linarith

private theorem psi_upper_step (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ Real.log (n ! : ℝ) + Real.log ((n / 10)! : ℝ) + Real.log ((n / 14)! : ℝ)
      + Real.log ((n / 30)! : ℝ) - Real.log ((n / 2)! : ℝ) - Real.log ((n / 3)! : ℝ)
      - Real.log ((n / 5)! : ℝ) - Real.log ((n / 7)! : ℝ) - Real.log ((n / 42)! : ℝ)
      - Real.log ((n / 210)! : ℝ) := by
  have h := log_le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (by positivity)) (upper_dvd n)
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_eq_log_lcmUpto]
  push_cast at h
  have hf : ∀ k : ℕ, ((k ! : ℕ) : ℝ) ≠ 0 := fun k => by positivity
  have hl : ∀ k : ℕ, ((lcmUpto k : ℕ) : ℝ) ≠ 0 := fun k => by exact_mod_cast lcmUpto_ne_zero k
  repeat rw [Real.log_mul (by first | exact hl _ | positivity) (by first | exact hl _ | positivity)] at h
  linarith

private theorem log_fact_ge (m : ℕ) : (m : ℝ) * Real.log m - m ≤ Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_log_factorial_stirling hm.ne'
  have h1 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

private theorem log_fact_le (m : ℕ) : Real.log (m ! : ℝ) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have ha := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply, Stirling.stirlingSeq_one] at ha
  rw [Stirling.log_stirlingSeq_formula] at ha
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_sqrt (by norm_num)] at ha
  have hm2 : Real.log (2 * ((k + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hk.ne'
  simp only [Nat.succ_eq_add_one] at ha
  push_cast at ha hm2 ⊢
  rw [hm2] at ha
  linarith

/-- For `1 ≤ a ≤ b`: `a log a - a ≤ b log b - b`. -/
private theorem g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < a) hb)
  rw [Real.log_div (by linarith) hb.ne'] at h
  have h2 : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) := mul_le_mul_of_nonneg_left h hb.le
  have e : b * (a / b - 1) = a - b := by field_simp
  have h3 : 0 ≤ (b - a) * Real.log a := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  rw [e] at h2
  linarith

/-- For `1 ≤ a ≤ b`: `b log b - b - (b - a) log b ≤ a log a - a`. -/
private theorem g_lip {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.log b - b - (b - a) * Real.log b ≤ a * Real.log a - a := by
  have ha0 : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < b) ha0)
  rw [Real.log_div (by linarith) ha0.ne'] at h
  have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha0.le
  have e : a * (b / a - 1) = b - a := by field_simp
  rw [e] at h2
  linarith

/-- `m = ⌊n/d⌋` sits in `[n/d - 1, n/d]`, and `m ≥ 1` when `d ≤ n`. -/
private theorem fl_bounds (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (1 : ℝ) ≤ (n / d : ℕ) ∧ ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ (n / d : ℕ) + 1 ∧ (n : ℝ) / d ≤ n := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨by exact_mod_cast Nat.div_pos hdn hd, Nat.cast_div_le, ?_, ?_⟩
  · rw [div_le_iff₀ hd']
    have := Nat.lt_mul_div_succ n hd
    have h2 : (n : ℝ) < d * ((n / d : ℕ) + 1 : ℕ) := by exact_mod_cast this
    push_cast at h2; linarith
  · exact div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd)

private theorem fl_lower (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (n : ℝ) / d * Real.log ((n : ℝ) / d) - (n : ℝ) / d - Real.log n ≤ Real.log ((n / d)! : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := fl_bounds n d hd hdn
  have hb1 : 1 ≤ (n : ℝ) / d := le_trans h1 h2
  have hg := g_lip h1 h2
  have hf := log_fact_ge (n / d)
  have hl : Real.log ((n : ℝ) / d) ≤ Real.log n := Real.log_le_log (by linarith) h4
  have hl0 : 0 ≤ Real.log ((n : ℝ) / d) := Real.log_nonneg hb1
  have : ((n : ℝ) / d - (n / d : ℕ)) * Real.log ((n : ℝ) / d) ≤ Real.log ((n : ℝ) / d) := by
    nlinarith
  linarith

private theorem fl_upper (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    Real.log ((n / d)! : ℝ) ≤ (n : ℝ) / d * Real.log ((n : ℝ) / d) - (n : ℝ) / d + Real.log n / 2 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := fl_bounds n d hd hdn
  have hg := g_mono h1 h2
  have hf := log_fact_le (n / d)
  have hl : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n := Real.log_le_log (by linarith) (le_trans h2 h4)
  linarith

/-- `log (n / d) = log n - log d`, with the denominator written through its prime factors. -/
private theorem log_div_eq (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : Real.log d = L) :
    Real.log ((n : ℝ) / d) = Real.log n - L := by
  rw [Real.log_div (by positivity) (by positivity), hL]

private theorem psiL (n : ℕ) (hn : 30 ≤ n) :
    (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5) * n - 5 / 2 * Real.log n - 3
      ≤ Chebyshev.psi n := by
  have hp : 0 < n := by omega
  have l2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have l3 : Real.log (3 : ℕ) = Real.log 3 := by norm_num
  have l5 : Real.log (5 : ℕ) = Real.log 5 := by norm_num
  have l30 : Real.log (30 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show ((30 : ℕ) : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h := psi_lower n
  have h1 := log_fact_ge n
  have h30 := fl_lower n 30 (by norm_num) hn
  have h2 := fl_upper n 2 (by norm_num) (by omega)
  have h3 := fl_upper n 3 (by norm_num) (by omega)
  have h5 := fl_upper n 5 (by norm_num) (by omega)
  rw [log_div_eq n hp 30 (by norm_num) _ l30] at h30
  rw [log_div_eq n hp 2 (by norm_num) _ l2] at h2
  rw [log_div_eq n hp 3 (by norm_num) _ l3] at h3
  rw [log_div_eq n hp 5 (by norm_num) _ l5] at h5
  push_cast at h30 h2 h3 h5
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  field_simp at h30 h2 h3 h5
  linarith

private theorem psiU_step (n : ℕ) (hn : 210 ≤ n) :
    Chebyshev.psi n - Chebyshev.psi (n / 6 : ℕ) ≤ (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5
      + 1 / 10 * Real.log 7) * n + 8 * Real.log n + 4 := by
  have hp : 0 < n := by omega
  have m2 : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by push_cast; exact Real.log_mul (by positivity) (by positivity)
  have l2 : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have l3 : Real.log (3 : ℕ) = Real.log 3 := by norm_num
  have l5 : Real.log (5 : ℕ) = Real.log 5 := by norm_num
  have l7 : Real.log (7 : ℕ) = Real.log 7 := by norm_num
  have l10 : Real.log (10 : ℕ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, m2 2 5 (by norm_num) (by norm_num), l2, l5]
  have l14 : Real.log (14 : ℕ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℕ) = 2 * 7 by norm_num, m2 2 7 (by norm_num) (by norm_num), l2, l7]
  have l30 : Real.log (30 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, m2 _ 5 (by norm_num) (by norm_num),
      m2 2 3 (by norm_num) (by norm_num), l2, l3, l5]
  have l42 : Real.log (42 : ℕ) = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (42 : ℕ) = 2 * 3 * 7 by norm_num, m2 _ 7 (by norm_num) (by norm_num),
      m2 2 3 (by norm_num) (by norm_num), l2, l3, l7]
  have l210 : Real.log (210 : ℕ) = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num, m2 _ 7 (by norm_num) (by norm_num),
      m2 _ 5 (by norm_num) (by norm_num), m2 2 3 (by norm_num) (by norm_num), l2, l3, l5, l7]
  have h := psi_upper_step n
  have h1 := log_fact_le n
  have a10 := fl_upper n 10 (by norm_num) (by omega)
  have a14 := fl_upper n 14 (by norm_num) (by omega)
  have a30 := fl_upper n 30 (by norm_num) (by omega)
  have b2 := fl_lower n 2 (by norm_num) (by omega)
  have b3 := fl_lower n 3 (by norm_num) (by omega)
  have b5 := fl_lower n 5 (by norm_num) (by omega)
  have b7 := fl_lower n 7 (by norm_num) (by omega)
  have b42 := fl_lower n 42 (by norm_num) (by omega)
  have b210 := fl_lower n 210 (by norm_num) hn
  rw [log_div_eq n hp 10 (by norm_num) _ l10] at a10
  rw [log_div_eq n hp 14 (by norm_num) _ l14] at a14
  rw [log_div_eq n hp 30 (by norm_num) _ l30] at a30
  rw [log_div_eq n hp 2 (by norm_num) _ l2] at b2
  rw [log_div_eq n hp 3 (by norm_num) _ l3] at b3
  rw [log_div_eq n hp 5 (by norm_num) _ l5] at b5
  rw [log_div_eq n hp 7 (by norm_num) _ l7] at b7
  rw [log_div_eq n hp 42 (by norm_num) _ l42] at b42
  rw [log_div_eq n hp 210 (by norm_num) _ l210] at b210
  push_cast at a10 a14 a30 b2 b3 b5 b7 b42 b210
  field_simp at a10 a14 a30 b2 b3 b5 b7 b42 b210
  linarith

/-- Two-sided bound on `-log (1 - x)` from the first `n` terms of its series. -/
private theorem neg_log_one_sub_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg hx0]; exact hx) n
  rw [abs_of_nonneg hx0] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

private theorem log3_le : Real.log 3 ≤ 1.0987 := by
  obtain ⟨-, h⟩ := neg_log_one_sub_bounds (1 / 3) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 3) = Real.log 2 - Real.log 3 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

private theorem log5_bounds : 1.6094 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.62 := by
  obtain ⟨h1, h2⟩ := neg_log_one_sub_bounds (1 / 5) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1 : ℝ) - 1 / 5 = 2 ^ 2 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [e] at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

private theorem log7_le : Real.log 7 ≤ 1.946 := by
  obtain ⟨h1, -⟩ := neg_log_one_sub_bounds (1 / 8) (by norm_num) (by norm_num) 8
  have e : Real.log (1 - 1 / 8) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 8 = 7 / 2 ^ 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  rw [e] at h1
  norm_num [Finset.sum_range_succ] at h1
  linarith [Real.log_two_lt_d9]

/-- The margin between the lower constant and the upper constant. -/
private theorem margin : 0.025 ≤ (7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5)
    - (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7) := by
  linarith [Real.log_two_gt_d9, log3_le, log5_bounds.1, log7_le]

private theorem psi_small (n : ℕ) (hn : n < 210) : Chebyshev.psi n ≤ 1300 := by
  have h1 : Chebyshev.psi n ≤ Real.log (n ! : ℝ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]; exact log_le_of_dvd (Nat.factorial_pos n) (lcmUpto_dvd_factorial n)
  have h2 := log_fact_le n
  have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hl : Real.log n ≤ 6 := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : (2.7 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
    rw [← Real.exp_nat_mul] at he
    have : (n : ℝ) ≤ 209 := by exact_mod_cast (by omega : n ≤ 209)
    norm_num at he ⊢; linarith
  have hn' : (n : ℝ) ≤ 209 := by exact_mod_cast (by omega : n ≤ 209)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem psiU (n : ℕ) :
    Chebyshev.psi n ≤ 6 / 5 * (34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5
      + 1 / 10 * Real.log 7) * n + 5 * Real.log (n + 1) ^ 2 + 1300 := by
  set k := 34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7
  have hk : 0 ≤ k := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 7 by norm_num)
    positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsq : 0 ≤ 5 * Real.log (n + 1) ^ 2 := by positivity
    have hkn : 0 ≤ 6 / 5 * k * n := by positivity
    rcases lt_or_ge n 210 with hn | hn
    · linarith [psi_small n hn]
    have hih := ih (n / 6) (Nat.div_lt_self (by omega) (by norm_num))
    set m := n / 6 with hm
    have hstep : Chebyshev.psi n - Chebyshev.psi m ≤ k * n + 8 * Real.log n + 4 := psiU_step n hn
    have hm6 : (m : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
    have hm5 : ((m : ℝ) + 1) * 5 ≤ n + 1 := by
      have : (m + 1) * 5 ≤ n + 1 := by omega
      exact_mod_cast this
    set u := Real.log ((n : ℝ) + 1)
    set v := Real.log ((m : ℝ) + 1)
    have hv0 : 0 ≤ v := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have huv : Real.log 5 + v ≤ u := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlogn : Real.log n ≤ u := Real.log_le_log (by positivity) (by linarith)
    have hu3 : 3 ≤ u := by
      have : (21 : ℝ) ≤ n + 1 := by
        have : (210 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.le_log_iff_exp_le (by positivity)]
      have he : Real.exp 1 ^ 3 ≤ (2.72 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) 3
      rw [← Real.exp_nat_mul] at he
      norm_num at he; linarith
    obtain ⟨h5l, h5u⟩ := log5_bounds
    have hvv : v ^ 2 ≤ (u - Real.log 5) ^ 2 := pow_le_pow_left₀ hv0 (by linarith) 2
    have a1 : 1.6094 * u ≤ Real.log 5 * u := mul_le_mul_of_nonneg_right h5l (by linarith)
    have a2 : Real.log 5 ^ 2 ≤ 2.6244 := by nlinarith
    have a3 : k * ((m : ℝ) * 6) ≤ k * n := mul_le_mul_of_nonneg_left hm6 hk
    nlinarith

private theorem exists_prime_of_theta_lt {a b : ℕ} (h : Chebyshev.theta (a : ℝ) < Chebyshev.theta (b : ℝ)) :
    ∃ p, p.Prime ∧ a < p ∧ p ≤ b := by
  by_contra H
  simp only [not_exists, not_and, not_le] at H
  refine absurd h (not_lt.mpr ?_)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hc
    have := H p hp.2 (by omega)
    omega
  · intro p _ _; exact Real.log_natCast_nonneg p

/-- With `t = (2x)^(1/8)`: `log (2x) ≤ 8 t`, `√(2x) = t ^ 4`, `2x = t ^ 8`. -/
private theorem eighth_root (y : ℝ) (hy : 1 ≤ y) :
    ∃ t : ℝ, 0 < t ∧ t ^ 8 = y ∧ t ^ 4 = √y ∧ Real.log y ≤ 8 * t := by
  refine ⟨√(√(√y)), by positivity, ?_, ?_, ?_⟩
  · have h1 : √(√(√y)) ^ 2 = √(√y) := Real.sq_sqrt (by positivity)
    have h2 : √(√y) ^ 2 = √y := Real.sq_sqrt (by positivity)
    have h3 : √y ^ 2 = y := Real.sq_sqrt (by linarith)
    calc √(√(√y)) ^ 8 = ((√(√(√y)) ^ 2) ^ 2) ^ 2 := by ring
      _ = y := by rw [h1, h2, h3]
  · have h1 : √(√(√y)) ^ 2 = √(√y) := Real.sq_sqrt (by positivity)
    have h2 : √(√y) ^ 2 = √y := Real.sq_sqrt (by positivity)
    calc √(√(√y)) ^ 4 = (√(√(√y)) ^ 2) ^ 2 := by ring
      _ = √y := by rw [h1, h2]
  · have e : Real.log y = 8 * Real.log (√(√(√y))) := by
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by linarith)]
      ring
    rw [e]
    have := Real.log_le_sub_one_of_pos (show 0 < √(√(√y)) by positivity)
    linarith

private theorem large (x : ℕ) (hx : 10 ^ 8 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 5 * p < 6 * x := by
  set N := (6 * x - 1) / 5 with hN
  have hN1 : 5 * N ≤ 6 * x - 1 := Nat.mul_div_le _ _
  have hN2 : 6 * x - 5 ≤ 5 * N := by omega
  suffices h : Chebyshev.theta (x : ℝ) < Chebyshev.theta (N : ℝ) by
    obtain ⟨p, hp, hxp, hpN⟩ := exists_prime_of_theta_lt h
    exact ⟨p, hp, hxp, by omega⟩
  set a := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5 with ha
  set k := 34 / 105 * Real.log 2 + 23 / 70 * Real.log 3 + 1 / 14 * Real.log 5 + 1 / 10 * Real.log 7
    with hk
  have hm : 0.025 ≤ a - k := margin
  have ha0 : 0 ≤ a := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  have ha1 : a ≤ 1 := by linarith [Real.log_two_lt_d9, log3_le, log5_bounds.2]
  set X : ℝ := (x : ℝ) with hX
  have hX9 : (10 : ℝ) ^ 8 ≤ X := by rw [hX]; exact_mod_cast hx
  have hNlo : 6 / 5 * X - 1 ≤ (N : ℝ) := by
    have : ((6 * x - 5 : ℕ) : ℝ) ≤ (5 * N : ℕ) := by exact_mod_cast hN2
    push_cast [show 5 ≤ 6 * x by omega] at this
    linarith
  have hNhi : (N : ℝ) ≤ 2 * X := by
    have : ((5 * N : ℕ) : ℝ) ≤ (6 * x : ℕ) := by exact_mod_cast (by omega : 5 * N ≤ 6 * x)
    push_cast at this
    linarith
  have hN30 : 30 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  -- the four estimates
  have e1 := Chebyshev.psi_sub_theta_le hN1r
  have e2 := psiL N hN30
  have e3 := Chebyshev.theta_le_psi X
  have e4 := psiU x
  rw [← hX] at e4
  rw [← ha] at e2
  rw [← hk] at e4
  -- bound every error term by `L = log (2X)`
  obtain ⟨t, ht0, ht8, ht4, htl⟩ := eighth_root (2 * X) (by linarith)
  set L := Real.log (2 * X)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlN : Real.log N ≤ L := Real.log_le_log (by linarith) hNhi
  have hlN0 : 0 ≤ Real.log N := Real.log_nonneg hN1r
  have hlX : Real.log (X + 1) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlX0 : 0 ≤ Real.log (X + 1) := Real.log_nonneg (by linarith)
  have hsN : √(N : ℝ) ≤ t ^ 4 := ht4 ▸ Real.sqrt_le_sqrt hNhi
  have p1 : 2 * √(N : ℝ) * Real.log N ≤ 2 * t ^ 4 * (8 * t) :=
    mul_le_mul (by linarith) (by linarith) hlN0 (by positivity)
  have p2 : Real.log (X + 1) ^ 2 ≤ (8 * t) ^ 2 := pow_le_pow_left₀ hlX0 (by linarith) 2
  have p3 : a * (6 / 5 * X - 1) ≤ a * N := mul_le_mul_of_nonneg_left hNlo ha0
  have p4 : 0.025 * X ≤ (a - k) * X := mul_le_mul_of_nonneg_right hm (by linarith)
  -- the polynomial inequality in `t ≥ 14`
  have ht14 : 10.9 ≤ t := le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) ht0.le (by rw [ht8]; norm_num at hX9 ⊢; linarith)
  have q1 : (1295 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) ht14 3; norm_num at this; linarith
  have q2 : 1295 * t ^ 5 ≤ t ^ 8 := by
    have := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ t ^ 5)
    have e : t ^ 3 * t ^ 5 = t ^ 8 := by ring
    linarith
  have q3 : 1295 * t ^ 2 ≤ t ^ 5 := by
    have := mul_le_mul_of_nonneg_right q1 (by positivity : (0 : ℝ) ≤ t ^ 2)
    have e : t ^ 3 * t ^ 2 = t ^ 5 := by ring
    linarith
  have q4 : 10.9 * t ≤ t ^ 2 := by
    have := mul_le_mul_of_nonneg_right ht14 ht0.le
    have e : t * t = t ^ 2 := by ring
    linarith
  have r1 : 2 * t ^ 4 * (8 * t) = 16 * t ^ 5 := by ring
  have r2 : (8 * t) ^ 2 = 64 * t ^ 2 := by ring
  rw [r1] at p1
  rw [r2] at p2
  linarith


private def Covers (m : ℕ) : Prop :=
  ∀ k : ℕ, m ≤ k → ∃ q : ℕ, q.Prime ∧ 3*k < q ∧ q < 4*k

private theorem step {m b q : ℕ} (hp : q.Prime) (hu : q < 4*m)
    (hl : 3*(b-1) < q) (next : Covers b) : Covers m := by
  intro k hk
  by_cases h : b ≤ k
  · exact next k h
  · exact ⟨q, hp, by omega, by omega⟩

/-- A prime strictly between three and four times any integer m at least two. -/
theorem window : ∀ m : ℕ, 2 ≤ m → ∃ q : ℕ, q.Prime ∧ 3*m < q ∧ q < 4*m := by
  change Covers 2
  apply step (b := 3) (q := 7) (by norm_num1) (by decide) (by decide)
  apply step (b := 4) (q := 11) (by norm_num1) (by decide) (by decide)
  apply step (b := 5) (q := 13) (by norm_num1) (by decide) (by decide)
  apply step (b := 7) (q := 19) (by norm_num1) (by decide) (by decide)
  apply step (b := 8) (q := 23) (by norm_num1) (by decide) (by decide)
  apply step (b := 11) (q := 31) (by norm_num1) (by decide) (by decide)
  apply step (b := 15) (q := 43) (by norm_num1) (by decide) (by decide)
  apply step (b := 20) (q := 59) (by norm_num1) (by decide) (by decide)
  apply step (b := 27) (q := 79) (by norm_num1) (by decide) (by decide)
  apply step (b := 36) (q := 107) (by norm_num1) (by decide) (by decide)
  apply step (b := 47) (q := 139) (by norm_num1) (by decide) (by decide)
  apply step (b := 61) (q := 181) (by norm_num1) (by decide) (by decide)
  apply step (b := 81) (q := 241) (by norm_num1) (by decide) (by decide)
  apply step (b := 106) (q := 317) (by norm_num1) (by decide) (by decide)
  apply step (b := 141) (q := 421) (by norm_num1) (by decide) (by decide)
  apply step (b := 188) (q := 563) (by norm_num1) (by decide) (by decide)
  apply step (b := 251) (q := 751) (by norm_num1) (by decide) (by decide)
  apply step (b := 333) (q := 997) (by norm_num1) (by decide) (by decide)
  apply step (b := 443) (q := 1327) (by norm_num1) (by decide) (by decide)
  apply step (b := 587) (q := 1759) (by norm_num1) (by decide) (by decide)
  apply step (b := 783) (q := 2347) (by norm_num1) (by decide) (by decide)
  apply step (b := 1041) (q := 3121) (by norm_num1) (by decide) (by decide)
  apply step (b := 1387) (q := 4159) (by norm_num1) (by decide) (by decide)
  apply step (b := 1844) (q := 5531) (by norm_num1) (by decide) (by decide)
  apply step (b := 2457) (q := 7369) (by norm_num1) (by decide) (by decide)
  apply step (b := 3273) (q := 9817) (by norm_num1) (by decide) (by decide)
  apply step (b := 4355) (q := 13063) (by norm_num1) (by decide) (by decide)
  apply step (b := 5807) (q := 17419) (by norm_num1) (by decide) (by decide)
  apply step (b := 7743) (q := 23227) (by norm_num1) (by decide) (by decide)
  apply step (b := 10324) (q := 30971) (by norm_num1) (by decide) (by decide)
  apply step (b := 13761) (q := 41281) (by norm_num1) (by decide) (by decide)
  apply step (b := 18341) (q := 55021) (by norm_num1) (by decide) (by decide)
  apply step (b := 24455) (q := 73363) (by norm_num1) (by decide) (by decide)
  apply step (b := 32605) (q := 97813) (by norm_num1) (by decide) (by decide)
  apply step (b := 43471) (q := 130411) (by norm_num1) (by decide) (by decide)
  apply step (b := 57956) (q := 173867) (by norm_num1) (by decide) (by decide)
  apply step (b := 77275) (q := 231823) (by norm_num1) (by decide) (by decide)
  apply step (b := 103031) (q := 309091) (by norm_num1) (by decide) (by decide)
  apply step (b := 137375) (q := 412123) (by norm_num1) (by decide) (by decide)
  apply step (b := 183161) (q := 549481) (by norm_num1) (by decide) (by decide)
  apply step (b := 244211) (q := 732631) (by norm_num1) (by decide) (by decide)
  apply step (b := 325608) (q := 976823) (by norm_num1) (by decide) (by decide)
  apply step (b := 434133) (q := 1302397) (by norm_num1) (by decide) (by decide)
  apply step (b := 578844) (q := 1736531) (by norm_num1) (by decide) (by decide)
  apply step (b := 771791) (q := 2315371) (by norm_num1) (by decide) (by decide)
  apply step (b := 1029038) (q := 3087113) (by norm_num1) (by decide) (by decide)
  apply step (b := 1372048) (q := 4116143) (by norm_num1) (by decide) (by decide)
  apply step (b := 1829394) (q := 5488181) (by norm_num1) (by decide) (by decide)
  apply step (b := 2439185) (q := 7317553) (by norm_num1) (by decide) (by decide)
  apply step (b := 3252243) (q := 9756727) (by norm_num1) (by decide) (by decide)
  apply step (b := 4336324) (q := 13008971) (by norm_num1) (by decide) (by decide)
  apply step (b := 5781764) (q := 17345291) (by norm_num1) (by decide) (by decide)
  apply step (b := 7709018) (q := 23127053) (by norm_num1) (by decide) (by decide)
  apply step (b := 10278688) (q := 30836063) (by norm_num1) (by decide) (by decide)
  apply step (b := 13704913) (q := 41114737) (by norm_num1) (by decide) (by decide)
  apply step (b := 18273215) (q := 54819643) (by norm_num1) (by decide) (by decide)
  apply step (b := 24364286) (q := 73092857) (by norm_num1) (by decide) (by decide)
  apply step (b := 32485711) (q := 97457131) (by norm_num1) (by decide) (by decide)
  apply step (b := 43314255) (q := 129942763) (by norm_num1) (by decide) (by decide)
  intro k hk
  obtain ⟨q, hq, hlo, hhi⟩ := large (3*k) (by omega)
  exact ⟨q, hq, hlo, by omega⟩

end AperyInterval

end

section

open Polynomial
namespace AperyExtra

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem five_recip_square (a : ℕ) :
    (recip (3*5^a)).map (Int.castRingHom (ZMod 25)) =
        X^(3*5^a) + C 19 * X^(2*5^a) := by
  let M := 5^a
  have t := AperyArithmetic.integral_tower 5 a _ (AperyPolynomial.ap_coeff_int _)
  change (AperyPolynomial.ap ℤ (3*M)).map (Int.castRingHom (ZMod 25)) =
    1 + 144*X^M + 900*X^(2*M) + 400*X^(3*M) at t
  have u : (AperyPolynomial.ap ℤ (3*M)).map (Int.castRingHom (ZMod 25)) =
      1 + C 19 * X^M := by
    rw [t, C_ofNat]
    reduce_mod_char
  change ((AperyPolynomial.ap ℤ (3*M)).reflect _).map _ = _
  rw [AperyPolynomial.ap_deg, ← reflect_map, u, reflect_add, reflect_one,
      reflect_C_mul_X_pow, revAt_le (show M ≤ 3*M by omega)]
  rw [show 3*M-M=2*M by omega]

theorem five_recip_residue (a : ℕ) :
    (recip (3*5^a)).map (Int.castRingHom (ZMod 5)) =
        X^(2*5^a) * (X - 1)^(5^a) := by
  let red : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide) (ZMod 5)
  have h := congrArg (Polynomial.map red) (five_recip_square a)
  simp only [Polynomial.map_map, RingHom.ext_int (red.comp _) (Int.castRingHom (ZMod 5)),
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X] at h
  rw [map_C, map_ofNat, C_ofNat] at h
  rw [h, sub_pow_char_pow, one_pow, mul_sub, mul_one, ← pow_add]
  rw [show 2*5^a+5^a=3*5^a by omega]
  ring_nf
  reduce_mod_char
  ac_rfl

theorem five_recip_low (a i : ℕ) (hi : i < 2*5^a) :
    (5 : ℤ)^2 ∣ (recip (3*5^a)).coeff i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [← eq_intCast (Int.castRingHom (ZMod 25)), ← coeff_map, five_recip_square,
    coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  simp [show ¬i=2*5^a by omega, show ¬i=3*5^a by omega]

theorem five_at_one (a : ℕ) : ¬ (5 : ℤ)^2 ∣ (recip (3*5^a)).eval 1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show (25:ℤ) ∣ _ from h)
  have e := congrArg (Polynomial.eval 1) (five_recip_square a)
  have c := eval_map_apply (p := recip (3*5^a)) (Int.castRingHom (ZMod 25)) (1:ℤ)
  rw [map_one] at c
  rw [c] at e
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at e
  simp only [eq_intCast] at e
  rw [z] at e
  revert e
  decide

private theorem five_central (a : ℕ) :
    (((6*5^a).choose (3*5^a)) : ZMod 25) = 20 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, show 6*(5^a*5)=5*(6*5^a) by ring,
      show 3*(5^a*5)=5*(3*5^a) by ring, AperyArithmetic.binomial_prime_square]
    exact ih

theorem five_at_zero (a : ℕ) : ¬ (5:ℤ)^3 ∣ (recip (3*5^a)).coeff 0 := by
  let b : ℤ := (6*5^a).choose (3*5^a)
  have hb : (b : ZMod 25) = 20 := by simpa [b] using five_central a
  have hd : (25:ℤ) ∣ b-20 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [hb]; simp)
  obtain ⟨k,hk⟩ := hd
  have he : b = 25*k+20 := by linarith
  have val : b^2 = 125*(5*k^2+8*k+3) + 25 := by rw [he]; ring
  rw [recip_coeff _ _ (by omega)]
  simp only [Nat.sub_zero, Nat.choose_self, one_mul, show 3*5^a+3*5^a=6*5^a by omega]
  change ¬ (125 : ℤ) ∣ b^2
  rintro ⟨w,hw⟩
  omega

end AperyExtra


open Polynomial
namespace AperyExtra

private abbrev K := ZMod 5
private abbrev red := Int.castRingHom K
private noncomputable abbrev line : K[X] := X - 1
private theorem line_monic : line.Monic := by simpa [line] using monic_X_sub_C (1:K)

private theorem split_shape {g : K[X]} (m n : ℕ) (hg : g.Monic)
    (hd : g ∣ X^m * line^n) : ∃ s t : ℕ, g = X^s * line^t := by
  obtain ⟨u,v,hu,hv,e⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨s,_,hs⟩ := (dvd_prime_pow prime_X m).mp hu
  have hl : Prime line := by simpa [line] using prime_X_sub_C (1:K)
  obtain ⟨t,_,ht⟩ := (dvd_prime_pow hl n).mp hv
  exact ⟨s,t,eq_of_monic_of_associated hg ((monic_X_pow _).mul (line_monic.pow _))
    (e ▸ hs.mul_mul ht)⟩

private theorem shape_order (s t : ℕ) : (X^s * line^t).natTrailingDegree = s := by
  have c : (line^t).coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; simp [line]
  rw [natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ line_monic.ne_zero),
    natTrailingDegree_X_pow, natTrailingDegree_eq_zero.mpr (.inr c), Nat.add_zero]

private theorem shape_degree (s t : ℕ) : (X^s * line^t).natDegree = s+t := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ line_monic.ne_zero),
    natDegree_X_pow, natDegree_pow]
  have h : line.natDegree = 1 := by simpa [line] using natDegree_X_sub_C (1:K)
  simp [h]

private theorem coeff_mod (g : ℤ[X]) (i : ℕ) :
    (g.map red).coeff i = 0 ↔ (5:ℤ) ∣ g.coeff i := by
  rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

private theorem one_divides {g : ℤ[X]} {s t : ℕ} (h : g.map red = X^s * line^t)
    (ht : t ≠ 0) : (5:ℤ) ∣ g.eval 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change red (g.eval 1) = 0
  rw [← eval_map_apply, map_one, h]
  simp [line, ht]

/-- Every monic integral factor of the reciprocal in degree 3·5ᵃ has degree a multiple of 5ᵃ. -/
theorem five_factor_degrees (a : ℕ) (g h : ℤ[X]) (mg : g.Monic) (mh : h.Monic)
    (fac : recip (3*5^a) = g*h) :
    g.natDegree = 0 ∨ g.natDegree = 5^a ∨ g.natDegree = 2*5^a ∨ g.natDegree = 3*5^a := by
  let M := 5^a
  let G := g.map red
  let H := h.map red
  have mg' : G.Monic := mg.map _
  have mh' : H.Monic := mh.map _
  have eq : G*H = X^(2*M)*line^M := by
    change (g.map red)*(h.map red) = _
    rw [← Polynomial.map_mul, ← fac]
    exact five_recip_residue a
  obtain ⟨s,j,gs⟩ := split_shape (2*M) M mg' (eq ▸ dvd_mul_right G H)
  obtain ⟨t,k,hs⟩ := split_shape (2*M) M mh' (eq ▸ dvd_mul_left H G)
  have go : G.natTrailingDegree = s := gs ▸ shape_order s j
  have ho : H.natTrailingDegree = t := hs ▸ shape_order t k
  have total : s+t=2*M := by
    have e := congrArg natTrailingDegree eq
    rwa [natTrailingDegree_mul mg'.ne_zero mh'.ne_zero, go, ho, shape_order] at e
  have gd : g.natDegree = s+j := by
    rw [← mg.natDegree_map red, show g.map red = X^s * line^j from gs, shape_degree]
  have hd : h.natDegree = t+k := by
    rw [← mh.natDegree_map red, show h.map red = X^t * line^k from hs, shape_degree]
  have degsum : g.natDegree+h.natDegree = 3*M := by
    rw [←natDegree_mul mg.ne_zero mh.ne_zero, ←fac, recip_degree]
  have gj : j=0 ∨ k=0 := by
    by_contra! both
    apply five_at_one a
    rw [fac,eval_mul,pow_two]
    exact mul_dvd_mul (one_divides gs both.1) (one_divides hs both.2)
  have possible : s = 0 ∨ s = M ∨ s = 2*M := by
    by_cases sz : s=0
    · exact Or.inl sz
    by_cases tz : t=0
    · exact Or.inr (Or.inr (by omega))
    have gl (i : ℕ) (hi : i<s) : (5:ℤ) ∣ g.coeff i :=
      (coeff_mod g i).mp (coeff_eq_zero_of_lt_natTrailingDegree (go ▸ hi))
    have hl (i : ℕ) (hi : i<t) : (5:ℤ) ∣ h.coeff i :=
      (coeff_mod h i).mp (coeff_eq_zero_of_lt_natTrailingDegree (ho ▸ hi))
    have g0 : ¬ (5:ℤ)^2 ∣ g.coeff 0 := by
      intro bad; apply five_at_zero a
      rw [fac, show (g*h).coeff 0 = g.coeff 0*h.coeff 0 by simp [coeff_mul], pow_succ]
      exact mul_dvd_mul bad (hl 0 (by omega))
    have h0 : ¬ (5:ℤ)^2 ∣ h.coeff 0 := by
      intro bad; apply five_at_zero a
      rw [fac, show (g*h).coeff 0 = g.coeff 0*h.coeff 0 by simp [coeff_mul], pow_succ', mul_comm (g.coeff 0)]
      simpa [mul_comm] using mul_dvd_mul (gl 0 (by omega)) bad
    have joint : ∀ i<s+t, (5:ℤ)^2 ∣ (g*h).coeff i := by
      intro i hi
      rw [←fac]
      exact five_recip_low a i (total ▸ hi)
    have gtop : ¬(5:ℤ) ∣ g.coeff s := by
      rw [← coeff_mod, ←go]
      exact (coeff_natTrailingDegree_eq_zero.not).mpr mg'.ne_zero
    have htop : ¬(5:ℤ) ∣ h.coeff t := by
      rw [← coeff_mod, ←ho]
      exact (coeff_natTrailingDegree_eq_zero.not).mpr mh'.ne_zero
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e := equal_orders (p:=5) g h gtop gl htop hl g0 h0 joint
    exact Or.inr (Or.inl (by omega))
  change g.natDegree=0 ∨ g.natDegree=M ∨ g.natDegree=2*M ∨ g.natDegree=3*M
  omega

end AperyExtra


open Polynomial
namespace AperyExtra

theorem rational_of_recip (n : ℕ) (hn : 0<n) (hir : Irreducible (recip n)) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  have back (g : ℤ[X]) (hc : g.coeff 0 ≠ 0) (hu : IsUnit g.reverse) : IsUnit g := by
    have deg := natDegree_eq_zero_of_isUnit hu
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero] at deg
    have e := eq_C_of_natDegree_eq_zero deg
    have hrev : g.reverse = g :=
      (congrArg reverse e).trans ((reverse_C _).trans e.symm)
    rwa [hrev] at hu
  have hirZ : Irreducible (AperyPolynomial.ap ℤ n) := by
    refine ⟨?_, ?_⟩
    · intro u
      have deg := natDegree_eq_zero_of_isUnit u
      rw [AperyPolynomial.ap_deg] at deg
      omega
    · intro g h fac
      have units := hir.isUnit_or_isUnit
        (show recip n = g.reverse*h.reverse by rw [recip,fac,reverse_mul_of_domain])
      have c : g.coeff 0*h.coeff 0 = 1 := by
        rw [← show (g*h).coeff 0 = g.coeff 0*h.coeff 0 by simp [coeff_mul], ← fac]
        simp [AperyPolynomial.ap_coeff]
      have nz : g.coeff 0*h.coeff 0 ≠ 0 := by rw [c]; decide
      exact units.imp (back g (left_ne_zero_of_mul nz)) (back h (right_ne_zero_of_mul nz))
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (AperyPolynomial.ap_primitive n)).mp hirZ
  rw [AperyPolynomial.ap_map] at hQ
  simpa only [OMA.S_oeis_a005259.aperyPoly,AperyPolynomial.ap,C_mul_X_pow_eq_monomial,mul_pow] using hQ

end AperyExtra


open Polynomial
namespace AperyExtra

theorem five_tower_of_exclusion (a : ℕ)
    (exclude : ∀ g h : ℤ[X], recip (3*5^a) = g*h →
      g.natDegree = 5^a → h.natDegree = 2*5^a → False) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*5^a)) := by
  let M := 5^a
  have hM : 0 < M := pow_pos (by decide) _
  apply rational_of_recip _ (by positivity)
  apply (irreducible_of_monic (recip_monic _) ?_).mpr
  · intro g h mg mh e
    have ds : g.natDegree + h.natDegree = 3*M := by
      rw [← natDegree_mul mg.ne_zero mh.ne_zero, e, recip_degree]
    rcases five_factor_degrees a g h mg mh e.symm with hg|hg|hg|hg
    · exact Or.inl (mg.natDegree_eq_zero.mp hg)
    · exact (exclude g h e.symm hg (by dsimp [M] at ds; omega)).elim
    · exact (exclude h g (by rw [mul_comm h g,e]) (by dsimp [M] at ds; omega) hg).elim
    · exact Or.inr (mh.natDegree_eq_zero.mp (by dsimp [M] at ds; omega))
  · intro e
    have d := recip_degree (3*5^a)
    rw [e, natDegree_one] at d
    change 0 = 3*M at d
    omega

end AperyExtra


namespace AperyExtra

/-- Sun's Apéry polynomial is irreducible in every degree three times a power of five. -/
theorem five_all (a : ℕ) : Irreducible (OMA.S_oeis_a005259.aperyPoly (3*5^a)) := by
  cases a with
  | zero => simpa using AperyPrimeSeed.base_three
  | succ a =>
    have hm : 2 ≤ 5^(a+1) := by
      have hp : 0 < 5^a := pow_pos (by decide) _
      rw [pow_succ]
      omega
    obtain ⟨q, hq, lower, upper⟩ := AperyInterval.window _ hm
    apply five_tower_of_exclusion
    intro g h fac dg dh
    exact no_aux_factor hq lower upper.le g h dg dh fac

end AperyExtra

end

section

open Polynomial
namespace AperyExtra
open AperyPolynomial

private abbrev iz (n : ℕ) := Int.castRingHom (ZMod n)

private theorem ap_nonzero (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) :
    ap R n ≠ 0 := by
  intro h
  have := congrArg (fun f : R[X] => f.coeff 0) h
  simp [ap_coeff] at this

private theorem integer_eval_at_residue {p : ℕ} [Fact p.Prime]
    (f : ℤ[X]) (x : ZMod p) (h : (f.map (iz p)).eval x = 0) :
    (p : ℤ) ∣ f.eval (x.val : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
  have he := eval_map_apply (p := f) (f := iz p) (x.val : ℤ)
  simpa [iz, h] using he.symm

/-- An integer factorization cannot have a common residue root if every lifted
    cubic value at its first Frobenius power survives modulo p squared. -/
private theorem no_common_root (p a : ℕ) [hp : Fact p.Prime]
    (ht : ∀ x : ZMod p, (ap (ZMod p) 3).eval x = 0 →
      (ap (ZMod (p^2)) 3).eval ((x.val : ZMod (p^2))^p) ≠ 0)
    (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1)) = g*h) (x : ZMod p)
    (gx : (g.map (iz p)).eval x = 0) (hx : (h.map (iz p)).eval x = 0) : False := by
  let N := 3*p^(a+1)
  have hdiv : (p:ℤ)^2 ∣ (ap ℤ N).eval (x.val : ℤ) := by
    rw [show ap ℤ N = g*h from fac, eval_mul, pow_two]
    exact mul_dvd_mul (integer_eval_at_residue g x gx) (integer_eval_at_residue h x hx)
  have ez : (ap (ZMod (p^2)) N).eval (x.val : ZMod (p^2)) = 0 := by
    have he := eval_map_apply (p := ap ℤ N) (f := iz (p^2)) (x.val : ℤ)
    rw [ap_map] at he
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ap ℤ N).eval (x.val : ℤ)) (p^2)).2
      (by exact_mod_cast hdiv)
    simpa [iz] using he.trans H
  rw [show N = 3*p^(a+1) from rfl,AperyPrime.ap_dilate,expand_eval] at ez
  have he := congrArg (fun P : ℤ[X] => (P.map (iz p)).eval x) fac
  simp only [Polynomial.map_mul,eval_mul,gx,zero_mul,ap_map,AperyPrime.ap_residue,eval_pow] at he
  apply ht x (by simpa using he)
  by_cases hzero : x = 0
  · subst x
    simpa [hp.out.ne_zero] using ez
  · have hv : x.val ≠ 0 := by
      intro he
      apply hzero
      rw [← ZMod.natCast_zmod_val x, he, Nat.cast_zero]
    have hc : Nat.Coprime x.val p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) x.val_lt)).symm
    have hu := (ZMod.isUnit_iff_coprime x.val (p^2)).2 (hc.pow_right 2)
    simpa only [AperyNorm.pow_prime_power_stabilizes _ hu (Nat.succ_pos a)] using ez

theorem split_coprime (p a : ℕ) [hp : Fact p.Prime]
    (hs : (ap (ZMod p) 3).Splits)
    (ht : ∀ x : ZMod p, (ap (ZMod p) 3).eval x = 0 →
      (ap (ZMod (p^2)) 3).eval ((x.val : ZMod (p^2))^p) ≠ 0)
    (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1)) = g*h) : IsCoprime (g.map (iz p)) (h.map (iz p)) := by
  classical
  let m := p^(a+1)
  let G := g.map (iz p)
  let H := h.map (iz p)
  have prod : G*H = ap (ZMod p) 3 ^ m := by
    have z := congrArg (Polynomial.map (iz p)) fac
    rw [ap_map, Polynomial.map_mul, AperyPrime.ap_residue] at z
    exact z.symm
  apply (gcd_isUnit_iff _ _).mp
  apply Polynomial.isUnit_iff_degree_eq_zero.mpr
  by_contra hdeg
  have ds : gcd G H ∣ ap (ZMod p) 3 ^ m := prod ▸
    (gcd_dvd_left G H).trans (dvd_mul_right G H)
  obtain ⟨x,hx⟩ := ((hs.pow m).of_dvd (pow_ne_zero _ (ap_nonzero _ _)) ds).exists_eval_eq_zero hdeg
  have van (P : (ZMod p)[X]) (hh : gcd G H ∣ P) : P.eval x = 0 := by
    obtain ⟨c,rfl⟩ := hh
    rw [eval_mul,hx, zero_mul]
  exact no_common_root p a ht g h fac x (van G (gcd_dvd_left ..)) (van H (gcd_dvd_right ..))

theorem degree_of_coprime (p a : ℕ) [hp : Fact p.Prime]
    (hd : (ap (ZMod p) 3).natDegree = 3)
    (g h : ℤ[X]) (fac : ap ℤ (3*p^(a+1)) = g*h)
    (co : IsCoprime (g.map (iz p)) (h.map (iz p))) : p^(a+1) ∣ g.natDegree := by
  classical
  let m := p^(a+1)
  let G := g.map (iz p)
  let H := h.map (iz p)
  have prod : G*H = ap (ZMod p) 3 ^ m := by
    have z := congrArg (Polynomial.map (iz p)) fac
    rw [ap_map, Polynomial.map_mul, AperyPrime.ap_residue] at z
    exact z.symm
  have pn : G*H ≠ 0 := prod ▸ pow_ne_zero _ (ap_nonzero _ _)
  have gn := left_ne_zero_of_mul pn
  have hn := right_ne_zero_of_mul pn
  obtain ⟨d,he⟩ := exists_associated_pow_of_mul_eq_pow' co prod
  have degG : G.natDegree = g.natDegree := by
    have all := congrArg Polynomial.natDegree prod
    rw [natDegree_mul gn hn, natDegree_pow, hd] at all
    have sz := congrArg Polynomial.natDegree fac
    have gz : g ≠ 0 := fun z => gn (by simp [G,z])
    have hz : h ≠ 0 := fun z => hn (by simp [H,z])
    rw [ap_deg,natDegree_mul gz hz] at sz
    have bg : G.natDegree ≤ g.natDegree := natDegree_map_le
    have bh : H.natDegree ≤ h.natDegree := natDegree_map_le
    change 3*m = _ at sz
    omega
  have de : (d^m).natDegree = G.natDegree := le_antisymm
    (natDegree_le_of_dvd he.dvd gn)
    (natDegree_le_of_dvd he.symm.dvd (he.ne_zero_iff.mpr gn))
  rw [←degG,←de,natDegree_pow]
  exact dvd_mul_right _ _

end AperyExtra

end

section

open Polynomial
namespace AperyExtra
open AperyPolynomial

theorem family_of_coprime (p a : ℕ) [hp : Fact p.Prime]
    (hd : (ap (ZMod p) 3).natDegree = 3)
    (hc : ∀ g h : ℤ[X], ap ℤ (3*p^(a+1)) = g*h →
      IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p)))) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  let m := p^(a+1)
  let P := ap ℤ (3*m)
  have hm : 2 ≤ m := by
    exact hp.out.two_le.trans (Nat.le_self_pow (by omega : a + 1 ≠ 0) p)
  obtain ⟨q,hq,hlo,hhi⟩ := AperyInterval.window m hm
  have pne : P ≠ 0 := by
    intro h
    have he := congrArg (fun t : ℤ[X] => t.coeff 0) h
    simp [P,ap_coeff] at he
  have primal : Irreducible P := by
    constructor
    · intro u
      have hu := natDegree_eq_zero_of_isUnit u
      rw [show P.natDegree = 3*m from ap_deg _] at hu
      omega
    · intro g h fac
      have gz : g ≠ 0 := by rintro rfl; simp [pne] at fac
      have hz : h ≠ 0 := by rintro rfl; simp [pne] at fac
      have hlc : g.natDegree + h.natDegree = 3*m := by
        rw [←natDegree_mul gz hz,←fac]; exact ap_deg _
      have scalar (t s : ℤ[X]) (f : P = t*s) (dt : t.natDegree = 0) : IsUnit t := by
        have e := eq_C_of_natDegree_eq_zero dt
        have d : C (t.coeff 0) ∣ P := by rw [f,←e]; exact dvd_mul_right _ _
        exact e ▸ (isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive (3*m)) _ d).map C
      by_cases g0 : g.natDegree=0
      · exact Or.inl (scalar g h fac g0)
      by_cases h0 : h.natDegree=0
      · exact Or.inr (scalar h g (fac.trans (mul_comm _ _)) h0)
      obtain ⟨k,hk⟩ := degree_of_coprime p a hd g h fac (hc g h fac)
      change g.natDegree = m*k at hk
      have kpos : 0 < k := by
        by_contra! hz
        have z : k = 0 := by omega
        simp [z,g0] at hk
      have klt : k < 3 := by
        by_contra! hh
        have h := Nat.mul_le_mul_left m hh
        rw [← hk,mul_comm m 3] at h
        omega
      have cases : k=1 ∨ k=2 := by omega
      exfalso
      rcases cases with rfl | rfl
      · rw [mul_one] at hk
        exact no_forward_factor hq hlo hhi.le g h hk (by omega) fac
      · exact no_forward_factor hq hlo hhi.le h g (by omega) (by omega) (fac.trans (mul_comm _ _))
  have result := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive (3*m))).mp primal
  rw [ap_map] at result
  simpa only [OMA.S_oeis_a005259.aperyPoly, ap, C_mul_X_pow_eq_monomial, mul_pow, m] using result

theorem split_family (p : ℕ) [Fact p.Prime] (hs : (ap (ZMod p) 3).Splits)
    (hd : (ap (ZMod p) 3).natDegree = 3)
    (ht : ∀ x : ZMod p, (ap (ZMod p) 3).eval x = 0 →
      (ap (ZMod (p^2)) 3).eval ((x.val : ZMod (p^2))^p) ≠ 0) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) :=
  family_of_coprime p a hd (split_coprime p a hs ht)

end AperyExtra

end

section

open Polynomial
namespace AperyExtra
open AperyPolynomial

private def value (R : Type*) [CommRing R] (t : R) : R := 1+144*t+900*t^2+400*t^3

private def liftTest (p : ℕ) (x : ZMod p) : Prop :=
  value (ZMod (p^2)) ((x.val : ZMod (p^2))^p) ≠ 0

private def row (p u v w : ℕ) : Prop :=
  let x : ZMod p := u
  let y : ZMod p := v
  let z : ZMod p := w
  p.Prime ∧ (400 : ZMod p) ≠ 0 ∧ -400*x*y*z = 1 ∧
    400*(x*y+x*z+y*z) = 144 ∧ -400*(x+y+z) = 900 ∧
    liftTest p x ∧ liftTest p y ∧ liftTest p z

private instance (p u v w : ℕ) : Decidable (row p u v w) := by
  unfold row liftTest; infer_instance

private theorem row_family {p u v w : ℕ} (check : row p u v w) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  obtain ⟨hp,hc,h0,h1,h2,hu,hv,hw⟩ := check
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := u
  let y : ZMod p := v
  let z : ZMod p := w
  have F : ap (ZMod p) 3 = C 400 * (X-C x) * (X-C y) * (X-C z) := by
    rw [ap_three]
    calc
      _ = C (1 : ZMod p) + C 144*X + C 900*X^2 + C 400*X^3 := by simp only [C_ofNat,map_one]
      _ = C (-400*x*y*z) + C (400*(x*y+x*z+y*z))*X + C (-400*(x+y+z))*X^2 + C 400*X^3 := by
        rw [show -400*x*y*z=1 from h0,show 400*(x*y+x*z+y*z)=144 from h1,show -400*(x+y+z)=900 from h2]
      _ = _ := by simp only [map_add,map_mul,map_neg]; ring
  have sp : (ap (ZMod p) 3).Splits := by
    rw [F]
    exact (((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
  have deg : (ap (ZMod p) 3).natDegree = 3 := by
    rw [F]
    compute_degree <;> simp_all
  apply split_family p sp deg _ a
  intro t h
  rw [F] at h
  simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero, hc, false_or, sub_eq_zero] at h
  have ht : liftTest p t := by
    rcases h with ((rfl | rfl) | rfl)
    · exact hu
    · exact hv
    · exact hw
  simpa only [liftTest,value,ap_three,eval_add,eval_pow,eval_mul,eval_one,eval_X,eval_ofNat] using ht


def splitPrimes : List ℕ := [23,109,149,199,241,263,271,353,379,431,449,487,499,521,571,577,587,613,631,647,661,761,769,787,887]

set_option maxRecDepth 6000 in
private theorem row23 : row 23 10 14 14 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row109 : row 109 74 79 90 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row149 : row 149 84 122 127 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row199 : row 199 50 144 152 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row241 : row 241 33 87 179 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row263 : row 263 6 22 167 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row271 : row 271 35 50 116 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row353 : row 353 51 74 314 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row379 : row 379 66 236 359 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row431 : row 431 165 238 349 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row449 : row 449 226 350 432 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row487 : row 487 200 208 442 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row499 : row 499 114 309 448 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row521 : row 521 97 215 337 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row571 : row 571 119 361 517 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row577 : row 577 25 137 557 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row587 : row 587 32 184 222 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row613 : row 613 32 294 438 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row631 : row 631 186 458 458 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row647 : row 647 66 489 575 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row661 : row 661 230 600 655 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row761 : row 761 243 250 456 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row769 : row 769 95 144 720 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row787 : row 787 28 86 474 := of_decide_eq_true rfl

set_option maxRecDepth 6000 in
private theorem row887 : row 887 98 258 307 := of_decide_eq_true rfl

/-- Each listed prime gives irreducibility for the entire positive-exponent family. -/
theorem certified_split (p : ℕ) (hp : p ∈ splitPrimes) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  simp only [splitPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_family row23 a
  · exact row_family row109 a
  · exact row_family row149 a
  · exact row_family row199 a
  · exact row_family row241 a
  · exact row_family row263 a
  · exact row_family row271 a
  · exact row_family row353 a
  · exact row_family row379 a
  · exact row_family row431 a
  · exact row_family row449 a
  · exact row_family row487 a
  · exact row_family row499 a
  · exact row_family row521 a
  · exact row_family row571 a
  · exact row_family row577 a
  · exact row_family row587 a
  · exact row_family row613 a
  · exact row_family row631 a
  · exact row_family row647 a
  · exact row_family row661 a
  · exact row_family row761 a
  · exact row_family row769 a
  · exact row_family row787 a
  · exact row_family row887 a

end AperyExtra

end

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R2.H1 := by
  intro p a hp
  change p ∈ 5 :: AperyExtra.splitPrimes at hp
  rcases List.mem_cons.mp hp with h | h
  · subst p
    exact AperyExtra.five_all (a+1)
  · exact AperyExtra.certified_split p h a
