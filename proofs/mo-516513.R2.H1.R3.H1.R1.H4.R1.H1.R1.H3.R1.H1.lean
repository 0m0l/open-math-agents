import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The exponent-ten case. Four prime divisors are fixed. A lower bound on
abundancy rules out any other prime below 53, and the upper bound then
rules out any other prime at least 2000. The two remaining primes cannot
supply enough factors of three in the divisor sum.
-/

namespace SixPrimeTen
open Finset ArithmeticFunction

-- The following geometric sum, valuation and abundancy lemmas are from the
-- parent reduction. Its private helpers are included here for local use.
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29abc2d6f/reductions/mo-516513.R2.H1.R3.H1.R1.H4.R1.H1.R1.H3.R1.lean
private def geom (p e : ℕ) : ℕ := ∑ i ∈ range (e+1), p^i

private theorem sigma_geom {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d = ∏ p ∈ n.primeFactors, geom p (n.factorization p) := by
  simpa [geom, sigma_one_apply] using
    (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn)

private theorem factor_from_geom {n p q : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ geom p (n.factorization p)) : q ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at h
  exact (hq.dvd_mul.mp h).resolve_left (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem geom_parity {p : ℕ} (po : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ range k, p^i) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, po, one_pow]
    omega

private theorem geom_pos (p e : ℕ) : 0 < geom p e := by
  have h : p ^ (0 : ℕ) ≤ ∑ i ∈ range (e + 1), p ^ i :=
    Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (by simp)
  exact Nat.succ_le_iff.mp (by simpa [geom] using h)

private theorem geom_three (e : ℕ) : geom 3 e % 3 = 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    have hg : geom 3 (e+1) = geom 3 e + 3^(e+1) := by
      exact Finset.sum_range_succ _ _
    rw [hg, Nat.add_mod, ih, Nat.pow_mod]
    simp

private theorem geom_neg_one (p : ℕ) (hp : p % 3 = 2) (k : ℕ) :
    geom p (2*k) % 3 = 1 := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have hs : geom p (2*(k+1)) =
        geom p (2*k) + p^(2*k+1)*(1+p) := by
      unfold geom
      rw [show 2 * (k + 1) + 1 = (2*k+1)+1+1 by omega,
        sum_range_succ, sum_range_succ, add_assoc, pow_succ p (2*k+1), ← mul_one_add]
    rw [hs, Nat.add_mod, ih, Nat.mul_mod]
    have h : (1+p) % 3 = 0 := by omega
    simp [h]

private theorem val_geom_one {p e : ℕ} (p2 : 2 ≤ p) (h : p % 3 = 1) :
    padicValNat 3 (geom p e) = padicValNat 3 (e+1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have va := padicValNat.pow_sub_pow (p := 3) (x := p) (y := 1)
    (by decide) (show 1 < p by omega) (show 3 ∣ p-1 by omega)
    (show ¬ 3 ∣ p by omega) (n := e+1) (by omega)
  rw [one_pow, ← geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at va
  change padicValNat 3 (geom p e * (p-1)) = _ at va
  rw [padicValNat.mul (geom_pos p e).ne' (by omega)] at va
  omega

private def cyclo (p i : ℕ) : ℕ :=
  (p ^ (3^i))^2 + p ^ (3^i) + 1

private theorem cyclo_prime {p : ℕ} (p2 : 2 ≤ p) (h : p % 3 = 1) (i : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ p ∧ q ∣ cyclo p i := by
  let x := p ^ (3^i)
  have hx : 1 < x := one_lt_pow₀ (by omega : 1 < p) (by positivity)
  have h3x : x % 3 = 1 := by simp [x, Nat.pow_mod p, h]
  have h9 : (x^2 + x + 1) % 9 = 3 := by
    have mod9 : x % 9 % 3 = 1 := by
      simpa [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)] using h3x
    have xx : (x^2 + x + 1) % 9 = ((x%9)^2 + x%9 + 1) % 9 := by
      exact (show x ≡ x%9 [MOD 9] from (Nat.mod_modEq x 9).symm).pow 2 |>.add
        ((Nat.mod_modEq x 9).symm) |>.add_right 1
    rw [xx]
    have hlt := Nat.mod_lt x (by decide : 0 < 9)
    interval_cases (x % 9) <;> norm_num at mod9 <;> decide +kernel
  have hx1 : 1 < x^2 + x + 1 := by omega
  have hquot : (x^2+x+1)/3 ≠ 1 := by
    have hxx : 2 ≤ x^2 := by nlinarith
    omega
  obtain ⟨q, pp, hd⟩ := Nat.exists_prime_and_dvd hquot
  have div : q ∣ x^2+x+1 := by
    have three : 3 ∣ x^2+x+1 := by omega
    exact hd.trans (Nat.div_dvd_of_dvd three)
  have ne3 : q ≠ 3 := by
    intro eq
    subst q
    omega
  have ne2 : q ≠ 2 := by
    intro eq
    subst q
    have hmod : (x^2+x+1) % 2 = ((x%2)^2+x%2+1) % 2 := by
      exact (show x ≡ x%2 [MOD 2] from (Nat.mod_modEq x 2).symm).pow 2 |>.add
        ((Nat.mod_modEq x 2).symm) |>.add_right 1
    have hlt := Nat.mod_lt x (by decide : 0 < 2)
    interval_cases (x%2) <;> norm_num at hmod <;> omega
  have ne5 : q ≠ 5 := by
    intro eq
    subst q
    have hmod : (x^2+x+1) % 5 = ((x%5)^2+x%5+1) % 5 := by
      exact (show x ≡ x%5 [MOD 5] from (Nat.mod_modEq x 5).symm).pow 2 |>.add
        ((Nat.mod_modEq x 5).symm) |>.add_right 1
    have hlt := Nat.mod_lt x (by decide : 0 < 5)
    interval_cases (x%5) <;> norm_num at hmod <;> omega
  have nep : q ≠ p := by
    intro eq
    subst q
    have hxdiv : p ∣ x := dvd_pow_self p (by positivity)
    have hxh := Nat.mod_eq_zero_of_dvd hxdiv
    have hmod : (x^2+x+1) % p = 1 := by
      have hxzero : x ≡ 0 [MOD p] := hxdiv.modEq_zero_nat
      have hh := ((hxzero.pow 2).add hxzero).add_right 1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hh
    omega
  exact ⟨q, pp, ne2, ne3, ne5, nep, div⟩

private theorem cyclo_pow_one {p q i : ℕ} (div : q ∣ cyclo p i) :
    (p : ZMod q)^(3^(i+1)) = 1 := by
  have hz : (↑(cyclo p i) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  rw [pow_succ, pow_mul]
  calc
    _ = ((p : ZMod q) ^ (3^i) - 1) * (((p : ZMod q) ^ (3^i))^2 +
        (p : ZMod q) ^ (3^i) + 1) + 1 := by ring
    _ = 1 := by rw [hz]; simp

private theorem cyclo_index_ne {p q i j : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (hi : i < j) (di : q ∣ cyclo p i) (dj : q ∣ cyclo p j) : False := by
  have hd : 3^(i+1) ∣ 3^j := pow_dvd_pow 3 (by omega)
  obtain ⟨a, ha⟩ := hd
  have hz := cyclo_pow_one di
  have eq : (p : ZMod q)^(3^j) = 1 := by rw [ha, pow_mul, hz, one_pow]
  have zero : (↑(cyclo p j) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dj
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one, eq, one_pow] at zero
  have h3 : (↑(3 : ℕ) : ZMod q) = 0 := by convert zero using 1; norm_num
  exact ne3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h3))

private theorem force_small {p q e : ℕ} (pp : q.Prime) (hp : (p : ZMod q) ≠ 1)
    (hpow : (p : ZMod q) ^ (e+1) = 1) : q ∣ geom p e := by
  let _ : Fact q.Prime := ⟨pp⟩
  have hm := geom_sum_mul (p : ZMod q) (e+1)
  rw [hpow, sub_self] at hm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [geom, Nat.cast_sum] using (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hp)

private theorem geom_five_limit {n : ℕ} (perf : Nat.Perfect n) (no7 : ¬ 7 ∣ n)
    (mem : 5 ∈ n.primeFactors) (e5 : Odd (n.factorization 5)) :
    padicValNat 3 (geom 5 (n.factorization 5)) ≤ 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k := (n.factorization 5 + 1)/2
  have ho := Nat.odd_iff.mp e5
  have hk : n.factorization 5 + 1 = 2*k := by dsimp [k]; omega
  have kp : k ≠ 0 := by omega
  have va := padicValNat.pow_sub_pow (p := 3) (x := 25) (y := 1)
    (by decide) (by decide) (by decide) (by decide) (n := k) kp
  rw [one_pow, ← show (5 : ℕ)^2 = 25 by decide, ← pow_mul, ← hk,
    ← geom_sum_mul_of_one_le (by decide : 1 ≤ (5 : ℕ))] at va
  change padicValNat 3 (geom 5 (n.factorization 5) * 4) =
    padicValNat 3 24 + padicValNat 3 k at va
  rw [padicValNat.mul (geom_pos 5 _).ne' (by decide),
    show padicValNat 3 4 = 0 by decide +kernel, show padicValNat 3 24 = 1 by decide +kernel] at va
  have nk : ¬ 3 ∣ k := by
    intro hdiv
    have h6 : 6 ∣ n.factorization 5 + 1 := by omega
    obtain ⟨j,hj⟩ := h6
    have hpow : (5 : ZMod 7)^(n.factorization 5+1) = 1 := by
      rw [hj, pow_mul, show (5 : ZMod 7)^6 = 1 by decide +kernel, one_pow]
    exact no7 (factor_from_geom perf mem (by decide) (by decide)
      (force_small (p := 5) (by decide) (by decide) hpow))
  have zero := padicValNat.eq_zero_of_not_dvd nk
  omega

private theorem cyclo_val_ne_one {p q i : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (div : q ∣ cyclo p i) : (p : ZMod q)^(3^i) ≠ 1 := by
  intro h
  have zero : (↑(cyclo p i) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one, h, one_pow] at zero
  have h3 : (↑(3 : ℕ) : ZMod q) = 0 := by convert zero using 1; norm_num
  exact ne3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h3))

private theorem cyclo_residue {p q i : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (div : q ∣ cyclo p i) : q % 3 = 1 := by
  let _ : Fact q.Prime := ⟨pp⟩
  let a : ZMod q := (p : ZMod q)^(3^i)
  have h3 : a^3 = 1 := by
    simpa only [a, ← pow_mul, ← pow_succ] using cyclo_pow_one div
  have h0 : a ≠ 0 := by
    intro eq
    simp [eq] at h3
  have h1 : a ≠ 1 := cyclo_val_ne_one pp ne3 div
  have ho : orderOf a = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3)).resolve_left
      (fun he => h1 (orderOf_eq_one_iff.mp he))
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  rw [ho] at hd
  have := pp.two_le
  omega

private theorem cyclo_forces_prime {n p m k q i : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hm : 0 < m) (he : n.factorization p+1 = m*k)
    (pp : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3)
    (hd : 3^(i+1) ∣ k) (div : q ∣ cyclo (p^m) i) :
    q ∈ n.primeFactors ∧ q ≠ p := by
  have h1 := cyclo_val_ne_one pp q3 div
  have np : (p : ZMod q) ≠ 1 := by
    intro h
    exact h1 (by simp [h])
  have ne : q ≠ p := by
    intro eq
    subst q
    let _ : Fact p.Prime := ⟨pp⟩
    have hz := cyclo_pow_one div
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hm.ne', zero_pow (by positivity)] at hz
    exact zero_ne_one hz
  obtain ⟨j,hj⟩ := hd
  have hpow : (p : ZMod q) ^ (n.factorization p+1) = 1 := by
    rw [he, hj, ← mul_assoc, pow_mul, pow_mul]
    have hh := cyclo_pow_one div
    push_cast at hh
    rw [hh, one_pow]
  have qn := factor_from_geom perf hp pp q2 (force_small pp np hpow)
  exact ⟨Nat.mem_primeFactors.mpr ⟨pp, qn, perf.2.ne'⟩, ne⟩

private theorem cap_cyclo {n p m k : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hm : 0 < m) (he : n.factorization p+1 = m*k)
    (base : 2 ≤ p^m) (res : p^m % 3 = 1)
    (s : Finset ℕ)
    (inside : ∀ q i, q.Prime → q ≠ 3 → q ≠ 5 → q ∈ n.primeFactors → q ≠ p →
      q ∣ cyclo (p^m) i → q ∈ s) :
    padicValNat 3 k ≤ s.card := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra! bad
  have kpos : k ≠ 0 := by rintro rfl; simp at he
  have dvd : 3^(s.card+1) ∣ k := (padicValNat_dvd_iff_le kpos).mpr (by omega)
  choose q hq using fun i : Fin (s.card+1) => cyclo_prime base res i
  have inj : Function.Injective q := by
    intro i j eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact False.elim (cyclo_index_ne (hq i).1 (hq i).2.2.1 lt
        (hq i).2.2.2.2.2 (eq.symm ▸ (hq j).2.2.2.2.2))
    · exact eq'
    · exact False.elim (cyclo_index_ne (hq j).1 (hq j).2.2.1 gt
        (hq j).2.2.2.2.2 (eq ▸ (hq i).2.2.2.2.2))
  have sub : Finset.univ.image q ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨pp, q2, q3, q5, _, qd⟩ := hq i
    have dd : 3^(i.val+1) ∣ k := (pow_dvd_pow 3 (by have := i.isLt; omega)).trans dvd
    obtain ⟨qm, qp⟩ := cyclo_forces_prime perf hp hm he pp q2 q3 dd qd
    exact inside (q i) i pp q3 q5 qm qp qd
  have hb := card_le_card sub
  rw [card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hb
  omega

private theorem prime_residue_ne_zero {n p : ℕ} (hp : p ∈ n.primeFactors) (ne : p ≠ 3) :
    p % 3 ≠ 0 := fun e =>
  ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp
    (Nat.dvd_of_mod_eq_zero e)).symm

private theorem exponent_even_of_special {n p q : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (eq : Odd (n.factorization q)) : Even (n.factorization p) := by
  let g : ℕ → ℕ := fun r => geom r (n.factorization r)
  have hd (r : ℕ) (hr : r ∈ n.primeFactors) (hodd : Odd (n.factorization r)) : 2 ∣ g r := by
    have nr : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hr))
    have rmod := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hr).odd_of_ne_two nr)
    have hmod := geom_parity rmod (n.factorization r+1)
    have := Nat.odd_iff.mp hodd
    change 2 ∣ ∑ i ∈ range (n.factorization r+1), r^i
    omega
  by_contra ne
  have dp := hd p hp (Nat.not_even_iff_odd.mp ne)
  have dq := hd q hq eq
  have hp' : p ∈ n.primeFactors.erase q := mem_erase.mpr ⟨hne,hp⟩
  have all := Nat.mul_dvd_mul dq (dp.trans (Finset.dvd_prod_of_mem g hp'))
  rw [Finset.mul_prod_erase n.primeFactors g hq] at all
  change 4 ∣ ∏ r ∈ n.primeFactors, geom r (n.factorization r) at all
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at all
  have := Nat.odd_iff.mp odd
  omega

private theorem val_neg_one_odd {p e : ℕ} (pp : 2 ≤ p) (res : p % 3 = 2) (odd : Odd e) :
    padicValNat 3 (geom p e) = padicValNat 3 (p+1) + padicValNat 3 ((e+1)/2) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k := (e+1)/2
  have ho := Nat.odd_iff.mp odd
  have hk : e+1 = 2*k := by dsimp [k]; omega
  have kpos : k ≠ 0 := by omega
  have non : ¬ 3 ∣ p := by omega
  have non2 : ¬ 3 ∣ p^2 := fun h => non (Nat.prime_three.dvd_of_dvd_pow h)
  have hd : 3 ∣ p^2-1 := by
    have hm : p^2 % 3 = 1 := by rw [Nat.pow_mod, res]
    have hle : 1 ≤ p^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have va := padicValNat.pow_sub_pow (p := 3) (x := p^2) (y := 1)
    (by decide) (by nlinarith) hd non2 kpos
  rw [one_pow, ← pow_mul, ← hk, ← geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at va
  change padicValNat 3 (geom p e * (p-1)) = padicValNat 3 (p^2-1) + padicValNat 3 k at va
  rw [Nat.pow_two_sub_pow_two p 1,
    padicValNat.mul (by omega : p + 1 ≠ 0) (by omega : p-1 ≠ 0),
    padicValNat.mul (geom_pos p e).ne' (by omega)] at va
  change padicValNat 3 (geom p e) = padicValNat 3 (p+1) + padicValNat 3 k
  omega

private theorem sum_val_three {n : ℕ} (perf : Nat.Perfect n) :
    (∑ p ∈ n.primeFactors, padicValNat 3 (geom p (n.factorization p))) = n.factorization 3 := by
  let g : ℕ → ℕ := fun p => geom p (n.factorization p)
  have eq : ∏ p ∈ n.primeFactors, g p = 2*n :=
    (sigma_geom perf.2.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf)
  have eqv := congrArg (fun a : ℕ => a.factorization 3) eq
  rw [Nat.factorization_prod_apply (fun p _ => (geom_pos p (n.factorization p)).ne'),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) perf.2.ne', Finsupp.add_apply,
    show (2 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at eqv
  simpa [g, Nat.factorization_def, Nat.prime_three] using eqv

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  linear_combination geo

private theorem one_le_primeRatio {p e : ℕ} (hp : 2 ≤ p) : 1 ≤ primeRatio p e := by
  exact (show primeRatio p 0 = 1 by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    simp [primeRatio, div_self (show (p : ℚ) - 1 ≠ 0 by linarith)]) ▸
    primeRatio_mono hp (Nat.zero_le e)

private theorem perfect_ratio {n : ℕ} (perf : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, primeRatio p (n.factorization p)) = 2 := by
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) :
      primeRatio p (n.factorization p) =
          (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p := by
    rw [← sigma_primeRatio (Nat.prime_of_mem_primeFactors hp)]
    simp [sigma_one_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), geom]
  calc
    _ = ∏ p ∈ n.primeFactors, (geom p (n.factorization p) : ℚ) / (p : ℚ)^n.factorization p :=
      Finset.prod_congr rfl hs
    _ = (∑ d ∈ n.divisors, d : ℕ) / (n : ℚ) := by
      rw [Finset.prod_div_distrib, sigma_geom perf.2.ne', Nat.cast_prod]
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization perf.2.ne').symm
    _ = 2 := by
      rw [(Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf]
      push_cast
      have hn : (n : ℚ) ≠ 0 := by exact_mod_cast perf.2.ne'
      field_simp

private theorem exponent_pos_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : 0 < n.factorization p :=
  pp.factorization_pos_of_dvd perf.2.ne' pd

private theorem member_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, pd, perf.2.ne'⟩

private theorem ratio_subset {n : ℕ} (perf : Nat.Perfect n) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) (a : ℕ → ℕ) (ha : ∀ p ∈ s, a p ≤ n.factorization p) :
    (∏ p ∈ s, primeRatio p (a p)) ≤ 2 := by
  have primes (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).two_le
  calc
    _ ≤ ∏ p ∈ s, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp => primeRatio_mono (primes p (hs hp)) (ha p hp))
    _ ≤ ∏ p ∈ n.primeFactors, primeRatio p (n.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le hs
        (fun p hp => primeRatio_nonneg (primes p (hs hp)))
        (fun p hp _ => one_le_primeRatio (primes p hp))
    _ = 2 := perfect_ratio perf

private theorem member_of_exp {n p : ℕ} (hp : 0 < n.factorization p) :
    p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

private theorem force_exact {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (eq : n.factorization p = a) (dv : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (eq.symm ▸ dv)

private theorem special_four {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (e : Odd (n.factorization p)) : p % 4 = 1 := by
  have p2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two p2)
  by_contra ne
  have p4 : p % 4 = 3 := by omega
  have blocks (k : ℕ) : 4 ∣ ∑ i ∈ range (2*k), p^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1+p) _)
  have eo := Nat.odd_iff.mp e
  have len : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by omega
  have hd : 4 ∣ geom p (n.factorization p) := by
    unfold geom
    rw [len]
    exact blocks _
  have dv := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at dv
  have hn := Nat.odd_iff.mp odd
  omega

-- End of reused lemmas.

private def val3 (n p : ℕ) := padicValNat 3 (geom p (n.factorization p))

private lemma val_zero {n p : ℕ} (hp : p % 3 = 2) (he : Even (n.factorization p)) :
    val3 n p = 0 := by
  obtain ⟨k, hk⟩ := he
  unfold val3
  rw [hk, ← two_mul]
  have h := geom_neg_one p hp k
  exact padicValNat.eq_zero_of_not_dvd (by omega)

-- Among the six primes, only the other unassigned prime can be a
-- nontrivial cyclotomic divisor. Its residue must be 1 modulo 3.
private lemma val_bound {n p q : ℕ} (perf : Nat.Perfect n) (hp : p ∈ n.primeFactors)
    (p3 : p ≠ 3) (lt : p < 2000)
    (cover : ∀ r ∈ n.primeFactors, r = 3 ∨ r = 5 ∨ r = 23 ∨ r = 3851 ∨ r = p ∨ r = q) :
    val3 n p ≤ 7 ∧ (Even (n.factorization p) → val3 n p ≤ 1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have cap (m k : ℕ) (hm : 0 < m) (hk : n.factorization p + 1 = m*k)
      (h : 2 ≤ p^m) (res : p^m % 3 = 1) : padicValNat 3 k ≤ 1 := by
    refine (cap_cyclo perf hp hm hk h res {q} ?_).trans (by simp)
    intro r i rp r3 r5 rn ne hd
    have hres := cyclo_residue rp r3 hd
    have hr := cover r rn
    exact mem_singleton.mpr (by omega)
  have nz := prime_residue_ne_zero hp p3
  by_cases rp : p % 3 = 1
  · have h := cap 1 (n.factorization p + 1) (by decide) (by simp) (by simpa) (by simpa)
    unfold val3
    rw [val_geom_one p2 rp]
    exact ⟨h.trans (by decide), fun _ => h⟩
  have res : p % 3 = 2 := by omega
  rcases Nat.even_or_odd (n.factorization p) with he | ho
  · rw [val_zero res he]
    simp
  have h := cap 2 ((n.factorization p + 1) / 2) (by decide)
    (by have := Nat.odd_iff.mp ho; omega) (by nlinarith) (by rw [Nat.pow_mod, res])
  have b : padicValNat 3 (p+1) ≤ 6 := by
    by_contra! bad
    have dv : 3^7 ∣ p+1 := (padicValNat_dvd_iff_le (by omega)).mpr bad
    have := Nat.le_of_dvd (by omega) dv
    omega
  refine ⟨?_, fun he => False.elim (Nat.not_even_iff_odd.mpr ho he)⟩
  unfold val3
  rw [val_neg_one_odd p2 res ho]
  omega

private lemma first_antitone {p : ℕ} (hp : 2 ≤ p) (h : p ≤ 47) :
    primeRatio 47 1 ≤ primeRatio p 1 := by
  have a : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have b : (p : ℚ) ≤ 47 := by exact_mod_cast h
  have eq : primeRatio p 1 = 1 + 1 / (p : ℚ) := by
    unfold primeRatio
    rw [pow_one]
    have h₁ : (p : ℚ) - 1 ≠ 0 := by linarith
    have h₀ : (p : ℚ) ≠ 0 := by linarith
    field_simp
    ring
  rw [eq]
  have inv := one_div_le_one_div_of_le (by linarith : (0 : ℚ) < p) b
  norm_num [primeRatio] at inv ⊢
  linarith

private lemma lower_bound {n r : ℕ} (perf : Nat.Perfect n)
    (h3 : n.factorization 3 = 10) (h5 : 2 ≤ n.factorization 5)
    (h23 : 2 ≤ n.factorization 23) (no13 : ¬ 13 ∣ n)
    (hr : r ∈ n.primeFactors) (r3 : r ≠ 3) (r5 : r ≠ 5) (r23 : r ≠ 23) :
    53 ≤ r := by
  have m3 := member_of_exp (show 0 < n.factorization 3 by omega)
  have m5 := member_of_exp (show 0 < n.factorization 5 by omega)
  have m23 := member_of_exp (show 0 < n.factorization 23 by omega)
  have test (p e : ℕ) (hp : p ∈ n.primeFactors) (a : p ≠ 3) (b : p ≠ 5) (c : p ≠ 23)
      (he : e ≤ n.factorization 5) :
      primeRatio 3 10 * (primeRatio 5 e * (primeRatio 23 2 * primeRatio p 1)) ≤ 2 := by
    have pos := exponent_pos_of_dvd perf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    have sub : ({3,5,23,p} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h := ratio_subset perf sub
      (fun x => if x = 3 then 10 else if x = 5 then e else if x = 23 then 2 else 1) (by
        intro x hx
        simp at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [*]
        omega)
    simpa [prod_insert, a.symm, b.symm, c.symm, a,b,c] using h
  have hi5 : 4 ≤ n.factorization 5 := by
    by_cases e : n.factorization 5 = 2
    · have d := force_exact perf m5 (by decide : Nat.Prime 31) (by decide) e (by decide +kernel)
      have h := test 31 2 (member_of_dvd perf (by decide) d)
        (by decide) (by decide) (by decide) h5
      norm_num [primeRatio] at h
    by_cases f : n.factorization 5 = 3
    · exact (no13 (force_exact perf m5 (by decide) (by decide) f (by decide +kernel))).elim
    omega
  have rp := Nat.prime_of_mem_primeFactors hr
  by_contra! small
  have le : r ≤ 47 := by
    by_contra! bad
    interval_cases r <;> norm_num at rp
  have h := test r 4 hr r3 r5 r23 hi5
  have ha := first_antitone rp.two_le le
  norm_num [primeRatio] at ha h
  linarith

private lemma upper_bound {n p q : ℕ} (perf : Nat.Perfect n)
    (eq : n.primeFactors = {3,5,23,3851,p,q})
    (pn : p ≠ 3851) (qn : q ≠ 3851) (ne : p ≠ q)
    (_pl : 53 ≤ p) (ql : 53 ≤ q) : p < 2000 := by
  by_contra! ph
  have top : 2 ≤ ∏ x ∈ n.primeFactors, primeLimit x := by
    rw [← perfect_ratio perf]
    refine prod_le_prod ?_ ?_
    · exact fun x hx => primeRatio_nonneg (Nat.prime_of_mem_primeFactors hx).two_le
    · exact fun x hx => (primeRatio_lt_limit (Nat.prime_of_mem_primeFactors hx).two_le).le
  have u := primeLimit_antitone (by decide) ph
  have v := primeLimit_antitone (by decide) ql
  have h := mul_le_mul u v (primeLimit_nonneg (by omega)) (primeLimit_nonneg (by decide))
  rw [eq] at top
  have hp : 23 ≠ p ∧ 5 ≠ p ∧ 3 ≠ p := by omega
  have hq : 23 ≠ q ∧ 5 ≠ q ∧ 3 ≠ q := by omega
  simp [prod_insert, hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, pn.symm, qn.symm, ne] at top
  norm_num [primeLimit] at h top
  linarith

end SixPrimeTen

open SixPrimeTen Finset

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro n odd card no7 _ no13 h3 h5 d23 d3851 perf
  have m3 := member_of_exp (show 0 < n.factorization 3 by omega)
  have m5 := member_of_exp (show 0 < n.factorization 5 by omega)
  have m23 := member_of_dvd perf (by decide) d23
  have m3851 := member_of_dvd perf (by norm_num) d3851
  have ev23 : Even (n.factorization 23) := by
    apply Nat.not_odd_iff_even.mp
    intro h
    have := special_four perf odd m23 h
    omega
  have ev3851 : Even (n.factorization 3851) := by
    apply Nat.not_odd_iff_even.mp
    intro h
    have := special_four perf odd m3851 h
    omega
  have h23 : 2 ≤ n.factorization 23 := by
    have := exponent_pos_of_dvd perf (by decide) d23
    have := Nat.even_iff.mp ev23
    omega
  let s : Finset ℕ := {3,5,23,3851}
  have sub : s ⊆ n.primeFactors := by
    intro x hx
    simp only [s,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have rem : (n.primeFactors \ s).card = 2 := by
    rw [card_sdiff_of_subset sub, card, show s.card = 4 by decide]
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp rem
  have hp : p ∈ n.primeFactors ∧ p ∉ s := mem_sdiff.mp (by rw [eq]; simp)
  have hq : q ∈ n.primeFactors ∧ q ∉ s := mem_sdiff.mp (by rw [eq]; simp)
  simp only [s, mem_insert, mem_singleton, not_or] at hp hq
  obtain ⟨pm,p3,p5,p23,pn⟩ := hp
  obtain ⟨qm,q3,q5,q23,qn⟩ := hq
  have decomp : n.primeFactors = {3,5,23,3851,p,q} := by
    calc
      _ = s ∪ (n.primeFactors \ s) := (union_sdiff_of_subset sub).symm
      _ = _ := by rw [eq]; ext x; simp [s, or_assoc, or_left_comm, or_comm]
  have pl := lower_bound perf h3 h5 h23 no13 pm p3 p5 p23
  have ql := lower_bound perf h3 h5 h23 no13 qm q3 q5 q23
  have pu := upper_bound perf decomp pn qn ne pl ql
  have qu := upper_bound perf (p := q) (q := p)
    (by rw [decomp]; simp [pair_comm q p]) qn pn ne.symm ql pl
  have vp := val_bound (q := q) perf pm p3 pu (by rw [decomp]; simp)
  have vq := val_bound (q := p) perf qm q3 qu (by rw [decomp]; simp)
  have pq : val3 n p + val3 n q ≤ 8 := by
    rcases Nat.even_or_odd (n.factorization p) with ep | op
    · exact (Nat.add_le_add (vp.2 ep) vq.1)
    · exact Nat.add_le_add vp.1 (vq.2 (exponent_even_of_special perf odd qm pm ne.symm op))
  have v3 : val3 n 3 = 0 := by
    unfold val3
    rw [h3]
    decide +kernel
  have v5 : val3 n 5 ≤ 1 := by
    rcases Nat.even_or_odd (n.factorization 5) with ev | od
    · rw [val_zero (by decide) ev]; decide
    · exact geom_five_limit perf no7 m5 od
  have total : (∑ r ∈ n.primeFactors, val3 n r) = 10 := (sum_val_three perf).trans h3
  rw [decomp] at total
  simp [sum_insert, Ne.symm p3, Ne.symm q3, Ne.symm p5, Ne.symm q5, Ne.symm p23, Ne.symm q23,
    Ne.symm pn, Ne.symm qn, ne, v3, val_zero (by decide) ev23, val_zero (by decide) ev3851] at total
  omega
