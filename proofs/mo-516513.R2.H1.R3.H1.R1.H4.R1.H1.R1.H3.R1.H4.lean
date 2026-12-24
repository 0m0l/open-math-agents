import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1

-- Credit: @bigdegenenergy

namespace SixPrimeFiveOnce

open Finset ArithmeticFunction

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

private theorem even_except_five {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (e5 : Odd (n.factorization 5)) (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    Even (n.factorization p) := by
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact e5.pos.ne'
  have pn2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two pn2)
  by_contra he
  have hw := geom_parity po (n.factorization p+1)
  rw [Nat.even_iff] at he
  have hd : 2 ∣ geom p (n.factorization p) := by
    unfold geom
    omega
  have hr : p ∈ n.primeFactors.erase 5 := mem_erase.mpr ⟨hne, hp⟩
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hr)
  have hmod := geom_parity (p := 5) (by decide) (n.factorization 5+1)
  have hv : 2 ∣ geom 5 (n.factorization 5) := by
    unfold geom
    have := Nat.odd_iff.mp e5
    omega
  have h2 : ∏ r ∈ n.primeFactors, geom r (n.factorization r) = 2*n :=
    (sigma_geom perf.2.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf)
  have h4 := Nat.mul_dvd_mul hv hh
  rw [Finset.mul_prod_erase n.primeFactors (fun r => geom r (n.factorization r)) h5, h2] at h4
  have hn := Nat.odd_iff.mp odd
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

private theorem cyclo_dvd_geom {p q i e : ℕ} (pp : q.Prime) (ne3 : q ≠ 3)
    (hpow : 3^(i+1) ∣ e+1) (div : q ∣ cyclo p i) : q ∣ geom p e := by
  let _ : Fact q.Prime := ⟨pp⟩
  have hnon : (p : ZMod q) ≠ 1 := by
    intro eq
    have zero : (↑(cyclo p i) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
    simp only [cyclo, Nat.cast_add, Nat.cast_pow, Nat.cast_one, eq, one_pow] at zero
    have h3 : (↑(3 : ℕ) : ZMod q) = 0 := by convert zero using 1; norm_num
    exact ne3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h3))
  obtain ⟨a, ha⟩ := hpow
  have hexp : (p : ZMod q)^(e+1) = 1 := by rw [ha, pow_mul, cyclo_pow_one div, one_pow]
  have hm := geom_sum_mul (p : ZMod q) (e+1)
  rw [hexp, sub_self] at hm
  have hz := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hnon)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [geom, Nat.cast_sum] using hz

private theorem cap_val {n p : ℕ} (c : Nat.Perfect n) (card : n.primeFactors.card = 6)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors) (hp : p ∈ n.primeFactors)
    (ne3 : p ≠ 3) (ne5 : p ≠ 5) (even : Even (n.factorization p)) :
    padicValNat 3 (geom p (n.factorization p)) ≤ 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hnon : p % 3 ≠ 0 := fun e =>
    ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp
      (Nat.dvd_of_mod_eq_zero e)).symm
  by_cases hm : p % 3 = 1
  · rw [val_geom_one p2 hm]
    by_contra! bad
    have dvd : 3^4 ∣ n.factorization p+1 :=
      (padicValNat_dvd_iff_le (by omega)).mpr (by omega : 4 ≤ padicValNat 3 (n.factorization p+1))
    choose q hq using fun i : Fin 4 => cyclo_prime p2 hm i
    have inj : Function.Injective q := by
      intro i j eq
      rcases lt_trichotomy i j with lt | eq' | gt
      · exact False.elim (cyclo_index_ne (hq i).1 (hq i).2.2.1 lt
          (hq i).2.2.2.2.2 (eq.symm ▸ (hq j).2.2.2.2.2))
      · exact eq'
      · exact False.elim (cyclo_index_ne (hq j).1 (hq j).2.2.1 gt
          (hq j).2.2.2.2.2 (eq ▸ (hq i).2.2.2.2.2))
    let s := ((n.primeFactors.erase 3).erase 5).erase p
    have sub : Finset.univ.image q ⊆ s := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨pp, q2, q3, q5, qp, qd⟩ := hq i
      have dd : 3^(i.val+1) ∣ n.factorization p+1 :=
        (pow_dvd_pow 3 (by have := i.isLt; omega)).trans dvd
      have qn := factor_from_geom c hp pp q2 (cyclo_dvd_geom pp q3 dd qd)
      exact mem_erase.mpr ⟨qp, mem_erase.mpr ⟨q5, mem_erase.mpr ⟨q3,
        Nat.mem_primeFactors.mpr ⟨pp, qn, c.2.ne'⟩⟩⟩⟩
    have hs : s.card = 3 := by
      have h5' : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,h5⟩
      have hp' : p ∈ (n.primeFactors.erase 3).erase 5 := mem_erase.mpr ⟨ne5, mem_erase.mpr ⟨ne3,hp⟩⟩
      simp [s, card_erase_of_mem hp', card_erase_of_mem h5', card_erase_of_mem h3, card]
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, hs] at h
    omega
  · have he : p % 3 = 2 := by omega
    obtain ⟨k, hk⟩ := even
    rw [hk, ← two_mul]
    have hmod := geom_neg_one p he k
    have hval := padicValNat.eq_zero_of_not_dvd (p := 3)
      (n := geom p (2*k)) (by omega)
    omega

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

private theorem five_odd_closed {n : ℕ} (odd : Odd n) (card : n.primeFactors.card = 6)
    (no7 : ¬ 7 ∣ n) (e3 : 14 ≤ n.factorization 3) (e5 : Odd (n.factorization 5)) :
    ¬ Nat.Perfect n := by
  intro perf
  let g : ℕ → ℕ := fun p => geom p (n.factorization p)
  let v : ℕ → ℕ := fun p => padicValNat 3 (g p)
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact e5.pos.ne'
  have g3 : v 3 = 0 := by
    have hh := geom_three (n.factorization 3)
    exact padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ g 3 by dsimp [g]; omega)
  have g5 : v 5 ≤ 1 := geom_five_limit perf no7 h5 e5
  have eq : ∏ p ∈ n.primeFactors, g p = 2*n :=
    (sigma_geom perf.2.ne').symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf)
  have eqv := congrArg (fun a : ℕ => a.factorization 3) eq
  rw [Nat.factorization_prod_apply (fun p _ => (geom_pos p (n.factorization p)).ne'),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) perf.2.ne', Finsupp.add_apply] at eqv
  have f2 : (2 : ℕ).factorization 3 = 0 := by decide +kernel
  rw [f2, zero_add] at eqv
  change (∑ p ∈ n.primeFactors, (g p).factorization 3) = n.factorization 3 at eqv
  simp only [Nat.factorization_def, Nat.prime_three] at eqv
  change (∑ p ∈ n.primeFactors, v p) = n.factorization 3 at eqv
  have h5' : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,h5⟩
  rw [← Finset.add_sum_erase _ _ h3, ← Finset.add_sum_erase _ _ h5', g3, zero_add] at eqv
  have bound : (∑ p ∈ (n.primeFactors.erase 3).erase 5, v p) ≤
      ∑ _p ∈ (n.primeFactors.erase 3).erase 5, 3 := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨np5, hp⟩ := mem_erase.mp hp
    obtain ⟨np3, hp⟩ := mem_erase.mp hp
    exact cap_val perf card h3 h5 hp np3 np5 (even_except_five perf odd e5 hp np5)
  simp [card_erase_of_mem h5', card_erase_of_mem h3, card] at bound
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

private theorem high_special {n : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (card : n.primeFactors.card = 6) (e3 : 14 ≤ n.factorization 3)
    (five : 2 ≤ n.factorization 5) (e5 : Even (n.factorization 5)) :
    ∃ p ∈ n.primeFactors, p ≠ 3 ∧ p ≠ 5 ∧ p % 3 = 2 ∧
      Odd (n.factorization p) ∧ 3^(n.factorization 3-9) ∣ p+1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let v := fun p => padicValNat 3 (geom p (n.factorization p))
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5' : 5 ∈ n.primeFactors.erase 3 := mem_erase.mpr ⟨by decide,h5⟩
  let s := (n.primeFactors.erase 3).erase 5
  have hs : s.card = 4 := by
    simp [s, card_erase_of_mem h5', card_erase_of_mem h3, card]
  have v3 : v 3 = 0 := by
    have hh := geom_three (n.factorization 3)
    apply padicValNat.eq_zero_of_not_dvd
    omega
  have zero_if_even (r : ℕ) (re : r % 3 = 2) (ev : Even (n.factorization r)) : v r = 0 := by
    obtain ⟨k, hk⟩ := ev
    dsimp [v]
    rw [hk, ← two_mul]
    have hh := geom_neg_one r re k
    exact padicValNat.eq_zero_of_not_dvd (by omega)
  have eqv := sum_val_three perf
  change (∑ p ∈ n.primeFactors, v p) = n.factorization 3 at eqv
  rw [← Finset.add_sum_erase _ _ h3, ← Finset.add_sum_erase _ _ h5',
    v3, zero_if_even 5 (by decide) e5, zero_add, zero_add] at eqv
  change (∑ p ∈ s, v p) = n.factorization 3 at eqv
  have split : ∃ p ∈ s, p % 3 = 2 ∧ Odd (n.factorization p) := by
    by_contra! absent
    have bound : (∑ p ∈ s, v p) ≤ ∑ _p ∈ s, 3 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ne5, ne3, pm⟩ := (show p ≠ 5 ∧ p ≠ 3 ∧ p ∈ n.primeFactors by simpa [s] using hp)
      have nz := prime_residue_ne_zero pm ne3
      by_cases e : p % 3 = 1
      · have p2 := (Nat.prime_of_mem_primeFactors pm).two_le
        let t := s.erase p
        have hc : t.card = 3 := by simp [t, card_erase_of_mem hp, hs]
        have cap := cap_cyclo perf pm (m := 1) (k := n.factorization p+1)
          (by decide) (by simp) (by simpa) (by simpa) t
          (fun q _ _ q3 q5 qm qp _ => mem_erase.mpr ⟨qp,
            mem_erase.mpr ⟨q5, mem_erase.mpr ⟨q3,qm⟩⟩⟩)
        simpa [v, val_geom_one p2 e, hc] using cap
      · have p2 : p % 3 = 2 := by omega
        rw [zero_if_even p p2 (Nat.not_odd_iff_even.mp (absent p hp p2))]
        decide
    simp [hs] at bound
    omega
  obtain ⟨p, pm, rp, po⟩ := split
  obtain ⟨np5, np3, pn⟩ := (show p ≠ 5 ∧ p ≠ 3 ∧ p ∈ n.primeFactors by simpa [s] using pm)
  refine ⟨p, pn, np3, np5, rp, po, ?_⟩
  let t := s.erase p
  have ht : t.card = 3 := by simp [t, card_erase_of_mem pm, hs]
  have bound : (∑ q ∈ t, v q) ≤ ∑ _q ∈ t, 2 := by
    apply Finset.sum_le_sum
    intro q qt
    have ⟨qp, qs⟩ := (mem_erase.mp qt)
    obtain ⟨nq5, nq3, qn⟩ := (show q ≠ 5 ∧ q ≠ 3 ∧ q ∈ n.primeFactors by simpa [s] using qs)
    have nz := prime_residue_ne_zero qn nq3
    by_cases e : q % 3 = 1
    · have q2 := (Nat.prime_of_mem_primeFactors qn).two_le
      let u := t.erase q
      have hu : u.card = 2 := by simp [u, card_erase_of_mem qt, ht]
      have cap := cap_cyclo perf qn (m := 1) (k := n.factorization q+1)
        (by decide) (by simp) (by simpa) (by simpa) u (by
          intro r i pp r3 r5 rn rq hd
          have res := cyclo_residue pp r3 hd
          have rnp : r ≠ p := by omega
          exact mem_erase.mpr ⟨rq, mem_erase.mpr ⟨rnp,
            mem_erase.mpr ⟨r5, mem_erase.mpr ⟨r3,rn⟩⟩⟩⟩)
      simpa [v, val_geom_one q2 e, hu] using cap
    · have q2 : q % 3 = 2 := by omega
      rw [zero_if_even q q2 (exponent_even_of_special perf odd qn pn qp po)]
      decide
  simp [ht] at bound
  let k := (n.factorization p + 1)/2
  have hk : n.factorization p+1 = 2*k := by
    have := Nat.odd_iff.mp po
    dsimp [k]
    omega
  have p2 := (Nat.prime_of_mem_primeFactors pn).two_le
  have st : p^2 % 3 = 1 := by rw [Nat.pow_mod, rp]
  have cap := cap_cyclo perf pn (m := 2) (by decide) hk (by nlinarith) st t
    (fun q _ _ q3 q5 qn qp _ => mem_erase.mpr ⟨qp,
      mem_erase.mpr ⟨q5, mem_erase.mpr ⟨q3,qn⟩⟩⟩)
  rw [ht] at cap
  have hv : v p = padicValNat 3 (p+1) + padicValNat 3 k := val_neg_one_odd p2 rp po
  rw [← Finset.add_sum_erase _ _ pm] at eqv
  change v p + (∑ q ∈ t, v q) = n.factorization 3 at eqv
  apply (padicValNat_dvd_iff_le (by omega)).mpr
  omega

private theorem special_square_cap {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (rp : p % 3 = 2) (po : Odd (n.factorization p))
    (k : ℕ) (count : (n.primeFactors.filter fun r => r % 3 = 1).card ≤ k) :
    n.factorization 3 ≤ padicValNat 3 (p+1) + k*k := by
  let s := n.primeFactors.filter fun r => r % 3 = 1
  let v := fun r => padicValNat 3 (geom r (n.factorization r))
  have sub : s ⊆ n.primeFactors.erase p := by
    intro q hq
    obtain ⟨hm, hr⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨by omega,hm⟩
  have zeros (q : ℕ) (hq : q ∈ n.primeFactors.erase p) (nq : q ∉ s) : v q = 0 := by
    obtain ⟨qp, qn⟩ := mem_erase.mp hq
    by_cases eq : q = 3
    · subst q
      have h := geom_three (n.factorization 3)
      exact padicValNat.eq_zero_of_not_dvd (by omega)
    · have nz := prime_residue_ne_zero qn eq
      have n1 : q % 3 ≠ 1 := fun h => nq (mem_filter.mpr ⟨qn,h⟩)
      obtain ⟨j,hj⟩ := exponent_even_of_special perf odd qn hp qp po
      dsimp [v]
      rw [hj, ← two_mul]
      have h := geom_neg_one q (by omega) j
      exact padicValNat.eq_zero_of_not_dvd (by omega)
  have eqs : (∑ q ∈ s, v q) = ∑ q ∈ n.primeFactors.erase p, v q := sum_subset sub zeros
  have bound : (∑ q ∈ s, v q) ≤ ∑ _q ∈ s, (k-1) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨qn, qr⟩ := mem_filter.mp hq
    have q2 := (Nat.prime_of_mem_primeFactors qn).two_le
    let t := s.erase q
    have hcard : t.card ≤ k-1 := by
      rw [show t.card = s.card-1 from card_erase_of_mem hq]
      exact Nat.sub_le_sub_right count 1
    have cap := cap_cyclo perf qn (m := 1) (k := n.factorization q+1)
      (by decide) (by simp) (by simpa) (by simpa) t (by
        intro r i pp r3 _ rn rq hd
        have res := cyclo_residue pp r3 hd
        exact mem_erase.mpr ⟨rq, mem_filter.mpr ⟨rn,res⟩⟩)
    have hv : v q = padicValNat 3 (n.factorization q+1) := val_geom_one q2 qr
    rw [hv]
    exact cap.trans hcard
  have hb : (∑ q ∈ s, v q) ≤ k*(k-1) := by
    simp only [sum_const, Nat.nsmul_eq_mul] at bound
    exact bound.trans (Nat.mul_le_mul_right _ count)
  let j := (n.factorization p+1)/2
  have hj : n.factorization p+1 = 2*j := by have := Nat.odd_iff.mp po; dsimp [j]; omega
  have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have res : p^2 % 3 = 1 := by rw [Nat.pow_mod, rp]
  have cap := cap_cyclo perf hp (m := 2) (by decide) hj (by nlinarith) res s
    (fun q _ pp q3 _ qn _ dv => mem_filter.mpr ⟨qn, cyclo_residue pp q3 dv⟩)
  have hv : v p = padicValNat 3 (p+1) + padicValNat 3 j := val_neg_one_odd p2 rp po
  have he := sum_val_three perf
  change (∑ q ∈ n.primeFactors, v q) = n.factorization 3 at he
  rw [← Finset.add_sum_erase _ _ hp, ← eqs, hv] at he
  have cap' := cap.trans count
  have hk : k*(k-1)+k = k*k := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

end SixPrimeFiveOnce
namespace SixPrimeLargeThree

open Finset ArithmeticFunction SixPrimeFiveOnce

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

private theorem stepRatio {p : ℕ} (hp : 2 ≤ p) :
    primeRatio p 1 = 1 + ((p : ℚ)⁻¹) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private structure Row where
  prime : ℕ
  exp : ℕ
  fixed : Bool
  deriving DecidableEq

private def Row.lower (r : Row) : ℚ := primeRatio r.prime r.exp

private def Row.upper (r : Row) : ℚ :=
  if r.fixed then r.lower else primeLimit r.prime

private def Row.Fits (f : ℕ → ℕ) (r : Row) : Prop :=
  2 ≤ r.prime ∧ r.exp ≤ f r.prime ∧ (r.fixed = true → f r.prime = r.exp)

private def knownRatio (f : ℕ → ℕ) (rs : List Row) : ℚ :=
  (rs.map (fun r => primeRatio r.prime (f r.prime))).prod

private def tailRatio (f : ℕ → ℕ) (ps : List ℕ) : ℚ :=
  (ps.map (fun p => primeRatio p (f p))).prod

private def lower (rs : List Row) : ℚ := (rs.map Row.lower).prod

private def upper (rs : List Row) : ℚ := (rs.map Row.upper).prod

private def tailUpper (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => primeLimit p * tailUpper (p+2) k
private theorem lower_le {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : lower rs ≤ knownRatio f rs := by
  induction rs with
  | nil => simp [lower, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, he, _⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change r.lower * lower rs ≤ primeRatio r.prime (f r.prime) * knownRatio f rs
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      r.lower * lower rs ≤ r.lower * knownRatio f rs :=
        mul_le_mul_of_nonneg_left hr (primeRatio_nonneg hp)
      _ ≤ _ := mul_le_mul_of_nonneg_right (primeRatio_mono hp he) hprod

private theorem known_le_upper {f : ℕ → ℕ} {rs : List Row}
    (h : ∀ r ∈ rs, r.Fits f) : knownRatio f rs ≤ upper rs := by
  induction rs with
  | nil => simp [upper, knownRatio]
  | cons r rs ih =>
    obtain ⟨hp, _, he⟩ := h r (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change primeRatio r.prime (f r.prime) * knownRatio f rs ≤ r.upper * upper rs
    have hb : primeRatio r.prime (f r.prime) ≤ r.upper := by
      cases hf : r.fixed
      · simpa [Row.upper, hf] using (primeRatio_lt_limit (e := f r.prime) hp).le
      · simp [Row.upper, Row.lower, hf, he hf]
    have hprod : 0 ≤ knownRatio f rs := by
      apply List.prod_nonneg
      intro a ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact primeRatio_nonneg (h s (by simp [hs])).1
    calc
      _ ≤ r.upper * knownRatio f rs := mul_le_mul_of_nonneg_right hb hprod
      _ ≤ _ := mul_le_mul_of_nonneg_left hr ((primeRatio_nonneg hp).trans hb)

private structure Fraction where
  num : ℕ
  den : ℕ

private def Fraction.val (a : Fraction) : ℚ := (a.num : ℚ) / a.den

private def Fraction.mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den⟩

private theorem Fraction.val_mul (a b : Fraction) :
    (a.mul b).val = a.val * b.val := by
  simp [Fraction.val, Fraction.mul, Nat.cast_mul, div_mul_div_comm]

private theorem Fraction.less {a : Fraction} (hd : 0 < a.den)
    (h : a.num < 2*a.den) : a.val < 2 := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (div_lt_iff₀ hd').2 (by exact_mod_cast h)

private theorem Fraction.more {a : Fraction} (hd : 0 < a.den)
    (h : 2*a.den < a.num) : 2 < a.val := by
  have hd' : (0 : ℚ) < a.den := by exact_mod_cast hd
  exact (lt_div_iff₀ hd').2 (by exact_mod_cast h)

private def exactFrac (p e : ℕ) : Fraction :=
  ⟨p^(e+1)-1, p^e*(p-1)⟩

private def limitFrac (p : ℕ) : Fraction := ⟨p,p-1⟩

private theorem exactFrac_pos {p : ℕ} (h : 2 ≤ p) (e : ℕ) : 0 < (exactFrac p e).den := by
  change 0 < p^e*(p-1)
  exact Nat.mul_pos (pow_pos (by omega) e) (by omega)

private theorem exactFrac_val {p : ℕ} (h : 2 ≤ p) (e : ℕ) :
    (exactFrac p e).val = primeRatio p e := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  have hpow : 1 ≤ p^(e+1) := Nat.one_le_pow _ _ (by omega)
  unfold Fraction.val exactFrac primeRatio
  push_cast [Nat.cast_sub hpow, Nat.cast_sub (show 1 ≤ p by omega)]
  rw [pow_succ]
  field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ)-1 ≠ 0 by linarith]

private theorem limitFrac_pos {p : ℕ} (h : 2 ≤ p) : 0 < (limitFrac p).den := by
  change 0 < p-1
  omega

private theorem limitFrac_val {p : ℕ} (h : 2 ≤ p) :
    (limitFrac p).val = primeLimit p := by
  unfold Fraction.val limitFrac primeLimit
  rw [Nat.cast_sub (show 1 ≤ p by omega)]
  rfl

private def boundsFrac (hi : Bool) : List Row → Fraction
  | [] => ⟨1,1⟩
  | r :: rs =>
    (if hi && !r.fixed then limitFrac r.prime else exactFrac r.prime r.exp).mul (boundsFrac hi rs)

private theorem boundsFrac_sound {f : ℕ → ℕ} {rs : List Row}
    (fits : ∀ r ∈ rs, r.Fits f) (hi : Bool) :
    0 < (boundsFrac hi rs).den ∧ (boundsFrac hi rs).val = (if hi then upper rs else lower rs) := by
  induction rs with
  | nil => simp [boundsFrac, Fraction.val, upper, lower]
  | cons r rs ih =>
    have hp := (fits r (by simp)).1
    obtain ⟨pos, val⟩ := ih (fun s hs => fits s (by simp [hs]))
    rw [boundsFrac]
    refine ⟨?_, ?_⟩
    · apply Nat.mul_pos _ pos
      split <;> first | exact exactFrac_pos hp _ | exact limitFrac_pos hp
    · rw [Fraction.val_mul, val]
      cases hi <;> cases hr : r.fixed <;>
        simp [hr, upper, lower, Row.upper, Row.lower, exactFrac_val hp, limitFrac_val hp]

private def tailFrac (p : ℕ) : ℕ → Fraction
  | 0 => ⟨1,1⟩
  | k+1 => (limitFrac p).mul (tailFrac (p+2) k)

private theorem tailFrac_sound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < (tailFrac p k).den ∧ (tailFrac p k).val = tailUpper p k := by
  induction k generalizing p with
  | zero => simp [tailFrac, Fraction.val, tailUpper]
  | succ k ih =>
    obtain ⟨pos, val⟩ := ih (p := p+2) (by omega)
    rw [tailFrac, tailUpper]
    exact ⟨Nat.mul_pos (limitFrac_pos hp) pos, by rw [Fraction.val_mul, limitFrac_val hp, val]⟩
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

private theorem four_geom_impossible {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hd : 4 ∣ geom p (n.factorization p)) : False := by
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun r => geom r (n.factorization r)) hp)
  rw [← sigma_geom perf.2.ne', (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at hh
  have hn := Nat.odd_iff.mp odd
  omega

private theorem even_prime_exp {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hmod : p % 4 = 3) : Even (n.factorization p) := by
  by_contra he
  rw [Nat.even_iff] at he
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hfour (k : ℕ) : 4 ∣ ∑ i ∈ range (2*k), p^i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2*k+2 = (2*k+1)+1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (Dvd.dvd.mul_left (by omega : 4 ∣ 1+p) _)
  have hEq : n.factorization p + 1 = 2 * ((n.factorization p + 1) / 2) := by omega
  apply four_geom_impossible perf odd hp
  unfold geom
  rw [hEq]
  exact hfour _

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

set_option maxRecDepth 1000 in
private theorem exponent_pos_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : 0 < n.factorization p :=
  pp.factorization_pos_of_dvd perf.2.ne' pd

private theorem member_of_dvd {n p : ℕ} (perf : Nat.Perfect n)
    (pp : p.Prime) (pd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, pd, perf.2.ne'⟩

private theorem forced {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (e : n.factorization p = a) (hd : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (e.symm ▸ hd)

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


private theorem geom_mod {p m : ℕ} (hp : p % m = 1) (k : ℕ) :
    (∑ i ∈ range k, p^i) % m = k % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 m).symm

private theorem prime_ne_two {n p : ℕ} (odd : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

private theorem prime_odd {n p : ℕ} (odd : Odd n) (hp : p ∈ n.primeFactors) :
    p % 2 = 1 :=
  Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (prime_ne_two odd hp))

private theorem odd_exp_shape {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (ne : n.factorization p % 2 = 1) :
    p % 4 = 1 ∧ n.factorization p % 4 = 1 := by
  have hp2 := prime_odd odd hp
  have hp3 : p % 4 ≠ 3 := fun h => by
    have he := Nat.even_iff.mp (even_prime_exp perf odd h)
    omega
  have hp1 : p % 4 = 1 := by omega
  have hs := geom_mod hp1 (n.factorization p + 1)
  refine ⟨hp1, ?_⟩
  by_contra bad
  have hd : 4 ∣ geom p (n.factorization p) := by
    unfold geom
    omega
  exact four_geom_impossible perf odd hp hd

private theorem unique_odd_exp {n p q : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ne : p ≠ q)
    (he : n.factorization q % 2 = 1) : n.factorization p % 2 = 0 := by
  by_contra he'
  let g : ℕ → ℕ := fun r => geom r (n.factorization r)
  have ev (r : ℕ) (hm : r ∈ n.primeFactors) (hr : n.factorization r % 2 = 1) :
      2 ∣ g r := by
    have h := geom_mod (prime_odd odd hm) (n.factorization r + 1)
    change 2 ∣ ∑ i ∈ range (n.factorization r + 1), r^i
    omega
  have hq' : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨Ne.symm ne, hq⟩
  have hd := (ev q hq he).trans (Finset.dvd_prod_of_mem g hq')
  have hh := Nat.mul_dvd_mul (ev p hp (by omega)) hd
  rw [Finset.mul_prod_erase _ _ hp] at hh
  change 4 ∣ ∏ r ∈ n.primeFactors, g r at hh
  rw [show (∏ r ∈ n.primeFactors, g r) = _ from (sigma_geom perf.2.ne').symm,
    (Nat.perfect_iff_sum_divisors_eq_two_mul perf.2).mp perf] at hh
  have h := Nat.odd_iff.mp odd
  omega

private structure Context (n : ℕ) : Prop where
  perf : Nat.Perfect n
  odd : Odd n
  card : n.primeFactors.card = 6
  special : ∃ p ∈ n.primeFactors, p % 3 = 2 ∧ p % 4 = 1 ∧
    Odd (n.factorization p) ∧ 3^(n.factorization 3-9) ∣ p+1

private def keys (rs : List Row) : List ℕ := rs.map Row.prime

private structure Fits (n : ℕ) (rs : List Row) (lo : ℕ) : Prop where
  distinct : (keys rs).Nodup
  members : ∀ r ∈ rs, r.prime ∈ n.primeFactors
  exps : ∀ r ∈ rs, r.Fits n.factorization
  floor : ∀ p ∈ n.primeFactors, p ∉ keys rs → lo ≤ p

private def Closed (rs : List Row) (lo : ℕ) : Prop :=
  ∀ n, Context n → Fits n rs lo → False

private theorem key_subset {n lo : ℕ} {rs : List Row} (fit : Fits n rs lo) :
    (keys rs).toFinset ⊆ n.primeFactors := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact fit.members r hr

private theorem len_le {n lo : ℕ} {rs : List Row} (c : Context n) (fit : Fits n rs lo) :
    rs.length ≤ 6 := by
  have h := card_le_card (key_subset fit)
  rw [List.toFinset_card_of_nodup fit.distinct, c.card] at h
  simpa [keys] using h

private theorem tail_le_upper {n : ℕ} (odd : Odd n) (ps : List ℕ) {lo : ℕ}
    (hlo : 2 ≤ lo) (ho : lo % 2 = 1) (sorted : ps.Pairwise (· < ·))
    (h : ∀ p ∈ ps, p ∈ n.primeFactors ∧ lo ≤ p) :
    tailRatio n.factorization ps ≤ tailUpper lo ps.length := by
  induction ps generalizing lo with
  | nil => simp [tailRatio, tailUpper]
  | cons p ps ih =>
    obtain ⟨hp, hle⟩ := h p (by simp)
    obtain ⟨before, hs⟩ := List.pairwise_cons.mp sorted
    have hb : ∀ q ∈ ps, q ∈ n.primeFactors ∧ lo+2 ≤ q := by
      intro q hq
      obtain ⟨member, _⟩ := h q (by simp [hq])
      have := before q hq
      have := prime_odd odd hp
      have := prime_odd odd member
      exact ⟨member, by omega⟩
    have hr := ih (lo := lo+2) (by omega) (by omega) hs hb
    have hfirst := (primeRatio_lt_limit (e := n.factorization p)
      (Nat.prime_of_mem_primeFactors hp).two_le).le.trans (primeLimit_antitone hlo hle)
    have nn : 0 ≤ tailRatio n.factorization ps := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact primeRatio_nonneg (Nat.prime_of_mem_primeFactors (hb q hq).1).two_le
    exact mul_le_mul hfirst hr nn (primeLimit_nonneg hlo)

private theorem known_nonneg {n lo : ℕ} {rs : List Row} (fit : Fits n rs lo) :
    0 ≤ knownRatio n.factorization rs := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  exact primeRatio_nonneg (fit.exps r hr).1

private theorem split_ratio {n lo : ℕ} {rs : List Row} (c : Context n) (fit : Fits n rs lo) :
    knownRatio n.factorization rs *
      (∏ p ∈ n.primeFactors \ (keys rs).toFinset, primeRatio p (n.factorization p)) = 2 := by
  have hk : knownRatio n.factorization rs =
      ∏ p ∈ (keys rs).toFinset, primeRatio p (n.factorization p) := by
    simpa [knownRatio, keys, List.map_map, Function.comp_def] using
      (List.prod_toFinset (fun p => primeRatio p (n.factorization p)) fit.distinct).symm
  rw [hk, mul_comm]
  exact (Finset.prod_sdiff (key_subset fit)).trans (perfect_ratio c.perf)

private theorem rest_ge_one {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
    1 ≤ ∏ p ∈ s, primeRatio p (n.factorization p) :=
  Finset.one_le_prod fun _p hp => one_le_primeRatio (Nat.prime_of_mem_primeFactors (h hp)).two_le

private theorem close_over {rs : List Row} {lo : ℕ} (h : 2 < lower rs) : Closed rs lo := by
  intro n c f
  have hr := rest_ge_one (s := n.primeFactors \ (keys rs).toFinset) Finset.sdiff_subset
  have h' := mul_le_mul_of_nonneg_left hr (known_nonneg f)
  rw [mul_one, split_ratio c f] at h'
  exact (not_lt_of_ge ((lower_le f.exps).trans h')) h

private theorem upper_nonneg {n lo : ℕ} {rs : List Row} (f : Fits n rs lo) :
    0 ≤ upper rs := (known_nonneg f).trans (known_le_upper f.exps)

private theorem close_under {rs : List Row} {lo : ℕ} (hl : 2 ≤ lo) (ho : lo % 2 = 1)
    (h : upper rs * tailUpper lo (6-rs.length) < 2) : Closed rs lo := by
  intro n c f
  let rest := n.primeFactors \ (keys rs).toFinset
  let ps := rest.sort
  have hlen : ps.length = 6 - rs.length := by
    rw [show ps.length = rest.card by simp [ps], show rest.card = _ from
      Finset.card_sdiff_of_subset (key_subset f), c.card, List.toFinset_card_of_nodup f.distinct]
    simp [keys]
  have hh (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors ∧ lo ≤ p := by
    have hr : p ∈ rest := by simpa [ps] using hp
    obtain ⟨hm, hk⟩ := mem_sdiff.mp hr
    exact ⟨hm, f.floor p hm (fun hx => hk (List.mem_toFinset.mpr hx))⟩
  have conv : tailRatio n.factorization ps = ∏ p ∈ rest, primeRatio p (n.factorization p) := by
    simpa [ps, tailRatio] using
      (List.prod_toFinset (fun p => primeRatio p (n.factorization p))
        (Finset.sort_nodup (s := rest) (r := (· ≤ ·)))).symm
  have hu := tail_le_upper c.odd ps hl ho (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) hh
  rw [conv, hlen] at hu
  have nn := (by decide : (0 : ℚ) ≤ 1).trans
    (rest_ge_one (n := n) (s := rest) Finset.sdiff_subset)
  have h' := mul_le_mul (known_le_upper f.exps) hu nn (upper_nonneg f)
  rw [show knownRatio n.factorization rs * (∏ p ∈ rest, _) = 2 from split_ratio c f] at h'
  exact (not_lt_of_ge h') h

private theorem lower_bump {n lo cut : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    (hc : 2 ≤ cut) (hb : 2 < lower rs * primeLimit cut) : Fits n rs cut := by
  refine ⟨f.distinct, f.members, f.exps, ?_⟩
  intro p hp hn
  by_contra! lt
  have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have he : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd c.perf.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hpc : (p : ℚ) ≤ (cut : ℚ) - 1 := by
    have h' : p + 1 ≤ cut := by omega
    exact (le_sub_iff_add_le).mpr (by exact_mod_cast h')
  have hlim : primeLimit cut ≤ primeRatio p (n.factorization p) := by
    apply le_trans _ (primeRatio_mono p2 he)
    rw [stepRatio p2]
    have hc' : (2 : ℚ) ≤ cut := by exact_mod_cast hc
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast p2
    unfold primeLimit
    rw [show (cut : ℚ) / ((cut : ℚ) - 1) = 1 + ((cut : ℚ) - 1)⁻¹ by
      field_simp [show (cut : ℚ) - 1 ≠ 0 by linarith]; ring]
    exact add_le_add_right ((inv_le_inv₀ (by linarith) (by linarith)).mpr hpc) _
  let rest := n.primeFactors \ (keys rs).toFinset
  have hpr : p ∈ rest := mem_sdiff.mpr ⟨hp, fun h => hn (List.mem_toFinset.mp h)⟩
  have hprod : primeRatio p (n.factorization p) ≤
      ∏ q ∈ rest, primeRatio q (n.factorization q) := by
    rw [← Finset.mul_prod_erase _ _ hpr]
    simpa using mul_le_mul_of_nonneg_left
      (rest_ge_one (n := n) (s := rest.erase p) ((erase_subset p rest).trans sdiff_subset))
      (primeRatio_nonneg p2)
  have main := mul_le_mul (lower_le f.exps) (hlim.trans hprod)
    (primeLimit_nonneg hc) (known_nonneg f)
  rw [show knownRatio n.factorization rs * (∏ p ∈ rest, _) = 2 from split_ratio c f] at main
  exact (not_lt_of_ge main) hb



private def lowerThree (rs : List Row) : ℕ :=
  ((rs.find? fun r => r.prime == 3).map Row.exp).getD 0

private def knownOne (rs : List Row) : ℕ :=
  ((keys rs).toFinset.filter fun p => p % 3 = 1).card

private def requirement (rs : List Row) (missing : Bool) : ℕ :=
  let k := knownOne rs + (6 - rs.length - if missing then 1 else 0)
  3 ^ max (lowerThree rs-9) (lowerThree rs-k*k)

private theorem lower_three_le {n p : ℕ} {rs : List Row} (f : Fits n rs p) :
    lowerThree rs ≤ n.factorization 3 := by
  unfold lowerThree
  cases h : rs.find? (fun r => r.prime == 3) with
  | none => simp
  | some r =>
    have hr := List.mem_of_find?_eq_some h
    have he : r.prime = 3 := by simpa using List.find?_some h
    simpa [he] using (f.exps r hr).2.1

private theorem cap_req {n lo p : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    (pm : p ∈ n.primeFactors) (p3 : p % 3 = 2)
    (op : Odd (n.factorization p)) (hd : 3^(n.factorization 3-9) ∣ p+1)
    (missing : Bool) (hn : missing = true → p ∉ keys rs) :
    requirement rs missing ∣ p+1 := by
  let u := n.primeFactors
  let a := (keys rs).toFinset
  let t := u \ a
  let s := u.filter fun q => q % 3 = 1
  let k := knownOne rs + (6 - rs.length - if missing then 1 else 0)
  have htc : t.card = 6 - rs.length := by
    rw [show t.card = u.card - a.card from card_sdiff_of_subset (key_subset f),
      show u.card = 6 from c.card, show a.card = _ from List.toFinset_card_of_nodup f.distinct]
    simp [keys]
  have htc' : (if missing then (t.erase p).card else t.card) =
      6-rs.length-(if missing then 1 else 0) := by
    cases h : missing
    · simp [htc]
    · have hm : p ∈ t := mem_sdiff.mpr ⟨pm, fun hp => hn h (List.mem_toFinset.mp hp)⟩
      simp [card_erase_of_mem hm, htc]
  have dbig : s \ a ⊆ if missing then t.erase p else t := by
    intro q hq
    obtain ⟨hqs,ha⟩ := mem_sdiff.mp hq
    obtain ⟨hu,hmod⟩ := mem_filter.mp hqs
    have ht : q ∈ t := mem_sdiff.mpr ⟨hu,ha⟩
    split
    · exact mem_erase.mpr ⟨by omega,ht⟩
    · exact ht
  have ismall : s ∩ a ⊆ a.filter (fun q => q%3=1) := by
    intro q hq
    obtain ⟨hs,ha⟩ := mem_inter.mp hq
    exact mem_filter.mpr ⟨ha,(mem_filter.mp hs).2⟩
  have hc := card_le_card dbig
  have hi := card_le_card ismall
  have he := card_sdiff_add_card_inter s a
  have hc' : (s \ a).card ≤ 6-rs.length-(if missing then 1 else 0) := by
    cases missing <;> simp_all
  change (s ∩ a).card ≤ knownOne rs at hi
  have cnt : s.card ≤ k := by dsimp [k]; omega
  have val := special_square_cap c.perf c.odd pm p3 op k cnt
  have le := lower_three_le f
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hv := (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mp hd
  apply (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mpr
  change max (lowerThree rs-9) (lowerThree rs-k*k) ≤ padicValNat 3 (p+1)
  exact max_le (by omega) (by omega)

private def eligible (rs : List Row) (p : ℕ) (missing : Bool) : Bool :=
  p % 4 == 1 && (p+1) % requirement rs missing == 0

private theorem eligible_special {n lo p : ℕ} {rs : List Row} (c : Context n)
    (f : Fits n rs lo) (pm : p ∈ n.primeFactors) (p3 : p % 3 = 2) (p4 : p % 4 = 1)
    (op : Odd (n.factorization p)) (hd : 3^(n.factorization 3-9) ∣ p+1)
    (missing : Bool) (hn : missing = true → p ∉ keys rs) : eligible rs p missing = true := by
  simp [eligible, p4, Nat.mod_eq_zero_of_dvd (cap_req c f pm p3 op hd missing hn)]

private def knownSpecial (rs : List Row) : Bool :=
  rs.any fun r => eligible rs r.prime false && (!r.fixed || r.exp % 2 == 1)

private theorem unknown_special {n lo : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    (h : knownSpecial rs = false) :
    ∃ p ∈ n.primeFactors, p ∉ keys rs ∧ eligible rs p true = true := by
  obtain ⟨p, pm, p3, p4, op, hd⟩ := c.special
  have hn : p ∉ keys rs := by
    intro hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have ev := eligible_special c f pm p3 p4 op hd false (by simp)
    have good : knownSpecial rs = true := by
      apply List.any_eq_true.mpr
      refine ⟨r,hr,?_⟩
      cases eq : r.fixed
      · simp [ev]
      · have hf := (f.exps r hr).2.2 eq
        have oo : r.exp % 2 = 1 := by rw [← hf]; exact Nat.odd_iff.mp op
        simp [ev, oo]
    simp [good] at h
  exact ⟨p,pm,hn,eligible_special c f pm p3 p4 op hd true (fun _ => hn)⟩

private def nextSpecial (rs : List Row) (lo : ℕ) : ℕ :=
  let z := requirement rs true
  z * (4*((lo+2*z)/(4*z))+2)-1

private theorem special_ge_next {rs : List Row} {lo p : ℕ} (h : lo ≤ p)
    (ok : eligible rs p true = true) : nextSpecial rs lo ≤ p := by
  let z := requirement rs true
  have zpos : 0 < z := by dsimp [z, requirement]; positivity
  have zo : z % 2 = 1 := by
    dsimp [z, requirement]
    rw [Nat.pow_mod]
    simp
  have ⟨p4,div⟩ : p % 4 = 1 ∧ z ∣ p+1 := by
    simpa [eligible, Nat.dvd_iff_mod_eq_zero, z] using ok
  obtain ⟨j,hj⟩ := div
  have a : (z*j) % 4 = 2 := by rw [← hj]; omega
  rw [Nat.mul_mod] at a
  have j4 : j % 4 = 2 := by
    have zm := Nat.mod_lt z (by decide : 0 < 4)
    have jm := Nat.mod_lt j (by decide : 0 < 4)
    have zz : z%4%2 = 1 := by rw [Nat.mod_mod_of_dvd z (by decide : 2 ∣ 4), zo]
    interval_cases (z%4) <;> interval_cases (j%4) <;>
      first | decide | (norm_num at a; done) | (norm_num at zz; done)
  let k := j/4
  have he : j = 4*k+2 := by dsimp [k]; omega
  have eq : z*j = (4*z)*k + 2*z := by rw [he]; ring
  have hb : lo+2*z < (k+1)*(4*z) := by
    rw [Nat.add_mul, one_mul, mul_comm k]
    omega
  have hc : (lo+2*z)/(4*z) ≤ k := by
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hb)
  have hd := Nat.mul_le_mul_left z (show 4*((lo+2*z)/(4*z))+2 ≤ j by omega)
  change z * (4*((lo+2*z)/(4*z))+2)-1 ≤ p
  omega

private theorem raise_special {n p : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs p)
    (hlen : rs.length = 5) (h : knownSpecial rs = false) : Fits n rs (nextSpecial rs p) := by
  obtain ⟨q,qm,qn,qe⟩ := unknown_special c f h
  let t := n.primeFactors \ (keys rs).toFinset
  have hc : t.card = 1 := by
    rw [show t.card = _ from card_sdiff_of_subset (key_subset f), c.card,
      List.toFinset_card_of_nodup f.distinct]
    simp [keys, hlen]
  have qin : q ∈ t := mem_sdiff.mpr ⟨qm, fun h => qn (List.mem_toFinset.mp h)⟩
  refine ⟨f.distinct, f.members, f.exps, ?_⟩
  intro r rm rn
  have rin : r ∈ t := mem_sdiff.mpr ⟨rm, fun h => rn (List.mem_toFinset.mp h)⟩
  obtain ⟨s,hs⟩ := card_eq_one.mp hc
  have eq : r = q := by rw [hs] at rin qin; simpa using (mem_singleton.mp rin).trans (mem_singleton.mp qin).symm
  exact eq ▸ special_ge_next (f.floor q qm qn) qe

private theorem no_special_closed {rs : List Row} {p : ℕ} (hlen : rs.length = 6)
    (h : knownSpecial rs = false) : Closed rs p := by
  intro n c f
  obtain ⟨q,qm,qn,_⟩ := unknown_special c f h
  let t := n.primeFactors \ (keys rs).toFinset
  have hc : t.card = 0 := by
    rw [show t.card = _ from card_sdiff_of_subset (key_subset f), c.card,
      List.toFinset_card_of_nodup f.distinct]
    simp [keys, hlen]
  have qin : q ∈ t := mem_sdiff.mpr ⟨qm, fun h => qn (List.mem_toFinset.mp h)⟩
  rw [card_eq_zero.mp hc] at qin
  simp at qin

private theorem close_under_special {rs : List Row} {lo : ℕ}
    (hl : 2 ≤ lo) (ho : lo % 2 = 1) (hc : 2 ≤ nextSpecial rs lo)
    (hs : knownSpecial rs = false)
    (bound : upper rs * (tailUpper lo (5-rs.length) * primeLimit (nextSpecial rs lo)) < 2) :
    Closed rs lo := by
  intro n c f
  obtain ⟨q,qm,qn,qe⟩ := unknown_special c f hs
  let other := n.primeFactors \ (keys rs).toFinset
  have oq : q ∈ other := mem_sdiff.mpr ⟨qm, fun h => qn (List.mem_toFinset.mp h)⟩
  let rest := other.erase q
  let ps := rest.sort
  have hlen : ps.length = 5 - rs.length := by
    have ho : other.card = 6-rs.length := by
      rw [show other.card = _ from card_sdiff_of_subset (key_subset f), c.card,
        List.toFinset_card_of_nodup f.distinct]
      simp [keys]
    rw [show ps.length = rest.card by simp [ps],
      show rest.card = other.card-1 from card_erase_of_mem oq, ho]
    omega
  have hh (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors ∧ lo ≤ p := by
    have hr : p ∈ rest := by simpa [ps] using hp
    obtain ⟨hm, hk⟩ := mem_sdiff.mp (mem_of_mem_erase hr)
    exact ⟨hm, f.floor p hm (fun hx => hk (List.mem_toFinset.mpr hx))⟩
  have conv : tailRatio n.factorization ps = ∏ p ∈ rest, primeRatio p (n.factorization p) := by
    simpa [ps, tailRatio] using
      (List.prod_toFinset (fun p => primeRatio p (n.factorization p))
        (Finset.sort_nodup (s := rest) (r := (· ≤ ·)))).symm
  have hu := tail_le_upper c.odd ps hl ho (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) hh
  rw [conv, hlen] at hu
  have qlow := special_ge_next (f.floor q qm qn) qe
  have qp := (Nat.prime_of_mem_primeFactors qm).two_le
  have hq := (primeRatio_lt_limit (e := n.factorization q) qp).le.trans (primeLimit_antitone hc qlow)
  have nonneg := (by decide : (0 : ℚ) ≤ 1).trans
    (rest_ge_one (n := n) (s := rest) ((erase_subset _ _).trans sdiff_subset))
  have ub := mul_le_mul hu hq (primeRatio_nonneg qp) (nonneg.trans hu)
  rw [mul_comm, show primeRatio q (n.factorization q) *
      (∏ p ∈ rest, primeRatio p (n.factorization p)) =
      ∏ p ∈ other, primeRatio p (n.factorization p) from
        Finset.mul_prod_erase other (fun p => primeRatio p (n.factorization p)) oq] at ub
  have hp := mul_le_mul (known_le_upper f.exps) ub
    ((by decide : (0 : ℚ) ≤ 1).trans (rest_ge_one (n := n) (s := other) sdiff_subset))
    (upper_nonneg f)
  rw [show knownRatio n.factorization rs * (∏ p ∈ other, _) = 2 from split_ratio c f] at hp
  exact (not_lt_of_ge hp) bound
private def Row.oddFixed (r : Row) : Bool := r.fixed && r.exp % 2 == 1

private def allowsOdd (rs : List Row) (p : ℕ) : Bool :=
  eligible rs p (decide (p ∉ keys rs)) && !rs.any Row.oddFixed

private def minExp (rs : List Row) (p : ℕ) : ℕ := if allowsOdd rs p then 1 else 2

private theorem same_key {rs : List Row} (h : (keys rs).Nodup) {r t : Row}
    (hr : r ∈ rs) (ht : t ∈ rs) (eq : r.prime = t.prime) : r = t := by
  exact List.inj_on_of_nodup_map h hr ht eq

private theorem even_when_blocked {n lo p : ℕ} {rs : List Row} (c : Context n)
    (f : Fits n rs lo) (hp : p ∈ n.primeFactors)
    (hn : ∀ r ∈ rs, r.prime = p → r.fixed = false)
    (h : allowsOdd rs p = false) : n.factorization p % 2 = 0 := by
  by_contra ne
  have odd : n.factorization p % 2 = 1 := by omega
  obtain ⟨q,qm,q3,q4,qo,dv⟩ := c.special
  have eq : p = q := by
    by_contra ne
    have ev := unique_odd_exp c.perf c.odd hp qm ne (Nat.odd_iff.mp qo)
    omega
  subst q
  have yes := eligible_special c f hp q3 q4 qo dv (decide (p ∉ keys rs)) (by simp)
  unfold allowsOdd at h
  rw [yes] at h
  simp at h
  obtain ⟨r, hr, hfix, he⟩ : ∃ r ∈ rs, r.fixed = true ∧ r.exp % 2 = 1 := by
    simpa [List.any_eq_true, Row.oddFixed, Bool.and_eq_true] using h
  have diff : p ≠ r.prime := fun h => by have bad := hn r hr h.symm; simp [hfix] at bad
  have hef := (f.exps r hr).2.2 hfix
  have even := unique_odd_exp c.perf c.odd hp (f.members r hr) diff (by rwa [hef])
  omega

private theorem add_fit {n lo p : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    (hp : p ∈ n.primeFactors) (fresh : p ∉ keys rs) :
    Fits n (⟨p,minExp rs p,false⟩ :: rs) lo := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pos := pp.factorization_pos_of_dvd c.perf.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hmin : minExp rs p ≤ n.factorization p := by
    unfold minExp
    split
    · omega
    next h =>
      have he := even_when_blocked c f hp (fun r hr eq => False.elim
        (fresh (List.mem_map.mpr ⟨r, hr, eq⟩))) (by simpa using h)
      omega
  refine ⟨List.nodup_cons.mpr ⟨fresh, f.distinct⟩, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp
    · exact f.members r hr
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨pp.two_le, hmin, by simp⟩
    · exact f.exps r hr
  · intro q hq hn
    exact f.floor q hq (fun hk => hn (List.mem_cons_of_mem _ hk))

private def changeRow (rs : List Row) (i e : ℕ) (fixed : Bool) : List Row :=
  rs.modify i (fun r => {r with exp := e, fixed := fixed})

private theorem modify_fit {n lo : ℕ} {rs : List Row} (f : Fits n rs lo)
    {i e : ℕ} {fixed : Bool} (hi : i < rs.length)
    (new : ({rs[i] with exp := e, fixed := fixed} : Row).Fits n.factorization) :
    Fits n (changeRow rs i e fixed) lo := by
  have hkeys : keys (changeRow rs i e fixed) = keys rs := by
    unfold keys changeRow
    clear f hi new
    induction rs generalizing i with
    | nil => simp
    | cons r rs ih => cases i <;> simp [List.modify_succ_cons, ih]
  refine ⟨hkeys ▸ f.distinct, ?_, ?_, ?_⟩
  · intro r hr
    have hm : r.prime ∈ keys (changeRow rs i e fixed) := List.mem_map.mpr ⟨r,hr,rfl⟩
    rw [hkeys] at hm
    exact key_subset f (List.mem_toFinset.mpr hm)
  · intro r hr
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hr
    subst r
    have hj' : j < rs.length := by simpa [changeRow] using hj
    by_cases he : j = i
    · subst j
      simpa [changeRow, List.getElem_modify] using new
    · simpa [changeRow, List.getElem_modify, he, Ne.symm he] using
        f.exps rs[j] (List.getElem_mem hj')
  · intro p hp hn
    exact f.floor p hp (by rwa [hkeys] at hn)

private def nextExp (rs : List Row) (r : Row) : ℕ :=
  if r.exp % 2 = 1 ∨ (allowsOdd rs r.prime = true ∧ r.exp % 4 = 0) then r.exp+1 else r.exp+2

private theorem split_fit {n lo : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    {i : ℕ} (hi : i < rs.length) (hf : rs[i].fixed = false) :
    Fits n (changeRow rs i rs[i].exp true) lo ∨
      Fits n (changeRow rs i (nextExp rs rs[i]) false) lo := by
  let r := rs[i]
  have hr : r ∈ rs := List.getElem_mem hi
  obtain ⟨p2, hlo, _⟩ := f.exps r hr
  by_cases eq : n.factorization r.prime = r.exp
  · exact Or.inl (modify_fit f hi ⟨p2, hlo, fun _ => eq⟩)
  · refine Or.inr (modify_fit f hi (e := nextExp rs rs[i]) (fixed := false) ⟨p2, ?_, by simp⟩)
    unfold nextExp
    split
    · change r.exp + 1 ≤ n.factorization r.prime
      omega
    next h =>
      change ¬ (r.exp % 2 = 1 ∨ (allowsOdd rs r.prime = true ∧ r.exp % 4 = 0)) at h
      have he : r.exp % 2 = 0 := by
        by_contra! ne
        exact h (Or.inl (by omega))
      change r.exp + 2 ≤ n.factorization r.prime
      by_contra! hl
      have odd : n.factorization r.prime % 2 = 1 := by omega
      have ho := (odd_exp_shape c.perf c.odd (f.members r hr) odd).2
      have hmod : r.exp % 4 = 0 := by omega
      have blocked : allowsOdd rs r.prime = false := by
        cases hh : allowsOdd rs r.prime
        · rfl
        · exact (h (Or.inr ⟨hh, hmod⟩)).elim
      have same : ∀ t ∈ rs, t.prime = r.prime → t.fixed = false := by
        intro t ht eq
        simpa [same_key f.distinct ht hr eq] using hf
      have even := even_when_blocked c f (f.members r hr) same blocked
      omega

private def Gap (rs : List Row) : ℕ → List ℕ → Bool
  | _, [] => true
  | p, d::ds =>
      (decide (p ∈ keys rs ∨ (2 ≤ d ∧ d < p ∧ d ∣ p))) && Gap rs (p+2) ds

private theorem gap_fit {n : ℕ} {rs : List Row} {lo : ℕ} {ds : List ℕ}
    (c : Context n) (f : Fits n rs lo) (ho : lo % 2 = 1)
    (v : Gap rs lo ds = true) : Fits n rs (lo + 2*ds.length) := by
  induction ds generalizing lo with
  | nil => simpa using f
  | cons d ds ih =>
    simp only [Gap, Bool.and_eq_true, decide_eq_true_eq] at v
    have higher : Fits n rs (lo+2) := by
      refine ⟨f.distinct, f.members, f.exps, ?_⟩
      intro p hp hn
      have h := f.floor p hp hn
      have odd := prime_odd c.odd hp
      have ne : p ≠ lo := by
        rintro rfl
        obtain ⟨hd, hx, dv⟩ := v.1.resolve_left hn
        have eq := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hp)).mp dv
        omega
      omega
    have out := ih higher (by omega) v.2
    convert out using 1
    simp [List.length_cons]
    omega

private theorem prime_split {n lo : ℕ} {rs : List Row} (c : Context n)
    (f : Fits n rs lo) (ho : lo % 2 = 1) (fresh : lo ∉ keys rs) :
    Fits n (⟨lo,minExp rs lo,false⟩ :: rs) (lo+2) ∨ Fits n rs (lo+2) := by
  by_cases hm : lo ∈ n.primeFactors
  · have fn := add_fit c f hm fresh
    refine Or.inl ⟨fn.distinct, fn.members, fn.exps, ?_⟩
    intro p hp hn
    have hl := fn.floor p hp hn
    have odd := prime_odd c.odd hp
    have hne : p ≠ lo := fun h => hn (by simp [keys, h])
    omega
  · refine Or.inr ⟨f.distinct, f.members, f.exps, ?_⟩
    intro p hp hn
    have hl := f.floor p hp hn
    have odd := prime_odd c.odd hp
    have hne : p ≠ lo := fun h => hm (h ▸ hp)
    omega

private def geomFast (p e : ℕ) : ℕ := (p^(e+1)-1)/(p-1)

private theorem geomFast_eq {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : geomFast p e = geom p e := by
  have hh : geom p e * (p-1) = p^(e+1)-1 := by
    unfold geom
    exact geom_sum_mul_of_one_le (by omega) (e+1)
  rw [geomFast, ← hh, Nat.mul_div_cancel _ (by omega)]

private def badExp (rs : List Row) (i : ℕ) : Bool :=
  if h : i < rs.length then
    let r := rs[i]
    r.fixed && r.exp % 2 == 1 &&
      (!eligible rs r.prime false || r.exp % 4 != 1 ||
        rs.any (fun s => s.prime != r.prime && s.oddFixed))
  else false

private theorem bad_exp_closed {rs : List Row} {lo i : ℕ} (v : badExp rs i = true) :
    Closed rs lo := by
  intro n c f
  unfold badExp at v
  split at v
  next hi =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
      List.any_eq_true, Row.oddFixed, Bool.not_eq_true'] at v
    let r := rs[i]
    change (r.fixed = true ∧ r.exp % 2 = 1) ∧ _ at v
    have hr : r ∈ rs := List.getElem_mem hi
    have eq := (f.exps r hr).2.2 v.1.1
    have odd : n.factorization r.prime % 2 = 1 := by rw [eq]; exact v.1.2
    obtain ⟨_, emod⟩ := odd_exp_shape c.perf c.odd (f.members r hr) odd
    rcases v.2 with (bad | bad) | ⟨s, hs, diff, hf, he⟩
    · obtain ⟨p,pm,p3,p4,op,dv⟩ := c.special
      have eq : r.prime = p := by
        by_contra hn
        have ev := unique_odd_exp c.perf c.odd (f.members r hr) pm hn (Nat.odd_iff.mp op)
        omega
      rw [eq] at bad
      have ok := eligible_special c f pm p3 p4 op dv false (by simp)
      simp [ok] at bad
    · exact bad (eq ▸ emod)
    · have even := unique_odd_exp c.perf c.odd (f.members r hr) (f.members s hs)
        (Ne.symm diff) (by rwa [(f.exps s hs).2.2 hf])
      omega
  next _ => simp at v

private inductive Tree where
  | above
  | under
  | underSpecial
  | card
  | noSpecial
  | raiseSpecial (later : Tree)
  | parity (i : ℕ)
  | exp (i : ℕ) (same higher : Tree)
  | prime (hit miss : Tree)
  | raise (p : ℕ) (later : Tree)
  | gap (ds : List ℕ) (later : Tree)
  | force (i q : ℕ) (later : Tree)
  | excluded (i q : ℕ)
  | use (i : ℕ)

private abbrev State := List Row × ℕ

private def forceTest (primes : List ℕ) (r : Row) (q : ℕ) : Bool :=
  decide (r.fixed = true ∧ q ∈ primes ∧ q ≠ 2 ∧ q ∣ geomFast r.prime r.exp)

private theorem forcedMember {n lo : ℕ} {rs : List Row} (c : Context n) (f : Fits n rs lo)
    {r : Row} {q : ℕ} {primes : List ℕ} (checked : ∀ k ∈ primes, Nat.Prime k)
    (hr : r ∈ rs) (v : forceTest primes r q = true) : q ∈ n.primeFactors := by
  obtain ⟨fixed, pm, ne, dv⟩ := of_decide_eq_true v
  have pp := checked q pm
  have hfit := f.exps r hr
  rw [geomFast_eq hfit.1, ← hfit.2.2 fixed] at dv
  exact member_of_dvd c.perf pp (factor_from_geom c.perf (f.members r hr) pp ne dv)

private def check (hyp : List State) (primes : List ℕ) : Tree → List Row → ℕ → Bool
  | .above, rs, _ =>
      let b := boundsFrac false rs
      decide (2*b.den < b.num)
  | .under, rs, p =>
      let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
      decide (2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den)
  | .underSpecial, rs, p =>
      let q := nextSpecial rs p
      let b := (boundsFrac true rs).mul ((tailFrac p (5-rs.length)).mul (limitFrac q))
      !knownSpecial rs && decide (2 ≤ p ∧ p % 2 = 1 ∧ 2 ≤ q ∧ b.num < 2*b.den)
  | .noSpecial, rs, _ => !knownSpecial rs && decide (rs.length = 6)
  | .raiseSpecial later, rs, p =>
      !knownSpecial rs && decide (rs.length = 5) && check hyp primes later rs (nextSpecial rs p)
  | .card, rs, _ => decide (6 < rs.length)
  | .parity i, rs, _ => badExp rs i
  | .exp i same higher, rs, p =>
      if h : i < rs.length then
        let r := rs[i]
        !r.fixed && check hyp primes same (changeRow rs i r.exp true) p &&
          check hyp primes higher (changeRow rs i (nextExp rs r) false) p
      else false
  | .prime hit miss, rs, p =>
      decide (p % 2 = 1 ∧ p ∉ keys rs) &&
        check hyp primes hit (⟨p,minExp rs p,false⟩ :: rs) (p+2) && check hyp primes miss rs (p+2)
  | .raise q later, rs, _ =>
      let b := (boundsFrac false rs).mul (limitFrac q)
      decide (2 ≤ q ∧ 2*b.den < b.num) && check hyp primes later rs q
  | .gap ds later, rs, p =>
      decide (p % 2 = 1) && Gap rs p ds && check hyp primes later rs (p+2*ds.length)
  | .force i q later, rs, p =>
      if h : i < rs.length then
        forceTest primes rs[i] q && decide (q ∉ keys rs) &&
          check hyp primes later (⟨q,minExp rs q,false⟩ :: rs) p
      else false
  | .excluded i q, rs, p =>
      if h : i < rs.length then
        forceTest primes rs[i] q && decide (q < p ∧ q ∉ keys rs)
      else false
  | .use i, rs, p => decide (hyp[i]? = some (rs,p))

private theorem check_sound {hyp : List State} {primes : List ℕ}
    (assumptions : ∀ s ∈ hyp, Closed s.1 s.2) (checked : ∀ q ∈ primes, Nat.Prime q)
    {tree : Tree} {rs : List Row} {p : ℕ} (verified : check hyp primes tree rs p = true) :
    Closed rs p := by
  induction tree generalizing rs p with
  | above =>
    intro n c f
    obtain ⟨pos, val⟩ := boundsFrac_sound f.exps false
    have h := Fraction.more pos (of_decide_eq_true verified)
    rw [val] at h
    exact close_over h n c f
  | under =>
    intro n c f
    let b := (boundsFrac true rs).mul (tailFrac p (6-rs.length))
    obtain ⟨hl, ho, h⟩ : 2 ≤ p ∧ p % 2 = 1 ∧ b.num < 2*b.den :=
      of_decide_eq_true verified
    obtain ⟨pos1, val1⟩ := boundsFrac_sound f.exps true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (6-rs.length)
    have h1 := Fraction.less (Nat.mul_pos pos1 pos2) h
    rw [Fraction.val_mul, val1, val2] at h1
    exact close_under hl ho h1 n c f
  | underSpecial =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at verified
    obtain ⟨hk, hl, ho, hq, h⟩ := verified
    intro n c f
    obtain ⟨pos1, val1⟩ := boundsFrac_sound f.exps true
    obtain ⟨pos2, val2⟩ := tailFrac_sound hl (5-rs.length)
    have h1 := Fraction.less (Nat.mul_pos pos1 (Nat.mul_pos pos2 (limitFrac_pos hq))) h
    rw [Fraction.val_mul, Fraction.val_mul, val1, val2, limitFrac_val hq] at h1
    exact close_under_special hl ho hq hk h1 n c f
  | noSpecial =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at verified
    exact no_special_closed verified.2 verified.1
  | raiseSpecial later ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at verified
    exact fun n c f => ih verified.2 n c (raise_special c f verified.1.2 verified.1.1)
  | card => exact fun n c f => (not_lt_of_ge (len_le c f)) (of_decide_eq_true verified)
  | parity => exact bad_exp_closed verified
  | exp i same higher ihs ihh =>
    simp only [check] at verified
    split at verified
    next hi =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at verified
      intro n c f
      rcases split_fit c f hi verified.1.1 with a | b
      · exact ihs verified.1.2 n c a
      · exact ihh verified.2 n c b
    next _ => simp at verified
  | prime hit miss ihh ihm =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    intro n c f
    rcases prime_split c f verified.1.1.1 verified.1.1.2 with a | b
    · exact ihh verified.1.2 n c a
    · exact ihm verified.2 n c b
  | raise q later ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨⟨hq, hb⟩, hv⟩ := verified
    intro n c f
    obtain ⟨pos, val⟩ := boundsFrac_sound f.exps false
    have h := Fraction.more (Nat.mul_pos pos (limitFrac_pos hq)) hb
    rw [Fraction.val_mul, val, limitFrac_val hq] at h
    exact ih hv n c (lower_bump c f hq h)
  | gap ds later ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at verified
    exact fun n c f => ih verified.2 n c (gap_fit c f verified.1.1 verified.1.2)
  | force i q later ih =>
    simp only [check] at verified
    split at verified
    next hi =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at verified
      intro n c f
      have hq := forcedMember c f checked (List.getElem_mem hi) verified.1.1
      exact ih verified.2 n c (add_fit c f hq verified.1.2)
    next _ => simp at verified
  | excluded i q =>
    simp only [check] at verified
    split at verified
    next hi =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at verified
      intro n c f
      have hq := forcedMember c f checked (List.getElem_mem hi) verified.1
      exact (not_lt_of_ge (f.floor q hq verified.2.2)) verified.2.1
    next _ => simp at verified
  | use i => exact assumptions _ (List.mem_of_getElem? (of_decide_eq_true verified))
private theorem certPrime7 : Nat.Prime 7 := by norm_num

private theorem certPrime11 : Nat.Prime 11 := by norm_num

private theorem certPrime13 : Nat.Prime 13 := by norm_num

private theorem certPrime19 : Nat.Prime 19 := by norm_num

private theorem certPrime31 : Nat.Prime 31 := by norm_num

private theorem certPrime61 : Nat.Prime 61 := by norm_num

private theorem certPrime127 : Nat.Prime 127 := by norm_num

private theorem certPrime151 : Nat.Prime 151 := by norm_num

private theorem certPrime181 : Nat.Prime 181 := by norm_num

private theorem certPrime307 : Nat.Prime 307 := by norm_num

private theorem certPrime331 : Nat.Prime 331 := by norm_num

private theorem certPrime701 : Nat.Prime 701 := by norm_num

private theorem certPrime3169 : Nat.Prime 3169 := by norm_num

private theorem certPrime3571 : Nat.Prime 3571 := by norm_num

private theorem certPrime5419 : Nat.Prime 5419 := by norm_num

private theorem certPrime10303 : Nat.Prime 10303 := by norm_num

private theorem certPrime19531 : Nat.Prime 19531 := by norm_num

private theorem certPrime88741 : Nat.Prime 88741 := by norm_num

private def s0 : State := ([⟨1153,2,false⟩,⟨307,2,false⟩,⟨17,2,true⟩,⟨3,14,false⟩,⟨5,6,false⟩],23973893)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_0 : Closed s0.1 s0.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [17,5,3,739,7,3,5,2003,3,13] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))
  decide +kernel

private def s1 : State := ([⟨1163,2,false⟩,⟨307,2,false⟩,⟨17,2,true⟩,⟨3,14,false⟩,⟨5,6,false⟩],1165)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_1 : Closed s1.1 s1.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 133229 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))))
  decide +kernel

private def s2 : State := ([⟨307,2,false⟩,⟨17,2,true⟩,⟨3,14,false⟩,⟨5,6,false⟩],1165)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_2 : Closed s2.1 s2.2 := by
  apply check_sound (hyp := []) (primes := [19,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime19531)
    (tree := .gap [5,3,7] (.prime (.raise 74709 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 911495 (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1651315 (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.underSpecial)))))))))))))))) (.gap [3,5,11,3] (.prime (.underSpecial) (.underSpecial)))))
  decide +kernel

private def s3 : State := ([⟨65407,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],2037544793)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_3 : Closed s3.1 s3.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [11621,5,3,47,311,3,5,5399,3,101,479,3,7,19,3,37,5,3,73,7,3,5,44207,3] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [313,17,3,5] (.raiseSpecial (.gap [31,13313,3,97,5,3,11,193,3,5,39511,3] (.raiseSpecial (.gap [5,37,3,53,11,3,7,23,3,4327,5,3,19,7,3,5,643,3,71,13,3,73,41,3] (.raiseSpecial (.gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [11,1013,3,7,17,3,31,5,3,71,7,3,5,541,3,13,47,3] (.raiseSpecial (.gap [13,43,3,5,23,3,659,107,3,11,15761,3,7,5,3,1433,19,3,5,7,3,59] (.raiseSpecial (.gap [7,11887,3,23,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [61,5,3,11,7,3,5,13,3,47] (.raiseSpecial (.gap [23,11,3,2819,29,3,7,5,3,109,2677,3,5,7,3,19,31,3,13,47,3] (.raiseSpecial (.gap [17,7,3,5,61,3] (.raiseSpecial (.exp 4 (.exp 3 (.exp 2 (.under) (.above)) (.above)) (.above))))))))))))))))))))))))))))
  decide +kernel

private def s4 : State := ([⟨65419,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,true⟩],373071581)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_4 : Closed s4.1 s4.2 := by
  apply check_sound (hyp := []) (primes := [19])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19)
    (tree := .exp 3 (.exp 2 (.under) (.raise 1060973605 (.raiseSpecial (.exp 2 (.excluded 2 19) (.raise 1070518101 (.underSpecial)))))) (.above))
  decide +kernel

private def s5 : State := ([⟨65423,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],430467209)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_5 : Closed s5.1 s5.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [31,19,3,5,17,3,2339,709,3] (.raiseSpecial (.exp 4 (.exp 3 (.under) (.above)) (.above))))
  decide +kernel

private def s6 : State := ([⟨65437,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],131996257)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_6 : Closed s6.1 s6.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.exp 4 (.exp 3 (.under) (.raise 1443335539 (.raiseSpecial (.gap [41,29,3,89,7,3,13147,5,3,11,47,3,5] (.raiseSpecial (.gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [5,311,3,37,929,3,11,127,3,53,5,3,7,67,3,5,33377,3] (.raiseSpecial (.exp 2 (.exp 3 (.under) (.above)) (.above))))))))))) (.above)))))))))))
  decide +kernel

private def s7 : State := ([⟨65447,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,18,false⟩,⟨5,10,true⟩],2324522933)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_7 : Closed s7.1 s7.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [271] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 2 (.under) (.exp 3 (.under) (.above)))))))))
  decide +kernel

private def s8 : State := ([⟨65449,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],373071581)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_8 : Closed s8.1 s8.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .exp 4 (.exp 3 (.under) (.raiseSpecial (.gap [17,11,3,7,5,3,13,197,3,5,7,3,11,15937,3,1447,797,3,37,5,3] (.raiseSpecial (.gap [7,13,3,5] (.raiseSpecial (.gap [41,29,3,89,7,3,13147,5,3,11,47,3,5] (.raiseSpecial (.gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [5,311,3,37,929,3,11,127,3,53,5,3,7,67,3,5,33377,3] (.raiseSpecial (.exp 2 (.under) (.exp 3 (.under) (.underSpecial))))))))))))))) (.above))
  decide +kernel

private def s9 : State := ([⟨65479,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],258280325)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_9 : Closed s9.1 s9.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.exp 4 (.under) (.above))))))
  decide +kernel

private def s10 : State := ([⟨65497,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],200884697)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_10 : Closed s10.1 s10.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [13,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.exp 4 (.under) (.raise 522277603 (.raiseSpecial (.gap [5,13,3,59,31,3] (.raiseSpecial (.exp 3 (.exp 2 (.exp 4 (.under) (.raise 886321655 (.raiseSpecial (.gap [7,5,3,73,3391,3,5,7,3] (.underSpecial))))) (.above)) (.above)))))))))))))
  decide +kernel

private def s11 : State := ([⟨65519,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],258280325)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_11 : Closed s11.1 s11.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5] (.raiseSpecial (.gap [31,19,3,5,17,3,2339,709,3] (.raiseSpecial (.exp 4 (.under) (.exp 3 (.under) (.raise 6317515601 (.raiseSpecial (.exp 2 (.exp 3 (.exp 4 (.under) (.above)) (.above)) (.above))))))))))
  decide +kernel

private def s12 : State := ([⟨65521,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],86093443)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_12 : Closed s12.1 s12.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.exp 4 (.under) (.exp 3 (.under) (.raise 1602086745 (.raiseSpecial (.gap [41,29,3,89,7,3,13147,5,3,11,47,3,5] (.raiseSpecial (.gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [5,311,3,37,929,3,11,127,3,53,5,3,7,67,3,5,33377,3] (.raiseSpecial (.exp 2 (.exp 3 (.exp 4 (.under) (.above)) (.above)) (.above)))))))))))))))))))))
  decide +kernel

private def s13 : State := ([⟨65537,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],32368469)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_13 : Closed s13.1 s13.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [7] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [31,19,3,5,17,3,2339,709,3] (.raiseSpecial (.exp 4 (.under) (.exp 3 (.under) (.raiseSpecial (.gap [17,11,3,7,5,3,13,197,3,5,7,3,11,15937,3,1447,797,3,37,5,3] (.raiseSpecial (.gap [167,5,3,43,13,3,5,19,3,163] (.raiseSpecial (.gap [271] (.underSpecial))))))))))))))))
  decide +kernel

private def s14 : State := ([⟨65539,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],373071581)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_14 : Closed s14.1 s14.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .exp 4 (.under) (.exp 3 (.under) (.raiseSpecial (.gap [17,11,3,7,5,3,13,197,3,5,7,3,11,15937,3,1447,797,3,37,5,3] (.raiseSpecial (.gap [7,13,3,5] (.underSpecial)))))))
  decide +kernel

private def s15 : State := ([⟨65551,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],258280325)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_15 : Closed s15.1 s15.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5] (.underSpecial))
  decide +kernel

private def s16 : State := ([⟨65557,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],143489069)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_16 : Closed s16.1 s16.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.underSpecial))))
  decide +kernel

private def s17 : State := ([⟨65563,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],86093441)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_17 : Closed s17.1 s17.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.underSpecial))))
  decide +kernel

private def s18 : State := ([⟨65579,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],86093441)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_18 : Closed s18.1 s18.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7] (.underSpecial))
  decide +kernel

private def s19 : State := ([⟨65581,2,false⟩,⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],65583)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_19 : Closed s19.1 s19.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 24312101 (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [7] (.underSpecial))))))
  decide +kernel

private def s20 : State := ([⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],65583)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_20 : Closed s20.1 s20.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,5] (.prime (.raise 23514615 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3,107,11,3,7] (.prime (.raise 22067311 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3,17,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 20202951 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3,211,137,3,29] (.prime (.raise 19126189 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,41,3,5] (.prime (.raise 17710923 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [11,3,13,5,3,97,17,3,5] (.prime (.raise 15767753 (.raiseSpecial (.gap [23,5,3,17] (.underSpecial)))) (.gap [3,7,19,3] (.underSpecial))))))))))))))))))))))
  decide +kernel

private def s21 : State := ([⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],65539)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_21 : Closed s21.1 s21.2 := by
  apply check_sound (hyp := [s14,s15,s16,s17,s18,s19,s20]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_14
    · exact manyThree_15
    · exact manyThree_16
    · exact manyThree_17
    · exact manyThree_18
    · exact manyThree_19
    · exact manyThree_20)
    (by simp)
    (tree := .prime (.raise 31887855 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.use 0))))))))))))) (.gap [3] (.prime (.raise 30968287 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [31,19,3,5,17,3,2339,709,3] (.raiseSpecial (.exp 4 (.under) (.exp 3 (.under) (.underSpecial))))))))))) (.gap [5,3,11] (.prime (.raise 29279879 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.use 1))))))))) (.gap [3,5] (.prime (.raise 28129883 (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [7] (.raiseSpecial (.use 2))))))) (.gap [3,53] (.prime (.raise 27066993 (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.use 3))))) (.gap [3,173,7,3,23,5,3] (.prime (.raise 24590121 (.raiseSpecial (.use 4))) (.prime (.use 5) (.use 6)))))))))))))
  decide +kernel

private def s22 : State := ([⟨257,4,false⟩,⟨17,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],65447)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_22 : Closed s22.1 s22.2 := by
  apply check_sound (hyp := [s7,s8,s9,s10,s11,s12,s13,s21]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_7
    · exact manyThree_8
    · exact manyThree_9
    · exact manyThree_10
    · exact manyThree_11
    · exact manyThree_12
    · exact manyThree_13
    · exact manyThree_21)
    (by simp)
    (tree := .prime (.raise 100897909 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [31,19,3,5,17,3,2339,709,3] (.raiseSpecial (.exp 4 (.exp 3 (.under) (.raiseSpecial (.gap [17,11,3,7,5,3,13,197,3,5,7,3,11,15937,3,1447,797,3,37,5,3] (.raiseSpecial (.use 0))))) (.above)))))))) (.prime (.raise 96358333 (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.use 1))))))))))) (.gap [3,29,5,3,67,11,3,5,17,3,7,233,3,41] (.prime (.raise 57542931 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [13,17,3] (.raiseSpecial (.use 2))))))))) (.gap [3,11,5,3,43,79,3,5] (.prime (.raise 46348887 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.use 3))))))) (.gap [3,17,31,3,13,109,3,7,5,3] (.prime (.raise 37450065 (.raiseSpecial (.gap [7] (.raiseSpecial (.use 4))))) (.prime (.raise 36807847 (.raiseSpecial (.gap [7] (.use 5)))) (.gap [3,5,7,3,19,13,3] (.prime (.raise 32368469 (.use 6)) (.use 7))))))))))))
  decide +kernel

private def s23 : State := ([⟨257,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],34613)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_23 : Closed s23.1 s23.2 := by
  apply check_sound (hyp := [s3,s4,s5,s6,s22]) (primes := [11,19,61,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_3
    · exact manyThree_4
    · exact manyThree_5
    · exact manyThree_6
    · exact manyThree_22)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime19
    · exact certPrime61
    · exact certPrime88741)
    (tree := .raise 60227 (.gap [229,13,3,29,5,3,59,107,3,5,11,3] (.exp 3 (.excluded 3 19) (.raise 62063 (.gap [53,5,3,7] (.exp 2 (.excluded 2 11) (.raise 62303 (.exp 0 (.excluded 0 61) (.raise 62533 (.exp 1 (.force 1 88741 (.underSpecial)) (.raise 65403 (.gap [3,5] (.prime (.raise 1764971255 (.raiseSpecial (.gap [41,29,3,89,7,3,13147,5,3,11,47,3,5] (.raiseSpecial (.gap [557,10151,3,5,769,3,7,11,3,19,17,3,2221,5,3] (.raiseSpecial (.gap [59,7,3,631,5,3] (.raiseSpecial (.gap [5,419,3,7,97,3,83] (.raiseSpecial (.use 0))))))))))) (.gap [3,149] (.prime (.raise 507878721 (.raiseSpecial (.gap [5,13,3,59,31,3] (.raiseSpecial (.exp 4 (.exp 3 (.exp 2 (.under) (.above)) (.above)) (.above)))))) (.gap [3,11] (.prime (.raise 296638261 (.raiseSpecial (.gap [2909,5,3,8297,227,3,5,16661,3,13] (.raiseSpecial (.exp 4 (.use 1) (.above)))))) (.gap [3] (.prime (.raise 232249017 (.raiseSpecial (.gap [5] (.raiseSpecial (.use 2))))) (.gap [5,3,7,59,3,5] (.prime (.raise 131996257 (.use 3)) (.gap [3,31,7,3] (.use 4)))))))))))))))))))))))
  decide +kernel

private def s24 : State := ([⟨9479,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],28697813)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_24 : Closed s24.1 s24.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))
  decide +kernel

private def s25 : State := ([⟨9491,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9565937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_25 : Closed s25.1 s25.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))
  decide +kernel

private def s26 : State := ([⟨9497,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9499)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_26 : Closed s26.1 s26.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .raise 2439551 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))))
  decide +kernel

private def s27 : State := ([⟨9511,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],35075105)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_27 : Closed s27.1 s27.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))
  decide +kernel

private def s28 : State := ([⟨9539,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],47829689)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_28 : Closed s28.1 s28.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above)))
  decide +kernel

private def s29 : State := ([⟨9547,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9565937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_29 : Closed s29.1 s29.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above)))))))))))))))
  decide +kernel

private def s30 : State := ([⟨9551,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9565937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_30 : Closed s30.1 s30.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above)))))))
  decide +kernel

private def s31 : State := ([⟨9587,2,false⟩,⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9589)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_31 : Closed s31.1 s31.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 715047 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.underSpecial))))
  decide +kernel

private def s32 : State := ([⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9589)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_32 : Closed s32.1 s32.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [43,3,53,5,3,29] (.prime (.raise 644901 (.raiseSpecial (.gap [5,7,3,23,13,3] (.underSpecial)))) (.gap [3,5,13,3,7] (.underSpecial))))
  decide +kernel

private def s33 : State := ([⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9499)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_33 : Closed s33.1 s33.2 := by
  apply check_sound (hyp := [s27,s28,s29,s30,s31,s32]) (primes := [19,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_27
    · exact manyThree_28
    · exact manyThree_29
    · exact manyThree_30
    · exact manyThree_31
    · exact manyThree_32)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .gap [7,3,13,5,3,37] (.prime (.raise 1770155 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.use 0))))))))))))) (.gap [3,5,31,3] (.prime (.raise 1480681 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))) (.gap [89,3,7,13,3] (.prime (.raise 1238251 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above))))))))) (.gap [5,3] (.prime (.raise 1144717 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.use 1))))))) (.gap [7,3,5] (.prime (.raise 1040113 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.use 2))))) (.gap [3] (.prime (.raise 994723 (.raiseSpecial (.use 3))) (.gap [41,3,19,11,3,73,5,3,7,17,3,5,61,3,11,7,3] (.prime (.use 4) (.use 5)))))))))))))))
  decide +kernel

private def s34 : State := ([⟨263,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],8475)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_34 : Closed s34.1 s34.2 := by
  apply check_sound (hyp := [s24,s25,s26,s33]) (primes := [19531,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_24
    · exact manyThree_25
    · exact manyThree_26
    · exact manyThree_33)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .gap [3,7,61,3,17,5,3,13,7,3,5,29,3] (.exp 3 (.force 3 19531 (.underSpecial)) (.raise 9459 (.gap [3] (.prime (.raise 108620119 (.raiseSpecial (.gap [17,5,3,947,97,3,5,13,3,11,31,3] (.raiseSpecial (.gap [359,11,3,5,9227,3,4357,19,3,7,233,3,11,5,3,13,7,3,5,4549,3,23,2753,3] (.raiseSpecial (.gap [5,31,3,29,11,3,37] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))))) (.prime (.raise 31697953 (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))) (.gap [3] (.prime (.raise 13122977 (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))) (.gap [17,3] (.prime (.raise 6987477 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))) (.gap [5,3] (.prime (.raise 4763279 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.use 0))))) (.gap [19,3,5,53,3] (.prime (.raise 2912577 (.raiseSpecial (.use 1))) (.gap [11,3] (.prime (.use 2) (.use 3)))))))))))))))))
  decide +kernel

private def s35 : State := ([⟨5261,2,false⟩,⟨269,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_35 : Closed s35.1 s35.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above))))))
  decide +kernel

private def s36 : State := ([⟨5273,2,false⟩,⟨269,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],851607)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_36 : Closed s36.1 s36.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above))))))))
  decide +kernel

private def s37 : State := ([⟨269,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],5279)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_37 : Closed s37.1 s37.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 719507 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.underSpecial)))) (.prime (.raise 684185 (.raiseSpecial (.gap [5,7,3,23,13,3] (.underSpecial)))) (.gap [3,5,17,3,11,67,3] (.underSpecial))))
  decide +kernel

private def s38 : State := ([⟨4583,2,false⟩,⟨271,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9565937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_38 : Closed s38.1 s38.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))))))))))
  decide +kernel

private def s39 : State := ([⟨4591,2,false⟩,⟨271,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4593)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_39 : Closed s39.1 s39.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .raise 1877973 (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))))
  decide +kernel

private def s40 : State := ([⟨4597,2,false⟩,⟨271,2,false⟩,⟨17,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2480057)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_40 : Closed s40.1 s40.2 := by
  apply check_sound (hyp := []) (primes := [19])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19)
    (tree := .raise 8696687 (.raiseSpecial (.gap [193,31,3,5,17,3,97,19,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [19,23,3,7,11,3,17,5,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [11,5,3] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [5,53,3,73] (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [103,61,3,11,5,3] (.raiseSpecial (.exp 4 (.excluded 4 19) (.above))))))))))))))))))))))
  decide +kernel

private def s41 : State := ([⟨4621,2,false⟩,⟨271,2,false⟩,⟨17,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],1327123)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_41 : Closed s41.1 s41.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [23,5,3] (.underSpecial)))
  decide +kernel

private def s42 : State := ([⟨4651,2,false⟩,⟨271,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],299129)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_42 : Closed s42.1 s42.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [19,5,3,11] (.underSpecial)))
  decide +kernel

private def s43 : State := ([⟨271,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4653)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_43 : Closed s43.1 s43.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,5] (.prime (.raise 276235 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.gap [3,59] (.prime (.raise 256643 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.gap [3,13,7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [31,3,5,43,3] (.prime (.underSpecial) (.gap [13,3,7,37,3] (.prime (.underSpecial) (.gap [5,3,17,7,3,5,53,3] (.prime (.underSpecial) (.prime (.raise 151025 (.underSpecial)) (.gap [3,29] (.prime (.raise 145135 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,11,3,5,47,3] (.prime (.underSpecial) (.gap [7,3,67] (.prime (.raise 121603 (.underSpecial)) (.gap [3,11,5,3,19,13,3,5,17,3,7] (.prime (.raise 107781 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 104821 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.underSpecial))))))))))))))))))))))))))))))))
  decide +kernel

private def s44 : State := ([⟨271,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4593)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_44 : Closed s44.1 s44.2 := by
  apply check_sound (hyp := [s40,s41,s42,s43]) (primes := [19,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_40
    · exact manyThree_41
    · exact manyThree_42
    · exact manyThree_43)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .gap [3,5] (.prime (.raise 1224221 (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.use 0)))))))))))))) (.gap [3,43] (.prime (.raise 908709 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 2508769 (.raiseSpecial (.exp 4 (.excluded 4 19) (.above))))))) (.gap [3,17,11,3,7,5,3,31] (.prime (.raise 513639 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 803193 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1327123 (.use 1)))))))))) (.gap [3,5,7,3,11,41,3] (.prime (.underSpecial) (.prime (.raise 358841 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.raise 627601 (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 299129 (.use 2)) (.use 3)))))))))))))))
  decide +kernel

private def s45 : State := ([⟨3359,2,false⟩,⟨277,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],1190559)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_45 : Closed s45.1 s45.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.above))))))))))))))))))
  decide +kernel

private def s46 : State := ([⟨3361,2,false⟩,⟨277,2,false⟩,⟨17,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4605821)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_46 : Closed s46.1 s46.2 := by
  apply check_sound (hyp := []) (primes := [19])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19)
    (tree := .gap [11,1993,3,17,131,3,557,5,3,7,71,3,5,19,3,97,7,3,743,43,3,797,5,3] (.raiseSpecial (.gap [19,7,3,67,5,3,23] (.raiseSpecial (.gap [7,5,3,29,379,3,5,7,3,1439,1759,3] (.raiseSpecial (.gap [79] (.raiseSpecial (.gap [5,109,3,11,23,3,563,17,3,13,5,3,7,97,3,5,53,3,19,7,3] (.raiseSpecial (.gap [31,11,3,13,7,3] (.raiseSpecial (.gap [509] (.raiseSpecial (.exp 4 (.excluded 4 19) (.above))))))))))))))))
  decide +kernel

private def s47 : State := ([⟨3457,2,false⟩,⟨277,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],107735)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_47 : Closed s47.1 s47.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))
  decide +kernel

private def s48 : State := ([⟨277,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],3459)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_48 : Closed s48.1 s48.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.prime (.raise 102215 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.underSpecial))))
  decide +kernel

private def s49 : State := ([⟨277,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],3361)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_49 : Closed s49.1 s49.2 := by
  apply check_sound (hyp := [s46,s47,s48]) (primes := [19,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_46
    · exact manyThree_47
    · exact manyThree_48)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .prime (.raise 983141 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 3171699 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [7,47,3,1531,31,3,41,5,3,1019,11,3,5,233,3,17,1289,3,293] (.raiseSpecial (.gap [61,37,3] (.raiseSpecial (.gap [17,5,3,137] (.raiseSpecial (.gap [199,17,3,5,7,3,13,131,3,31] (.raiseSpecial (.gap [5,521,3,7,29,3,47,19,3,1777,5,3] (.raiseSpecial (.use 0)))))))))))))))))) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 481701 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 727741 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1133021 (.raiseSpecial (.gap [13] (.underSpecial)))))))))))) (.gap [3,11,31,3,17,5,3] (.prime (.underSpecial) (.prime (.raise 273959 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.gap [3,5,43,3,19,41,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,13,11,3,5,23,3,47] (.prime (.raise 137759 (.underSpecial)) (.gap [3,7,19,3,11,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 107735 (.use 1)) (.use 2))))))))))))))))))
  decide +kernel

private def s50 : State := ([⟨281,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2767)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_50 : Closed s50.1 s50.2 := by
  apply check_sound (hyp := []) (primes := [88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime88741)
    (tree := .raise 2855 (.gap [5] (.prime (.raise 11697831 (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))))))))) (.gap [3] (.prime (.raise 1739067 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))) (.gap [7,3,47,19,3,13,5,3] (.underSpecial)))))))
  decide +kernel

private def s51 : State := ([⟨283,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,true⟩],2579)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_51 : Closed s51.1 s51.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .force 3 19531 (.underSpecial))
  decide +kernel

private def s52 : State := ([⟨2671,2,false⟩,⟨283,2,false⟩,⟨17,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],5314409)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_52 : Closed s52.1 s52.2 := by
  apply check_sound (hyp := []) (primes := [19])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19)
    (tree := .gap [79] (.raiseSpecial (.gap [5,109,3,11,23,3,563,17,3,13,5,3,7,97,3,5,53,3,19,7,3] (.raiseSpecial (.gap [31,11,3,13,7,3] (.raiseSpecial (.gap [509] (.raiseSpecial (.exp 4 (.excluded 4 19) (.above))))))))))
  decide +kernel

private def s53 : State := ([⟨2707,2,false⟩,⟨283,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2709)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_53 : Closed s53.1 s53.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 168865 (.underSpecial))
  decide +kernel

private def s54 : State := ([⟨283,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2709)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_54 : Closed s54.1 s54.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.prime (.raise 148385 (.underSpecial)) (.gap [3,11] (.prime (.raise 132399 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 109057 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3,5,7,3] (.underSpecial))))))))))
  decide +kernel

private def s55 : State := ([⟨283,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2579)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_55 : Closed s55.1 s55.2 := by
  apply check_sound (hyp := [s52,s53,s54]) (primes := [19,88741])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_52
    · exact manyThree_53
    · exact manyThree_54)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .raise 2663 (.prime (.above) (.gap [5,3,17] (.prime (.raise 1062629 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 4180563 (.raiseSpecial (.gap [5,521,3,7,29,3,47,19,3,1777,5,3] (.raiseSpecial (.gap [11,1993,3,17,131,3,557,5,3,7,71,3,5,19,3,97,7,3,743,43,3,797,5,3] (.raiseSpecial (.gap [19,7,3,67,5,3,23] (.raiseSpecial (.gap [7,5,3,29,379,3,5,7,3,1439,1759,3] (.raiseSpecial (.use 0)))))))))))))) (.gap [3,5] (.prime (.raise 561637 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.raise 927089 (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1703213 (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.underSpecial)))))))))))) (.gap [3,7] (.prime (.raise 382235 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.raise 702833 (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 290011 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [37,3,5] (.prime (.use 1) (.use 2))))))))))))))))))
  decide +kernel

private def s56 : State := ([⟨1987,2,false⟩,⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],22320559)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_56 : Closed s56.1 s56.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))
  decide +kernel

private def s57 : State := ([⟨1993,2,false⟩,⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],15943237)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_57 : Closed s57.1 s57.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))
  decide +kernel

private def s58 : State := ([⟨1997,2,false⟩,⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],28697821)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_58 : Closed s58.1 s58.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))
  decide +kernel

private def s59 : State := ([⟨1999,2,false⟩,⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_59 : Closed s59.1 s59.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s60 : State := ([⟨2003,2,false⟩,⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],107173)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_60 : Closed s60.1 s60.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))
  decide +kernel

private def s61 : State := ([⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2011)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_61 : Closed s61.1 s61.2 := by
  apply check_sound (hyp := []) (primes := [19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .prime (.raise 88355 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))) (.gap [3,5] (.prime (.raise 78139 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 2 (.excluded 2 88741) (.above))))))))))))))))))) (.gap [3,43,7,3] (.underSpecial)))))
  decide +kernel

private def s62 : State := ([⟨293,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],295)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_62 : Closed s62.1 s62.2 := by
  apply check_sound (hyp := [s56,s57,s58,s59,s60,s61]) (primes := [19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_56
    · exact manyThree_57
    · exact manyThree_58
    · exact manyThree_59
    · exact manyThree_60
    · exact manyThree_61)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 1965 (.gap [3,7,11,3] (.prime (.raise 576147 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [5,3] (.prime (.raise 305519 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [7,3,5] (.prime (.raise 188373 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.use 0)))))))))) (.gap [3,11] (.prime (.raise 146531 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.use 1)))))))) (.gap [3] (.prime (.raise 127713 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.use 2)))))) (.prime (.raise 120029 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 3)))) (.gap [3] (.prime (.raise 107173 (.use 4)) (.gap [5,3,7] (.use 5))))))))))))))))
  decide +kernel

private def s63 : State := ([⟨1511,2,false⟩,⟨307,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_63 : Closed s63.1 s63.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))
  decide +kernel

private def s64 : State := ([⟨1523,2,false⟩,⟨307,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_64 : Closed s64.1 s64.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s65 : State := ([⟨1531,2,false⟩,⟨307,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],87097)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_65 : Closed s65.1 s65.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))
  decide +kernel

private def s66 : State := ([⟨307,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1543)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_66 : Closed s66.1 s66.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 60371 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3,7] (.prime (.raise 52421 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.underSpecial)))))))
  decide +kernel

private def s67 : State := ([⟨1423,2,false⟩,⟨311,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_67 : Closed s67.1 s67.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s68 : State := ([⟨1427,2,false⟩,⟨311,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],170189)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_68 : Closed s68.1 s68.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))
  decide +kernel

private def s69 : State := ([⟨1429,2,false⟩,⟨311,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1431)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_69 : Closed s69.1 s69.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 145831 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))))
  decide +kernel

private def s70 : State := ([⟨311,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1431)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_70 : Closed s70.1 s70.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [3] (.prime (.raise 113481 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [5,3] (.prime (.raise 85297 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [11,3,5] (.underSpecial))))))
  decide +kernel

private def s71 : State := ([⟨1381,2,false⟩,⟨313,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],354293)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_71 : Closed s71.1 s71.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))
  decide +kernel

private def s72 : State := ([⟨1399,2,false⟩,⟨313,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1401)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_72 : Closed s72.1 s72.2 := by
  apply check_sound (hyp := []) (primes := [19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .raise 80309 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 6109349 (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above)))))))))))
  decide +kernel

private def s73 : State := ([⟨313,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1401)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_73 : Closed s73.1 s73.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,23,5,3] (.prime (.underSpecial) (.gap [17,3,5,13,3,7] (.underSpecial))))
  decide +kernel

private def s74 : State := ([⟨1303,2,false⟩,⟨317,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1305)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_74 : Closed s74.1 s74.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 5246895 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))
  decide +kernel

private def s75 : State := ([⟨317,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1305)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_75 : Closed s75.1 s75.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [3] (.prime (.raise 393521 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [7,3,13,5,3] (.prime (.raise 105183 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.prime (.raise 93843 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))) (.gap [3,5] (.underSpecial)))))))
  decide +kernel

private def s76 : State := ([⟨331,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1109)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_76 : Closed s76.1 s76.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .prime (.above) (.gap [11,3,5] (.prime (.raise 163275 (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))) (.gap [3,19] (.prime (.raise 91641 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [3,7] (.prime (.raise 63903 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))))) (.gap [3,11,5,3,17,7,3,5,31,3] (.underSpecial)))))))))
  decide +kernel

private def s77 : State := ([⟨1049,2,false⟩,⟨337,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_77 : Closed s77.1 s77.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))
  decide +kernel

private def s78 : State := ([⟨1051,2,false⟩,⟨337,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],590489)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_78 : Closed s78.1 s78.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .exp 4 (.excluded 4 19531) (.above))
  decide +kernel

private def s79 : State := ([⟨1061,2,false⟩,⟨337,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188645)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_79 : Closed s79.1 s79.2 := by
  apply check_sound (hyp := []) (primes := [19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 2 (.excluded 2 88741) (.above)))))))))))))))))
  decide +kernel

private def s80 : State := ([⟨1063,2,false⟩,⟨337,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],68711)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_80 : Closed s80.1 s80.2 := by
  apply check_sound (hyp := []) (primes := [19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 2 (.excluded 2 88741) (.raise 639597 (.raiseSpecial (.gap [5,419,3,37,7,3] (.underSpecial)))))))))))
  decide +kernel

private def s81 : State := ([⟨337,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1069)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_81 : Closed s81.1 s81.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 50407 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3,29,5,3,13,23,3,5] (.underSpecial)))
  decide +kernel

private def s82 : State := ([⟨967,2,false⟩,⟨347,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_82 : Closed s82.1 s82.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s83 : State := ([⟨971,2,false⟩,⟨347,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],90117)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_83 : Closed s83.1 s83.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))
  decide +kernel

private def s84 : State := ([⟨947,2,false⟩,⟨349,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188645)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_84 : Closed s84.1 s84.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))
  decide +kernel

private def s85 : State := ([⟨953,2,false⟩,⟨349,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],955)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_85 : Closed s85.1 s85.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 122147 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))))
  decide +kernel

private def s86 : State := ([⟨349,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],955)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_86 : Closed s86.1 s86.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5,3,7,31,3,5] (.underSpecial))
  decide +kernel

private def s87 : State := ([⟨919,2,false⟩,⟨353,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],921)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_87 : Closed s87.1 s87.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 530689 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))))
  decide +kernel

private def s88 : State := ([⟨353,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],921)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_88 : Closed s88.1 s88.2 := by
  apply check_sound (hyp := []) (primes := [11,19,19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime19
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .gap [3,13,5,3] (.prime (.raise 73475 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 2 (.excluded 2 88741) (.exp 4 (.excluded 4 19) (.exp 3 (.excluded 3 11) (.underSpecial))))))))))) (.underSpecial)))
  decide +kernel

private def s89 : State := ([⟨359,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],879)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_89 : Closed s89.1 s89.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [3] (.prime (.raise 420889 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.prime (.raise 202029 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))) (.gap [3] (.prime (.raise 99377 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [7,3,19,5,3,29,17,3,5] (.underSpecial)))))))
  decide +kernel

private def s90 : State := ([⟨839,2,false⟩,⟨367,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],15943237)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_90 : Closed s90.1 s90.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))
  decide +kernel

private def s91 : State := ([⟨809,2,false⟩,⟨373,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_91 : Closed s91.1 s91.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))
  decide +kernel

private def s92 : State := ([⟨811,2,false⟩,⟨373,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],354293)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_92 : Closed s92.1 s92.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))
  decide +kernel

private def s93 : State := ([⟨787,2,false⟩,⟨379,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],118127)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_93 : Closed s93.1 s93.2 := by
  apply check_sound (hyp := []) (primes := [19,19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime19
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 2 (.excluded 2 88741) (.raise 963001 (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1828489 (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.underSpecial))))))))))))))
  decide +kernel

private def s94 : State := ([⟨769,2,false⟩,⟨383,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],771)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_94 : Closed s94.1 s94.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 84199 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))))
  decide +kernel

private def s95 : State := ([⟨389,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],741)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_95 : Closed s95.1 s95.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [3] (.prime (.raise 149537 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [5,3,7] (.underSpecial))))
  decide +kernel

private def s96 : State := ([⟨397,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],399)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_96 : Closed s96.1 s96.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 711 (.gap [3,23,5,3] (.prime (.raise 73345 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.underSpecial)))))))))) (.gap [7,3,5] (.underSpecial)))))
  decide +kernel

private def s97 : State := ([⟨677,2,false⟩,⟨409,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_97 : Closed s97.1 s97.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))
  decide +kernel

private def s98 : State := ([⟨653,2,false⟩,⟨419,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_98 : Closed s98.1 s98.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))
  decide +kernel

private def s99 : State := ([⟨647,2,false⟩,⟨421,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188645)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_99 : Closed s99.1 s99.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))))))
  decide +kernel

private def s100 : State := ([⟨421,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],655)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_100 : Closed s100.1 s100.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5,3] (.underSpecial))
  decide +kernel

private def s101 : State := ([⟨433,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],619)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_101 : Closed s101.1 s101.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.above) (.gap [3,7,5,3,17] (.underSpecial)))
  decide +kernel

private def s102 : State := ([⟨613,2,false⟩,⟨439,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],590489)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_102 : Closed s102.1 s102.2 := by
  apply check_sound (hyp := []) (primes := [19,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19
    · exact certPrime88741)
    (tree := .exp 2 (.excluded 2 88741) (.raise 744331 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 4 (.excluded 4 19) (.raise 1173753 (.raiseSpecial (.gap [13] (.underSpecial))))))))))
  decide +kernel

private def s103 : State := ([⟨601,2,false⟩,⟨443,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],15943229)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_103 : Closed s103.1 s103.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))))
  decide +kernel

private def s104 : State := ([⟨593,2,false⟩,⟨449,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],28697813)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_104 : Closed s104.1 s104.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))
  decide +kernel

private def s105 : State := ([⟨577,2,false⟩,⟨457,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],590489)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_105 : Closed s105.1 s105.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .exp 4 (.excluded 4 19531) (.above))
  decide +kernel

private def s106 : State := ([⟨461,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],571)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_106 : Closed s106.1 s106.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .prime (.raise 323977 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))) (.gap [3,5] (.underSpecial)))
  decide +kernel

private def s107 : State := ([⟨463,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],565)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_107 : Closed s107.1 s107.2 := by
  apply check_sound (hyp := []) (primes := [19531,88741])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime19531
    · exact certPrime88741)
    (tree := .gap [5,3] (.prime (.raise 158465 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))) (.prime (.raise 80147 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 5293123 (.raiseSpecial (.gap [79] (.raiseSpecial (.gap [5,109,3,11,23,3,563,17,3,13,5,3,7,97,3,5,53,3,19,7,3] (.raiseSpecial (.gap [31,11,3,13,7,3] (.raiseSpecial (.gap [509] (.raiseSpecial (.exp 2 (.excluded 2 88741) (.above))))))))))))))))))) (.gap [3,5] (.underSpecial)))))
  decide +kernel

private def s108 : State := ([⟨547,2,false⟩,⟨479,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],22320521)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_108 : Closed s108.1 s108.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))
  decide +kernel

private def s109 : State := ([⟨521,2,false⟩,⟨499,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],4173521)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_109 : Closed s109.1 s109.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s110 : State := ([⟨523,2,false⟩,⟨499,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],525)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_110 : Closed s110.1 s110.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 131691 (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))
  decide +kernel

private def s111 : State := ([⟨499,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],525)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_111 : Closed s111.1 s111.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,17,23,3,13,5,3,7] (.underSpecial))
  decide +kernel

private def s112 : State := ([⟨509,2,false⟩,⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],511)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_112 : Closed s112.1 s112.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7,3,5,11,3] (.underSpecial))
  decide +kernel

private def s113 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],511)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_113 : Closed s113.1 s113.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7,3,5,11,3] (.underSpecial))
  decide +kernel

private def s114 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],467)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_114 : Closed s114.1 s114.2 := by
  apply check_sound (hyp := [s108,s109,s110,s111,s112,s113]) (primes := [19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_108
    · exact manyThree_109
    · exact manyThree_110
    · exact manyThree_111
    · exact manyThree_112
    · exact manyThree_113)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .prime (.raise 561 (.gap [3] (.prime (.raise 164283 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [5,3] (.underSpecial))))) (.gap [7,3,11,5,3] (.prime (.raise 543 (.gap [3,5] (.prime (.raise 128253 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.use 0))))))))) (.underSpecial)))) (.gap [13,3,5] (.prime (.raise 533 (.gap [13,5,3,7] (.prime (.raise 45767 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.underSpecial)))) (.gap [3] (.prime (.raise 529 (.gap [23,3,13,5,3,7] (.underSpecial))) (.gap [17,3,7] (.prime (.raise 519 (.gap [3] (.prime (.raise 4173521 (.use 1)) (.prime (.use 2) (.use 3))))) (.gap [3] (.prime (.raise 515 (.gap [5,11,3] (.underSpecial))) (.gap [5,3] (.prime (.use 4) (.use 5))))))))))))))
  decide +kernel

private def s115 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],439)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_115 : Closed s115.1 s115.2 := by
  apply check_sound (hyp := [s102,s103,s104,s105,s106,s107,s114]) (primes := [19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_102
    · exact manyThree_103
    · exact manyThree_104
    · exact manyThree_105
    · exact manyThree_106
    · exact manyThree_107
    · exact manyThree_114)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .prime (.raise 607 (.prime (.above) (.gap [3,13] (.prime (.raise 69767 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.use 0)))))))) (.gap [3] (.underSpecial)))))) (.gap [3] (.prime (.raise 599 (.prime (.above) (.prime (.raise 430623 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.use 1))))))) (.gap [3,5] (.underSpecial))))) (.gap [5,3] (.prime (.raise 589 (.gap [19,3] (.prime (.raise 99307 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.use 2))))) (.underSpecial)))) (.gap [11,3,5] (.prime (.raise 575 (.gap [5] (.prime (.raise 434427 (.raiseSpecial (.use 3))) (.gap [3,7,11,3] (.underSpecial))))) (.gap [3] (.prime (.raise 569 (.prime (.above) (.use 4))) (.prime (.raise 565 (.use 5)) (.gap [3] (.use 6))))))))))))
  decide +kernel

private def s116 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],399)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_116 : Closed s116.1 s116.2 := by
  apply check_sound (hyp := [s97,s98,s99,s100,s101,s115]) (primes := [19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_97
    · exact manyThree_98
    · exact manyThree_99
    · exact manyThree_100
    · exact manyThree_101
    · exact manyThree_115)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [3] (.prime (.raise 699 (.gap [3] (.prime (.raise 326839 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [19,3,7] (.underSpecial))))) (.gap [13,3,11] (.prime (.raise 675 (.gap [3] (.prime (.raise 761775 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 0)))))) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,13] (.underSpecial))))))) (.gap [3,7,5,3] (.prime (.raise 649 (.gap [11,3] (.prime (.raise 183965 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 1)))) (.gap [5,3] (.underSpecial))))) (.prime (.raise 645 (.gap [3] (.prime (.raise 387993 (.raiseSpecial (.use 2))) (.gap [11,3] (.prime (.underSpecial) (.use 3)))))) (.gap [3,5,7,3] (.prime (.raise 623 (.gap [7,5,3,17] (.underSpecial))) (.prime (.raise 619 (.use 4)) (.gap [3,19] (.use 5))))))))))))
  decide +kernel

private def s117 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],361)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_117 : Closed s117.1 s117.2 := by
  apply check_sound (hyp := [s90,s91,s92,s93,s94,s95,s96,s116]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_90
    · exact manyThree_91
    · exact manyThree_92
    · exact manyThree_93
    · exact manyThree_94
    · exact manyThree_95
    · exact manyThree_96
    · exact manyThree_116)
    (by simp)
    (tree := .gap [19,3,5] (.prime (.raise 833 (.gap [7,5,3] (.prime (.raise 156871 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.use 0)))))))) (.gap [29,3,5,7,3,23] (.underSpecial))))) (.gap [3,7] (.prime (.raise 805 (.gap [5,3] (.prime (.raise 164727 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 1)))))) (.prime (.raise 109615 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.use 2))))) (.gap [3,5,19,3] (.underSpecial)))))) (.gap [3,13] (.prime (.raise 777 (.gap [3,19,11,3,5] (.prime (.raise 71283 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.use 3)))) (.gap [3,7,13,3] (.underSpecial))))) (.gap [3] (.prime (.raise 761 (.prime (.above) (.gap [7,3,13] (.prime (.use 4) (.underSpecial))))) (.gap [5,3] (.prime (.raise 739 (.prime (.above) (.use 5))) (.gap [17,3,5] (.prime (.use 6) (.use 7)))))))))))))
  decide +kernel

private def s118 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],337)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_118 : Closed s118.1 s118.2 := by
  apply check_sound (hyp := [s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s117]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_77
    · exact manyThree_78
    · exact manyThree_79
    · exact manyThree_80
    · exact manyThree_81
    · exact manyThree_82
    · exact manyThree_83
    · exact manyThree_84
    · exact manyThree_85
    · exact manyThree_86
    · exact manyThree_87
    · exact manyThree_88
    · exact manyThree_89
    · exact manyThree_117)
    (by simp)
    (tree := .prime (.raise 1045 (.gap [5,3] (.prime (.raise 503403 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 0)))))) (.prime (.raise 263001 (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.use 1))))) (.gap [3,5,7,3] (.prime (.raise 78257 (.raiseSpecial (.use 2))) (.prime (.raise 68711 (.use 3)) (.gap [3,11] (.use 4))))))))) (.gap [3,11,7,3] (.prime (.raise 959 (.gap [7,31,3,5] (.prime (.raise 146363 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 5)))) (.gap [3] (.prime (.raise 90117 (.use 6)) (.gap [7,3] (.underSpecial))))))) (.prime (.raise 945 (.gap [3] (.prime (.raise 652941 (.raiseSpecial (.use 7))) (.gap [13,3] (.prime (.use 8) (.use 9)))))) (.gap [3] (.prime (.raise 917 (.gap [7] (.prime (.use 10) (.use 11)))) (.gap [5,3] (.prime (.raise 879 (.use 12)) (.use 13)))))))))
  decide +kernel

private def s119 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],295)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_119 : Closed s119.1 s119.2 := by
  apply check_sound (hyp := [s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s118]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_63
    · exact manyThree_64
    · exact manyThree_65
    · exact manyThree_66
    · exact manyThree_67
    · exact manyThree_68
    · exact manyThree_69
    · exact manyThree_70
    · exact manyThree_71
    · exact manyThree_72
    · exact manyThree_73
    · exact manyThree_74
    · exact manyThree_75
    · exact manyThree_76
    · exact manyThree_118)
    (by simp)
    (tree := .gap [5,3,13,7,3,5] (.prime (.raise 1503 (.gap [3,5,11,3] (.prime (.raise 353339 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 0)))))) (.gap [17,3,37,7,3] (.prime (.raise 124253 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 1)))) (.gap [5,3,11] (.prime (.raise 87097 (.use 2)) (.gap [3,5,29,3,23] (.use 3))))))))) (.gap [3] (.prime (.raise 1415 (.gap [5,13,3,7] (.prime (.raise 256111 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 4)))) (.gap [3] (.prime (.raise 170189 (.use 5)) (.prime (.use 6) (.use 7))))))) (.prime (.raise 1375 (.gap [5,3,7] (.prime (.raise 319653 (.raiseSpecial (.use 8))) (.gap [3,5,19,3,13,7,3,11] (.prime (.use 9) (.use 10)))))) (.gap [3] (.prime (.raise 1301 (.prime (.above) (.prime (.use 11) (.use 12)))) (.gap [11,3,17,5,3,7] (.prime (.raise 1109 (.use 13)) (.gap [3,5] (.use 14)))))))))))
  decide +kernel

private def s120 : State := ([⟨17,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],269)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_120 : Closed s120.1 s120.2 := by
  apply check_sound (hyp := [s35,s36,s37,s38,s39,s44,s45,s49,s50,s51,s55,s62,s119]) (primes := [19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_35
    · exact manyThree_36
    · exact manyThree_37
    · exact manyThree_38
    · exact manyThree_39
    · exact manyThree_44
    · exact manyThree_45
    · exact manyThree_49
    · exact manyThree_50
    · exact manyThree_51
    · exact manyThree_55
    · exact manyThree_62
    · exact manyThree_119)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .prime (.raise 4923 (.gap [3,5,13,3] (.exp 3 (.force 3 19531 (.underSpecial)) (.raise 5239 (.gap [13,3,7,5,3,29,59,3,5,7,3] (.prime (.raise 1348435 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 0)))) (.gap [19,3,23,11,3] (.prime (.raise 851607 (.use 1)) (.gap [5,3] (.use 2)))))))))) (.prime (.raise 4335 (.gap [3] (.exp 3 (.force 3 19531 (.underSpecial)) (.raise 4579 (.gap [19,3] (.prime (.raise 6570827 (.raiseSpecial (.use 3))) (.gap [5,3,13] (.prime (.use 4) (.use 5))))))))) (.gap [3,5] (.prime (.raise 3217 (.exp 3 (.force 3 19531 (.underSpecial)) (.raise 3349 (.gap [17,3,7,5,3] (.prime (.raise 1190559 (.use 6)) (.use 7)))))) (.gap [3] (.prime (.raise 2759 (.gap [31,11,3,5] (.exp 3 (.force 3 19531 (.underSpecial)) (.use 8)))) (.prime (.raise 2579 (.exp 3 (.use 9) (.use 10))) (.gap [3,7,17,3] (.prime (.use 11) (.use 12))))))))))
  decide +kernel

private def s121 : State := ([⟨9187,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4162591)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_121 : Closed s121.1 s121.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [43] (.raiseSpecial (.gap [101,5,3] (.raiseSpecial (.gap [5,23,3,7,11,3] (.raiseSpecial (.gap [7,17,3,61,5,3,53,7,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.exp 4 (.excluded 4 31) (.above)))))))))))))
  decide +kernel

private def s122 : State := ([⟨9199,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2617129)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_122 : Closed s122.1 s122.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.above)))
  decide +kernel

private def s123 : State := ([⟨9209,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],1998239)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_123 : Closed s123.1 s123.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 112104077 (.raiseSpecial (.gap [17,7,3,2273,5,3] (.raiseSpecial (.gap [7,5,3,173] (.raiseSpecial (.exp 3 (.excluded 3 11) (.above))))))))))))))
  decide +kernel

private def s124 : State := ([⟨9221,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],6731591)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_124 : Closed s124.1 s124.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .raiseSpecial (.gap [23,229,3] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [13,5,3,599,7,3,5] (.raiseSpecial (.gap [47] (.raiseSpecial (.gap [5,13,3] (.raiseSpecial (.gap [733,7,3,11,37,3,919,5,3] (.raiseSpecial (.gap [7,11,3,547,5,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 11324615 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [17,1123,3,5] (.underSpecial))))))))))))))))))))))))
  decide +kernel

private def s125 : State := ([⟨9227,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2480057)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_125 : Closed s125.1 s125.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 4529413 (.raiseSpecial (.gap [11,1993,3,17,131,3,557,5,3,7,71,3,5,19,3,97,7,3,743,43,3,797,5,3] (.raiseSpecial (.gap [19,7,3,67,5,3,23] (.raiseSpecial (.gap [7,5,3,29,379,3,5,7,3,1439,1759,3] (.raiseSpecial (.gap [79] (.raiseSpecial (.gap [5,109,3,11,23,3,563,17,3,13,5,3,7,97,3,5,53,3,19,7,3] (.raiseSpecial (.gap [31,11,3,13,7,3] (.raiseSpecial (.gap [509] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 6296003 (.raiseSpecial (.gap [13,5,3,599,7,3,5] (.underSpecial))))))))))))))))))))))
  decide +kernel

private def s126 : State := ([⟨9239,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],2007665)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_126 : Closed s126.1 s126.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 2765795 (.raiseSpecial (.gap [631,41,3,5,337,3,29,1427,3,7,13,3,421,5,3] (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [7,47,3,1531,31,3,41,5,3,1019,11,3,5,233,3,17,1289,3,293] (.raiseSpecial (.gap [61,37,3] (.underSpecial)))))))))))))))
  decide +kernel

private def s127 : State := ([⟨9241,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],1143557)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_127 : Closed s127.1 s127.2 := by
  apply check_sound (hyp := []) (primes := [11,31,701])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime701)
    (tree := .gap [29,31,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 2597485 (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 3095597 (.raiseSpecial (.gap [5,613,3] (.raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.exp 3 (.under) (.raise 3174193 (.underSpecial))) (.raise 3308377 (.raiseSpecial (.exp 3 (.exp 1 (.excluded 1 11) (.exp 4 (.under) (.raise 3318289 (.underSpecial)))) (.raise 3385471 (.underSpecial)))))))))))))))))
  decide +kernel

private def s128 : State := ([⟨9257,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],1748111)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_128 : Closed s128.1 s128.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.underSpecial)))))
  decide +kernel

private def s129 : State := ([⟨9277,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],772253)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_129 : Closed s129.1 s129.2 := by
  apply check_sound (hyp := []) (primes := [11,31,701])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime701)
    (tree := .gap [89,5,3,17,7,3,5,71,3,23] (.raiseSpecial (.gap [5,7,3] (.raiseSpecial (.gap [17] (.raiseSpecial (.gap [23,47,3,5,13,3,11,17,3,7] (.raiseSpecial (.gap [149] (.raiseSpecial (.gap [29,5,3,7,17,3,5,13,3,571,7,3] (.raiseSpecial (.gap [5,379,3] (.raiseSpecial (.gap [19,17,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 1242295 (.raiseSpecial (.gap [251,7,3,89,13,3,23,5,3,37,491,3,5,47,3,7,19,3,29] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 1345869 (.raiseSpecial (.gap [5,7,3,13,37,3,61,47,3,647,5,3] (.raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.exp 3 (.under) (.underSpecial)) (.raise 1384585 (.raiseSpecial (.exp 3 (.under) (.underSpecial))))))))))))))))))))))))))))))))
  decide +kernel

private def s130 : State := ([⟨9281,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9283)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_130 : Closed s130.1 s130.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raise 744631 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 1174501 (.raiseSpecial (.gap [13] (.underSpecial)))))))))
  decide +kernel

private def s131 : State := ([⟨9283,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],1237843)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_131 : Closed s131.1 s131.2 := by
  apply check_sound (hyp := []) (primes := [701])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime701)
    (tree := .raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.under) (.raise 1262759 (.raiseSpecial (.gap [5,11,3,523,353,3,373,137,3,17,5,3,7,173,3,5,547,3,347,7,3,19] (.raiseSpecial (.exp 3 (.under) (.underSpecial)))))))))
  decide +kernel

private def s132 : State := ([⟨9319,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],775169)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_132 : Closed s132.1 s132.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .gap [23,47,3,5,13,3,11,17,3,7] (.raiseSpecial (.gap [149] (.raiseSpecial (.gap [29,5,3,7,17,3,5,13,3,571,7,3] (.raiseSpecial (.gap [5,379,3] (.raiseSpecial (.gap [19,17,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 813747 (.raiseSpecial (.gap [433,181,3,7,5,3,11] (.raiseSpecial (.gap [5,419,3,37,7,3] (.underSpecial)))))))))))))))))
  decide +kernel

private def s133 : State := ([⟨9337,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],503017)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_133 : Closed s133.1 s133.2 := by
  apply check_sound (hyp := []) (primes := [11,31,701])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime701)
    (tree := .raiseSpecial (.gap [47] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 667679 (.raiseSpecial (.gap [19,491,3,5,37,3,11,43,3,31,7,3] (.raiseSpecial (.gap [7,223,3,13,11,3,29,5,3,17] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 696487 (.raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.under) (.raise 706715 (.underSpecial)))))))))))))))))
  decide +kernel

private def s134 : State := ([⟨9341,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9343)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_134 : Closed s134.1 s134.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raise 491373 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 647839 (.underSpecial)))))
  decide +kernel

private def s135 : State := ([⟨9391,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],385397)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_135 : Closed s135.1 s135.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .raise 473117 (.raiseSpecial (.gap [613,7,3,5] (.raiseSpecial (.gap [37,457,3,17,19,3,337,5,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 487403 (.raiseSpecial (.gap [173,7,3] (.underSpecial)))))))))))
  decide +kernel

private def s136 : State := ([⟨9397,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],374713)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_136 : Closed s136.1 s136.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.gap [107,197,3,7,5,3,31,43,3,5,7,3,157] (.raiseSpecial (.gap [7,11,3,5] (.raiseSpecial (.gap [17] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 458371 (.raiseSpecial (.gap [61] (.raiseSpecial (.gap [17,7,3] (.raiseSpecial (.gap [311,5,3,11,61,3,5,13,3,83] (.raiseSpecial (.gap [5,11,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 471767 (.raiseSpecial (.gap [5,19,3,307,11,3,7,59,3] (.underSpecial)))))))))))))))))))))))
  decide +kernel

private def s137 : State := ([⟨9403,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],364821)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_137 : Closed s137.1 s137.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.gap [5,7,3,11] (.raiseSpecial (.gap [293,11,3,13,5,3] (.raiseSpecial (.gap [37,131,3,5,29,3] (.raiseSpecial (.gap [167,79,3,233] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 444533 (.raiseSpecial (.gap [7,13,3,5,11,3] (.raiseSpecial (.gap [137,311,3,71,7,3,349,5,3,13,103,3,5,11,3] (.raiseSpecial (.gap [11,5,3,367,13,3,5] (.raiseSpecial (.gap [5,157,3] (.raiseSpecial (.gap [59,17,3,293,5,3,173,11,3,5] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 457121 (.raiseSpecial (.gap [61] (.underSpecial)))))))))))))))))))))))))))
  decide +kernel

private def s138 : State := ([⟨9421,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],343601)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_138 : Closed s138.1 s138.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .raise 407703 (.raiseSpecial (.gap [71,5,3,11,173,3,5,23,3,7,409,3,37,17,3] (.raiseSpecial (.gap [5,11,3,17,13,3,7,37,3] (.raiseSpecial (.gap [19,23,3,7,5,3] (.raiseSpecial (.gap [7] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 418267 (.underSpecial)))))))))))))
  decide +kernel

private def s139 : State := ([⟨9433,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],395905)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_139 : Closed s139.1 s139.2 := by
  apply check_sound (hyp := []) (primes := [701])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime701)
    (tree := .raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.under) (.raise 399187 (.underSpecial)))))
  decide +kernel

private def s140 : State := ([⟨9439,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],319301)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_140 : Closed s140.1 s140.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [83,269,3,149,23,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 376619 (.raiseSpecial (.gap [7,11,3,5] (.raiseSpecial (.gap [17] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 385615 (.raiseSpecial (.gap [5] (.underSpecial))))))))))))))
  decide +kernel

private def s141 : State := ([⟨9461,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],354293)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_141 : Closed s141.1 s141.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [19,5,3,11] (.underSpecial))
  decide +kernel

private def s142 : State := ([⟨9463,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],292787)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_142 : Closed s142.1 s142.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.gap [227,13,3,17,5,3,7] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 342005 (.raiseSpecial (.gap [7,23,3,5,41,3,13,7,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 349409 (.underSpecial)))))))))))
  decide +kernel

private def s143 : State := ([⟨9547,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],260009)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_143 : Closed s143.1 s143.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .exp 3 (.excluded 3 11) (.underSpecial))
  decide +kernel

private def s144 : State := ([⟨9613,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],202661)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_144 : Closed s144.1 s144.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 218673 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [7,137,3] (.raiseSpecial (.gap [397,251,3,5,7,3,19,13,3,281,37,3,17,5,3] (.raiseSpecial (.gap [11,7,3] (.raiseSpecial (.gap [37,5,3,19,41,3,5] (.underSpecial)))))))))))))
  decide +kernel

private def s145 : State := ([⟨9619,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],199745)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_145 : Closed s145.1 s145.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [5,19,3] (.raiseSpecial (.gap [11,17,3] (.raiseSpecial (.gap [139,7,3,5,101,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 215613 (.raiseSpecial (.gap [23,11,3,5,19,3,13,313,3,31] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))))))
  decide +kernel

private def s146 : State := ([⟨9631,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],210437)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_146 : Closed s146.1 s146.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .exp 3 (.excluded 3 11) (.underSpecial))
  decide +kernel

private def s147 : State := ([⟨9643,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],186149)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_147 : Closed s147.1 s147.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.gap [13] (.raiseSpecial (.gap [19,7,3,127,11,3,239,5,3,79,137,3,5] (.raiseSpecial (.gap [97,5,3,13] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 204219 (.raiseSpecial (.gap [5,13,3,11] (.raiseSpecial (.gap [167,11,3,7,5,3] (.raiseSpecial (.gap [7] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))))))))))))))))
  decide +kernel

private def s148 : State := ([⟨9649,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9651)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_148 : Closed s148.1 s148.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raise 183395 (.raiseSpecial (.gap [47,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [7,23,3,19,5,3] (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [19,7,3,127,11,3,239,5,3,79,137,3,5] (.raiseSpecial (.gap [97,5,3,13] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 201565 (.raiseSpecial (.gap [139,7,3,5,101,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))))))))))))))))
  decide +kernel

private def s149 : State := ([⟨9661,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],198811)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_149 : Closed s149.1 s149.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5,19,3] (.underSpecial)))
  decide +kernel

private def s150 : State := ([⟨9697,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],169627)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_150 : Closed s150.1 s150.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [5,179,3,23,31,3,7,11,3] (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [7,37,3,5,47,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 182673 (.raiseSpecial (.gap [53,43,3,11,41,3,97,5,3,7,23,3,5] (.raiseSpecial (.gap [47,5,3] (.raiseSpecial (.gap [5] (.underSpecial))))))))))))))))
  decide +kernel

private def s151 : State := ([⟨9721,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],161837)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_151 : Closed s151.1 s151.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [13] (.raiseSpecial (.gap [17,11,3,5,23,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 174553 (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))))
  decide +kernel

private def s152 : State := ([⟨9733,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],157549)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_152 : Closed s152.1 s152.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [11] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [127,5,3] (.raiseSpecial (.gap [5,7,3,17,19,3] (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [17,11,3,5,23,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 170773 (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [7,37,3,5,47,3] (.underSpecial))))))))))))))))))))
  decide +kernel

private def s153 : State := ([⟨9739,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],162809)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_153 : Closed s153.1 s153.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [17,11,3,5,23,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 168947 (.raiseSpecial (.gap [19,5,3,71,29,3,5] (.raiseSpecial (.gap [5,179,3,23,31,3,7,11,3] (.raiseSpecial (.gap [23] (.underSpecial)))))))))))
  decide +kernel

private def s154 : State := ([⟨9769,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],152117)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_154 : Closed s154.1 s154.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [7,11,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 160401 (.raiseSpecial (.gap [5,7,3,17,19,3] (.raiseSpecial (.gap [13] (.underSpecial)))))))))
  decide +kernel

private def s155 : State := ([⟨9781,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],148229)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_155 : Closed s155.1 s155.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 157233 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [7] (.underSpecial)))))))
  decide +kernel

private def s156 : State := ([⟨9787,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],146285)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_156 : Closed s156.1 s156.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [5,241,3] (.raiseSpecial (.gap [11,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 155699 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [29] (.underSpecial)))))))))))
  decide +kernel

private def s157 : State := ([⟨9803,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9805)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_157 : Closed s157.1 s157.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 141223 (.underSpecial))
  decide +kernel

private def s158 : State := ([⟨9859,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],130733)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_158 : Closed s158.1 s158.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [239,5,3,7,13,3,5,17,3,53,7,3,11,229,3,43,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [19] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 139491 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))))
  decide +kernel

private def s159 : State := ([⟨9871,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],133649)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_159 : Closed s159.1 s159.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .raise 137131 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))
  decide +kernel

private def s160 : State := ([⟨9901,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],125887)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_160 : Closed s160.1 s160.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [5,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 131591 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [19] (.underSpecial))))))))))
  decide +kernel

private def s161 : State := ([⟨9907,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],130733)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_161 : Closed s161.1 s161.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [239,5,3,7,13,3,5,17,3,53,7,3,11,229,3,43,5,3] (.raiseSpecial (.gap [5] (.underSpecial))))
  decide +kernel

private def s162 : State := ([⟨9931,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9933)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_162 : Closed s162.1 s162.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raise 119105 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 126511 (.raiseSpecial (.gap [5,7,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))
  decide +kernel

private def s163 : State := ([⟨9967,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],118097)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_163 : Closed s163.1 s163.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 120947 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))
  decide +kernel

private def s164 : State := ([⟨9973,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],117125)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_164 : Closed s164.1 s164.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [5] (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 120069 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial)))))))))
  decide +kernel

private def s165 : State := ([⟨10009,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],110321)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_165 : Closed s165.1 s165.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 115085 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [41,5,3] (.underSpecial)))))))
  decide +kernel

private def s166 : State := ([⟨10039,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],106433)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_166 : Closed s166.1 s166.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 111261 (.raiseSpecial (.gap [7,5,3,17] (.raiseSpecial (.gap [5,131,3,19,7,3,11] (.underSpecial)))))))
  decide +kernel

private def s167 : State := ([⟨10099,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],101573)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_167 : Closed s167.1 s167.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 104387 (.raiseSpecial (.gap [7] (.underSpecial))))
  decide +kernel

private def s168 : State := ([⟨10111,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],98663)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_168 : Closed s168.1 s168.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [67,7,3,5,17,3,37] (.raiseSpecial (.gap [29,37,3,13] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 103123 (.raiseSpecial (.gap [61,13,3,7,5,3] (.underSpecial))))))))))
  decide +kernel

private def s169 : State := ([⟨10177,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],95747)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_169 : Closed s169.1 s169.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [17,5,3,7,311,3,5,197,3] (.underSpecial)))
  decide +kernel

private def s170 : State := ([⟨10273,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],88937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_170 : Closed s170.1 s170.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .exp 3 (.excluded 3 11) (.underSpecial))
  decide +kernel

private def s171 : State := ([⟨10303,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],84089)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_171 : Closed s171.1 s171.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 86651 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))
  decide +kernel

private def s172 : State := ([⟨10357,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],82139)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_172 : Closed s172.1 s172.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5,41,3,7,17,3] (.underSpecial)))
  decide +kernel

private def s173 : State := ([⟨10369,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],80191)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_173 : Closed s173.1 s173.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [277] (.raiseSpecial (.gap [23,5,3] (.underSpecial)))))
  decide +kernel

private def s174 : State := ([⟨10399,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10401)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_174 : Closed s174.1 s174.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 77351 (.raiseSpecial (.gap [5,13,3,17,7,3,139] (.raiseSpecial (.gap [37,7,3,227,5,3] (.raiseSpecial (.gap [17] (.underSpecial))))))))
  decide +kernel

private def s175 : State := ([⟨10501,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],72413)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_175 : Closed s175.1 s175.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [11,5,3,139] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 74791 (.underSpecial)))))))
  decide +kernel

private def s176 : State := ([⟨10627,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10629)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_176 : Closed s176.1 s176.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 66705 (.raiseSpecial (.gap [43,5,3] (.raiseSpecial (.gap [5,17,3] (.underSpecial))))))
  decide +kernel

private def s177 : State := ([⟨10687,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],66581)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_177 : Closed s177.1 s177.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [139,11,3] (.underSpecial))
  decide +kernel

private def s178 : State := ([⟨10711,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],63575)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_178 : Closed s178.1 s178.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.gap [5] (.raiseSpecial (.gap [109,37,3,127,5,3,13,17,3,5,19,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 65625 (.underSpecial))))))))
  decide +kernel

private def s179 : State := ([⟨10831,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],59779)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_179 : Closed s179.1 s179.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [13,79,3,5] (.raiseSpecial (.gap [11] (.underSpecial)))))
  decide +kernel

private def s180 : State := ([⟨10837,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],59471)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_180 : Closed s180.1 s180.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [23] (.raiseSpecial (.gap [13,79,3,5] (.underSpecial)))))
  decide +kernel

private def s181 : State := ([⟨10939,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],56861)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_181 : Closed s181.1 s181.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7,101,3,19,29,3] (.raiseSpecial (.gap [151,5,3] (.underSpecial))))
  decide +kernel

private def s182 : State := ([⟨11059,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],53951)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_182 : Closed s182.1 s182.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 55017 (.underSpecial))))
  decide +kernel

private def s183 : State := ([⟨11071,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11073)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_183 : Closed s183.1 s183.2 := by
  apply check_sound (hyp := []) (primes := [11,31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .raise 53289 (.raiseSpecial (.gap [5,73,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial)))))))
  decide +kernel

private def s184 : State := ([⟨11161,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],52001)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_184 : Closed s184.1 s184.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [149,7,3,131] (.underSpecial))
  decide +kernel

private def s185 : State := ([⟨11287,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],48793)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_185 : Closed s185.1 s185.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5,191,3,7,11,3,29,37,3] (.raiseSpecial (.gap [7,113,3,13,5,3] (.underSpecial)))))
  decide +kernel

private def s186 : State := ([⟨11437,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],46175)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_186 : Closed s186.1 s186.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [17] (.underSpecial)))
  decide +kernel

private def s187 : State := ([⟨11551,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11553)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_187 : Closed s187.1 s187.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raise 44405 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 45397 (.underSpecial)))))
  decide +kernel

private def s188 : State := ([⟨11719,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],42085)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_188 : Closed s188.1 s188.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 42975 (.underSpecial))))
  decide +kernel

private def s189 : State := ([⟨11833,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],41309)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_189 : Closed s189.1 s189.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [101,109,3,5,79,3,7,31,3,11,37,3] (.underSpecial))
  decide +kernel

private def s190 : State := ([⟨11839,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11841)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_190 : Closed s190.1 s190.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 40607 (.raiseSpecial (.gap [101,109,3,5,79,3,7,31,3,11,37,3] (.underSpecial))))
  decide +kernel

private def s191 : State := ([⟨11971,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],39127)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_191 : Closed s191.1 s191.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5] (.underSpecial)))
  decide +kernel

private def s192 : State := ([⟨12109,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],37723)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_192 : Closed s192.1 s192.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 38435 (.underSpecial))))
  decide +kernel

private def s193 : State := ([⟨12253,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],36449)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_193 : Closed s193.1 s193.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7] (.underSpecial))
  decide +kernel

private def s194 : State := ([⟨12517,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],34245)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_194 : Closed s194.1 s194.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5,11,3] (.underSpecial)))
  decide +kernel

private def s195 : State := ([⟨12637,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],33533)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_195 : Closed s195.1 s195.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 33935 (.underSpecial)))
  decide +kernel

private def s196 : State := ([⟨12763,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],32561)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_196 : Closed s196.1 s196.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 33057 (.underSpecial))
  decide +kernel

private def s197 : State := ([⟨12781,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],32413)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_197 : Closed s197.1 s197.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 32937 (.underSpecial))))
  decide +kernel

private def s198 : State := ([⟨13009,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],31589)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_198 : Closed s198.1 s198.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [31,7,3,5,19,3] (.underSpecial))
  decide +kernel

private def s199 : State := ([⟨13121,1,false⟩,⟨97,4,false⟩,⟨19,8,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],30931)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_199 : Closed s199.1 s199.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .exp 4 (.exp 3 (.prime (.above) (.gap [3,5] (.under))) (.underSpecial)) (.raise 30949 (.exp 3 (.prime (.above) (.gap [3,13,5,3,83,7,3,5,173,3] (.under))) (.underSpecial))))
  decide +kernel

private def s200 : State := ([⟨13159,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13161)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_200 : Closed s200.1 s200.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 30211 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial))))
  decide +kernel

private def s201 : State := ([⟨13309,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],29449)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_201 : Closed s201.1 s201.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.underSpecial)))
  decide +kernel

private def s202 : State := ([⟨13477,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13479)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_202 : Closed s202.1 s202.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 28659 (.raiseSpecial (.gap [53,5,3,7,23,3,5] (.underSpecial))))
  decide +kernel

private def s203 : State := ([⟨14083,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14085)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_203 : Closed s203.1 s203.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 26257 (.underSpecial))
  decide +kernel

private def s204 : State := ([⟨14593,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],24785)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_204 : Closed s204.1 s204.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5,7,3,13] (.underSpecial))
  decide +kernel

private def s205 : State := ([⟨14923,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],23763)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_205 : Closed s205.1 s205.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.raise 24043 (.underSpecial))))
  decide +kernel

private def s206 : State := ([⟨23813,1,false⟩,⟨15031,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],23815)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_206 : Closed s206.1 s206.2 := by
  apply check_sound (hyp := []) (primes := [11])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime11)
    (tree := .exp 4 (.excluded 4 11) (.noSpecial))
  decide +kernel

private def s207 : State := ([⟨15817,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],21799)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_207 : Closed s207.1 s207.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [19] (.underSpecial)))
  decide +kernel

private def s208 : State := ([⟨16339,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],20897)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_208 : Closed s208.1 s208.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .exp 4 (.excluded 4 31) (.raise 21097 (.underSpecial)))
  decide +kernel

private def s209 : State := ([⟨16447,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,10,false⟩],20897)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_209 : Closed s209.1 s209.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 20919 (.underSpecial))
  decide +kernel

private def s210 : State := ([⟨16987,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],19925)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_210 : Closed s210.1 s210.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5] (.underSpecial))
  decide +kernel

private def s211 : State := ([⟨16993,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16995)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_211 : Closed s211.1 s211.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 19901 (.raiseSpecial (.gap [5] (.underSpecial))))
  decide +kernel

private def s212 : State := ([⟨17839,2,false⟩,⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],18953)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_212 : Closed s212.1 s212.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [11,5,3] (.underSpecial))
  decide +kernel

private def s213 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17981)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_213 : Closed s213.1 s213.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.raise 18697 (.gap [7,3] (.exp 4 (.excluded 4 31) (.raise 18871 (.gap [113,3,5,43,3,79,23,3,11,13,3,7,5,3] (.prime (.noSpecial) (.gap [41,3,5,7,3] (.under)))))))) (.underSpecial))
  decide +kernel

private def s214 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17851)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_214 : Closed s214.1 s214.2 := by
  apply check_sound (hyp := [s213]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_213)
    (by simp)
    (tree := .prime (.raise 18841 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,5,7,3,53] (.prime (.raise 18827 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,17,107,3,61,5,3,19] (.prime (.raise 18807 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,5,31,3] (.prime (.underSpecial) (.gap [29,3,11,7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 18775 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,5,19,3] (.prime (.underSpecial) (.prime (.raise 18761 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,7] (.prime (.raise 18755 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,79,5,3] (.prime (.underSpecial) (.gap [7,3,5,131,3,29,13,3] (.prime (.underSpecial) (.prime (.raise 18721 (.underSpecial)) (.gap [3,11,5,3,7] (.prime (.raise 18709 (.underSpecial)) (.gap [3,5] (.prime (.raise 18703 (.underSpecial)) (.gap [3] (.use 0))))))))))))))))))))))))))))
  decide +kernel

private def s215 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17669)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_215 : Closed s215.1 s215.2 := by
  apply check_sound (hyp := [s212,s214]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_212
    · exact manyThree_214)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [41,3,5,11,3] (.prime (.underSpecial) (.prime (.raise 19031 (.underSpecial)) (.gap [3,23,7,3,13,5,3,11,31,3,5] (.prime (.raise 19003 (.underSpecial)) (.gap [3,89] (.prime (.raise 18997 (.underSpecial)) (.gap [3,7,13,3,37,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 18969 (.underSpecial)) (.gap [3,113,11,3] (.prime (.underSpecial) (.prime (.raise 18955 (.underSpecial)) (.gap [3,41,5,3,7] (.prime (.raise 18943 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,5,109,3,13,7,3,29,23,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 18909 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,5,13,3,7,19,3] (.prime (.underSpecial) (.gap [11,3,47,5,3,103,71,3,5] (.prime (.raise 18867 (.raiseSpecial (.gap [11,5,3] (.underSpecial)))) (.gap [3,11,17,3] (.prime (.underSpecial) (.prime (.raise 18855 (.raiseSpecial (.use 0))) (.gap [3,7,5,3,13] (.use 1)))))))))))))))))))))))))))))))
  decide +kernel

private def s216 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17483)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_216 : Closed s216.1 s216.2 := by
  apply check_sound (hyp := [s215]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_215)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 19259 (.underSpecial)) (.gap [3,5] (.prime (.raise 19251 (.underSpecial)) (.gap [3,11,23,3,7] (.prime (.raise 19237 (.underSpecial)) (.gap [3,83,5,3] (.prime (.underSpecial) (.gap [7,3,5,17,3,47,89,3,13] (.prime (.raise 19201 (.underSpecial)) (.gap [3,53,5,3,7] (.prime (.raise 19187 (.underSpecial)) (.gap [3,5,97,3,17,7,3,11] (.prime (.raise 19165 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 19151 (.underSpecial)) (.gap [3,5,43,3,7,73,3] (.prime (.underSpecial) (.prime (.raise 19129 (.underSpecial)) (.gap [3,29,5,3] (.prime (.underSpecial) (.gap [11,3,5,79,3,67] (.prime (.raise 19101 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3,7,5,3,31,13,3,5,7,3,19,127,3] (.prime (.underSpecial) (.prime (.raise 19059 (.underSpecial)) (.gap [3,17,5,3] (.use 0)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s217 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17333)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_217 : Closed s217.1 s217.2 := by
  apply check_sound (hyp := [s216]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_216)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 19445 (.underSpecial)) (.gap [3,5,11,3] (.prime (.underSpecial) (.gap [7,3,17] (.prime (.raise 19421 (.underSpecial)) (.gap [3,97,5,3,11,29,3,5] (.prime (.raise 19399 (.underSpecial)) (.gap [3,7] (.prime (.raise 19391 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 19385 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,127] (.prime (.raise 19369 (.underSpecial)) (.gap [3,5,13,3,23,11,3] (.prime (.underSpecial) (.prime (.raise 19347 (.underSpecial)) (.gap [3,7,5,3,29] (.prime (.raise 19333 (.underSpecial)) (.gap [3,5,7,3,107] (.prime (.raise 19317 (.underSpecial)) (.gap [3,73] (.prime (.raise 19311 (.underSpecial)) (.gap [3,31,5,3,13,19,3,5] (.prime (.raise 19289 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [101,3] (.prime (.underSpecial) (.gap [7,3] (.use 0)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s218 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17137)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_218 : Closed s218.1 s218.2 := by
  apply check_sound (hyp := [s217]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_217)
    (by simp)
    (tree := .prime (.raise 19707 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,61,7,3,13,11,3,17,5,3] (.prime (.underSpecial) (.gap [131,3,5] (.prime (.raise 19667 (.underSpecial)) (.gap [3,7,13,3,89,41,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 19637 (.underSpecial)) (.gap [3,5,29,3,103] (.prime (.raise 19621 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 19613 (.underSpecial)) (.gap [3,7,5,3,67,17,3,5,7,3] (.prime (.underSpecial) (.gap [19,3,11] (.prime (.raise 19575 (.underSpecial)) (.gap [3,43,5,3,47,13,3,5] (.prime (.raise 19551 (.underSpecial)) (.gap [3,41,61,3,31,7,3,23,5,3,37,11,3,5,59,3] (.prime (.underSpecial) (.prime (.raise 19505 (.underSpecial)) (.gap [3,7] (.prime (.raise 19497 (.underSpecial)) (.gap [3,11,5,3,19,7,3,5] (.prime (.raise 19475 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.gap [13,3] (.use 0))))))))))))))))))))))))))))))))))
  decide +kernel

private def s219 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16995)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_219 : Closed s219.1 s219.2 := by
  apply check_sound (hyp := [s218]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_218)
    (by simp)
    (tree := .gap [3,23,89,3,7,5,3,73] (.prime (.raise 19877 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5,7,3] (.prime (.underSpecial) (.gap [29,3] (.prime (.underSpecial) (.prime (.raise 19853 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 19837 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5] (.prime (.raise 19827 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,17] (.prime (.raise 19819 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,37,7,3,113,5,3,13,43,3,5] (.prime (.raise 19787 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,19,11,3,7,23,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 19747 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,71,109,3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.gap [5,3,7,37,3,5] (.use 0)))))))))))))))))))))))))))))
  decide +kernel

private def s220 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16831)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_220 : Closed s220.1 s220.2 := by
  apply check_sound (hyp := [s210,s211,s219]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_210
    · exact manyThree_211
    · exact manyThree_219)
    (by simp)
    (tree := .prime (.raise 20129 (.underSpecial)) (.gap [3,5,113,3,11] (.prime (.raise 20111 (.underSpecial)) (.gap [3,17,7,3,19,5,3,23,13,3,5,101,3] (.prime (.underSpecial) (.gap [47,3,7] (.prime (.raise 20061 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5,61,3] (.prime (.underSpecial) (.prime (.raise 20027 (.underSpecial)) (.gap [3,11,37,3,13,5,3,7] (.prime (.raise 20001 (.underSpecial)) (.gap [3,5] (.prime (.raise 19993 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3,17,11,3,5,31,3,7] (.prime (.raise 19943 (.underSpecial)) (.gap [3,19,71,3,11,5,3] (.prime (.underSpecial) (.prime (.raise 19917 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5] (.prime (.raise 19909 (.raiseSpecial (.use 0))) (.gap [3,13] (.prime (.use 1) (.use 2))))))))))))))))))))))))))))))))))
  decide +kernel

private def s221 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16633)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_221 : Closed s221.1 s221.2 := by
  apply check_sound (hyp := [s220]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_220)
    (by simp)
    (tree := .prime (.raise 20419 (.underSpecial)) (.gap [3,127,7,3,11,5,3] (.prime (.underSpecial) (.prime (.raise 20393 (.underSpecial)) (.gap [3,5] (.prime (.raise 20383 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [19,3,7,79,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5,11,3] (.prime (.underSpecial) (.prime (.raise 20329 (.underSpecial)) (.gap [3,59] (.prime (.raise 20321 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,17,3,5,73,3,23,7,3,43] (.prime (.raise 20277 (.underSpecial)) (.gap [3,29,5,3,19] (.prime (.raise 20259 (.underSpecial)) (.gap [3,5] (.prime (.raise 20249 (.underSpecial)) (.gap [3,7,11,3,13] (.prime (.raise 20233 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,41,31,3,5,19,3,97,13,3] (.prime (.underSpecial) (.gap [103,3,7,5,3,107,53,3,5,7,3] (.prime (.underSpecial) (.gap [17,3,67,11,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s222 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16453)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_222 : Closed s222.1 s222.2 := by
  apply check_sound (hyp := [s221]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_221)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 20697 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 20909 (.underSpecial))))) (.gap [3,7,109,3,101,5,3,43,7,3,5] (.prime (.raise 20659 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [53,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [5,3,7,29,3,5,17,3,11,7,3,83] (.prime (.raise 20593 (.underSpecial)) (.gap [3,13,5,3] (.prime (.underSpecial) (.gap [61,3,5,23,3,7,71,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3,29] (.prime (.raise 20529 (.underSpecial)) (.gap [3,5] (.prime (.raise 20519 (.underSpecial)) (.gap [3,73] (.prime (.raise 20511 (.underSpecial)) (.gap [3,11,59,3,7,5,3,53,47,3,5,7,3,13] (.prime (.raise 20465 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3,37,5,3] (.prime (.underSpecial) (.gap [11,3,5,13,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))
  decide +kernel

private def s223 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16349)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_223 : Closed s223.1 s223.2 := by
  apply check_sound (hyp := [s209,s222]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_209
    · exact manyThree_222)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [83,3,5,11,3] (.prime (.underSpecial) (.prime (.raise 20841 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 21057 (.underSpecial))))) (.gap [3,13] (.prime (.raise 20831 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 21047 (.underSpecial))))) (.gap [3,7,5,3,11] (.prime (.raise 20813 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 21027 (.underSpecial))))) (.gap [3,5,7,3,37,13,3,19,23,3,47,5,3,61] (.prime (.raise 20763 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 20979 (.underSpecial))))) (.gap [3,5] (.prime (.raise 20755 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 20969 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,17,41,3,5] (.prime (.raise 20707 (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))) (.gap [3] (.prime (.underSpecial) (.use 1)))))))))))))))))))))))
  decide +kernel

private def s224 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],16141)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_224 : Closed s224.1 s224.2 := by
  apply check_sound (hyp := [s208,s223]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_208
    · exact manyThree_223)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.raise 21213 (.underSpecial)) (.gap [3,5,67,3,31,29,3,107,11,3,7,5,3,19,103,3,5,7,3,11] (.prime (.raise 21141 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 21131 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,97,17,3,5,19,3,13,31,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 21059 (.underSpecial)) (.gap [3,5,13,3,109,37,3,7] (.prime (.raise 21029 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,71,7,3,5] (.prime (.raise 20999 (.underSpecial)) (.gap [3,53] (.prime (.raise 20989 (.underSpecial)) (.gap [3,41,73,3,19,5,3,7,11,3,5,43,3] (.prime (.underSpecial) (.gap [7,3,23,47,3,11,5,3] (.prime (.underSpecial) (.gap [19,3,5,29,3,7] (.prime (.raise 20891 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 21107 (.underSpecial))))) (.gap [3,17] (.prime (.raise 20881 (.raiseSpecial (.use 0))) (.gap [3,59,5,3] (.use 1)))))))))))))))))))))))))))))))))
  decide +kernel

private def s225 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15961)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_225 : Closed s225.1 s225.2 := by
  apply check_sound (hyp := [s224]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_224)
    (by simp)
    (tree := .gap [11,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 21511 (.underSpecial)) (.gap [3,13,19,3,11,5,3,59] (.prime (.raise 21477 (.underSpecial)) (.gap [3,5,17,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [7,3,67,5,3,83,37,3,5,11,3,17] (.prime (.raise 21403 (.underSpecial)) (.gap [3,7,43,3,61,5,3,11,7,3,5] (.prime (.raise 21359 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 21349 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 21339 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,13,3,5] (.prime (.raise 21307 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.gap [5,3,89] (.prime (.raise 21265 (.underSpecial)) (.gap [3,5,71,3,7,23,3] (.prime (.underSpecial) (.gap [127,3,13,5,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s226 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15819)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_226 : Closed s226.1 s226.2 := by
  apply check_sound (hyp := [s225]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_225)
    (by simp)
    (tree := .gap [3,13] (.prime (.raise 21789 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,7,11,3,71,5,3,47,7,3,5,13,3,11,83,3,101] (.prime (.raise 21721 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,29,5,3,7,59,3,5] (.prime (.raise 21687 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.prime (.raise 21665 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,23,5,3,13] (.prime (.raise 21643 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,5] (.prime (.raise 21631 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,7] (.prime (.raise 21621 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3,11] (.prime (.raise 21609 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,17,89,3,5] (.prime (.raise 21575 (.underSpecial)) (.gap [3,19,107,3,37,41,3,7,5,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))
  decide +kernel

private def s227 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15667)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_227 : Closed s227.1 s227.2 := by
  apply check_sound (hyp := [s207,s226]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_207
    · exact manyThree_226)
    (by simp)
    (tree := .prime (.raise 22091 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,61] (.prime (.raise 22067 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,29,13,3,5,11,3,7,41,3,113,23,3,19,5,3,11,79,3,5] (.prime (.raise 21973 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 21961 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 21949 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [19,3,5,7,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3,31,43,3,5] (.prime (.raise 21857 (.raiseSpecial (.gap [19] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [97,3,5] (.prime (.raise 21799 (.use 0)) (.use 1))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s228 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15495)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_228 : Closed s228.1 s228.2 := by
  apply check_sound (hyp := [s227]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_227)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [11,3,37,5,3,13] (.prime (.raise 22409 (.underSpecial)) (.gap [3,5,59,3,11,19,3] (.prime (.underSpecial) (.gap [53,3,7,5,3,41] (.prime (.raise 22347 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.gap [103,3,47] (.prime (.raise 22309 (.underSpecial)) (.gap [3,79,5,3] (.prime (.underSpecial) (.gap [23,3,5,37,3] (.prime (.underSpecial) (.prime (.raise 22261 (.underSpecial)) (.gap [3,11,7,3,31,5,3,19] (.prime (.raise 22225 (.underSpecial)) (.gap [3,5] (.prime (.raise 22211 (.underSpecial)) (.gap [3,67,13,3,7] (.prime (.raise 22187 (.underSpecial)) (.gap [3,17,5,3] (.prime (.underSpecial) (.gap [7,3,5,19,3] (.prime (.underSpecial) (.prime (.raise 22139 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 22127 (.underSpecial)) (.gap [3,11,5,3,7] (.prime (.raise 22103 (.underSpecial)) (.gap [3,5] (.use 0)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s229 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15359)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_229 : Closed s229.1 s229.2 := by
  apply check_sound (hyp := [s228]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_228)
    (by simp)
    (tree := .prime (.underSpecial) (.prime (.raise 22731 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,5,11,3,19] (.prime (.raise 22703 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 22665 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,5,89,3] (.prime (.underSpecial) (.gap [73,3,7,19,3] (.prime (.underSpecial) (.gap [5,3,17,7,3,5] (.prime (.raise 22587 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,13,11,3,43] (.prime (.raise 22561 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 22535 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [31,3] (.prime (.underSpecial) (.gap [5,3,23,113,3,5,17,3,7] (.prime (.raise 22447 (.underSpecial)) (.use 0)))))))))))))))))))))))))))))))
  decide +kernel

private def s230 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15233)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_230 : Closed s230.1 s230.2 := by
  apply check_sound (hyp := [s229]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_229)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 22997 (.underSpecial)) (.gap [3,5,79,3,101,7,3,11] (.prime (.raise 22957 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 22931 (.underSpecial)) (.gap [3,5] (.prime (.raise 22917 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.prime (.raise 22889 (.underSpecial)) (.gap [3,41,5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 22849 (.underSpecial)) (.gap [3,61] (.prime (.raise 22835 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,17] (.prime (.raise 22823 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 22797 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,5,7,3,23,67,3,103] (.prime (.raise 22757 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial)))) (.gap [3,13,5,3] (.use 0))))))))))))))))))))))))))))))
  decide +kernel

private def s231 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],15063)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_231 : Closed s231.1 s231.2 := by
  apply check_sound (hyp := [s230]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_230)
    (by simp)
    (tree := .gap [3,5,13,3,7] (.prime (.raise 23391 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.gap [5,3,79] (.prime (.raise 23349 (.underSpecial)) (.gap [3,5,31,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [29,3,7,5,3,13] (.prime (.raise 23277 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.gap [37,3] (.prime (.underSpecial) (.prime (.raise 23235 (.underSpecial)) (.gap [3,19,5,3] (.prime (.underSpecial) (.gap [109,3,5,23,3] (.prime (.underSpecial) (.gap [59,3,29,7,3] (.prime (.underSpecial) (.gap [5,3,43,17,3,5] (.prime (.raise 23123 (.underSpecial)) (.gap [3,11] (.prime (.raise 23109 (.underSpecial)) (.gap [3,7] (.prime (.raise 23095 (.underSpecial)) (.gap [3,23,5,3,67,7,3,5] (.prime (.raise 23053 (.underSpecial)) (.gap [3,31,13,3] (.prime (.underSpecial) (.gap [97,3] (.use 0)))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s232 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14929)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_232 : Closed s232.1 s232.2 := by
  apply check_sound (hyp := [s206,s231]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_206
    · exact manyThree_231)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 23747 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 24027 (.underSpecial))))) (.gap [3,109,5,3] (.prime (.underSpecial) (.gap [67,3,5] (.prime (.raise 23701 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 23981 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [19,3] (.prime (.underSpecial) (.gap [7,3,13,5,3] (.prime (.underSpecial) (.gap [11,3,5,17,3,71] (.prime (.raise 23611 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 23889 (.underSpecial))))) (.gap [3,7,13,3,11,5,3,53,7,3,5,43,3,17] (.prime (.raise 23537 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [23,3,83,5,3,7] (.prime (.raise 23493 (.raiseSpecial (.prime (.exp 5 (.excluded 5 31) (.use 0)) (.underSpecial)))) (.gap [3,5,11,3,13,7,3,41,101,3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 23421 (.underSpecial)) (.use 1))))))))))))))))))))))))
  decide +kernel

private def s233 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14761)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_233 : Closed s233.1 s233.2 := by
  apply check_sound (hyp := [s205,s232]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_205
    · exact manyThree_232)
    (by simp)
    (tree := .gap [29,3,5] (.prime (.raise 24169 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,7] (.prime (.raise 24137 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,23,7,3,5] (.prime (.raise 24089 (.underSpecial)) (.gap [3,19,113,3,13,59,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 24025 (.underSpecial)) (.gap [3,5] (.prime (.raise 24009 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,37,11,3] (.prime (.underSpecial) (.gap [5,3,31] (.prime (.raise 23947 (.underSpecial)) (.gap [3,5,83,3,7,89,3] (.prime (.underSpecial) (.prime (.raise 23901 (.underSpecial)) (.gap [3,107,5,3] (.prime (.underSpecial) (.gap [23,3,5] (.prime (.raise 23855 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [53,3] (.prime (.underSpecial) (.gap [47,3,7,5,3,17,13,3,5,7,3,43] (.prime (.raise 23763 (.use 0)) (.gap [3,11] (.use 1)))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s234 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14623)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_234 : Closed s234.1 s234.2 := by
  apply check_sound (hyp := [s233]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_233)
    (by simp)
    (tree := .gap [7,3] (.prime (.underSpecial) (.prime (.raise 24547 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5,97,3,7] (.prime (.raise 24481 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [107,3,11,5,3] (.prime (.underSpecial) (.gap [17,3,5,13,3,53] (.prime (.raise 24397 (.underSpecial)) (.gap [3,19,37,3,7,5,3] (.prime (.underSpecial) (.gap [61,3,5,7,3,47] (.prime (.raise 24315 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [41,3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 24265 (.underSpecial)) (.gap [3,5] (.prime (.raise 24249 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s235 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14449)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_235 : Closed s235.1 s235.2 := by
  apply check_sound (hyp := [s204,s234]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_204
    · exact manyThree_234)
    (by simp)
    (tree := .prime (.raise 25071 (.underSpecial)) (.gap [3,97,5,3,19] (.prime (.raise 25035 (.underSpecial)) (.gap [3,5,17,3,29,41,3,31] (.prime (.raise 24983 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [43,3,5,7,3,17] (.prime (.raise 24911 (.underSpecial)) (.gap [3,89,11,3,23,5,3] (.prime (.underSpecial) (.gap [13,3,5,73,3,11] (.prime (.raise 24823 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 24771 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial)))) (.gap [3,5] (.prime (.raise 24753 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 24735 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial)))) (.gap [3,7,17,3,13,5,3,61,7,3,5,29,3] (.prime (.underSpecial) (.prime (.raise 24649 (.raiseSpecial (.use 0))) (.gap [3,11,13,3,17,5,3,7,19,3,5,47,3] (.prime (.underSpecial) (.use 1)))))))))))))))))))))))))))))))
  decide +kernel

private def s236 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14303)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_236 : Closed s236.1 s236.2 := by
  apply check_sound (hyp := [s235]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_235)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3,41,11,3,5,103,3] (.prime (.underSpecial) (.prime (.raise 25461 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3,13] (.prime (.raise 25403 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3,5] (.prime (.raise 25385 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3,113,31,3,7,83,3,53,5,3] (.prime (.underSpecial) (.gap [7,3,5,11,3,73,19,3] (.prime (.underSpecial) (.prime (.raise 25255 (.underSpecial)) (.gap [3,37,5,3,7] (.prime (.raise 25217 (.underSpecial)) (.gap [3,5] (.prime (.raise 25199 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,13] (.prime (.raise 25163 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,47] (.prime (.raise 25127 (.underSpecial)) (.gap [3,5] (.prime (.raise 25109 (.underSpecial)) (.gap [3,7,11,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))
  decide +kernel

private def s237 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],14085)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_237 : Closed s237.1 s237.2 := by
  apply check_sound (hyp := [s236]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_236)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [73,3,17,5,3,23,59,3,5] (.prime (.raise 26173 (.underSpecial)) (.gap [3,103,11,3,19,7,3,29,5,3,71,13,3,5,67,3,79] (.prime (.raise 26051 (.underSpecial)) (.gap [3,7] (.prime (.raise 26029 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5,31,3,37] (.prime (.raise 25949 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,13,5,3,7,23,3,5] (.prime (.raise 25869 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.gap [13,3,61,5,3,59] (.prime (.raise 25789 (.underSpecial)) (.gap [3,5,41,3,7,43,3,23,29,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 25691 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3,5,53,3,13,17,3,11,19,3,7,5,3,109] (.prime (.raise 25595 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3,5,7,3,31] (.prime (.raise 25555 (.raiseSpecial (.gap [43] (.underSpecial)))) (.gap [3,17,79,3] (.use 0)))))))))))))))))))))))))))))))))
  decide +kernel

private def s238 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13923)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_238 : Closed s238.1 s238.2 := by
  apply check_sound (hyp := [s203,s237]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_203
    · exact manyThree_237)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [3,5,19,3] (.prime (.underSpecial) (.prime (.raise 26793 (.underSpecial)) (.gap [3,7,53,3,73,5,3,13,7,3,5,17,3,23] (.prime (.raise 26683 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 27039 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [61,3,89,5,3,7,11,3,5,71,3,17,7,3] (.prime (.underSpecial) (.prime (.raise 26553 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 26905 (.underSpecial))))) (.gap [3,11,5,3] (.prime (.underSpecial) (.prime (.raise 26511 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 26861 (.underSpecial))))) (.gap [3,5,107,3,7,37,3,13] (.prime (.raise 26445 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 26795 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,101,19,3,5,11,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [17,3,7,5,3,11] (.prime (.raise 26297 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.use 0) (.use 1)))))))))))))))))))))))))))
  decide +kernel

private def s239 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13781)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_239 : Closed s239.1 s239.2 := by
  apply check_sound (hyp := [s238]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_238)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [7,3,17] (.prime (.raise 27343 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 27715 (.underSpecial))))) (.gap [3,13,5,3] (.prime (.underSpecial) (.gap [37,3,5] (.prime (.raise 27273 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3,7,19,3,41,13,3,23,5,3] (.prime (.underSpecial) (.prime (.raise 27179 (.underSpecial)) (.gap [3,5,101,3] (.prime (.underSpecial) (.gap [109,3,61,11,3,7,5,3] (.prime (.underSpecial) (.gap [83,3,5,7,3,11] (.prime (.raise 27019 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 26995 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,17,29,3,5,13,3] (.prime (.underSpecial) (.prime (.raise 26905 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,31] (.prime (.raise 26839 (.underSpecial)) (.use 0)))))))))))))))))))))))))))))))
  decide +kernel

private def s240 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13679)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_240 : Closed s240.1 s240.2 := by
  apply check_sound (hyp := [s239]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_239)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.underSpecial) (.prime (.raise 27779 (.underSpecial)) (.gap [3,5] (.prime (.raise 27753 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 27729 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,71,5,3] (.prime (.underSpecial) (.prime (.raise 27655 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 28037 (.underSpecial))))) (.gap [3,5,11,3] (.prime (.underSpecial) (.prime (.raise 27607 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 27987 (.underSpecial))))) (.gap [3,7] (.prime (.raise 27583 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 27961 (.underSpecial))))) (.gap [3,31,5,3,11,7,3,5,59,3] (.prime (.underSpecial) (.gap [17,3] (.prime (.underSpecial) (.prime (.raise 27461 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 27837 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,47,3,5,23,3] (.use 0))))))))))))))))))))))))))
  decide +kernel

private def s241 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13479)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_241 : Closed s241.1 s241.2 := by
  apply check_sound (hyp := [s240]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_240)
    (by simp)
    (tree := .gap [3,13,97,3] (.prime (.underSpecial) (.gap [7,3,103,5,3] (.prime (.underSpecial) (.gap [23,3,5,13,3,59] (.prime (.raise 28497 (.raiseSpecial (.gap [53,5,3,7,23,3,5] (.underSpecial)))) (.gap [3,7,11,3] (.prime (.underSpecial) (.gap [5,3,83,7,3,5] (.prime (.raise 28391 (.raiseSpecial (.gap [53,5,3,7,23,3,5] (.underSpecial)))) (.gap [3,11,29,3,19,17,3] (.prime (.underSpecial) (.gap [5,3,7,71,3,5] (.prime (.raise 28261 (.raiseSpecial (.gap [53,5,3,7,23,3,5] (.underSpecial)))) (.gap [3,41,7,3] (.prime (.underSpecial) (.gap [37,3,17,5,3,107] (.prime (.raise 28157 (.underSpecial)) (.gap [3,5] (.prime (.raise 28131 (.underSpecial)) (.gap [3,7,61,3,11,31,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [53,3,5] (.prime (.raise 28003 (.underSpecial)) (.gap [3,43] (.prime (.raise 27979 (.underSpecial)) (.gap [3,13,23,3,7,5,3] (.prime (.underSpecial) (.gap [11,3,5,7,3,19,13,3,79] (.prime (.raise 27827 (.underSpecial)) (.gap [3,11,5,3] (.use 0))))))))))))))))))))))))))))))))))
  decide +kernel

private def s242 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13311)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_242 : Closed s242.1 s242.2 := by
  apply check_sound (hyp := [s202,s241]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_202
    · exact manyThree_241)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [5,3,19,7,3,5] (.prime (.raise 29361 (.raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [67,3] (.prime (.underSpecial) (.prime (.raise 29303 (.raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.underSpecial)))) (.gap [3,11,5,3,7,13,3,5,19,3,31,7,3] (.prime (.underSpecial) (.gap [29,3,43,5,3,17] (.prime (.raise 29103 (.underSpecial)) (.gap [3,5,11,3,7,59,3] (.prime (.underSpecial) (.prime (.raise 29019 (.underSpecial)) (.gap [3,13,5,3,11] (.prime (.raise 28963 (.underSpecial)) (.gap [3,5] (.prime (.raise 28935 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [31,3,29,13,3,7,5,3,89] (.prime (.raise 28823 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [43,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.prime (.use 0) (.use 1)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s243 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13161)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_243 : Closed s243.1 s243.2 := by
  apply check_sound (hyp := [s201,s242]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_201
    · exact manyThree_242)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [5,3,13] (.prime (.raise 30149 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3,5] (.prime (.raise 30117 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3,7] (.prime (.raise 30085 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [11,3,79,5,3,67,43,3,5,47,3,11,73,3] (.prime (.underSpecial) (.prime (.raise 29901 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [101,3,5,7,3] (.prime (.underSpecial) (.gap [17,3,13] (.prime (.raise 29747 (.underSpecial)) (.gap [3,29,5,3] (.prime (.underSpecial) (.gap [89,3,5] (.prime (.raise 29657 (.underSpecial)) (.gap [3,23,13,3,11,7,3,37,5,3,97] (.prime (.raise 29539 (.raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 29509 (.raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.underSpecial)))) (.gap [3,47,53,3,7] (.prime (.raise 29449 (.use 0)) (.use 1))))))))))))))))))))))))))))))
  decide +kernel

private def s244 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],13033)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_244 : Closed s244.1 s244.2 := by
  apply check_sound (hyp := [s199,s200,s243]) (primes := [11,31,701])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_199
    · exact manyThree_200
    · exact manyThree_243)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime701)
    (tree := .prime (.raise 30897 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [31,3,5,11,3,37] (.prime (.raise 30731 (.underSpecial)) (.gap [3,73,7,3,17,5,3,11,103,3,5,23,3,13] (.prime (.raise 30565 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3,7] (.prime (.raise 30533 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5,13,3] (.prime (.raise 30409 (.gap [47,3,17,5,3,19,29,3,5] (.exp 4 (.excluded 4 31) (.raise 30869 (.exp 3 (.excluded 3 11) (.raise 30929 (.gap [157] (.exp 2 (.excluded 2 701) (.use 0))))))))) (.gap [11,3] (.prime (.underSpecial) (.gap [19,3,23,5,3,7,17,3,5] (.prime (.raise 30275 (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,59] (.prime (.use 1) (.use 2))))))))))))))))))))))))))))
  decide +kernel

private def s245 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12907)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_245 : Closed s245.1 s245.2 := by
  apply check_sound (hyp := [s198,s244]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_198
    · exact manyThree_244)
    (by simp)
    (tree := .prime (.raise 31629 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [37,3] (.prime (.underSpecial) (.prime (.raise 31557 (.raiseSpecial (.gap [31,7,3,5,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,67,3,5,17,3] (.prime (.underSpecial) (.gap [7,3,11,23,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [13,3,5] (.prime (.raise 31275 (.raiseSpecial (.gap [31,7,3,5,19,3] (.underSpecial)))) (.gap [3,7] (.prime (.raise 31241 (.raiseSpecial (.gap [31,7,3,5,19,3] (.underSpecial)))) (.gap [3,19] (.prime (.raise 31205 (.raiseSpecial (.gap [31,7,3,5,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,31,11,3,5,41,3] (.prime (.underSpecial) (.prime (.raise 31067 (.raiseSpecial (.gap [31,7,3,5,19,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 31033 (.raiseSpecial (.use 0))) (.gap [3,7,5,3,47,29,3,5,7,3,83] (.use 1))))))))))))))))))))))))))))))
  decide +kernel

private def s246 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12791)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_246 : Closed s246.1 s246.2 := by
  apply check_sound (hyp := [s245]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_245)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [11,3,67] (.prime (.raise 32297 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 32819 (.underSpecial))))) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [23,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 32145 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 32661 (.underSpecial))))) (.gap [3,101] (.prime (.raise 32109 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 32623 (.underSpecial))))) (.gap [3,41,5,3,37] (.prime (.raise 32033 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3,5,29,3,71] (.prime (.raise 31959 (.raiseSpecial (.prime (.exp 5 (.excluded 5 31) (.exp 4 (.excluded 4 11) (.noSpecial))) (.underSpecial)))) (.gap [3,13,7,3,19,5,3,17,61,3,5,79,3,11,13,3,7] (.prime (.raise 31739 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.use 0))))))))))))))))))))))
  decide +kernel

private def s247 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12643)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_247 : Closed s247.1 s247.2 := by
  apply check_sound (hyp := [s196,s197,s246]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_196
    · exact manyThree_197
    · exact manyThree_246)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [47,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5,53,3] (.prime (.underSpecial) (.gap [19,3,7,31,3,11,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 32965 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3,13] (.prime (.raise 32925 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3,97,71,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 32805 (.underSpecial)) (.gap [3,5,11,3,29,7,3,47] (.prime (.raise 32687 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11,41,3,5] (.prime (.raise 32569 (.underSpecial)) (.gap [3,7] (.prime (.raise 32529 (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))) (.gap [3,17,113,3,53,5,3,13] (.prime (.raise 32413 (.use 1)) (.gap [3,5,19,3] (.use 2))))))))))))))))))))))))))))))
  decide +kernel

private def s248 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12527)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_248 : Closed s248.1 s248.2 := by
  apply check_sound (hyp := [s195,s247]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_195
    · exact manyThree_247)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [11,3,83,5,3] (.prime (.underSpecial) (.prime (.raise 34067 (.raiseSpecial (.gap [5,11,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 34023 (.raiseSpecial (.gap [5,11,3] (.underSpecial)))) (.gap [3,7] (.prime (.raise 33979 (.raiseSpecial (.gap [5,11,3] (.underSpecial)))) (.gap [3,29,19,3,17,5,3] (.prime (.underSpecial) (.gap [13,3,5] (.prime (.raise 33803 (.underSpecial)) (.gap [3,23] (.prime (.raise 33761 (.underSpecial)) (.gap [3,41] (.prime (.raise 33717 (.underSpecial)) (.gap [3,7,5,3,43] (.prime (.raise 33631 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 33547 (.underSpecial)) (.gap [3,11] (.prime (.raise 33503 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 34065 (.underSpecial))))) (.gap [3,13,5,3,73,17,3,5] (.prime (.raise 33377 (.raiseSpecial (.use 0))) (.gap [3] (.prime (.underSpecial) (.use 1))))))))))))))))))))))))))))
  decide +kernel

private def s249 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12409)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_249 : Closed s249.1 s249.2 := by
  apply check_sound (hyp := [s194,s248]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_194
    · exact manyThree_248)
    (by simp)
    (tree := .prime (.raise 35081 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 34985 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3,5,17,3,31] (.prime (.raise 34889 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,23,5,3,59] (.prime (.raise 34749 (.underSpecial)) (.gap [3,5] (.prime (.raise 34701 (.underSpecial)) (.gap [3,17,11,3,7,37,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 34471 (.raiseSpecial (.gap [5,11,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [29,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 34289 (.raiseSpecial (.gap [5,11,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 34245 (.use 0)) (.gap [3,19,7,3] (.use 1)))))))))))))))))))))))))))))))
  decide +kernel

private def s250 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12263)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_250 : Closed s250.1 s250.2 := by
  apply check_sound (hyp := [s249]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_249)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 36179 (.raiseSpecial (.gap [7] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [71,3,11] (.prime (.raise 36077 (.raiseSpecial (.gap [7] (.underSpecial)))) (.gap [3,19,5,3,7] (.prime (.raise 35973 (.raiseSpecial (.gap [7] (.underSpecial)))) (.gap [3,5,31,3,13,7,3,109,97,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5,13,3,7] (.prime (.raise 35619 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [53,3,11,5,3,17,47,3,5,83,3,89] (.prime (.raise 35371 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 35323 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3,7,5,3,13] (.prime (.raise 35225 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.underSpecial)))) (.gap [3,5,7,3] (.prime (.underSpecial) (.gap [79,3,19] (.use 0))))))))))))))))))))))))))))))
  decide +kernel

private def s251 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],12111)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_251 : Closed s251.1 s251.2 := by
  apply check_sound (hyp := [s193,s250]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_193
    · exact manyThree_250)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5,67,3,7,11,3,53,61,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.raise 37329 (.gap [3,7,37,3] (.exp 4 (.excluded 4 31) (.raise 38027 (.gap [11,17,3,73,5,3] (.exp 3 (.excluded 3 11) (.underSpecial))))))) (.gap [29,3,5] (.prime (.raise 37263 (.raiseSpecial (.gap [23] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 37207 (.raiseSpecial (.gap [23] (.underSpecial)))) (.gap [3,23,43,3,7,5,3,19,13,3,5,7,3,73,89,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [5,3,29] (.prime (.raise 36765 (.raiseSpecial (.gap [23] (.underSpecial)))) (.gap [3,5,19,3,11,17,3] (.prime (.underSpecial) (.gap [7,3,13,5,3] (.prime (.underSpecial) (.prime (.raise 36497 (.underSpecial)) (.gap [3,5,37,3] (.prime (.underSpecial) (.prime (.raise 36389 (.raiseSpecial (.use 0))) (.gap [3,7,13,3] (.use 1)))))))))))))))))))))))))))))
  decide +kernel

private def s252 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11981)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_252 : Closed s252.1 s252.2 := by
  apply check_sound (hyp := [s192,s251]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_192
    · exact manyThree_251)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [19,3,67,5,3,13,11,3,5] (.prime (.raise 38747 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [41,3,61,7,3,11,5,3,23,53,3,5] (.prime (.raise 38439 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 38377 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 39115 (.underSpecial))))) (.gap [3,7] (.prime (.raise 38317 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 39053 (.underSpecial))))) (.gap [3,17,5,3,31,7,3,5,11,3] (.prime (.underSpecial) (.prime (.raise 38077 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 38803 (.underSpecial))))) (.gap [3,13,47,3,43,5,3,7,107,3,5] (.prime (.raise 37839 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 38557 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.prime (.raise 37723 (.use 0)) (.use 1)))))))))))))))))))))))))
  decide +kernel

private def s253 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11841)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_253 : Closed s253.1 s253.2 := by
  apply check_sound (hyp := [s191,s252]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_191
    · exact manyThree_252)
    (by simp)
    (tree := .gap [3,13,5,3,17,7,3,5,71,3,29] (.prime (.raise 40327 (.raiseSpecial (.gap [11,13,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [11,3,31,5,3,7,109,3,5] (.prime (.raise 40053 (.raiseSpecial (.gap [11,13,3] (.underSpecial)))) (.gap [3,11,7,3] (.prime (.underSpecial) (.gap [73,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [43,3,5,17,3,7] (.prime (.raise 39649 (.raiseSpecial (.gap [11,13,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [79,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 39451 (.raiseSpecial (.gap [11,13,3] (.underSpecial)))) (.gap [3,5,13,3,17] (.prime (.raise 39321 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,11] (.prime (.raise 39257 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 39127 (.use 0)) (.gap [3,5,7,3] (.use 1))))))))))))))))))))))))))))))
  decide +kernel

private def s254 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11731)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_254 : Closed s254.1 s254.2 := by
  apply check_sound (hyp := [s189,s190,s253]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_189
    · exact manyThree_190
    · exact manyThree_253)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 41931 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 42815 (.underSpecial))))) (.gap [3,5,11,3,59] (.prime (.raise 41779 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 42655 (.underSpecial))))) (.gap [3,17,31,3,7,5,3,11,19,3,5,7,3,79,61,3] (.prime (.underSpecial) (.prime (.raise 41329 (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [13,3,5,47,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,53] (.prime (.raise 40821 (.raiseSpecial (.gap [101,109,3,5,79,3,7,31,3,11,37,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 40749 (.raiseSpecial (.gap [101,109,3,5,79,3,7,31,3,11,37,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 40679 (.raiseSpecial (.use 0))) (.gap [3,7] (.prime (.use 1) (.use 2))))))))))))))))))))))))))
  decide +kernel

private def s255 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11553)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_255 : Closed s255.1 s255.2 := by
  apply check_sound (hyp := [s188,s254]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_188
    · exact manyThree_254)
    (by simp)
    (tree := .gap [3,5,7,3,11,31,3,43,23,3,71,5,3] (.prime (.underSpecial) (.gap [37,3,5] (.prime (.raise 43881 (.raiseSpecial (.gap [5,47,3,11,7,3,31,13,3,151,5,3] (.underSpecial)))) (.gap [3,67] (.prime (.raise 43795 (.raiseSpecial (.gap [5,47,3,11,7,3,31,13,3,151,5,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,41,5,3,13,17,3,5] (.prime (.raise 43457 (.raiseSpecial (.gap [5,47,3,11,7,3,31,13,3,151,5,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [59,3,7,29,3] (.prime (.underSpecial) (.gap [5,3,103,7,3,5,19,3,61,43,3] (.prime (.underSpecial) (.gap [89,3,107,5,3,7,11,3,5] (.prime (.raise 42637 (.raiseSpecial (.gap [7,5,3,181] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,13] (.prime (.raise 42477 (.raiseSpecial (.gap [7,5,3,181] (.underSpecial)))) (.gap [3,11,5,3] (.prime (.underSpecial) (.prime (.raise 42319 (.raiseSpecial (.gap [7,5,3,181] (.underSpecial)))) (.gap [3,5,23,3,7,13,3] (.prime (.underSpecial) (.prime (.raise 42085 (.use 0)) (.gap [3,19,5,3,37] (.use 1))))))))))))))))))))))))))))))
  decide +kernel

private def s256 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11439)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_256 : Closed s256.1 s256.2 := by
  apply check_sound (hyp := [s187,s255]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_187
    · exact manyThree_255)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [3,17] (.prime (.raise 46077 (.raiseSpecial (.gap [137] (.raiseSpecial (.gap [17] (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.gap [107,3,13,5,3,7,73,3,5] (.prime (.raise 45693 (.raiseSpecial (.gap [137] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,23,13,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 45315 (.raiseSpecial (.gap [137] (.underSpecial)))) (.gap [3,5] (.prime (.raise 45223 (.raiseSpecial (.gap [137] (.underSpecial)))) (.gap [3,7] (.prime (.raise 45129 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 46153 (.raiseSpecial (.gap [137] (.underSpecial))))))) (.gap [3,37,17,3,29,5,3] (.prime (.underSpecial) (.gap [41,3,5] (.prime (.raise 44763 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 45771 (.underSpecial))))) (.gap [3,13,19,3,83,11,3,7,5,3] (.prime (.underSpecial) (.prime (.use 0) (.use 1)))))))))))))))))))))))))
  decide +kernel

private def s257 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11299)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_257 : Closed s257.1 s257.2 := by
  apply check_sound (hyp := [s186,s256]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_186
    · exact manyThree_256)
    (by simp)
    (tree := .prime (.raise 48571 (.raiseSpecial (.gap [5,191,3,7,11,3,29,37,3] (.underSpecial)))) (.gap [3,89,5,3,43] (.prime (.raise 48349 (.raiseSpecial (.gap [5,191,3,7,11,3,29,37,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 48241 (.raiseSpecial (.gap [5,191,3,7,11,3,29,37,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [13,3,47] (.prime (.raise 48023 (.raiseSpecial (.gap [13,5,3] (.raiseSpecial (.gap [5,191,3,7,11,3,29,37,3] (.underSpecial)))))) (.gap [3,7,5,3,17,11,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 47597 (.raiseSpecial (.gap [13,5,3] (.underSpecial)))) (.gap [3,41,37,3,11,5,3] (.prime (.underSpecial) (.gap [83,3,5,31,3,19] (.prime (.raise 47077 (.raiseSpecial (.gap [17] (.raiseSpecial (.gap [13,5,3] (.underSpecial)))))) (.gap [3,59,7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [13,3,5,11,3] (.prime (.underSpecial) (.gap [101,3,7,19,3] (.prime (.underSpecial) (.gap [5,3,11,7,3,5] (.prime (.raise 46175 (.use 0)) (.use 1)))))))))))))))))))))))))))
  decide +kernel

private def s258 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11173)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_258 : Closed s258.1 s258.2 := by
  apply check_sound (hyp := [s185,s257]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_185
    · exact manyThree_257)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 51045 (.raiseSpecial (.gap [149,7,3,131] (.underSpecial)))) (.gap [3] (.prime (.raise 50941 (.gap [11,3,5,13,3] (.exp 4 (.excluded 4 31) (.raise 52249 (.exp 3 (.excluded 3 11) (.underSpecial)))))) (.gap [7,3,53,5,3,67,19,3,5] (.prime (.raise 50551 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [149,7,3,131] (.underSpecial)))))) (.gap [3,23,17,3,7,11,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5,103,3,11,47,3,17] (.prime (.raise 49711 (.raiseSpecial (.gap [7,113,3,13,5,3] (.raiseSpecial (.gap [11] (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 49477 (.raiseSpecial (.gap [7,113,3,13,5,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 49363 (.raiseSpecial (.gap [7,113,3,13,5,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [7,3,19,59,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [29,3,5] (.prime (.raise 48793 (.use 0)) (.gap [3,7,23,3,11] (.use 1)))))))))))))))))))))))))
  decide +kernel

private def s259 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],11073)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_259 : Closed s259.1 s259.2 := by
  apply check_sound (hyp := [s184,s258]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_184
    · exact manyThree_258)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [3,5,11,3,7] (.prime (.raise 53013 (.raiseSpecial (.gap [5,73,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3,11,17,3,5,29,3,41] (.prime (.raise 52337 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 53719 (.raiseSpecial (.gap [5,73,3] (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 52203 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 53579 (.underSpecial))))) (.gap [3,7,5,3,31] (.prime (.raise 51941 (.raiseSpecial (.gap [149,7,3,131] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 53301 (.underSpecial))))))) (.gap [3,5,7,3,13,11,3,71] (.prime (.raise 51553 (.raiseSpecial (.gap [149,7,3,131] (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))))) (.gap [3,19,5,3] (.prime (.underSpecial) (.prime (.raise 51297 (.raiseSpecial (.use 0))) (.gap [3,5,13,3] (.prime (.underSpecial) (.use 1)))))))))))))))))))))
  decide +kernel

private def s260 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10949)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_260 : Closed s260.1 s260.2 := by
  apply check_sound (hyp := [s182,s183,s259]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_182
    · exact manyThree_183
    · exact manyThree_259)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [47,3,5] (.prime (.raise 56099 (.raiseSpecial (.gap [7,101,3,19,29,3] (.raiseSpecial (.gap [151,5,3] (.underSpecial)))))) (.gap [3,97,19,3,11,7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [79,3,5] (.prime (.raise 55325 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 56871 (.underSpecial))))) (.gap [3,29] (.prime (.raise 55173 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 56711 (.raiseSpecial (.gap [7,101,3,19,29,3] (.underSpecial))))))) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,101,7,3,5,23,3,103,73,3] (.prime (.underSpecial) (.gap [41,3,11,5,3,7,61,3,5] (.prime (.raise 53851 (.raiseSpecial (.gap [5,73,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 55315 (.underSpecial))))))) (.gap [3,43,7,3] (.prime (.underSpecial) (.prime (.raise 53569 (.raiseSpecial (.gap [5,73,3] (.use 0)))) (.gap [3,13,5,3] (.prime (.underSpecial) (.prime (.use 1) (.use 2))))))))))))))))))))))))
  decide +kernel

private def s261 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10839)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_261 : Closed s261.1 s261.2 := by
  apply check_sound (hyp := [s181,s260]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_181
    · exact manyThree_260)
    (by simp)
    (tree := .gap [3,37,7,3] (.prime (.underSpecial) (.gap [19,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 58757 (.raiseSpecial (.gap [5,7,3,23,103,3,11,131,3,59,5,3,89] (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [13,79,3,5] (.underSpecial)))))))) (.gap [3,5] (.prime (.raise 58583 (.raiseSpecial (.gap [5,7,3,23,103,3,11,131,3,59,5,3,89] (.raiseSpecial (.gap [23] (.underSpecial)))))) (.gap [3,7,83,3,73,11,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 57895 (.raiseSpecial (.gap [5,7,3,23,103,3,11,131,3,59,5,3,89] (.raiseSpecial (.gap [23] (.underSpecial)))))) (.gap [3,5,17,3,11] (.prime (.raise 57557 (.raiseSpecial (.gap [151,5,3] (.raiseSpecial (.gap [5,7,3,23,103,3,11,131,3,59,5,3,89] (.underSpecial)))))) (.gap [3,13] (.prime (.raise 57391 (.raiseSpecial (.gap [151,5,3] (.raiseSpecial (.gap [5,7,3,23,103,3,11,131,3,59,5,3,89] (.underSpecial)))))) (.gap [3,7,5,3,61,67,3,5,7,3,17,13,3] (.prime (.underSpecial) (.prime (.raise 56575 (.raiseSpecial (.use 0))) (.gap [3,31,5,3] (.use 1)))))))))))))))))))))))
  decide +kernel

private def s262 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10723)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_262 : Closed s262.1 s262.2 := by
  apply check_sound (hyp := [s179,s180,s261]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_179
    · exact manyThree_180
    · exact manyThree_261)
    (by simp)
    (tree := .prime (.raise 63155 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [109,37,3,127,5,3,13,17,3,5,19,3] (.underSpecial)))))) (.gap [3,17] (.prime (.raise 62947 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [109,37,3,127,5,3,13,17,3,5,19,3] (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [23,3,5,11,3,13] (.prime (.raise 62133 (.raiseSpecial (.gap [71,5,3,7] (.raiseSpecial (.gap [5] (.underSpecial)))))) (.gap [3,31,7,3,47,5,3,11] (.prime (.raise 61539 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [71,5,3,7] (.raiseSpecial (.gap [5] (.underSpecial)))))))) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [41,3,7] (.prime (.raise 60959 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [71,5,3,7] (.underSpecial)))))) (.gap [3,43,5,3] (.prime (.underSpecial) (.gap [7,3,5,101,3,19,11,3,29,31,3,79,5,3,7] (.prime (.raise 59651 (.raiseSpecial (.gap [23] (.use 0)))) (.gap [3,5] (.prime (.raise 59471 (.use 1)) (.use 2))))))))))))))))))))))
  decide +kernel

private def s263 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10629)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_263 : Closed s263.1 s263.2 := by
  apply check_sound (hyp := [s177,s178,s262]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_177
    · exact manyThree_178
    · exact manyThree_262)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [7,3,11] (.prime (.raise 66235 (.raiseSpecial (.gap [139,11,3] (.raiseSpecial (.gap [43,5,3] (.raiseSpecial (.gap [5,17,3] (.underSpecial)))))))) (.gap [3,29,5,3,23] (.prime (.raise 65775 (.raiseSpecial (.gap [139,11,3] (.raiseSpecial (.gap [43,5,3] (.underSpecial)))))) (.gap [3,5] (.prime (.raise 65547 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 67729 (.underSpecial))))) (.gap [3,7] (.prime (.raise 65321 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 67487 (.raiseSpecial (.gap [43,5,3] (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [47,3,13,5,3,59,11,3,5] (.prime (.raise 64433 (.raiseSpecial (.gap [109,37,3,127,5,3,13,17,3,5,19,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 66541 (.raiseSpecial (.use 0)))))))) (.gap [3] (.prime (.underSpecial) (.gap [17,3,19,13,3,7,5,3] (.prime (.underSpecial) (.prime (.raise 63575 (.use 1)) (.gap [3,5,7,3,71] (.use 2)))))))))))))))))))))
  decide +kernel

private def s264 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10513)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_264 : Closed s264.1 s264.2 := by
  apply check_sound (hyp := [s176,s263]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_176
    · exact manyThree_263)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 71577 (.raiseSpecial (.gap [11,5,3,139] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.raise 74529 (.underSpecial)))))))))) (.gap [3,13,67,3,17,5,3] (.prime (.underSpecial) (.prime (.raise 70753 (.raiseSpecial (.gap [199] (.raiseSpecial (.gap [11,5,3,139] (.raiseSpecial (.gap [5] (.underSpecial)))))))) (.gap [3,5,41,3,83,13,3,53,7,3,61,5,3] (.prime (.underSpecial) (.gap [59,3,5] (.prime (.raise 69169 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 71605 (.underSpecial))))) (.gap [3,11,97,3,7,71,3,19,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 67911 (.raiseSpecial (.gap [5,17,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 70257 (.raiseSpecial (.gap [7,19,3,5,11,3] (.underSpecial))))))))) (.gap [3] (.prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [103,3] (.prime (.underSpecial) (.gap [5,3,7,13,3,5] (.prime (.use 0) (.use 1)))))))))))))))))))))
  decide +kernel

private def s265 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10401)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_265 : Closed s265.1 s265.2 := by
  apply check_sound (hyp := [s175,s264]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_175
    · exact manyThree_264)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [3,101,5,3,7,29,3,5,11,3,17,7,3] (.prime (.underSpecial) (.prime (.raise 75731 (.raiseSpecial (.gap [41] (.raiseSpecial (.gap [7,5,3] (.raiseSpecial (.gap [5,13,3,17,7,3,139] (.raiseSpecial (.gap [37,7,3,227,5,3] (.underSpecial)))))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11,53,3,5,31,3,7] (.prime (.raise 74489 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 77319 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 74185 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 76993 (.raiseSpecial (.gap [7,5,3] (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,19,37,3,5] (.prime (.raise 73291 (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 76031 (.raiseSpecial (.gap [41] (.underSpecial))))))))) (.gap [3,47,11,3] (.prime (.underSpecial) (.gap [17,3,7,5,3] (.prime (.underSpecial) (.prime (.raise 72139 (.raiseSpecial (.use 0))) (.gap [3,5,7,3,23] (.use 1)))))))))))))))))))))
  decide +kernel

private def s266 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10315)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_266 : Closed s266.1 s266.2 := by
  apply check_sound (hyp := [s172,s173,s174,s265]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_172
    · exact manyThree_173
    · exact manyThree_174
    · exact manyThree_265)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [5,3,17] (.prime (.raise 81959 (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [5,41,3,7,17,3] (.raiseSpecial (.gap [7,83,3,47,5,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 85399 (.raiseSpecial (.gap [13,7,3] (.underSpecial))))))))))))) (.gap [3,5,23,3] (.prime (.underSpecial) (.prime (.raise 81209 (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [5,41,3,7,17,3] (.raiseSpecial (.gap [7,83,3,47,5,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.underSpecial))))))))))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3,79,11,3,5] (.prime (.raise 79757 (.raiseSpecial (.gap [17] (.raiseSpecial (.gap [277] (.raiseSpecial (.gap [23,5,3] (.use 0)))))))) (.gap [3,13,43,3,7] (.prime (.raise 79053 (.raiseSpecial (.gap [37,7,3,227,5,3] (.raiseSpecial (.gap [17] (.use 1)))))) (.gap [3,11,5,3,97,7,3,5,13,3] (.prime (.underSpecial) (.gap [19,3,37] (.prime (.use 2) (.use 3))))))))))))))))))
  decide +kernel

private def s267 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10223)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_267 : Closed s267.1 s267.2 := by
  apply check_sound (hyp := [s170,s171,s266]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_170
    · exact manyThree_171
    · exact manyThree_266)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [5,3,53,13,3,5,29,3,7] (.prime (.raise 87235 (.raiseSpecial (.gap [5,11,3,13] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 91143 (.raiseSpecial (.gap [31,5,3,97,7,3,5] (.underSpecial))))))))) (.gap [3] (.prime (.underSpecial) (.gap [37,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [31,3,5] (.prime (.raise 85531 (.raiseSpecial (.gap [13,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 89285 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 85117 (.raiseSpecial (.gap [13,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 88833 (.raiseSpecial (.use 0)))))))) (.gap [3,43,19,3,7,5,3] (.prime (.underSpecial) (.gap [41,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 83111 (.raiseSpecial (.gap [7,83,3,47,5,3] (.use 1)))) (.gap [3,11,13,3] (.prime (.underSpecial) (.use 2))))))))))))))))))))))
  decide +kernel

private def s268 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10135)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_268 : Closed s268.1 s268.2 := by
  apply check_sound (hyp := [s169,s267]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_169
    · exact manyThree_267)
    (by simp)
    (tree := .gap [5,3] (.prime (.underSpecial) (.prime (.raise 95407 (.raiseSpecial (.gap [19,67,3] (.raiseSpecial (.gap [17,5,3,7,311,3,5,197,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [13,11,3] (.raiseSpecial (.gap [67,7,3,5,17,3,37] (.raiseSpecial (.gap [29,37,3,13] (.underSpecial)))))))))))))) (.gap [3,5,73,3] (.prime (.underSpecial) (.gap [11,3,7] (.prime (.raise 93843 (.raiseSpecial (.gap [97] (.raiseSpecial (.gap [19,67,3] (.raiseSpecial (.gap [17,5,3,7,311,3,5,197,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [13,11,3] (.underSpecial)))))))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 92335 (.raiseSpecial (.gap [5,7,3] (.raiseSpecial (.gap [11,97,3,19,5,3] (.raiseSpecial (.gap [97] (.raiseSpecial (.gap [19,67,3] (.use 0)))))))))) (.gap [3] (.prime (.underSpecial) (.gap [17,3,61,23,3] (.prime (.underSpecial) (.gap [5,3,7,101,3,5,59,3] (.prime (.underSpecial) (.gap [7,3,17,11,3] (.use 1)))))))))))))))))))))
  decide +kernel

private def s269 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],10061)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_269 : Closed s269.1 s269.2 := by
  apply check_sound (hyp := [s167,s168,s268]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_167
    · exact manyThree_168
    · exact manyThree_268)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.underSpecial) (.gap [29,3] (.prime (.underSpecial) (.prime (.raise 102289 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [61,13,3,7,5,3] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [163,263,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 107705 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))))))))))) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [17,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 99877 (.raiseSpecial (.gap [29,37,3,13] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 105033 (.raiseSpecial (.gap [163,263,3] (.underSpecial))))))))) (.gap [3,23] (.prime (.raise 99293 (.raiseSpecial (.gap [67,7,3,5,17,3,37] (.raiseSpecial (.gap [29,37,3,13] (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 98147 (.raiseSpecial (.gap [13,11,3] (.use 1)))) (.gap [3,5,67,3,29,53,3,13,7,3] (.prime (.underSpecial) (.use 2))))))))))))))))))
  decide +kernel

private def s270 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9933)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_270 : Closed s270.1 s270.2 := by
  apply check_sound (hyp := [s163,s164,s165,s166,s269]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_163
    · exact manyThree_164
    · exact manyThree_165
    · exact manyThree_166
    · exact manyThree_269)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [3,5,19,3] (.prime (.raise 117685 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [61,3,7] (.prime (.raise 116575 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 123661 (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [7,29,3] (.underSpecial))))))))))))) (.gap [3,37,5,3,23,7,3,5] (.prime (.raise 114159 (.raiseSpecial (.gap [19,181,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [41,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.use 0))))))))))) (.gap [3,13] (.prime (.raise 113379 (.raiseSpecial (.gap [19,181,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [41,5,3] (.raiseSpecial (.use 1))))))))) (.gap [3,11,17,3,67,5,3,7,97,3,5,13,3,73,7,3] (.prime (.underSpecial) (.prime (.raise 108923 (.raiseSpecial (.gap [43,11,3,5] (.raiseSpecial (.use 2))))) (.gap [3,17,5,3,43,11,3,5,37,3,7,79,3] (.prime (.underSpecial) (.prime (.raise 105493 (.raiseSpecial (.use 3))) (.gap [3,11,5,3,13,19,3,5,89,3] (.use 4))))))))))))))))
  decide +kernel

private def s271 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9871)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_271 : Closed s271.1 s271.2 := by
  apply check_sound (hyp := [s159,s160,s161,s162,s270]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_159
    · exact manyThree_160
    · exact manyThree_161
    · exact manyThree_162
    · exact manyThree_270)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 128471 (.raiseSpecial (.gap [29,13,3,5,37,3,19,151,3,7,17,3] (.raiseSpecial (.gap [17] (.raiseSpecial (.gap [239,5,3,7,13,3,5,17,3,53,7,3,11,229,3,43,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [19] (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))))))))))))) (.gap [3,5,7,3,41] (.prime (.raise 126473 (.raiseSpecial (.gap [5,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 134857 (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 135993 (.underSpecial)))))))))) (.gap [3] (.prime (.raise 125821 (.underSpecial)) (.gap [11,3,13,5,3,19] (.prime (.raise 123597 (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [7,29,3] (.raiseSpecial (.gap [11,5,3,13,7,3,5] (.use 1)))))))) (.gap [3,5] (.prime (.raise 122669 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 130541 (.raiseSpecial (.use 2)))))) (.gap [3,11,23,3,47,7,3] (.prime (.raise 120269 (.underSpecial)) (.gap [5,3] (.prime (.raise 119393 (.underSpecial)) (.prime (.use 3) (.use 4)))))))))))))))
  decide +kernel

private def s272 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9805)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_272 : Closed s272.1 s272.2 := by
  apply check_sound (hyp := [s158,s271]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_158
    · exact manyThree_271)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .gap [5,3,17] (.prime (.raise 139583 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 149865 (.raiseSpecial (.gap [263,5,3,79,179,3,5,101,3,29] (.raiseSpecial (.gap [5,17,3,7] (.underSpecial))))))))) (.gap [3,5] (.prime (.raise 138379 (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [101] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 148479 (.raiseSpecial (.gap [13,31,3,19,17,3] (.raiseSpecial (.gap [263,5,3,79,179,3,5,101,3,29] (.underSpecial))))))))))))) (.gap [3,7,11,3,31] (.prime (.raise 136039 (.raiseSpecial (.gap [5,37,3,41] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 145787 (.raiseSpecial (.gap [5,241,3] (.raiseSpecial (.gap [11,7,3] (.underSpecial))))))))))) (.gap [3] (.prime (.raise 135277 (.underSpecial)) (.gap [5,3] (.prime (.raise 134151 (.underSpecial)) (.gap [13,3,5,43,3] (.prime (.raise 131959 (.underSpecial)) (.gap [59,3] (.prime (.raise 130891 (.underSpecial)) (.prime (.raise 130541 (.raiseSpecial (.use 0))) (.gap [3,7,5,3,71] (.use 1)))))))))))))))))
  decide +kernel

private def s273 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9739)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_273 : Closed s273.1 s273.2 := by
  apply check_sound (hyp := [s153,s154,s155,s156,s157,s272]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_153
    · exact manyThree_154
    · exact manyThree_155
    · exact manyThree_156
    · exact manyThree_157
    · exact manyThree_272)
    (by simp)
    (tree := .prime (.raise 155993 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [29] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [127,5,3] (.raiseSpecial (.gap [5,7,3,17,19,3] (.raiseSpecial (.gap [13] (.raiseSpecial (.use 0))))))))))))))))) (.gap [3] (.prime (.raise 154973 (.underSpecial)) (.gap [5,3] (.prime (.raise 153471 (.underSpecial)) (.gap [7,3,5,11,3,43,13,3] (.prime (.raise 149143 (.underSpecial)) (.prime (.raise 148679 (.raiseSpecial (.gap [13,31,3,19,17,3] (.raiseSpecial (.gap [263,5,3,79,179,3,5,101,3,29] (.raiseSpecial (.gap [5,17,3,7] (.raiseSpecial (.use 1))))))))) (.gap [3,29,5,3,7] (.prime (.raise 145953 (.raiseSpecial (.gap [5,241,3] (.raiseSpecial (.gap [11,7,3] (.raiseSpecial (.use 2))))))) (.gap [3,5] (.prime (.raise 144629 (.raiseSpecial (.gap [7,5,3,29,11,3,5,7,3,19,17,3,23,101,3,11,5,3] (.raiseSpecial (.use 3))))) (.gap [3] (.prime (.raise 143761 (.underSpecial)) (.gap [7,3,97,41,3] (.prime (.use 4) (.use 5)))))))))))))))))
  decide +kernel

private def s274 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9651)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_274 : Closed s274.1 s274.2 := by
  apply check_sound (hyp := [s149,s150,s151,s152,s273]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_149
    · exact manyThree_150
    · exact manyThree_151
    · exact manyThree_152
    · exact manyThree_273)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .gap [3,7,5,3,13] (.prime (.raise 179165 (.raiseSpecial (.gap [7,5,3,37,19,3,5,7,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 196465 (.raiseSpecial (.gap [149] (.raiseSpecial (.gap [223] (.raiseSpecial (.gap [197,5,3,7,11,3,5,137,3,269,7,3,19,61,3,11,5,3,13] (.use 0))))))))))))))) (.gap [3,5,7,3,19,17,3] (.prime (.raise 173833 (.underSpecial)) (.prime (.raise 173191 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 189305 (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))))) (.gap [3,23,5,3] (.prime (.raise 170049 (.underSpecial)) (.gap [11,3,5] (.prime (.raise 167623 (.raiseSpecial (.gap [107,7,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [19,5,3,71,29,3,5] (.use 1)))))))) (.gap [3,89,31,3,17,7,3,11,5,3] (.prime (.raise 161311 (.underSpecial)) (.prime (.raise 160761 (.raiseSpecial (.gap [5,7,3,17,19,3] (.raiseSpecial (.use 2))))) (.gap [3,5,71,3,37] (.prime (.raise 157549 (.use 3)) (.gap [3,7] (.use 4))))))))))))))))
  decide +kernel

private def s275 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9601)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_275 : Closed s275.1 s275.2 := by
  apply check_sound (hyp := [s144,s145,s146,s147,s148,s274]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_144
    · exact manyThree_145
    · exact manyThree_146
    · exact manyThree_147
    · exact manyThree_148
    · exact manyThree_274)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 202653 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 225073 (.raiseSpecial (.exp 3 (.excluded 3 11) (.underSpecial))))))) (.gap [3,5,13,3,7] (.prime (.raise 197451 (.raiseSpecial (.gap [223] (.raiseSpecial (.gap [197,5,3,7,11,3,5,137,3,269,7,3,19,61,3,11,5,3,13] (.raiseSpecial (.gap [5,19,3] (.raiseSpecial (.gap [11,17,3] (.raiseSpecial (.gap [139,7,3,5,101,3] (.raiseSpecial (.use 0))))))))))))) (.gap [3,59] (.prime (.raise 194953 (.raiseSpecial (.gap [17,73,3] (.raiseSpecial (.gap [149] (.raiseSpecial (.gap [223] (.raiseSpecial (.gap [197,5,3,7,11,3,5,137,3,269,7,3,19,61,3,11,5,3,13] (.raiseSpecial (.use 1))))))))))) (.gap [3] (.prime (.raise 193323 (.underSpecial)) (.gap [5,3] (.prime (.raise 190933 (.underSpecial)) (.prime (.raise 190151 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 209755 (.raiseSpecial (.use 2)))))) (.gap [3,5,23,3,31] (.prime (.raise 185589 (.raiseSpecial (.gap [7,23,3,19,5,3] (.use 3)))) (.gap [3,11] (.prime (.use 4) (.use 5)))))))))))))))
  decide +kernel

private def s276 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9467)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_276 : Closed s276.1 s276.2 := by
  apply check_sound (hyp := [s143,s275]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_143
    · exact manyThree_275)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 289009 (.underSpecial)) (.gap [17,3] (.prime (.raise 283525 (.underSpecial)) (.gap [5,3] (.prime (.raise 278253 (.underSpecial)) (.gap [19,3,5,53,3] (.prime (.raise 268295 (.underSpecial)) (.gap [11,3] (.prime (.raise 263587 (.underSpecial)) (.gap [7,3,13,5,3,37] (.prime (.raise 253239 (.raiseSpecial (.gap [7] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 289243 (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 294521 (.underSpecial)))))))))) (.gap [3,5,31,3] (.prime (.raise 246349 (.underSpecial)) (.gap [89,3,7,13,3] (.prime (.raise 238579 (.underSpecial)) (.gap [5,3] (.prime (.raise 234881 (.underSpecial)) (.gap [7,3,5] (.prime (.raise 230131 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 259483 (.raiseSpecial (.use 0)))))) (.gap [3] (.prime (.raise 227831 (.underSpecial)) (.gap [41,3,19,11,3,73,5,3,7,17,3,5,61,3,11,7,3] (.prime (.raise 209099 (.underSpecial)) (.gap [43,3,53,5,3,29] (.use 1)))))))))))))))))))))))))
  decide +kernel

private def s277 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9413)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_277 : Closed s277.1 s277.2 := by
  apply check_sound (hyp := [s138,s139,s140,s141,s142,s276]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_138
    · exact manyThree_139
    · exact manyThree_140
    · exact manyThree_141
    · exact manyThree_142
    · exact manyThree_276)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 350377 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.gap [5,3] (.prime (.raise 342261 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.prime (.raise 339641 (.raiseSpecial (.gap [11,5,3,83,383,3,5] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [149] (.raiseSpecial (.gap [7,23,3,5,41,3,13,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))))))))))) (.gap [3,5,11,3] (.prime (.raise 327135 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.prime (.raise 324745 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 386427 (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 395905 (.use 1)))))))) (.gap [3] (.prime (.raise 320075 (.raiseSpecial (.gap [19,5,3,11] (.underSpecial)))) (.prime (.raise 317791 (.raiseSpecial (.gap [11,13,3,5] (.raiseSpecial (.use 2))))) (.gap [3,7,5,3,11,13,3,5,7,3] (.prime (.raise 294715 (.raiseSpecial (.use 3))) (.prime (.raise 292787 (.use 4)) (.gap [3] (.use 5)))))))))))))))
  decide +kernel

private def s278 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9343)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_278 : Closed s278.1 s278.2 := by
  apply check_sound (hyp := [s135,s136,s137,s277]) (primes := [11,31,701])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_135
    · exact manyThree_136
    · exact manyThree_137
    · exact manyThree_277)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime701)
    (tree := .prime (.raise 485901 (.raiseSpecial (.gap [5,53,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 638361 (.raiseSpecial (.gap [11] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 664645 (.raiseSpecial (.gap [7,223,3,13,11,3,29,5,3,17] (.underSpecial)))))))))))))) (.gap [3,13] (.prime (.raise 470205 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 611543 (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 635623 (.raiseSpecial (.exp 2 (.excluded 2 701) (.exp 4 (.under) (.raise 644129 (.underSpecial)))))))))))) (.gap [3,47,5,3,7,11,3,5,17,3] (.prime (.raise 420545 (.underSpecial)) (.gap [7,3] (.prime (.raise 408803 (.underSpecial)) (.gap [83,3,11,5,3,41] (.prime (.raise 383853 (.raiseSpecial (.gap [5,19,3,31,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.use 0)))))) (.gap [3,5] (.prime (.raise 374089 (.raiseSpecial (.gap [5,367,3,97] (.use 1)))) (.gap [3,7] (.prime (.raise 364821 (.use 2)) (.gap [3,23,97,3] (.use 3)))))))))))))))
  decide +kernel

private def s279 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9283)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_279 : Closed s279.1 s279.2 := by
  apply check_sound (hyp := [s131,s132,s133,s134,s278]) (primes := [11,31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_131
    · exact manyThree_132
    · exact manyThree_133
    · exact manyThree_134
    · exact manyThree_278)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime31)
    (tree := .prime (.raise 731977 (.raiseSpecial (.gap [47,7,3,13,73,3,11,5,3,43,131,3,5,61,3,7,13,3,31] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 1143325 (.raiseSpecial (.gap [29,31,3] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 1230477 (.raiseSpecial (.gap [11] (.use 0)))))))))))))) (.gap [3,37,7,3] (.prime (.raise 674721 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.exp 3 (.excluded 3 11) (.raise 1076861 (.underSpecial)))))))) (.gap [5,3,17,71,3,5,41,3] (.prime (.raise 591665 (.raiseSpecial (.gap [5,419,3,37,7,3] (.underSpecial)))) (.gap [67,3,7] (.prime (.raise 561057 (.raiseSpecial (.gap [83,41,3,5,7,3,11] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 774695 (.raiseSpecial (.use 1)))))))) (.gap [3] (.prime (.raise 546927 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 748013 (.underSpecial))))) (.gap [5,3,19,7,3,5] (.prime (.raise 502703 (.raiseSpecial (.gap [13,677,3,5] (.use 2)))) (.gap [3] (.prime (.use 3) (.use 4))))))))))))))
  decide +kernel

private def s280 : State := ([⟨97,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],9221)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_280 : Closed s280.1 s280.2 := by
  apply check_sound (hyp := [s124,s125,s126,s127,s128,s129,s130,s279]) (primes := [31])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_124
    · exact manyThree_125
    · exact manyThree_126
    · exact manyThree_127
    · exact manyThree_128
    · exact manyThree_129
    · exact manyThree_130
    · exact manyThree_279)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .prime (.raise 1558187 (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 6655511 (.raiseSpecial (.gap [5,401,3] (.use 0))))))))))))) (.gap [23,3] (.prime (.raise 1403903 (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.use 1))))))))))) (.gap [11,3,7,5,3] (.prime (.raise 1172223 (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.use 2))))))))) (.prime (.raise 1140891 (.raiseSpecial (.gap [11,5,3,331,13,3,5,173,3] (.raiseSpecial (.gap [5,17,3,61] (.raiseSpecial (.use 3))))))) (.gap [3,5,7,3,11,19,3] (.prime (.raise 940233 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 1748111 (.use 4))))) (.gap [47,3,59,5,3,13,73,3,5] (.prime (.raise 771317 (.raiseSpecial (.use 5))) (.gap [3] (.prime (.use 6) (.use 7)))))))))))))
  decide +kernel

private def s281 : State := ([⟨97,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],8137)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_281 : Closed s281.1 s281.2 := by
  apply check_sound (hyp := [s121,s122,s123,s280]) (primes := [31,151,3169,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_121
    · exact manyThree_122
    · exact manyThree_123
    · exact manyThree_280)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact certPrime31
    · exact certPrime151
    · exact certPrime3169
    · exact certPrime19531)
    (tree := .gap [79,3,7,17,3] (.exp 0 (.excluded 0 3169) (.raise 8211 (.gap [3,43,5,3] (.exp 1 (.excluded 1 151) (.raise 8237 (.exp 3 (.force 3 19531 (.raise 14249 (.underSpecial))) (.raise 9165 (.gap [3,89,53,3] (.prime (.raise 13471965 (.raiseSpecial (.gap [13,11,3,5,977,3,7,17,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [29,13,3,23,7,3,19,5,3,17,193,3,5] (.raiseSpecial (.exp 4 (.excluded 4 31) (.above)))))))))) (.gap [5,3,67] (.prime (.raise 5909085 (.raiseSpecial (.exp 4 (.excluded 4 31) (.above)))) (.gap [3,5] (.prime (.raise 4160177 (.raiseSpecial (.gap [5,127,3,11,7,3,157,29,3,13,5,3] (.raiseSpecial (.gap [17,7,3,41,5,3] (.raiseSpecial (.gap [79] (.use 0)))))))) (.gap [3,7,29,3,17] (.prime (.raise 2615181 (.raiseSpecial (.gap [71] (.raiseSpecial (.gap [11,7,3,5,19,3,13,73,3,103] (.use 1)))))) (.gap [3] (.prime (.raise 2327547 (.raiseSpecial (.exp 4 (.excluded 4 31) (.above)))) (.gap [5,3] (.prime (.raise 1998239 (.use 2)) (.gap [61,3,5,13,3] (.use 3))))))))))))))))))))))
  decide +kernel

private def s282 : State := ([⟨1871,2,false⟩,⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],28697821)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_282 : Closed s282.1 s282.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))
  decide +kernel

private def s283 : State := ([⟨1877,2,false⟩,⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],22320521)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_283 : Closed s283.1 s283.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))))
  decide +kernel

private def s284 : State := ([⟨1889,2,false⟩,⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_284 : Closed s284.1 s284.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))
  decide +kernel

private def s285 : State := ([⟨1901,2,false⟩,⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_285 : Closed s285.1 s285.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s286 : State := ([⟨1907,2,false⟩,⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],93527)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_286 : Closed s286.1 s286.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))))))))
  decide +kernel

private def s287 : State := ([⟨101,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1909)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_287 : Closed s287.1 s287.2 := by
  apply check_sound (hyp := []) (primes := [10303,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime10303
    · exact certPrime19531)
    (tree := .gap [23,3] (.prime (.raise 81053 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.exp 1 (.excluded 1 10303) (.above))))))))))))))))))) (.gap [5,3,19,17,3,5,41,3] (.prime (.underSpecial) (.prime (.raise 56341 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [3,13,7,3,29,5,3] (.prime (.underSpecial) (.prime (.raise 44395 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.underSpecial)))))))))
  decide +kernel

private def s288 : State := ([⟨101,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1469)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_288 : Closed s288.1 s288.2 := by
  apply check_sound (hyp := [s282,s283,s284,s285,s286,s287]) (primes := [127,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_282
    · exact manyThree_283
    · exact manyThree_284
    · exact manyThree_285
    · exact manyThree_286
    · exact manyThree_287)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime127
    · exact certPrime19531)
    (tree := .gap [13] (.exp 1 (.excluded 1 127) (.raise 1867 (.prime (.above) (.gap [3] (.prime (.raise 1675135 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.use 0)))))))))))) (.prime (.raise 856175 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))) (.gap [3] (.prime (.raise 433581 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.use 1))))))))) (.prime (.raise 347977 (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))) (.gap [3,7,5,3] (.prime (.raise 175667 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.use 2)))))) (.gap [31,3,5,7,3] (.prime (.raise 110667 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 3)))) (.gap [11,3] (.prime (.raise 93527 (.use 4)) (.use 5)))))))))))))))))
  decide +kernel

private def s289 : State := ([⟨1399,4,false⟩,⟨103,6,false⟩,⟨19,8,false⟩,⟨3,18,true⟩,⟨5,14,false⟩],13502537)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_289 : Closed s289.1 s289.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 13523295 (.underSpecial))
  decide +kernel

private def s290 : State := ([⟨1399,2,false⟩,⟨103,4,false⟩,⟨19,8,false⟩,⟨3,16,false⟩,⟨5,10,false⟩],9872117)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_290 : Closed s290.1 s290.2 := by
  apply check_sound (hyp := [s289]) (primes := [11,181])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_289)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime11
    · exact certPrime181)
    (tree := .exp 4 (.exp 0 (.excluded 0 181) (.exp 3 (.exp 1 (.excluded 1 11) (.raise 9873925 (.underSpecial))) (.raise 10584255 (.raiseSpecial (.gap [7,5,3,109,179,3,5,7,3,659] (.raiseSpecial (.gap [5,163,3,199] (.underSpecial)))))))) (.raise 12185091 (.raiseSpecial (.exp 0 (.excluded 0 181) (.raise 12239559 (.raiseSpecial (.gap [5,1559,3,23,107,3,379,7,3,29,5,3] (.raiseSpecial (.gap [113,5,3,41] (.raiseSpecial (.gap [1499] (.raiseSpecial (.gap [241] (.raiseSpecial (.gap [29,19,3,1201,5,3,31,383,3,5,11,3,59] (.raiseSpecial (.gap [5,823,3,11,13,3,23] (.raiseSpecial (.gap [31,5,3,797] (.raiseSpecial (.gap [7,43,3] (.raiseSpecial (.gap [101,7,3,5,11,3,131,37,3,1009] (.raiseSpecial (.gap [19] (.raiseSpecial (.gap [5,11,3,7] (.raiseSpecial (.gap [3467,5,3,17,7,3,5,13,3,1019,41,3,613,97,3,59,5,3,7,103,3,5] (.raiseSpecial (.exp 3 (.exp 1 (.excluded 1 11) (.exp 4 (.under) (.raise 12371705 (.raiseSpecial (.gap [5,7,3] (.underSpecial)))))) (.raise 13365561 (.raiseSpecial (.gap [5,3631,3,47,13,3,11,1447,3,7,5,3,17] (.raiseSpecial (.exp 1 (.excluded 1 11) (.exp 3 (.exp 4 (.under) (.use 0)) (.underSpecial))))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s291 : State := ([⟨1399,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],74357)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_291 : Closed s291.1 s291.2 := by
  apply check_sound (hyp := [s290]) (primes := [11,31,151,701,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_290)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certPrime11
    · exact certPrime31
    · exact certPrime151
    · exact certPrime701
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .exp 4 (.excluded 4 19531) (.raise 506557 (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [191,7,3,5,29,3,11] (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 944237 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 1762007 (.raiseSpecial (.exp 2 (.excluded 2 151) (.raise 6068251 (.raiseSpecial (.gap [59,347,3,47,11,3] (.raiseSpecial (.gap [821,5,3] (.raiseSpecial (.gap [5,37,3,7,19,3,31,1753,3,23,5,3,13] (.raiseSpecial (.gap [7,269,3,113,5,3,23,7,3,5] (.raiseSpecial (.exp 3 (.excluded 3 11) (.raise 9723471 (.raiseSpecial (.gap [7,11,3,5] (.raiseSpecial (.gap [29,7,3,41,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [83,5,3,7,313,3,5] (.raiseSpecial (.gap [137,41,3,13,7,3,11,5,3,19] (.raiseSpecial (.gap [1103,101,3,5,23,3,17,53,3,557,11,3,7,5,3,71,43,3,5,7,3,11] (.raiseSpecial (.gap [23,17,3,11,5,3,7,1151,3,5] (.raiseSpecial (.gap [5,29,3] (.raiseSpecial (.gap [11,5,3] (.raiseSpecial (.exp 2 (.excluded 2 701) (.raise 9830105 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [17,5,3,31,233,3,5] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [593,7,3,5,227,3,11,17,3,79,23,3,29,5,3,7,2411,3,5,241,3,41,7,3,17] (.raiseSpecial (.use 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s292 : State := ([⟨1423,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],71441)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_292 : Closed s292.1 s292.2 := by
  apply check_sound (hyp := []) (primes := [3571])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime3571)
    (tree := .gap [199] (.raiseSpecial (.gap [11,5,3,139] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 76201 (.raiseSpecial (.gap [41] (.raiseSpecial (.gap [7,5,3] (.raiseSpecial (.gap [5,13,3,17,7,3,139] (.raiseSpecial (.gap [37,7,3,227,5,3] (.raiseSpecial (.gap [17] (.raiseSpecial (.gap [277] (.raiseSpecial (.gap [23,5,3] (.underSpecial)))))))))))))))))))))))
  decide +kernel

private def s293 : State := ([⟨1429,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],34505)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_293 : Closed s293.1 s293.2 := by
  apply check_sound (hyp := []) (primes := [31,151,3571,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact certPrime31
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .gap [5,11,3] (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [23] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 58855 (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [13,79,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [71,5,3,7] (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [109,37,3,127,5,3,13,17,3,5,19,3] (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 4 (.excluded 4 31) (.exp 2 (.excluded 2 151) (.raise 65869 (.underSpecial))))))))))))))))))))))))))))
  decide +kernel

private def s294 : State := ([⟨1453,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],35477)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_294 : Closed s294.1 s294.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [13,17,3,7,5,3,23] (.raiseSpecial (.gap [7] (.raiseSpecial (.gap [23] (.underSpecial))))))
  decide +kernel

private def s295 : State := ([⟨1459,2,false⟩,⟨103,4,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],32813)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_295 : Closed s295.1 s295.2 := by
  apply check_sound (hyp := []) (primes := [31,151])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime31
    · exact certPrime151)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 31) (.exp 2 (.excluded 2 151) (.raise 33805 (.underSpecial)))))
  decide +kernel

private def s296 : State := ([⟨1471,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],27701)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_296 : Closed s296.1 s296.2 := by
  apply check_sound (hyp := []) (primes := [3571])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime3571)
    (tree := .exp 1 (.excluded 1 3571) (.raise 27723 (.underSpecial)))
  decide +kernel

private def s297 : State := ([⟨1483,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],18953)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_297 : Closed s297.1 s297.2 := by
  apply check_sound (hyp := []) (primes := [3571,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .gap [11,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 23535 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 24053 (.underSpecial))))))))))
  decide +kernel

private def s298 : State := ([⟨1549,2,false⟩,⟨103,4,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],12149)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_298 : Closed s298.1 s298.2 := by
  apply check_sound (hyp := []) (primes := [151,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime151
    · exact certPrime19531)
    (tree := .exp 2 (.excluded 2 151) (.raise 12163 (.raiseSpecial (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 14301 (.underSpecial))))))
  decide +kernel

private def s299 : State := ([⟨1783,2,false⟩,⟨103,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,6,true⟩],6317)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_299 : Closed s299.1 s299.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .force 4 19531 (.noSpecial))
  decide +kernel

private def s300 : State := ([⟨1783,2,false⟩,⟨103,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],6317)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_300 : Closed s300.1 s300.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 6463 (.underSpecial))
  decide +kernel

private def s301 : State := ([⟨1789,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],6317)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_301 : Closed s301.1 s301.2 := by
  apply check_sound (hyp := []) (primes := [151,3571,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 6387 (.underSpecial)))))
  decide +kernel

private def s302 : State := ([⟨2017,2,false⟩,⟨103,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,6,true⟩],4373)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_302 : Closed s302.1 s302.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .force 4 19531 (.noSpecial))
  decide +kernel

private def s303 : State := ([⟨2017,2,false⟩,⟨103,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],4373)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_303 : Closed s303.1 s303.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 4549 (.underSpecial))
  decide +kernel

private def s304 : State := ([⟨2029,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],4231)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_304 : Closed s304.1 s304.2 := by
  apply check_sound (hyp := []) (primes := [151,3571,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 4489 (.underSpecial))))))
  decide +kernel

private def s305 : State := ([⟨2311,2,false⟩,⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2313)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_305 : Closed s305.1 s305.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 3373 (.raiseSpecial (.gap [19,41,3] (.underSpecial))))
  decide +kernel

private def s306 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2313)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_306 : Closed s306.1 s306.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,5,7,3,11,23,3,13,17,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 3311 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 3299 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [7,3,17,5,3,23] (.prime (.raise 3251 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 3241 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 3229 (.underSpecial)) (.gap [3,7] (.prime (.raise 3219 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5,29,3] (.prime (.underSpecial) (.gap [19,3] (.prime (.underSpecial) (.gap [41,3] (.prime (.underSpecial) (.gap [5,3,7,11,3,5] (.underSpecial))))))))))))))))))))))))))))))))
  decide +kernel

private def s307 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2161)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_307 : Closed s307.1 s307.2 := by
  apply check_sound (hyp := [s305,s306]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_305
    · exact manyThree_306)
    (by simp)
    (tree := .prime (.raise 3753 (.underSpecial)) (.gap [3,5,11,3,13,41,3,7] (.prime (.raise 3699 (.underSpecial)) (.gap [3,37,5,3,11,7,3,5,13,3,31] (.prime (.raise 3633 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [47,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 3585 (.underSpecial)) (.gap [3,5,17,3,23,7,3] (.prime (.underSpecial) (.prime (.raise 3539 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,13] (.prime (.raise 3509 (.underSpecial)) (.gap [3,5,37,3,7,31,3] (.prime (.underSpecial) (.prime (.raise 3465 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3,43] (.prime (.raise 3439 (.underSpecial)) (.gap [3,5] (.prime (.raise 3425 (.underSpecial)) (.gap [3,29] (.prime (.raise 3411 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,7,5,3] (.prime (.underSpecial) (.prime (.use 0) (.use 1)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s308 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2039)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_308 : Closed s308.1 s308.2 := by
  apply check_sound (hyp := [s307]) (primes := [151,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_307)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.gap [13,3,5,23,3,7] (.prime (.raise 4129 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 4375 (.underSpecial))))))) (.gap [3,11,29,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5,31,3] (.prime (.underSpecial) (.prime (.raise 4013 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 3991 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [11,3,5,7,3] (.prime (.underSpecial) (.prime (.raise 3907 (.underSpecial)) (.gap [3,29,13,3,11,5,3] (.prime (.underSpecial) (.prime (.raise 3847 (.underSpecial)) (.gap [3,5] (.prime (.raise 3827 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 3809 (.underSpecial)) (.gap [3,19,7,3] (.prime (.underSpecial) (.gap [5,3,17] (.use 0))))))))))))))))))))))))))))))
  decide +kernel

private def s309 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1949)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_309 : Closed s309.1 s309.2 := by
  apply check_sound (hyp := [s302,s303,s304,s308]) (primes := [151,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_302
    · exact manyThree_303
    · exact manyThree_304
    · exact manyThree_308)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.prime (.raise 4615 (.underSpecial)) (.gap [3,5,19,3,37,13,3,7,11,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 4425 (.underSpecial)) (.gap [3,11] (.prime (.raise 4397 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 4367 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 4385 (.underSpecial))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 4311 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 4579 (.underSpecial))))))) (.gap [3,5] (.prime (.raise 4283 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.use 0) (.use 1)))))) (.gap [3,43,7,3] (.prime (.underSpecial) (.prime (.raise 4231 (.use 2)) (.gap [3,19,5,3] (.use 3))))))))))))))))))))))))
  decide +kernel

private def s310 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1801)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_310 : Closed s310.1 s310.2 := by
  apply check_sound (hyp := [s309]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_309)
    (by simp)
    (tree := .prime (.raise 5749 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [7,3,23,17,3] (.prime (.underSpecial) (.gap [5,3,31] (.prime (.raise 5463 (.underSpecial)) (.gap [3,5,11,3,7,19,3] (.prime (.underSpecial) (.gap [43,3,17,5,3,11] (.prime (.raise 5213 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5] (.prime (.raise 5167 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 5121 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 5077 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [31,3,5,7,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [5,3,19,17,3,5,41,3] (.prime (.underSpecial) (.prime (.raise 4719 (.underSpecial)) (.gap [3,13,7,3,29,5,3] (.use 0))))))))))))))))))))))))))))))))
  decide +kernel

private def s311 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1733)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_311 : Closed s311.1 s311.2 := by
  apply check_sound (hyp := [s299,s300,s301,s310]) (primes := [151,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_299
    · exact manyThree_300
    · exact manyThree_301
    · exact manyThree_310)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.gap [5,3,37] (.prime (.raise 6461 (.underSpecial)) (.gap [3,5] (.prime (.raise 6379 (.underSpecial)) (.gap [3,17] (.prime (.raise 6301 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 6337 (.underSpecial))))) (.gap [3,7] (.prime (.raise 6225 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 6801 (.underSpecial))))))) (.gap [3,41,5,3,29,7,3,5] (.prime (.raise 6009 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 6543 (.underSpecial))))))) (.gap [3,13] (.prime (.raise 5941 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.use 0) (.use 1)))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 5875 (.raiseSpecial (.use 2))) (.gap [3,11,5,3,7] (.use 3))))))))))))))))))
  decide +kernel

private def s312 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1615)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_312 : Closed s312.1 s312.2 := by
  apply check_sound (hyp := [s311]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_311)
    (by simp)
    (tree := .gap [5,3] (.prime (.underSpecial) (.prime (.raise 8911 (.raiseSpecial (.gap [7,5,3] (.underSpecial)))) (.gap [3,5] (.prime (.raise 8733 (.raiseSpecial (.gap [7,5,3] (.underSpecial)))) (.gap [3,7,23,3] (.prime (.underSpecial) (.gap [11,3,31,5,3,17,13,3,5] (.prime (.raise 7959 (.raiseSpecial (.gap [11] (.underSpecial)))) (.gap [3,11] (.prime (.raise 7823 (.raiseSpecial (.gap [11] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 7693 (.raiseSpecial (.gap [11] (.underSpecial)))) (.gap [3,7,5,3,23,41,3,5,7,3,19] (.prime (.raise 7221 (.raiseSpecial (.gap [37,23,3,5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 7113 (.raiseSpecial (.gap [37,23,3,5] (.underSpecial)))) (.gap [3,13,5,3] (.prime (.underSpecial) (.gap [29,3,5,17,3] (.prime (.underSpecial) (.prime (.raise 6721 (.raiseSpecial (.gap [37,23,3,5] (.underSpecial)))) (.gap [3,11,7,3] (.use 0))))))))))))))))))))))))))
  decide +kernel

private def s313 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1559)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_313 : Closed s313.1 s313.2 := by
  apply check_sound (hyp := [s312]) (primes := [151,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_312)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 10995 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 12929 (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [11,3,19] (.prime (.raise 10437 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 12165 (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,7,37,3,5] (.prime (.raise 9713 (.raiseSpecial (.gap [5,59,3] (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 11193 (.underSpecial))))))))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.prime (.raise 9291 (.raiseSpecial (.gap [5,59,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.use 0)))))))))))))))))))
  decide +kernel

private def s314 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1487)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_314 : Closed s314.1 s314.2 := by
  apply check_sound (hyp := [s298,s313]) (primes := [151,3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_298
    · exact manyThree_313)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.prime (.raise 17391 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 22783 (.raiseSpecial (.gap [7,53,3,11,73,3] (.underSpecial))))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5,11,3] (.prime (.underSpecial) (.gap [17,3,37,7,3] (.prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 13169 (.raiseSpecial (.gap [17,5,3,23,59,3,5] (.raiseSpecial (.gap [5,13,3,7] (.raiseSpecial (.gap [7,43,3,61,5,3,11,7,3,5] (.underSpecial)))))))) (.gap [3,5,29,3,23] (.prime (.raise 12343 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 14835 (.underSpecial))))))) (.gap [3,7] (.prime (.raise 11971 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.use 0)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.use 1))))))))))))))))))))
  decide +kernel

private def s315 : State := ([⟨103,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1433)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_315 : Closed s315.1 s315.2 := by
  apply check_sound (hyp := [s294,s295,s296,s297,s314]) (primes := [3571,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact manyThree_294
    · exact manyThree_295
    · exact manyThree_296
    · exact manyThree_297
    · exact manyThree_314)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime3571
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 26323 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 38907 (.raiseSpecial (.gap [5] (.raiseSpecial (.gap [11,13,3] (.raiseSpecial (.gap [101,109,3,5,79,3,7,31,3,11,37,3] (.underSpecial))))))))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 24481 (.raiseSpecial (.gap [5,7,3,13] (.raiseSpecial (.gap [43] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 35017 (.raiseSpecial (.use 0)))))))))) (.gap [3,31] (.prime (.raise 22895 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 31857 (.raiseSpecial (.exp 1 (.excluded 1 3571) (.raise 32813 (.use 1)))))))) (.gap [3,7,5,3,13] (.prime (.raise 20295 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 27037 (.raiseSpecial (.use 2)))))) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 18255 (.raiseSpecial (.use 3))) (.gap [3] (.use 4)))))))))))))))))
  decide +kernel

private def s316 : State := ([⟨103,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],105)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_316 : Closed s316.1 s316.2 := by
  apply check_sound (hyp := [s291,s292,s293,s315]) (primes := [127,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_291
    · exact manyThree_292
    · exact manyThree_293
    · exact manyThree_315)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime127
    · exact certPrime19531)
    (tree := .raise 1143 (.gap [3,5,31,3] (.exp 1 (.excluded 1 127) (.raise 1371 (.gap [3] (.prime (.raise 1395473 (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))))))) (.gap [5,3,7] (.prime (.raise 202477 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))) (.gap [3,5,19,3,13,7,3,11] (.prime (.raise 70115 (.raiseSpecial (.gap [7,19,3,5,11,3] (.raiseSpecial (.gap [199] (.raiseSpecial (.gap [11,5,3,139] (.raiseSpecial (.gap [5] (.raiseSpecial (.use 0))))))))))) (.gap [3,23,5,3] (.prime (.raise 51709 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.underSpecial)))) (.gap [17,3,5,13,3,7] (.prime (.raise 37985 (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 71233 (.raiseSpecial (.use 1)))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 34153 (.raiseSpecial (.use 2))) (.gap [3] (.use 3)))))))))))))))))))
  decide +kernel

private def s317 : State := ([⟨919,2,false⟩,⟨107,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],354301)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_317 : Closed s317.1 s317.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))
  decide +kernel

private def s318 : State := ([⟨797,2,false⟩,⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],75759)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_318 : Closed s318.1 s318.2 := by
  apply check_sound (hyp := []) (primes := [7,31,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime7
    · exact certPrime31
    · exact certPrime19531)
    (tree := .raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 1097057 (.raiseSpecial (.gap [13] (.raiseSpecial (.gap [23,5,3] (.raiseSpecial (.gap [7,13,3,5,47,3] (.raiseSpecial (.gap [5,71,3,109,19,3,7] (.raiseSpecial (.gap [53,307,3,257,43,3,31,5,3,11,17,3,5] (.raiseSpecial (.exp 1 (.excluded 1 7) (.raise 7173097 (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [13,5,3,599,7,3,5] (.raiseSpecial (.gap [47] (.raiseSpecial (.gap [5,13,3] (.raiseSpecial (.gap [733,7,3,11,37,3,919,5,3] (.raiseSpecial (.gap [7,11,3,547,5,3] (.raiseSpecial (.exp 4 (.excluded 4 31) (.above)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s319 : State := ([⟨811,2,false⟩,⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],45197)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_319 : Closed s319.1 s319.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .exp 1 (.excluded 1 7) (.raise 45817 (.raiseSpecial (.gap [137] (.raiseSpecial (.gap [17] (.underSpecial)))))))
  decide +kernel

private def s320 : State := ([⟨829,2,false⟩,⟨109,4,false⟩,⟨19,6,false⟩,⟨3,14,false⟩,⟨5,8,false⟩],17981)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_320 : Closed s320.1 s320.2 := by
  apply check_sound (hyp := []) (primes := [31])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime31)
    (tree := .raise 20735 (.raiseSpecial (.exp 4 (.excluded 4 31) (.raise 20947 (.underSpecial)))))
  decide +kernel

private def s321 : State := ([⟨853,2,false⟩,⟨109,4,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],11177)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_321 : Closed s321.1 s321.2 := by
  apply check_sound (hyp := []) (primes := [151,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime151
    · exact certPrime19531)
    (tree := .exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 12163 (.underSpecial))))
  decide +kernel

private def s322 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1319)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_322 : Closed s322.1 s322.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.underSpecial) (.prime (.raise 1955 (.underSpecial)) (.gap [3,5] (.prime (.raise 1941 (.underSpecial)) (.gap [3,11,31,3,7,13,3,17,5,3,19,7,3,5,23,3] (.prime (.underSpecial) (.gap [29,3] (.prime (.underSpecial) (.gap [37,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 1837 (.underSpecial)) (.gap [3,5,19,3,13,7,3,11] (.prime (.raise 1805 (.underSpecial)) (.gap [3,23,5,3] (.prime (.underSpecial) (.gap [17,3,5,13,3,7] (.prime (.raise 1767 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1759 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 1731 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1723 (.underSpecial)) (.gap [3,31] (.underSpecial))))))))))))))))))))))))))))))))
  decide +kernel

private def s323 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1193)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_323 : Closed s323.1 s323.2 := by
  apply check_sound (hyp := [s322]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_322)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3,11] (.prime (.raise 2295 (.underSpecial)) (.gap [3,5,17,3,7] (.prime (.raise 2253 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 2193 (.underSpecial)) (.gap [3,5] (.prime (.raise 2173 (.underSpecial)) (.gap [3,17,11,3,29] (.prime (.raise 2137 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [13,3,5,7,3,31,19,3] (.prime (.underSpecial) (.prime (.raise 2055 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 2025 (.underSpecial)) (.gap [3,5] (.prime (.raise 2011 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1995 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,13,5,3] (.use 0)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s324 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],1061)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_324 : Closed s324.1 s324.2 := by
  apply check_sound (hyp := [s323]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_323)
    (by simp)
    (tree := .prime (.underSpecial) (.prime (.raise 3053 (.underSpecial)) (.gap [3,11] (.prime (.raise 3005 (.underSpecial)) (.gap [3,29,5,3,13,23,3,5] (.prime (.raise 2871 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 2829 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 2681 (.underSpecial)) (.gap [3,19] (.prime (.raise 2647 (.underSpecial)) (.gap [3,7] (.prime (.raise 2613 (.underSpecial)) (.gap [3,11,5,3,17,7,3,5,31,3] (.prime (.underSpecial) (.prime (.raise 2493 (.underSpecial)) (.gap [3,13,19,3] (.prime (.underSpecial) (.gap [5,3,7] (.prime (.raise 2413 (.raiseSpecial (.gap [7,11,3,5] (.underSpecial)))) (.gap [3,5,11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [29,3] (.use 0))))))))))))))))))))))))))))))))))
  decide +kernel

private def s325 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],967)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_325 : Closed s325.1 s325.2 := by
  apply check_sound (hyp := [s324]) (primes := [7,151,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_324)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime7
    · exact certPrime151
    · exact certPrime19531)
    (tree := .prime (.raise 4273 (.raiseSpecial (.exp 1 (.excluded 1 7) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 4533 (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [5,3,23] (.prime (.raise 3859 (.underSpecial)) (.gap [3,5] (.prime (.raise 3771 (.underSpecial)) (.gap [3,7,17,3,19] (.prime (.raise 3609 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 3463 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.prime (.raise 3331 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3,17] (.prime (.raise 3269 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 3157 (.underSpecial)) (.gap [3,5,7,3] (.use 0))))))))))))))))))))))))))))
  decide +kernel

private def s326 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],859)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_326 : Closed s326.1 s326.2 := by
  apply check_sound (hyp := [s325]) (primes := [7,151,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_325)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime7
    · exact certPrime151
    · exact certPrime19531)
    (tree := .prime (.raise 9627 (.raiseSpecial (.gap [5,59,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3,11,13,3,5] (.prime (.raise 7825 (.raiseSpecial (.gap [11] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 7377 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,19,5,3,29,17,3,5] (.prime (.raise 6041 (.raiseSpecial (.exp 1 (.excluded 1 7) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 6575 (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [11,3,7] (.prime (.raise 5557 (.underSpecial)) (.gap [3,13,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.prime (.raise 4977 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [23,3] (.prime (.underSpecial) (.gap [13,3] (.prime (.underSpecial) (.gap [5,3,7,31,3,5] (.use 0))))))))))))))))))))))))))))
  decide +kernel

private def s327 : State := ([⟨109,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],809)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_327 : Closed s327.1 s327.2 := by
  apply check_sound (hyp := [s319,s320,s321,s326]) (primes := [7,151,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact manyThree_319
    · exact manyThree_320
    · exact manyThree_321
    · exact manyThree_326)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime7
    · exact certPrime151
    · exact certPrime19531)
    (tree := .prime (.underSpecial) (.prime (.raise 28665 (.raiseSpecial (.gap [53,5,3,7,23,3,5] (.raiseSpecial (.gap [5,23,3,149,13,3,47,7,3] (.raiseSpecial (.gap [17,67,3,113,5,3,109] (.raiseSpecial (.gap [31,7,3,5,19,3] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 44251 (.raiseSpecial (.use 0)))))))))))))) (.gap [3,5,19,3] (.prime (.underSpecial) (.prime (.raise 18907 (.raiseSpecial (.gap [11,5,3] (.raiseSpecial (.gap [5] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 24631 (.raiseSpecial (.gap [5,7,3,13] (.underSpecial))))))))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 16209 (.raiseSpecial (.gap [73] (.raiseSpecial (.exp 1 (.excluded 1 7) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.use 1)))))))) (.gap [3,7,5,3] (.prime (.underSpecial) (.gap [29,3,5,7,3,23] (.prime (.raise 10451 (.raiseSpecial (.exp 1 (.excluded 1 7) (.use 2)))) (.gap [3] (.prime (.underSpecial) (.use 3)))))))))))))))
  decide +kernel

private def s328 : State := ([⟨631,2,false⟩,⟨113,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],633)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_328 : Closed s328.1 s328.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raise 97277 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above))))))))
  decide +kernel

private def s329 : State := ([⟨113,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],633)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_329 : Closed s329.1 s329.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,5,7,3] (.underSpecial))
  decide +kernel

private def s330 : State := ([⟨127,2,false⟩,⟨19,2,true⟩,⟨3,14,false⟩,⟨5,6,false⟩],443)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_330 : Closed s330.1 s330.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 1869 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1775 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3] (.prime (.underSpecial) (.gap [13,3,5] (.prime (.raise 1493 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3,7] (.underSpecial))))))))))))))))))
  decide +kernel

private def s331 : State := ([⟨127,2,false⟩,⟨19,2,true⟩,⟨3,14,false⟩,⟨5,6,false⟩],373)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_331 : Closed s331.1 s331.2 := by
  apply check_sound (hyp := [s330]) (primes := [5419,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_330)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime5419
    · exact certPrime19531)
    (tree := .prime (.raise 24547 (.raiseSpecial (.gap [5,7,3,13] (.raiseSpecial (.gap [43] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.raise 35151 (.raiseSpecial (.gap [13,17,3,7,5,3,23] (.raiseSpecial (.gap [7] (.underSpecial))))))))))))) (.gap [3,13] (.prime (.raise 12005 (.raiseSpecial (.exp 1 (.excluded 1 5419) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 14181 (.underSpecial)))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 4921 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 3605 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 2879 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 2419 (.raiseSpecial (.gap [7,11,3,5] (.underSpecial)))) (.gap [3,19] (.prime (.raise 2247 (.underSpecial)) (.gap [3] (.use 0)))))))))))))))))))))))
  decide +kernel

private def s332 : State := ([⟨463,2,false⟩,⟨127,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],465)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_332 : Closed s332.1 s332.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 2393 (.raiseSpecial (.gap [7,11,3,5] (.underSpecial))))
  decide +kernel

private def s333 : State := ([⟨127,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],465)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_333 : Closed s333.1 s333.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3] (.prime (.underSpecial) (.gap [13,3,5] (.prime (.raise 1907 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [17,3,7] (.prime (.raise 1743 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [7,3,5,11,3] (.prime (.underSpecial) (.prime (.raise 1501 (.underSpecial)) (.gap [3,17,23,3,13,5,3,7] (.underSpecial)))))))))))))))))))
  decide +kernel

private def s334 : State := ([⟨127,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],389)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_334 : Closed s334.1 s334.2 := by
  apply check_sound (hyp := [s332,s333]) (primes := [151,5419,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_332
    · exact manyThree_333)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime151
    · exact certPrime5419
    · exact certPrime19531)
    (tree := .prime (.raise 169629 (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))) (.gap [17,3,5] (.prime (.raise 17291 (.raiseSpecial (.exp 1 (.excluded 1 5419) (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 22397 (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 7581 (.raiseSpecial (.gap [11] (.underSpecial)))) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 4955 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 3735 (.underSpecial)) (.gap [3,19] (.prime (.raise 3339 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 2569 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.use 0) (.use 1)))))))))))))))))))))))))
  decide +kernel

private def s335 : State := ([⟨131,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],337)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_335 : Closed s335.1 s335.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 353 (.prime (.above) (.gap [5,3] (.underSpecial))))
  decide +kernel

private def s336 : State := ([⟨137,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],139)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_336 : Closed s336.1 s336.2 := by
  apply check_sound (hyp := []) (primes := [127])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .raise 303 (.gap [3,5] (.exp 1 (.excluded 1 127) (.raise 317 (.prime (.above) (.gap [11,3,17,5,3,7] (.underSpecial)))))))
  decide +kernel

private def s337 : State := ([⟨307,2,false⟩,⟨139,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],480661)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_337 : Closed s337.1 s337.2 := by
  apply check_sound (hyp := []) (primes := [19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime19531)
    (tree := .raiseSpecial (.gap [5,17,3,19] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))
  decide +kernel

private def s338 : State := ([⟨313,2,false⟩,⟨139,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],16037)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_338 : Closed s338.1 s338.2 := by
  apply check_sound (hyp := []) (primes := [151,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime151
    · exact certPrime19531)
    (tree := .gap [7,43,3,61,5,3,11,7,3,5] (.raiseSpecial (.gap [73] (.raiseSpecial (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 19217 (.underSpecial))))))))
  decide +kernel

private def s339 : State := ([⟨139,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],431)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_339 : Closed s339.1 s339.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.underSpecial) (.prime (.raise 1049 (.underSpecial)) (.gap [3,19] (.prime (.raise 1015 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 931 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 907 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3] (.prime (.underSpecial) (.gap [13,3,5] (.underSpecial)))))))))))))))))))
  decide +kernel

private def s340 : State := ([⟨139,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],319)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_340 : Closed s340.1 s340.2 := by
  apply check_sound (hyp := [s339]) (primes := [151,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_339)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime151
    · exact certPrime19531)
    (tree := .gap [11,3,17,5,3,7] (.prime (.raise 4183 (.raiseSpecial (.exp 2 (.excluded 2 151) (.exp 4 (.force 4 19531 (.noSpecial)) (.raise 4419 (.underSpecial)))))) (.gap [3,5] (.prime (.raise 3413 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.raise 2529 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.prime (.raise 1865 (.underSpecial)) (.gap [3,7] (.prime (.raise 1723 (.underSpecial)) (.gap [3,13] (.prime (.raise 1605 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 1347 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 1223 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 1127 (.underSpecial)) (.gap [3,5,7,3] (.use 0))))))))))))))))))))))))))))))))
  decide +kernel

private def s341 : State := ([⟨151,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],379)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_341 : Closed s341.1 s341.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 833 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 759 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 717 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 683 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 653 (.underSpecial)) (.gap [3,19] (.prime (.raise 641 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 605 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 595 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3] (.prime (.underSpecial) (.gap [13,3,5] (.underSpecial))))))))))))))))))))))))))))))))))
  decide +kernel

private def s342 : State := ([⟨151,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],271)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_342 : Closed s342.1 s342.2 := by
  apply check_sound (hyp := [s341]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_341)
    (by simp)
    (tree := .prime (.raise 6967 (.raiseSpecial (.gap [37,23,3,5] (.underSpecial)))) (.gap [3,5] (.prime (.raise 4469 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 3327 (.raiseSpecial (.gap [19,41,3] (.underSpecial)))) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 1731 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1561 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,17,5,3,7] (.prime (.raise 1227 (.underSpecial)) (.gap [3,5] (.prime (.raise 1151 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.raise 1029 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.prime (.raise 899 (.underSpecial)) (.gap [3,7] (.prime (.raise 865 (.underSpecial)) (.gap [3,13] (.use 0))))))))))))))))))))))))))))))))
  decide +kernel

private def s343 : State := ([⟨367,2,false⟩,⟨157,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],369)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_343 : Closed s343.1 s343.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 731 (.underSpecial))
  decide +kernel

private def s344 : State := ([⟨157,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],481)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_344 : Closed s344.1 s344.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [13,3,5] (.underSpecial))
  decide +kernel

private def s345 : State := ([⟨157,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],369)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_345 : Closed s345.1 s345.2 := by
  apply check_sound (hyp := [s344]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_344)
    (by simp)
    (tree := .gap [3,7] (.prime (.raise 709 (.underSpecial)) (.gap [3,13] (.prime (.raise 687 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 635 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 607 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 581 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 561 (.underSpecial)) (.gap [3,19] (.prime (.raise 551 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [11,3,5] (.prime (.raise 525 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 517 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3,11,5,3] (.prime (.underSpecial) (.use 0))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s346 : State := ([⟨157,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],251)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_346 : Closed s346.1 s346.2 := by
  apply check_sound (hyp := [s343,s345]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_343
    · exact manyThree_345)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 2511 (.underSpecial)) (.gap [3,5] (.prime (.raise 2089 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1801 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 1201 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1117 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,17,5,3,7] (.prime (.raise 935 (.underSpecial)) (.gap [3,5] (.prime (.raise 889 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.raise 815 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.prime (.use 0) (.use 1))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s347 : State := ([⟨349,2,false⟩,⟨163,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],351)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_347 : Closed s347.1 s347.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 683 (.underSpecial))
  decide +kernel

private def s348 : State := ([⟨163,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],351)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_348 : Closed s348.1 s348.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.prime (.raise 623 (.underSpecial)) (.gap [3,7] (.prime (.raise 607 (.underSpecial)) (.gap [3,13] (.prime (.raise 591 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 553 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 531 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 511 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 495 (.underSpecial)) (.gap [3,19] (.prime (.raise 487 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.underSpecial)))))))))))))))))))))))))))))))
  decide +kernel

private def s349 : State := ([⟨163,2,false⟩,⟨19,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],231)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_349 : Closed s349.1 s349.2 := by
  apply check_sound (hyp := [s347,s348]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact manyThree_347
    · exact manyThree_348)
    (by simp)
    (tree := .gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 5779 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 1577 (.underSpecial)) (.gap [3,5] (.prime (.raise 1399 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1263 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 935 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 883 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,17,5,3,7] (.prime (.raise 765 (.underSpecial)) (.gap [3,5] (.prime (.raise 735 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.use 0) (.use 1))))))))))))))))))))))))))))))))))))
  decide +kernel

private def s350 : State := ([⟨167,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],169)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_350 : Closed s350.1 s350.2 := by
  apply check_sound (hyp := []) (primes := [127])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .raise 215 (.gap [5,7,3,13] (.exp 1 (.excluded 1 127) (.prime (.above) (.underSpecial)))))
  decide +kernel

private def s351 : State := ([⟨199,2,false⟩,⟨181,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],20897)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_351 : Closed s351.1 s351.2 := by
  apply check_sound (hyp := []) (primes := [127])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .exp 2 (.excluded 2 127) (.above))
  decide +kernel

private def s352 : State := ([⟨211,2,false⟩,⟨181,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2945)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_352 : Closed s352.1 s352.2 := by
  apply check_sound (hyp := []) (primes := [127])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .raiseSpecial (.gap [19,41,3] (.raiseSpecial (.exp 2 (.excluded 2 127) (.raise 5153 (.raiseSpecial (.gap [5] (.underSpecial))))))))
  decide +kernel

private def s353 : State := ([⟨181,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],331)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_353 : Closed s353.1 s353.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 483 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5] (.prime (.raise 471 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.raise 449 (.raiseSpecial (.gap [5] (.underSpecial)))) (.underSpecial)))))))
  decide +kernel

private def s354 : State := ([⟨181,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],223)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_354 : Closed s354.1 s354.2 := by
  apply check_sound (hyp := [s353]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_353)
    (by simp)
    (tree := .prime (.raise 1679 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1401 (.raiseSpecial (.gap [31] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 1073 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 717 (.underSpecial)) (.gap [3,5] (.prime (.raise 679 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 645 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 547 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 529 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,17,5,3,7] (.use 0))))))))))))))))))))))))))))))))))
  decide +kernel

private def s355 : State := ([⟨199,2,false⟩,⟨193,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],2515)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_355 : Closed s355.1 s355.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raiseSpecial (.gap [19,41,3] (.underSpecial)))
  decide +kernel

private def s356 : State := ([⟨193,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],211)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_356 : Closed s356.1 s356.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 1459 (.underSpecial)) (.gap [3,5,7,3,13] (.prime (.raise 1063 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 943 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 783 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 575 (.underSpecial)) (.gap [3,5] (.prime (.raise 549 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 527 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 459 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3] (.prime (.underSpecial) (.underSpecial))))))))))))))))))))))))))))))))
  decide +kernel

private def s357 : State := ([⟨199,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],211)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_357 : Closed s357.1 s357.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 1187 (.raiseSpecial (.gap [31] (.underSpecial)))) (.gap [3,5,7,3,13] (.prime (.raise 911 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 821 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 697 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 527 (.underSpecial)) (.gap [3,5] (.prime (.raise 505 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 487 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.underSpecial)))))))))))))))))))))))))))))
  decide +kernel

private def s358 : State := ([⟨211,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],253)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_358 : Closed s358.1 s358.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 457 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,5] (.underSpecial)))))))))
  decide +kernel

private def s359 : State := ([⟨223,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],251)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_359 : Closed s359.1 s359.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [11,3] (.underSpecial)))
  decide +kernel

private def s360 : State := ([⟨241,2,false⟩,⟨229,2,false⟩,⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],485)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_360 : Closed s360.1 s360.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [5] (.underSpecial))
  decide +kernel

private def s361 : State := ([⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],211)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_361 : Closed s361.1 s361.2 := by
  apply check_sound (hyp := [s358,s359,s360]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact manyThree_358
    · exact manyThree_359
    · exact manyThree_360)
    (by simp)
    (tree := .prime (.gap [3,5,7,3,13] (.prime (.raise 721 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 665 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 581 (.underSpecial)) (.gap [3,5,13,3] (.prime (.underSpecial) (.use 0))))))))))))) (.gap [3,5,7,3,13] (.prime (.gap [3] (.prime (.underSpecial) (.prime (.raise 567 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 505 (.underSpecial)) (.gap [3,5,13,3] (.use 1)))))))))) (.gap [3] (.prime (.underSpecial) (.prime (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 477 (.raiseSpecial (.use 2))) (.gap [3,5,13,3] (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.underSpecial))))))))))
  decide +kernel

private def s362 : State := ([⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],169)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_362 : Closed s362.1 s362.2 := by
  apply check_sound (hyp := [s351,s352,s354,s355,s356,s357,s361]) (primes := [127])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_351
    · exact manyThree_352
    · exact manyThree_354
    · exact manyThree_355
    · exact manyThree_356
    · exact manyThree_357
    · exact manyThree_361)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .gap [13,3] (.prime (.raise 207 (.gap [3,11] (.prime (.raise 12113 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 2 (.excluded 2 127) (.above)))))))) (.gap [3,5,7,3,13] (.underSpecial))))) (.gap [5,3] (.prime (.raise 199 (.prime (.above) (.gap [3,7,5,3,11] (.underSpecial)))) (.prime (.raise 195 (.gap [3] (.prime (.raise 976873 (.raiseSpecial (.exp 2 (.excluded 2 127) (.above)))) (.prime (.raise 19121 (.raiseSpecial (.gap [5] (.raiseSpecial (.use 0))))) (.gap [3,7,5,3,11] (.prime (.raise 2945 (.use 1)) (.gap [3,5,7,3,13] (.use 2)))))))) (.gap [3,5,11,3] (.prime (.underSpecial) (.prime (.gap [3] (.prime (.underSpecial) (.prime (.raise 2515 (.use 3)) (.gap [3,7,5,3,11] (.use 4))))) (.gap [3] (.prime (.underSpecial) (.prime (.gap [3,7,5,3,11] (.use 5)) (.gap [3,7,5,3,11] (.use 6)))))))))))))
  decide +kernel

private def s363 : State := ([⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],139)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_363 : Closed s363.1 s363.2 := by
  apply check_sound (hyp := [s337,s338,s340,s342,s346,s349,s350,s362]) (primes := [127])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_337
    · exact manyThree_338
    · exact manyThree_340
    · exact manyThree_342
    · exact manyThree_346
    · exact manyThree_349
    · exact manyThree_350
    · exact manyThree_362)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .prime (.raise 293 (.exp 1 (.excluded 1 127) (.raise 305 (.gap [5] (.prime (.raise 479201 (.raiseSpecial (.gap [107,73,3,13,7,3,19,5,3,11] (.raiseSpecial (.gap [83,5,3,101] (.use 0)))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 15449 (.raiseSpecial (.use 1))) (.gap [3] (.prime (.underSpecial) (.use 2))))))))))) (.gap [3,11,5,3] (.prime (.raise 257 (.exp 1 (.excluded 1 127) (.raise 267 (.gap [3] (.underSpecial))))) (.prime (.raise 251 (.exp 1 (.excluded 1 127) (.raise 259 (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.use 3)))))))) (.gap [3,5] (.prime (.raise 235 (.gap [5,3] (.exp 1 (.excluded 1 127) (.raise 243 (.gap [3,5,13,3] (.use 4)))))) (.gap [3,7] (.prime (.raise 223 (.exp 1 (.excluded 1 127) (.raise 231 (.use 5)))) (.gap [3] (.prime (.use 6) (.use 7)))))))))))
  decide +kernel

private def s364 : State := ([⟨19,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],105)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_364 : Closed s364.1 s364.2 := by
  apply check_sound (hyp := [s317,s318,s327,s328,s329,s331,s334,s335,s336,s363]) (primes := [127])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_317
    · exact manyThree_318
    · exact manyThree_327
    · exact manyThree_328
    · exact manyThree_329
    · exact manyThree_331
    · exact manyThree_334
    · exact manyThree_335
    · exact manyThree_336
    · exact manyThree_363)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime127)
    (tree := .gap [3] (.prime (.raise 805 (.gap [5,3] (.exp 1 (.excluded 1 127) (.raise 913 (.gap [11,3,7] (.prime (.raise 144529 (.raiseSpecial (.gap [19,5,3,11] (.use 0)))) (.gap [3,13,5,3] (.prime (.underSpecial) (.gap [7,3,5] (.underSpecial)))))))))) (.prime (.raise 707 (.gap [7] (.exp 1 (.excluded 1 127) (.raise 787 (.prime (.above) (.gap [3,7,13,3] (.prime (.raise 75759 (.use 1)) (.gap [17,3,11,5,3] (.use 2))))))))) (.gap [3] (.prime (.raise 573 (.gap [3,5] (.exp 1 (.excluded 1 127) (.raise 625 (.gap [5,3,17] (.prime (.use 3) (.use 4))))))) (.gap [5,3,7,11,3,5] (.prime (.raise 367 (.exp 1 (.prime (.above) (.gap [3,7] (.use 5))) (.raise 387 (.gap [3] (.use 6))))) (.gap [3] (.prime (.raise 337 (.exp 1 (.excluded 1 127) (.use 7))) (.gap [7,3] (.prime (.use 8) (.use 9))))))))))))
  decide +kernel

private def s365 : State := ([⟨53,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],877)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_365 : Closed s365.1 s365.2 := by
  apply check_sound (hyp := []) (primes := [7,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime7
    · exact certPrime19531)
    (tree := .exp 1 (.excluded 1 7) (.raise 945 (.gap [3] (.prime (.raise 560929 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [13,3] (.prime (.raise 118511 (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.exp 4 (.excluded 4 19531) (.above)))))))) (.gap [5,3,7,31,3,5] (.underSpecial))))))))
  decide +kernel

private def s366 : State := ([⟨331,2,false⟩,⟨59,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],15943237)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_366 : Closed s366.1 s366.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 7) (.above)))))))))))
  decide +kernel

private def s367 : State := ([⟨277,2,false⟩,⟨61,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],590489)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_367 : Closed s367.1 s367.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .exp 2 (.excluded 2 7) (.above))
  decide +kernel

private def s368 : State := ([⟨281,2,false⟩,⟨61,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],9565937)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_368 : Closed s368.1 s368.2 := by
  apply check_sound (hyp := []) (primes := [7,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact certPrime7
    · exact certPrime19531)
    (tree := .gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 7) (.exp 4 (.excluded 4 19531) (.above)))))))))))))))
  decide +kernel

private def s369 : State := ([⟨197,2,false⟩,⟨67,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3188657)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_369 : Closed s369.1 s369.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.raiseSpecial (.gap [107,41,3,31,7,3,157,5,3,601,17,3,5,263,3,11,73,3,7] (.raiseSpecial (.gap [23,5,3,17] (.raiseSpecial (.gap [5,347,3,1723,47,3,7,131,3,29,5,3] (.raiseSpecial (.gap [7,239,3] (.raiseSpecial (.exp 2 (.excluded 2 7) (.above)))))))))))))))
  decide +kernel

private def s370 : State := ([⟨157,2,false⟩,⟨73,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],159)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_370 : Closed s370.1 s370.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .raise 653591 (.raiseSpecial (.gap [5,419,3,37,7,3] (.raiseSpecial (.exp 2 (.excluded 2 7) (.above))))))
  decide +kernel

private def s371 : State := ([⟨73,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],159)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_371 : Closed s371.1 s371.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [3,7] (.underSpecial))
  decide +kernel

private def s372 : State := ([⟨79,2,false⟩,⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],133)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_372 : Closed s372.1 s372.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .gap [7,3] (.underSpecial))
  decide +kernel

private def s373 : State := ([⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],83)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_373 : Closed s373.1 s373.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .prime (.raise 123 (.gap [3,5] (.underSpecial))) (.gap [5,3] (.prime (.raise 113 (.prime (.above) (.underSpecial))) (.gap [7,3,5] (.prime (.raise 101 (.prime (.above) (.prime (.raise 15415 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 2 (.excluded 2 7) (.above)))))))) (.underSpecial)))) (.gap [3] (.underSpecial)))))))
  decide +kernel

private def s374 : State := ([⟨23,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],59)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_374 : Closed s374.1 s374.2 := by
  apply check_sound (hyp := [s366,s367,s368,s369,s370,s371,s372,s373]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_366
    · exact manyThree_367
    · exact manyThree_368
    · exact manyThree_369
    · exact manyThree_370
    · exact manyThree_371
    · exact manyThree_372
    · exact manyThree_373)
    (by simp)
    (tree := .prime (.raise 323 (.gap [17,5,3,7] (.prime (.raise 15023 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.gap [1063,179,3,37,5,3,19,17,3,5,47,3,1151,11,3] (.raiseSpecial (.gap [17,1123,3,5] (.use 0)))))))) (.gap [3,5] (.underSpecial))))) (.prime (.raise 273 (.gap [3,5] (.prime (.raise 24793 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.use 1))))))) (.gap [3] (.prime (.raise 10881 (.raiseSpecial (.gap [5,7,3,23,13,3] (.raiseSpecial (.use 2))))) (.underSpecial)))))) (.gap [3,5] (.prime (.raise 193 (.prime (.above) (.gap [3] (.prime (.raise 17143 (.raiseSpecial (.gap [5,7,3,23,13,3] (.use 3)))) (.underSpecial))))) (.gap [3] (.prime (.raise 167 (.prime (.above) (.gap [13,3] (.underSpecial)))) (.prime (.raise 155 (.gap [5] (.prime (.use 4) (.use 5)))) (.gap [3,7] (.prime (.raise 133 (.use 6)) (.gap [3] (.use 7)))))))))))
  decide +kernel

private def s375 : State := ([⟨29,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],37)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_375 : Closed s375.1 s375.2 := by
  apply check_sound (hyp := []) (primes := [7,13,19531])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime7
    · exact certPrime13
    · exact certPrime19531)
    (tree := .prime (.raise 471 (.gap [3,11,5,3] (.exp 1 (.excluded 1 13) (.raise 481 (.gap [13,3,5] (.prime (.raise 39373 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 1 (.excluded 1 7) (.exp 4 (.excluded 4 19531) (.above))))))))) (.gap [3] (.underSpecial)))))))) (.gap [3] (.prime (.raise 207 (.gap [3,11] (.underSpecial))) (.prime (.raise 167 (.prime (.above) (.gap [13,3] (.underSpecial)))) (.gap [3] (.prime (.raise 125 (.gap [5] (.underSpecial))) (.gap [7,3] (.prime (.raise 95 (.gap [5] (.underSpecial))) (.gap [5,3] (.prime (.raise 81 (.gap [3] (.underSpecial))) (.prime (.raise 77 (.gap [7] (.underSpecial))) (.gap [3,5] (.prime (.gap [3] (.underSpecial)) (.underSpecial))))))))))))))
  decide +kernel

private def s376 : State := ([⟨229,2,false⟩,⟨37,2,false⟩,⟨31,4,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],164477)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_376 : Closed s376.1 s376.2 := by
  apply check_sound (hyp := []) (primes := [7])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime7)
    (tree := .raiseSpecial (.gap [67,5,3,7,37,3,5] (.raiseSpecial (.gap [5,103,3,53,17,3,11,7,3,107,5,3] (.raiseSpecial (.gap [89,13,3] (.raiseSpecial (.gap [107,7,3,5] (.raiseSpecial (.gap [11] (.raiseSpecial (.gap [19,5,3,71,29,3,5] (.raiseSpecial (.gap [5,179,3,23,31,3,7,11,3] (.raiseSpecial (.gap [23] (.raiseSpecial (.gap [7,37,3,5,47,3] (.raiseSpecial (.exp 1 (.excluded 1 7) (.above)))))))))))))))))))))
  decide +kernel

private def s377 : State := ([⟨241,2,false⟩,⟨37,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],3875)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_377 : Closed s377.1 s377.2 := by
  apply check_sound (hyp := []) (primes := [331])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime331)
    (tree := .raiseSpecial (.exp 2 (.excluded 2 331) (.raise 4455 (.underSpecial))))
  decide +kernel

private def s378 : State := ([⟨37,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],367)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_378 : Closed s378.1 s378.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 593 (.underSpecial)) (.gap [3,7] (.prime (.raise 577 (.underSpecial)) (.gap [3,13] (.prime (.raise 563 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [17,3,5] (.prime (.raise 527 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [13,3,11] (.prime (.raise 507 (.underSpecial)) (.gap [3,7,5,3] (.prime (.underSpecial) (.prime (.raise 491 (.underSpecial)) (.gap [3,5,7,3] (.prime (.underSpecial) (.prime (.raise 475 (.raiseSpecial (.gap [5] (.underSpecial)))) (.gap [3,19] (.underSpecial)))))))))))))))))))))))
  decide +kernel

private def s379 : State := ([⟨37,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],251)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_379 : Closed s379.1 s379.2 := by
  apply check_sound (hyp := [s378]) (primes := [])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst s
    exact manyThree_378)
    (by simp)
    (tree := .prime (.underSpecial) (.gap [11,3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 1391 (.raiseSpecial (.gap [31] (.underSpecial)))) (.gap [3,5] (.prime (.raise 1251 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 1141 (.underSpecial)) (.gap [3,7,17,3] (.prime (.underSpecial) (.gap [5,3,13,7,3,5] (.prime (.raise 867 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.prime (.raise 821 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [11,3,17,5,3,7] (.prime (.raise 719 (.underSpecial)) (.gap [3,5] (.prime (.raise 691 (.underSpecial)) (.gap [3,11,7,3] (.prime (.underSpecial) (.prime (.raise 647 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.gap [19,3,5] (.use 0)))))))))))))))))))))))))))))))))))
  decide +kernel

private def s380 : State := ([⟨43,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],139)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_380 : Closed s380.1 s380.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.raise 945 (.underSpecial)) (.gap [3,11,5,3] (.prime (.underSpecial) (.prime (.raise 611 (.underSpecial)) (.gap [3,5] (.prime (.raise 529 (.underSpecial)) (.gap [3,7] (.underSpecial))))))))
  decide +kernel

private def s381 : State := ([⟨79,2,false⟩,⟨53,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],81)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_381 : Closed s381.1 s381.2 := by
  apply check_sound (hyp := []) (primes := [331])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime331)
    (tree := .raise 60023 (.raiseSpecial (.gap [7,17,3,89,5,3,83,7,3,5,29,3,41,19,3] (.raiseSpecial (.gap [19,5,3,11] (.raiseSpecial (.exp 2 (.excluded 2 331) (.above))))))))
  decide +kernel

private def s382 : State := ([⟨59,2,false⟩,⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],61)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_382 : Closed s382.1 s382.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .raise 67 (.prime (.above) (.underSpecial)))
  decide +kernel

private def s383 : State := ([⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],61)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_383 : Closed s383.1 s383.2 := by
  apply check_sound (hyp := []) (primes := [331])
    (by simp)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime331)
    (tree := .prime (.raise 65 (.gap [5] (.prime (.raise 4243 (.raiseSpecial (.exp 2 (.excluded 2 331) (.raise 4947 (.raiseSpecial (.gap [5] (.underSpecial))))))) (.gap [3] (.prime (.underSpecial) (.prime (.raise 675 (.underSpecial)) (.gap [3,7] (.underSpecial)))))))) (.gap [3,5] (.underSpecial)))
  decide +kernel

private def s384 : State := ([⟨31,2,false⟩,⟨3,14,false⟩,⟨5,6,false⟩],37)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_384 : Closed s384.1 s384.2 := by
  apply check_sound (hyp := [s376,s377,s379,s380,s381,s382,s383]) (primes := [331])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_376
    · exact manyThree_377
    · exact manyThree_379
    · exact manyThree_380
    · exact manyThree_381
    · exact manyThree_382
    · exact manyThree_383)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst q
    exact certPrime331)
    (tree := .prime (.raise 225 (.gap [3] (.prime (.raise 1029555 (.raiseSpecial (.exp 2 (.excluded 2 331) (.above)))) (.prime (.raise 25243 (.raiseSpecial (.gap [43] (.raiseSpecial (.exp 2 (.excluded 2 331) (.raise 164477 (.use 0))))))) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.prime (.underSpecial) (.prime (.raise 3875 (.use 1)) (.gap [3,5,13,3] (.use 2))))))))))) (.gap [3] (.prime (.raise 141 (.gap [3,11,5,3] (.underSpecial))) (.prime (.raise 121 (.gap [11,3,5] (.prime (.raise 2683 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [7,3] (.prime (.underSpecial) (.use 3)))))))) (.gap [3] (.prime (.raise 97 (.prime (.above) (.underSpecial))) (.gap [7,3] (.prime (.raise 77 (.gap [7] (.prime (.use 4) (.underSpecial)))) (.gap [5,3] (.prime (.use 5) (.use 6)))))))))))
  decide +kernel

private def s385 : State := ([⟨3,14,false⟩,⟨5,6,false⟩],37)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree_385 : Closed s385.1 s385.2 := by
  apply check_sound (hyp := []) (primes := [])
    (by simp)
    (by simp)
    (tree := .prime (.gap [3] (.prime (.raise 79 (.prime (.above) (.underSpecial))) (.prime (.raise 73 (.prime (.above) (.gap [3,7] (.prime (.raise 1089 (.underSpecial)) (.gap [3] (.prime (.underSpecial) (.gap [5,3] (.underSpecial)))))))) (.gap [3] (.prime (.raise 63 (.gap [3,5] (.underSpecial))) (.gap [7,3] (.prime (.gap [5,3] (.underSpecial)) (.gap [5,3] (.underSpecial))))))))) (.gap [3] (.prime (.prime (.raise 61 (.prime (.above) (.underSpecial))) (.gap [3] (.prime (.raise 53 (.prime (.above) (.gap [5,3] (.underSpecial)))) (.gap [7,3] (.underSpecial))))) (.prime (.gap [3] (.prime (.raise 51 (.gap [3] (.underSpecial))) (.gap [7,3] (.underSpecial)))) (.gap [3] (.underSpecial))))))
  decide +kernel

private def s386 : State := ([⟨3,14,false⟩,⟨5,6,false⟩],17)
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem manyThree : Closed s386.1 s386.2 := by
  apply check_sound (hyp := [s0,s1,s2,s23,s34,s120,s281,s288,s316,s364,s365,s374,s375,s384,s385]) (primes := [127,307,19531])
    (by
    intro s h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact manyThree_0
    · exact manyThree_1
    · exact manyThree_2
    · exact manyThree_23
    · exact manyThree_34
    · exact manyThree_120
    · exact manyThree_281
    · exact manyThree_288
    · exact manyThree_316
    · exact manyThree_364
    · exact manyThree_365
    · exact manyThree_374
    · exact manyThree_375
    · exact manyThree_384
    · exact manyThree_385)
    (by
    intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact certPrime127
    · exact certPrime307
    · exact certPrime19531)
    (tree := .prime (.raise 241 (.exp 0 (.force 0 307 (.raise 1151 (.prime (.above) (.prime (.raise 23808563 (.raiseSpecial (.use 0))) (.gap [3,13,19,3] (.prime (.use 1) (.use 2))))))) (.raise 255 (.gap [3] (.prime (.raise 34611 (.gap [3] (.exp 3 (.excluded 3 19531) (.use 3)))) (.gap [7,3] (.prime (.raise 8475 (.use 4)) (.gap [5,3] (.use 5))))))))) (.prime (.raise 93 (.gap [3,5] (.prime (.raise 3727 (.exp 1 (.excluded 1 127) (.raise 8137 (.use 6)))) (.gap [3] (.prime (.raise 1469 (.use 7)) (.prime (.use 8) (.use 9))))))) (.gap [3] (.prime (.raise 49 (.gap [7,3] (.prime (.raise 877 (.use 10)) (.gap [5,3] (.use 11))))) (.gap [5,3] (.prime (.raise 33 (.gap [3,5] (.use 12))) (.prime (.gap [3,5] (.use 13)) (.gap [3,5] (.use 14)))))))))
  decide +kernel

private theorem floor17 {n p : ℕ} (odd : Odd n) (no7 : ¬ 7 ∣ n)
    (no11 : ¬ 11 ∣ n) (no13 : ¬ 13 ∣ n) (hp : p ∈ n.primeFactors)
    (ne3 : p ≠ 3) (ne5 : p ≠ 5) : 17 ≤ p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have ne7 : p ≠ 7 := fun h => no7 (h ▸ pd)
  have ne11 : p ≠ 11 := fun h => no11 (h ▸ pd)
  have ne13 : p ≠ 13 := fun h => no13 (h ▸ pd)
  have ne9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ pp)
  have ne15 : p ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ pp)
  have h2 := pp.two_le
  have hpodd := prime_odd odd hp
  omega

private theorem mem_of_exp {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

private theorem fitted_start {n p e : ℕ} (pp : Nat.Prime p)
    (he : e ≤ n.factorization p) : (Row.mk p e false).Fits n.factorization :=
  ⟨pp.two_le, he, by simp⟩

private theorem fitted_equal {n p e : ℕ} (pp : Nat.Prime p)
    (he : n.factorization p = e) : (Row.mk p e true).Fits n.factorization :=
  ⟨pp.two_le, he.ge, fun _ => he⟩

private theorem even_min {n p : ℕ} (perf : Nat.Perfect n) (odd : Odd n)
    (pp : p.Prime) (pd : p ∣ n) (mod : p % 4 = 3) : 2 ≤ n.factorization p := by
  have pos := exponent_pos_of_dvd perf pp pd
  have even := Nat.even_iff.mp (even_prime_exp perf odd mod)
  omega

private theorem finishSpecial {n : ℕ} (odd : Odd n) (card : n.primeFactors.card = 6)
    (no7 : ¬ 7 ∣ n) (no11 : ¬ 11 ∣ n) (no13 : ¬ 13 ∣ n)
    (e3 : 14 ≤ n.factorization 3) (e5 : 6 ≤ n.factorization 5)
    (special : ∃ p ∈ n.primeFactors, p ≠ 3 ∧ p ≠ 5 ∧ p % 4 = 1 ∧
      Odd (n.factorization p) ∧ 3^(n.factorization 3-9) ∣ p+1) :
    ¬ Nat.Perfect n := by
  intro perf
  have hsp : ∃ p ∈ n.primeFactors, p % 3 = 2 ∧ p % 4 = 1 ∧
      Odd (n.factorization p) ∧ 3^(n.factorization 3-9) ∣ p+1 := by
    obtain ⟨p,pm,_,_,p4,op,dv⟩ := special
    have h : 3 ∣ p+1 := (show 3^1 ∣ 3^(n.factorization 3-9) from pow_dvd_pow 3 (by omega)).trans dv
    exact ⟨p,pm,by omega,p4,op,dv⟩
  apply manyThree n ⟨perf, odd, card, hsp⟩
  change Fits n [⟨3,14,false⟩,⟨5,6,false⟩] 17
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact mem_of_exp (p := 3) (by omega)
    · exact mem_of_exp (p := 5) (by omega)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fitted_start Nat.prime_three e3
    · exact fitted_start (by decide) e5
  · intro p hp hn
    exact floor17 odd no7 no11 no13 hp
      (fun h => hn (by simp [h, keys])) (fun h => hn (by simp [h, keys]))

end SixPrimeLargeThree

theorem OMA.solution : OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
  intro n odd card no7 no11 no13 e3 _ e5 _ _ _ _ special
  exact SixPrimeLargeThree.finishSpecial odd card no7 no11 no13 e3 e5 special
