import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1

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

end SixPrimeFiveOnce

namespace SixPrimePartition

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

private theorem exponents_421 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 4 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d11 : 11 ∣ n) : False := by
  have h11 := exponent_pos_of_dvd perf (by decide : Nat.Prime 11) d11
  let s : Finset ℕ := {3,5,11}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide : Nat.Prime 11) d11
  have h := ratio_subset perf sub (fun p => if p = 3 then 4 else if p = 5 then 2 else 1) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> omega)
  have hbad : 2 < ∏ p ∈ s, primeRatio p (if p = 3 then 4 else if p = 5 then 2 else 1) := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad

private theorem exponents_621 {n : ℕ} (perf : Nat.Perfect n)
    (h3 : 6 ≤ n.factorization 3) (h5 : 2 ≤ n.factorization 5)
    (d3 : 3 ∣ n) (d5 : 5 ∣ n) (d13 : 13 ∣ n) : False := by
  have h13 := exponent_pos_of_dvd perf (by decide : Nat.Prime 13) d13
  let s : Finset ℕ := {3,5,13}
  have sub : s ⊆ n.primeFactors := by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl
    · exact member_of_dvd perf (by decide) d3
    · exact member_of_dvd perf (by decide) d5
    · exact member_of_dvd perf (by decide) d13
  have h := ratio_subset perf sub (fun p => if p = 3 then 6 else if p = 5 then 2 else 1) (by
    intro p hp
    simp [s] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> omega)
  have hbad : 2 < ∏ p ∈ s, primeRatio p (if p = 3 then 6 else if p = 5 then 2 else 1) := by
    dsimp [s]
    norm_num [Finset.prod_insert, primeRatio]
  exact (not_lt_of_ge h) hbad


open SixPrimeFiveOnce

private theorem member_of_exp {n p : ℕ} (hp : 0 < n.factorization p) :
    p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

private theorem force_exact {n p q a : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (eq : n.factorization p = a) (dv : q ∣ geom p a) : q ∣ n :=
  factor_from_geom perf hp hq hq2 (eq.symm ▸ dv)

private theorem force_period {n p q k : ℕ} (perf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) (qp : q.Prime) (q2 : q ≠ 2)
    (ne : (p : ZMod q) ≠ 1) (pw : (p : ZMod q)^k = 1)
    (dvd : k ∣ n.factorization p+1) : q ∣ n := by
  obtain ⟨m, hm⟩ := dvd
  have hpow : (p : ZMod q)^(n.factorization p+1) = 1 := by
    rw [hm, pow_mul, pw, one_pow]
  exact factor_from_geom perf hp qp q2 (force_small qp ne hpow)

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

end SixPrimePartition

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1

open SixPrimeFiveOnce SixPrimePartition

def H1 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n →
    n.factorization 3 = 10 → 2 ≤ n.factorization 5 →
    23 ∣ n → 3851 ∣ n → ¬ Nat.Perfect n

def H2 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n →
    n.factorization 3 = 12 → 2 ≤ n.factorization 5 →
    797161 ∣ n → ¬ Nat.Perfect n

def H3 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n →
    14 ≤ n.factorization 3 → n.factorization 5 = 2 →
    31 ∣ n → ¬ Nat.Perfect n

def H4 : Prop :=
  ∀ n : ℕ, Odd n → n.primeFactors.card = 6 → ¬ 7 ∣ n → ¬ 11 ∣ n → ¬ 13 ∣ n →
    14 ≤ n.factorization 3 → Even (n.factorization 3) →
    6 ≤ n.factorization 5 → Even (n.factorization 5) →
    ¬ 3 ∣ n.factorization 3+1 → ¬ 5 ∣ n.factorization 3+1 → ¬ 5 ∣ n.factorization 5+1 →
    (∃ p ∈ n.primeFactors, p ≠ 3 ∧ p ≠ 5 ∧ p % 4 = 1 ∧
      Odd (n.factorization p) ∧ 3^(n.factorization 3-9) ∣ p+1) → ¬ Nat.Perfect n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n odd card no7 lo3 even3 d5 once perf
  have hp3 := member_of_exp (p := 3) (show 0 < n.factorization 3 by omega)
  have d3 := Nat.dvd_of_mem_primeFactors hp3
  have pos5 := exponent_pos_of_dvd perf (by decide : Nat.Prime 5) d5
  by_cases once5 : n.factorization 5 = 1
  · exact five_odd_closed odd card no7 (once once5)
      (show Odd (n.factorization 5) by rw [once5]; decide) perf
  have lo5 : 2 ≤ n.factorization 5 := by omega
  have hp5 := member_of_exp (p := 5) pos5
  have no11 : ¬ 11 ∣ n := fun d => exponents_421 perf (by omega) lo5 d3 d5 d
  have no13 : ¬ 13 ∣ n := fun d => exponents_621 perf (by omega) lo5 d3 d5 d
  by_cases ten : n.factorization 3 = 10
  · have d23 := force_exact perf hp3 (by decide : Nat.Prime 23) (by decide)
      ten (by decide +kernel)
    have d3851 := force_exact perf hp3 (by norm_num : Nat.Prime 3851) (by decide)
      ten (by decide +kernel)
    exact h1 n odd card no7 no11 no13 ten lo5 d23 d3851 perf
  by_cases twelve : n.factorization 3 = 12
  · have dv := force_exact perf hp3 (by norm_num : Nat.Prime 797161) (by decide)
      twelve (by decide +kernel)
    exact h2 n odd card no7 no11 no13 twelve lo5 dv perf
  have high3 : 14 ≤ n.factorization 3 := by
    have := Nat.even_iff.mp even3
    omega
  by_cases even5 : Even (n.factorization 5)
  · by_cases two : n.factorization 5 = 2
    · have d31 := force_exact perf hp5 (by decide : Nat.Prime 31) (by decide)
        two (by decide +kernel)
      exact h3 n odd card no7 no11 no13 high3 two d31 perf
    have f3 : ¬ 3 ∣ n.factorization 3+1 := fun h =>
      no13 (force_period perf hp3 (q := 13) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel : (3 : ZMod 13)^3 = 1) h)
    have f5 : ¬ 5 ∣ n.factorization 3+1 := fun h =>
      no11 (force_period perf hp3 (q := 11) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel : (3 : ZMod 11)^5 = 1) h)
    have g5 : ¬ 5 ∣ n.factorization 5+1 := fun h =>
      no11 (force_period perf hp5 (q := 11) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel : (5 : ZMod 11)^5 = 1) h)
    have high5 : 6 ≤ n.factorization 5 := by
      have := Nat.even_iff.mp even5
      omega
    obtain ⟨p, hp, p3, p5, _, op, divisor⟩ := high_special perf odd card high3 lo5 even5
    exact h4 n odd card no7 no11 no13 high3 even3 high5 even5 f3 f5 g5
      ⟨p, hp, p3, p5, special_four perf odd hp op, op, divisor⟩ perf
  · exact five_odd_closed odd card no7 high3 (Nat.not_even_iff_odd.mp even5) perf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1_H1_R1_H3_R1
