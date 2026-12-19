import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1

/-! In the remaining even Markov case, write `c = 32*t + 2`.
Each of `16*t+1`, `24*t+1`, and `12*t+1` has at least two distinct
prime factors, all one modulo four. Finite support and discriminant
checks then resolve `t < 1024`.

The even congruence is Zhang's Theorem 1 (arXiv:math/0612620). The
half-sum and half-difference identities are from earlier reductions. -/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1 (markov_coprime markov_small_two)
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1
  (markov_add_identity markov_sub_identity)
open scoped BigOperators

private theorem sum_square_prime_mod_four {q : ℕ} {x y : ℤ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hy : ¬ (q : ℤ) ∣ y) (hs : (q : ℤ) ∣ x^2+y^2) :
    q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp h)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+y^2) q).mpr hs
  push_cast at hz
  have hsquare : (x : ZMod q)^2 = -(y : ZMod q)^2 := eq_neg_of_add_eq_zero_left hz
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy0 hsquare
  have hOdd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  omega

private theorem odd_entry_mod_four {n r s : ℕ} (hn : 0 < n) (ho : Odd n) (hcop : n.Coprime r)
    (he : n^2+r^2+s^2 = 3*n*r*s) : n % 4 = 1 := by
  have hEach (q : ℕ) (hq : q ∈ n.primeFactors) : q % 4 = 1 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hd)
    have hnot : ¬ q ∣ r := by
      intro hr
      have h := Nat.dvd_gcd hd hr
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h
      exact hp.not_dvd_one h
    have hAll : q ∣ n^2+r^2+s^2 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 3) r) s
    have hsub := Nat.dvd_sub hAll (hd.trans (dvd_pow_self n (by decide : 2 ≠ 0)))
    have hSum : q ∣ s^2+r^2 := by rwa [show n^2+r^2+s^2-n^2 = s^2+r^2 by omega] at hsub
    apply sum_square_prime_mod_four hp hq2 (y := (r : ℤ)) (x := (s : ℤ))
    · exact_mod_cast hnot
    · exact_mod_cast hSum
  have hF : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  have hC : (n : ZMod 4) = 1 := calc
    _ = ((∏ q ∈ n.primeFactors, q ^ n.factorization q : ℕ) : ZMod 4) := by rw [hF]
    _ = ∏ q ∈ n.primeFactors, (q : ZMod 4) ^ n.factorization q := by
      simp only [Nat.cast_prod, Nat.cast_pow]
    _ = 1 := by
      apply Finset.prod_eq_one
      intro q hq
      rw [← ZMod.natCast_mod q 4, hEach q hq, Nat.cast_one, one_pow]
  have hVal := congrArg ZMod.val hC
  have hOne : (1 : ZMod 4).val = 1 := by decide
  simpa only [ZMod.val_natCast, hOne] using hVal

private theorem odd_of_coprime_even {n c : ℕ} (h : n.Coprime c) (hc : 2 ∣ c) : Odd n := by
  apply Nat.odd_iff.mpr
  by_contra hn
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  have hOne := Nat.dvd_gcd hd hc
  rw [Nat.coprime_iff_gcd_eq_one.mp h] at hOne
  norm_num at hOne

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem residue_table : ∀ a : Fin 32, a.val % 4 = 1 →
    ∀ b : Fin 32, b.val % 4 = 1 → ∀ c : Fin 32, c.val % 2 = 0 →
      (a.val : ZMod 32)^2+(b.val : ZMod 32)^2+(c.val : ZMod 32)^2 =
        3*(a.val : ZMod 32)*(b.val : ZMod 32)*(c.val : ZMod 32) → c.val = 2 := by
  decide +kernel

private theorem even_markov_residue {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : Even c) : c % 32 = 2 ∧ Odd a ∧ Odd b := by
  obtain ⟨j, hj⟩ := hc
  have h2 : 2 ∣ c := ⟨j, by omega⟩
  obtain ⟨hab, hbc, hac⟩ := markov_coprime ht
  have hao := odd_of_coprime_even hac h2
  have hbo := odd_of_coprime_even hbc h2
  obtain ⟨ha, ha_b, _, hEq⟩ := ht
  have hb : 0 < b := ha.trans_le ha_b
  have hA := odd_entry_mod_four ha hao hab hEq
  have hB := odd_entry_mod_four hb hbo hab.symm
    (show b^2+a^2+c^2 = 3*b*a*c by
      calc
        _ = a^2+b^2+c^2 := by ring
        _ = _ := hEq.trans (by ring))
  let a' : Fin 32 := ⟨a % 32, Nat.mod_lt _ (by decide)⟩
  let b' : Fin 32 := ⟨b % 32, Nat.mod_lt _ (by decide)⟩
  let c' : Fin 32 := ⟨c % 32, Nat.mod_lt _ (by decide)⟩
  have ha' : a'.val % 4 = 1 := by
    change (a%32)%4 = 1
    simpa only [Nat.mod_mod_of_dvd a (by decide : 4 ∣ 32)] using hA
  have hb' : b'.val % 4 = 1 := by
    change (b%32)%4 = 1
    simpa only [Nat.mod_mod_of_dvd b (by decide : 4 ∣ 32)] using hB
  have hc' : c'.val % 2 = 0 := by
    change (c%32)%2 = 0
    simpa only [Nat.mod_mod_of_dvd c (by decide : 2 ∣ 32)] using Nat.mod_eq_zero_of_dvd h2
  have hCast := congrArg (fun z : ℕ => (z : ZMod 32)) hEq
  push_cast at hCast
  have hEq' : (a'.val : ZMod 32)^2+(b'.val : ZMod 32)^2+(c'.val : ZMod 32)^2 =
      3*(a'.val : ZMod 32)*(b'.val : ZMod 32)*(c'.val : ZMod 32) := by
    simpa only [a', b', c', ZMod.natCast_mod] using hCast
  exact ⟨residue_table a' ha' b' hb' c' hc' hEq', hao, hbo⟩

private def admissible (n : ℕ) : Prop :=
  2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q % 4 = 1)

private instance (n : ℕ) : Decidable (admissible n) := by
  unfold admissible
  infer_instance

private theorem prime_count {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (hNot : ∀ q k : ℕ, q.Prime → q ≠ 2 → 0 < k → n ≠ q^k) :
    2 ≤ n.primeFactors.card := by
  have h : ¬ IsPrimePow n := by
    intro hpw
    obtain ⟨q,k,hq,hk,hPow⟩ := (isPrimePow_nat_iff n).mp hpw
    have he : n = q^k := by omega
    have hq2 : q ≠ 2 := by
      intro hq2
      apply ho.not_two_dvd_nat
      rw [he, hq2]
      exact dvd_pow_self 2 hk.ne'
    exact hNot q k hq hq2 hk he
  obtain ⟨r, hr, s, hs, hrs⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp h
  exact Finset.one_lt_card.mpr ⟨r, hr, s, hs, hrs⟩

private theorem half_support {c m : ℕ} (hm : c = 2*m) (hmPos : 0 < m) (hmOdd : Odd m)
    (hcard : 2 ≤ (c.primeFactors.erase 2).card)
    (hmod : ∀ q ∈ c.primeFactors, q ≠ 2 → q % 4 = 1) : admissible m := by
  have hSupport : c.primeFactors.erase 2 = m.primeFactors := by
    ext q
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hne, hq, hdiv, _⟩
      rw [hm] at hdiv
      rcases hq.dvd_mul.mp hdiv with hq2 | hqm
      · exact (hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)).elim
      · exact ⟨hq, hqm, hmPos.ne'⟩
    · rintro ⟨hq, hqm, _⟩
      have hne : q ≠ 2 := fun h => hmOdd.not_two_dvd_nat (h ▸ hqm)
      have hdvd : q ∣ c := by rw [hm]; exact dvd_mul_of_dvd_right hqm 2
      exact ⟨hne, hq, hdvd, by omega⟩
  refine ⟨hSupport ▸ hcard, ?_⟩
  intro q hq
  rw [← hSupport] at hq
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
  exact hmod q hmem hne

private theorem shifted_prime_classes {m n : ℕ} {x v : ℤ} (ho : Odd n)
    (hcop : ∀ q, q.Prime → q ∣ n → ¬ q ∣ m) (hSquare : x^2+(m : ℤ)^2 = (n : ℤ)*v) :
    ∀ q ∈ n.primeFactors, q % 4 = 1 := by
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hne : q ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hd)
  have hqm := hcop q hp hd
  have hqMZ : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
  have hz : (q : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
  exact sum_square_prime_mod_four hp hne hqMZ
    (by rw [hSquare]; exact dvd_mul_of_dvd_left hz v)

private theorem shifted_support {a b c t : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (hc : c = 32*t+2) (htpos : 0 < t) (ha : Odd a) (hb : Odd b)
    (hcard : 2 ≤ (c.primeFactors.erase 2).card)
    (hmod : ∀ q ∈ c.primeFactors, q ≠ 2 → q % 4 = 1)
    (hnot : ¬ ∃ q k : ℕ, q.Prime ∧ q ≠ 2 ∧ 0 < k ∧
      (3*(c : ℤ)-2 = 4*(q : ℤ)^k ∨ 3*(c : ℤ)+2 = 8*(q : ℤ)^k)) :
    admissible (16*t+1) ∧ admissible (24*t+1) ∧ admissible (12*t+1) := by
  let m := 16*t+1
  let d := 24*t+1
  let e := 12*t+1
  have hm : c = 2*m := by dsimp [m]; omega
  have hmPos : 0 < m := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨8*t, by dsimp [m]; omega⟩
  have hdOdd : Odd d := ⟨12*t, by dsimp [d]; omega⟩
  have heOdd : Odd e := ⟨6*t, by dsimp [e]; omega⟩
  have hcZ : (c : ℤ) = 32*(t : ℤ)+2 := by exact_mod_cast hc
  have hmZ : (c : ℤ) = 2*(m : ℤ) := by exact_mod_cast hm
  have hdZ : 3*(c : ℤ)-2 = 4*(d : ℤ) := by dsimp [d]; push_cast; omega
  have heZ : 3*(c : ℤ)+2 = 8*(e : ℤ) := by dsimp [e]; push_cast; omega
  have hdCard : 2 ≤ d.primeFactors.card := by
    apply prime_count (by dsimp [d]; omega) hdOdd
    intro q k hp hq2 hk h
    apply hnot
    have hd' : (d : ℤ) = (q : ℤ)^k := by exact_mod_cast h
    exact ⟨q,k,hp,hq2,hk,Or.inl (hdZ.trans (congrArg (4*·) hd'))⟩
  have heCard : 2 ≤ e.primeFactors.card := by
    apply prime_count (by dsimp [e]; omega) heOdd
    intro q k hp hq2 hk h
    apply hnot
    have he' : (e : ℤ) = (q : ℤ)^k := by exact_mod_cast h
    exact ⟨q,k,hp,hq2,hk,Or.inr (heZ.trans (congrArg (8*·) he'))⟩
  have ha' : (a : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp ha; omega
  have hb' : (b : ℤ) % 2 = 1 := by have := Nat.odd_iff.mp hb; omega
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (b : ℤ)-a = 2*x := ⟨((b : ℤ)-a)/2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, (a : ℤ)+b = 2*y := ⟨((a : ℤ)+b)/2, by omega⟩
  have hXd : x^2+(m : ℤ)^2 = (d : ℤ)*((a : ℤ)*b) := by
    have h := markov_sub_identity ht.2.2.2
    rw [hdZ, hx, hmZ] at h
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination h
  have hYe : y^2+(m : ℤ)^2 = (e : ℤ)*(2*(a : ℤ)*b) := by
    have h := markov_add_identity ht.2.2.2
    rw [heZ, hy, hmZ] at h
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination h
  have hdM : 3*m-2*d = 1 := by dsimp [m,d]; omega
  have heM : 4*e-3*m = 1 := by dsimp [m,e]; omega
  have hdCop (q : ℕ) (hp : q.Prime) (hd : q ∣ d) : ¬ q ∣ m := by
    intro h
    have hone := Nat.dvd_sub (dvd_mul_of_dvd_right h 3) (dvd_mul_of_dvd_right hd 2)
    rw [hdM] at hone
    exact hp.not_dvd_one hone
  have heCop (q : ℕ) (hp : q.Prime) (he : q ∣ e) : ¬ q ∣ m := by
    intro h
    have hone := Nat.dvd_sub (dvd_mul_of_dvd_right he 4) (dvd_mul_of_dvd_right h 3)
    rw [heM] at hone
    exact hp.not_dvd_one hone
  exact ⟨half_support hm hmPos hmOdd hcard hmod,
    ⟨hdCard, shifted_prime_classes hdOdd hdCop hXd⟩,
    ⟨heCard, shifted_prime_classes heOdd heCop hYe⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem support_table (j : Fin 32) : ∀ i : Fin 32,
    let t := 32*j.val+i.val
    admissible (16*t+1) → admissible (24*t+1) → admissible (12*t+1) →
      t = 202 ∨ t = 789 ∨ t = 859 ∨ t = 862 ∨ t = 1015 := by
  fin_cases j <;> decide +kernel

private theorem support_below {t : ℕ} (ht : t < 1024) (hm : admissible (16*t+1))
    (hd : admissible (24*t+1)) (he : admissible (12*t+1)) :
    t = 202 ∨ t = 789 ∨ t = 859 ∨ t = 862 ∨ t = 1015 := by
  have h := support_table ⟨t/32, by omega⟩ ⟨t%32, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [show 32*(t/32)+t%32 = t by omega] at h
  exact h hm hd he

private def disc (a c : ℕ) : ℕ := (3*a*c)^2-4*(a^2+c^2)

private theorem entry_square_le {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) : a^2 ≤ c := by
  obtain ⟨ha, hab, hbc, he⟩ := ht
  have hc : 0 < c := (ha.trans_le hab).trans_le hbc
  have hA := Nat.pow_le_pow_left (hab.trans hbc) 2
  have hB := Nat.pow_le_pow_left hbc 2
  have hMul : (a*b)*(3*c) ≤ c*(3*c) := by nlinarith only [he, hA, hB]
  have hProd := Nat.le_of_mul_le_mul_right hMul (show 0 < 3*c by positivity)
  rw [pow_two]
  exact (Nat.mul_le_mul_left a hab).trans hProd

private theorem entry_lt {a b c U : ℕ} (ht : IsNormalizedMarkovTriple a b c) (hU : c < U^2) :
    a < U := by
  by_contra! h
  exact (not_le_of_gt hU) ((Nat.pow_le_pow_left h 2).trans (entry_square_le ht))

private theorem square_discriminant {a b c : ℕ} (ht : IsNormalizedMarkovTriple a b c) :
    (disc a c).sqrt^2 = disc a c ∧ 2*b+(disc a c).sqrt = 3*a*c := by
  obtain ⟨ha, _, hbc, he⟩ := ht
  have hAC : c ≤ a*c := by simpa using Nat.mul_le_mul_right c (show 1 ≤ a by omega)
  have hBound : 2*b ≤ 3*a*c := by rw [Nat.mul_assoc]; omega
  let z := 3*a*c-2*b
  have hZ : 3*a*c = 2*b+z := by dsimp [z]; omega
  have hSq := congrArg (fun n : ℕ => n^2) hZ
  have hMul := congrArg (fun n : ℕ => b*n) hZ
  have hDisc : (3*a*c)^2 = z^2+4*(a^2+c^2) := by nlinarith only [he,hSq,hMul]
  have hD : disc a c = z^2 := by dsimp [disc]; omega
  have hS : (disc a c).sqrt = z := by rw [hD, Nat.sqrt_eq']
  exact ⟨by rw [hS, hD], by rw [hS, hZ]⟩

set_option maxRecDepth 8192 in
private theorem disc_6466 : ∀ a : Fin 81, 0 < a.val →
    (disc a.val 6466).sqrt^2 = disc a.val 6466 → a.val = 5 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem disc_25250 : ∀ a : Fin 159, 0 < a.val →
    (disc a.val 25250).sqrt^2 ≠ disc a.val 25250 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem disc_27490 : ∀ a : Fin 166, 0 < a.val →
    (disc a.val 27490).sqrt^2 ≠ disc a.val 27490 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem disc_27586 : ∀ a : Fin 167, 0 < a.val →
    (disc a.val 27586).sqrt^2 ≠ disc a.val 27586 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem disc_32482 : ∀ a : Fin 181, 0 < a.val →
    (disc a.val 32482).sqrt^2 ≠ disc a.val 32482 := by decide +kernel

private theorem uniqueness_6466 {a b a' b' : ℕ} (ht : IsNormalizedMarkovTriple a b 6466)
    (ht' : IsNormalizedMarkovTriple a' b' 6466) : a = a' ∧ b = b' := by
  obtain ⟨haD, hb⟩ := square_discriminant ht
  obtain ⟨haD', hb'⟩ := square_discriminant ht'
  have ha := disc_6466 ⟨a, entry_lt ht (by decide)⟩ ht.1 haD
  have ha' := disc_6466 ⟨a', entry_lt ht' (by decide)⟩ ht'.1 haD'
  change a = 5 at ha
  change a' = 5 at ha'
  rw [ha] at hb
  rw [ha'] at hb'
  exact ⟨ha.trans ha'.symm, by omega⟩

private theorem uniqueness_small {a b c a' b' t : ℕ} (ht : IsNormalizedMarkovTriple a b c)
    (ht' : IsNormalizedMarkovTriple a' b' c) (hc : c = 32*t+2) (hSmall : t < 1024)
    (hm : admissible (16*t+1)) (hd : admissible (24*t+1)) (he : admissible (12*t+1)) :
    a = a' ∧ b = b' := by
  rcases support_below hSmall hm hd he with hc1 | hc2 | hc3 | hc4 | hc5
  · have hC : c = 6466 := by omega
    rw [hC] at ht ht'
    exact uniqueness_6466 ht ht'
  · have hC : c = 25250 := by omega
    rw [hC] at ht
    exact (disc_25250 ⟨a, entry_lt ht (by decide)⟩ ht.1 (square_discriminant ht).1).elim
  · have hC : c = 27490 := by omega
    rw [hC] at ht
    exact (disc_27490 ⟨a, entry_lt ht (by decide)⟩ ht.1 (square_discriminant ht).1).elim
  · have hC : c = 27586 := by omega
    rw [hC] at ht
    exact (disc_27586 ⟨a, entry_lt ht (by decide)⟩ ht.1 (square_discriminant ht).1).elim
  · have hC : c = 32482 := by omega
    rw [hC] at ht
    exact (disc_32482 ⟨a, entry_lt ht (by decide)⟩ ht.1 (square_discriminant ht).1).elim

/-- The first residual congruence class of `t`. -/
def H1 : Prop := ∀ a b c a' b' t : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c = 32*t+2 → 1024 ≤ t → t % 3 = 0 →
    (∀ n ∈ ({16*t+1, 24*t+1, 12*t+1} : Finset ℕ),
       2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q % 4 = 1)) →
    a = a' ∧ b = b'

/-- The second residual congruence class of `t`. -/
def H2 : Prop := ∀ a b c a' b' t : ℕ,
    IsNormalizedMarkovTriple a b c → IsNormalizedMarkovTriple a' b' c →
    c = 32*t+2 → 1024 ≤ t → t % 3 = 1 →
    (∀ n ∈ ({16*t+1, 24*t+1, 12*t+1} : Finset ℕ),
       2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q % 4 = 1)) →
    a = a' ∧ b = b'

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 a b c a' b' ht ht' _ hcard hmod hEven hnot
  obtain ⟨hc32, ha, hb⟩ := even_markov_residue ht hEven
  obtain ⟨t, hc⟩ : ∃ t : ℕ, c = 32*t+2 := ⟨c/32, by omega⟩
  by_cases ht0 : t = 0
  · have hc2 : c = 2 := by omega
    rw [hc2] at ht ht'
    obtain ⟨ha2, hb2⟩ := markov_small_two ht
    obtain ⟨ha', hb'⟩ := markov_small_two ht'
    exact ⟨ha2.trans ha'.symm, hb2.trans hb'.symm⟩
  obtain ⟨hm, hd, he⟩ := shifted_support ht hc (Nat.pos_of_ne_zero ht0) ha hb hcard hmod hnot
  by_cases hSmall : t < 1024
  · exact uniqueness_small ht ht' hc hSmall hm hd he
  have hMod : t % 3 ≠ 2 := by
    intro h
    have hDvd : 3 ∣ 16*t+1 := ⟨(16*t+1)/3, by omega⟩
    have hMem : 3 ∈ (16*t+1).primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hDvd, by omega⟩
    have hBad := hm.2 3 hMem
    norm_num at hBad
  have hSupports : ∀ n ∈ ({16*t+1, 24*t+1, 12*t+1} : Finset ℕ),
      2 ≤ n.primeFactors.card ∧ (∀ q ∈ n.primeFactors, q % 4 = 1) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact hm
    · exact hd
    · exact he
  rcases (show t % 3 = 0 ∨ t % 3 = 1 by omega) with hz | ho
  · exact h1 a b c a' b' t ht ht' hc (by omega) hz hSupports
  · exact h2 a b c a' b' t ht ht' hc (by omega) ho hSupports

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R1_H2_R1_H2_R1
