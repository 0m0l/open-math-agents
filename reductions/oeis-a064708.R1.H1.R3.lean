import OMAReductions.R_oeis_a064708_R1

-- Reduction oeis-a064708.R1.H1.R3 of step oeis-a064708.R1.H1
-- Credit: @connoranderson

/-! # The extra primes on the two sides of a smooth center

Invert the second exponent modulo a smooth period to recover a residue
of the extra prime. All numerical bounds below use kernel reduction.
-/

namespace OMA.R_oeis_a064708_R1_H1_R3

open OMA.R_oeis_a064708_R1

lemma reduce_power (x n b k m : ℕ) (hn : b ≤ n)
    (h : x^(b+k) ≡ x^b [MOD m]) : x^n ≡ x^(b+(n-b)%k) [MOD m] := by
  have aux (i j : ℕ) : x^(b+i+k*j) ≡ x^(b+i) [MOD m] := by
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [show b+i+k*(j+1) = b+k+(i+k*j) by ring,
        pow_add (x) (b+k)]
      apply (h.mul_right _).trans
      rw [← pow_add, ← add_assoc]
      exact ih
  have ht := aux ((n-b)%k) ((n-b)/k)
  rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn] at ht
  exact ht

lemma split_two {z c : ℕ} (hz : z ≠ 0) (hc : c.Prime) (hd : c ∣ z)
    (h : z.primeFactors.card = 2) :
    ∃ p s t : ℕ, p.Prime ∧ p ≠ c ∧ 0 < s ∧ 0 < t ∧ z = c^s*p^t := by
  have hc' : c ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨hc,hd,hz⟩
  obtain ⟨x,y,hxy,e⟩ := Finset.card_eq_two.mp h
  obtain ⟨p,hp,h'⟩ : ∃ p, p ≠ c ∧ z.primeFactors = {c,p} := by
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨y,Ne.symm hxy,e⟩
    · exact ⟨x,hxy,e.trans (Finset.pair_comm _ _)⟩
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp
    (show p ∈ z.primeFactors by rw [h']; simp)
  refine ⟨p,z.factorization c,z.factorization p,hpp,hp,
    (hc.dvd_iff_one_le_factorization hz).mp hd,
    (hpp.dvd_iff_one_le_factorization hz).mp hpd,?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hz]
  rw [Finsupp.prod, Nat.support_factorization, h']
  simp [Ne.symm hp]

lemma no_power (n p c s t d m r : ℕ) (hm : 0 < m) (hc : c^12 % m = 1)
    (hr : n ≡ r [MOD m]) (h : n = c^s*p^t)
    (check : ∀ i : Fin 12, ∀ j : Fin m, (c^i.val*j.val^d)%m ≠ r%m) :
    t % d ≠ 0 := by
  intro he
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero he
  rw [h,hk,mul_comm d k,pow_mul] at hr
  apply check ⟨s%12,Nat.mod_lt _ (by decide)⟩ ⟨p^k%m,Nat.mod_lt _ hm⟩
  have hs : c^(s%12) ≡ c^s [MOD m] := (pow_mod_period c 12 m s hc).symm
  exact (hs.mul ((Nat.mod_modEq _ _).pow d)).trans hr

lemma core_mod (a b : ℕ) (ha : a % 12 = 1) (hb : b % 12 = 1) :
    2^a * 3^b ≡ 6 [MOD 455] := by
  have h₁ : 2^a ≡ 2^(a%12) [MOD 455] := pow_mod_period 2 12 455 a (by decide)
  have h₂ : 3^b ≡ 3^(b%12) [MOD 455] := pow_mod_period 3 12 455 b (by decide)
  rw [ha] at h₁
  rw [hb] at h₂
  exact h₁.mul h₂

lemma core_two (N : ℕ) (h : N ≡ 6 [MOD 455]) (h8 : 8 ∣ N) : N ≡ 32 [MOD 104] := by
  have h' := h.of_dvd (by decide : 13 ∣ 455)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 13)).mp
    ⟨Nat.modEq_zero_iff_dvd.mpr h8,h'.trans (by decide : 6 ≡ 32 [MOD 13])⟩

lemma exponent_two (N p q s t v w : ℕ) (h : N ≡ 6 [MOD 455])
    (h8 : 8 ∣ N) (hn : 1 ≤ N)
    (hl : N-1 = 5^s*p^t) (hr : N+1 = 7^v*q^w) : t%2 ≠ 0 ∧ w%2 ≠ 0 := by
  have h₂ := core_two N h h8
  exact ⟨no_power _ _ _ _ _ 2 104 31 (by decide) (by decide)
    (h₂.sub hn (by decide : 1 ≤ 32) (Nat.ModEq.refl 1)) hl (by decide +kernel),
    no_power _ _ _ _ _ 2 104 33 (by decide) (by decide) (h₂.add_right 1) hr
      (by decide +kernel)⟩

lemma exponent_three (N p q s t v w : ℕ) (h : N ≡ 6 [MOD 455])
    (h9 : 9 ∣ N) (hn : 1 ≤ N)
    (hl : N-1 = 5^s*p^t) (hr : N+1 = 7^v*q^w) : t%3 ≠ 0 ∧ w%3 ≠ 0 := by
  have h₉ := Nat.modEq_zero_iff_dvd.mpr h9
  have h₁ : N ≡ 27 [MOD 63] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 7)).mp
      ⟨h₉,(h.of_dvd (by decide : 7 ∣ 455)).trans (by decide : 6 ≡ 27 [MOD 7])⟩
  have h₂ : N ≡ 45 [MOD 117] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 13)).mp
      ⟨h₉,(h.of_dvd (by decide : 13 ∣ 455)).trans (by decide : 6 ≡ 45 [MOD 13])⟩
  exact ⟨no_power _ _ _ _ _ 3 63 26 (by decide) (by decide)
    (h₁.sub hn (by decide : 1 ≤ 27) (Nat.ModEq.refl 1)) hl (by decide +kernel),
    no_power _ _ _ _ _ 3 117 46 (by decide) (by decide) (h₂.add_right 1) hr
      (by decide +kernel)⟩

lemma power_period (p : ℕ) (hp : p%2 ≠ 0) (hp' : p%3 ≠ 0) :
    p^73 ≡ p [MOD 20174525280] := by
  have local_step (m b : ℕ) (hm : 0 < m) (hd : b ∣ m) (h : p%b ≠ 0)
      (check : ∀ r : Fin m, r.val%b ≠ 0 → r.val^73%m = r.val%m) :
      p^73 ≡ p [MOD m] := by
    have e := Nat.mod_modEq p m
    refine (e.pow 73).symm.trans (Nat.ModEq.trans ?_ e)
    apply check ⟨p%m,Nat.mod_lt _ hm⟩
    change p%m%b ≠ 0
    rw [show p%m%b = p%b from e.of_dvd hd]
    exact h
  have general_step (m : ℕ) (hm : 0 < m)
      (check : ∀ r : Fin m, r.val^73%m = r.val%m) : p^73 ≡ p [MOD m] := by
    have e := Nat.mod_modEq p m
    refine (e.pow 73).symm.trans (Nat.ModEq.trans ?_ e)
    exact check ⟨p%m,Nat.mod_lt _ hm⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 630453915)).mp
  constructor
  · exact local_step 32 2 (by decide) (by decide) hp (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 27 23350145)).mp
  constructor
  · exact local_step 27 3 (by decide) (by decide) hp' (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5 4670029)).mp
  constructor
  · exact general_step 5 (by decide) (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 667147)).mp
  constructor
  · exact general_step 7 (by decide) (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 13 51319)).mp
  constructor
  · exact general_step 13 (by decide) (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 19 2701)).mp
  constructor
  · exact general_step 19 (by decide) (by decide +kernel)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 37 73)).mp
  constructor
  · exact general_step 37 (by decide) (by decide +kernel)
  exact general_step 73 (by decide) (by decide +kernel)

lemma invert_power (p c s t m r : ℕ) (hp : p%2 ≠ 0) (hp' : p%3 ≠ 0)
    (ht : t%2 ≠ 0) (ht' : t%3 ≠ 0) (hm : m ∣ 20174525280)
    (hc : c^72 % m = 1) (hr : c^s*p^t ≡ r [MOD m]) :
    ∃ d e : Fin 72, d.val%2 ≠ 0 ∧ d.val%3 ≠ 0 ∧
      (r^d.val % m) * c^e.val ≡ p [MOD m] := by
  have inv : ∀ i : Fin 72, i.val%2 ≠ 0 → i.val%3 ≠ 0 →
      ∃ d : Fin 72, d.val%2 ≠ 0 ∧ d.val%3 ≠ 0 ∧ i.val*d.val%72 = 1 := by
    decide +kernel
  obtain ⟨d,hd,hd',hdm⟩ := inv ⟨t%72,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    (by dsimp; omega)
  have hx : t*d.val%72 = 1 :=
    ((Nat.mod_modEq t 72).mul_right d.val).symm.trans
      (show t%72*d.val ≡ 1 [MOD 72] from hdm)
  let e : Fin 72 := ⟨(72-(s*d.val)%72)%72,Nat.mod_lt _ (by decide)⟩
  refine ⟨d,e,hd,hd',?_⟩
  have he : (s*d.val+e.val)%72 = 0 := by dsimp [e]; omega
  have hce : c^(s*d.val+e.val) ≡ 1 [MOD m] := by
    change c^(s*d.val+e.val)%m = 1%m
    rw [pow_mod_period c 72 m _ hc,he,pow_zero]
  have hpe : p^(t*d.val) ≡ p [MOD m] := by
    have hpd : p^(1+72) ≡ p^1 [MOD m] := by
      rw [pow_one]
      exact (power_period p hp hp').of_dvd hm
    have hl := reduce_power p (t*d.val) 1 72 m (by omega) hpd
    rw [show (t*d.val-1)%72 = 0 by omega] at hl
    simpa using hl
  apply ((Nat.mod_modEq (r^d.val) m).trans (hr.symm.pow d.val) |>.mul_right _).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_right_comm,← pow_add]
  simpa only [one_mul] using hce.mul hpe

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma table_left :
    ∀ i j : Fin 6, ∀ d : Fin 72, d.val % 2 ≠ 0 → d.val % 3 ≠ 0 →
      ∀ e : Fin 72,
      let N := (2^(13+12*i.val) * 3^(13+12*j.val)) % 4034905056
      6787 ≤ (((N + (4034905056 - 1)) ^ d.val % 4034905056) * 5^e.val) % 4034905056 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma table_right :
    ∀ i j : Fin 6, ∀ d : Fin 72, d.val % 2 ≠ 0 → d.val % 3 ≠ 0 →
      ∀ e : Fin 72,
      let N := (2^(13+12*i.val) * 3^(13+12*j.val)) % 2882075040
      152833 ≤ (((N + 1) ^ d.val % 2882075040) * 7^e.val) % 2882075040 := by
  decide +kernel

lemma modulus_index (a : ℕ) (ha : 13 ≤ a) (hr : a%12 = 1) :
    ∃ i : Fin 6, 13+(a-13)%72 = 13+12*i.val := by
  refine ⟨⟨((a-13)%72)/12,by omega⟩,?_⟩
  dsimp
  omega

lemma center_residue (a b m : ℕ) (ha : 13 ≤ a) (hb : 13 ≤ b)
    (hr : a%12 = 1) (ht : b%12 = 1) (hm : m ∣ 20174525280) :
    ∃ i j : Fin 6, 2^a*3^b ≡ (2^(13+12*i.val)*3^(13+12*j.val))%m [MOD m] := by
  obtain ⟨i,hi⟩ := modulus_index a ha hr
  obtain ⟨j,hj⟩ := modulus_index b hb ht
  refine ⟨i,j,?_⟩
  have h₂ := reduce_power 2 a 13 72 20174525280 ha (by decide)
  have h₃ := reduce_power 3 b 13 72 20174525280 hb (by decide)
  rw [hi] at h₂
  rw [hj] at h₃
  exact ((h₂.mul h₃).of_dvd hm).trans (Nat.mod_modEq _ _).symm

lemma coprime_extra (N c p s t : ℕ) (hN : 6 ∣ N)
    (h : N-1 = c^s*p^t ∨ N+1 = c^s*p^t) (hn : 1 ≤ N) (ht : 0 < t) :
    p%2 ≠ 0 ∧ p%3 ≠ 0 := by
  have hd : p ∣ c^s*p^t := dvd_mul_of_dvd_right (dvd_pow_self p ht.ne') _
  constructor
  · intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hd
    omega
  · intro he
    have := dvd_trans (Nat.dvd_of_mod_eq_zero he) hd
    omega

lemma lower_bounds (a b p q s t v w : ℕ) (ha : 13 ≤ a) (hb : 13 ≤ b)
    (hr : a%12 = 1) (ht : b%12 = 1) (ht₁ : 0 < t) (hw₁ : 0 < w)
    (hl : 2^a*3^b-1 = 5^s*p^t) (hu : 2^a*3^b+1 = 7^v*q^w) :
    6787 ≤ p ∧ 152833 ≤ q ∧ t%2 ≠ 0 ∧ t%3 ≠ 0 ∧ w%2 ≠ 0 ∧ w%3 ≠ 0 := by
  let N := 2^a*3^b
  have hn : 1 ≤ N := by unfold N; exact Nat.succ_le_of_lt (by positivity)
  have h8 : 8 ∣ N := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ a)) _
  have h9 : 9 ∣ N := dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ b)) _
  have h6 : 6 ∣ N := by omega
  obtain ⟨ht₂,hw₂⟩ := exponent_two _ _ _ _ _ _ _ (core_mod a b hr ht) h8 hn hl hu
  obtain ⟨ht₃,hw₃⟩ := exponent_three _ _ _ _ _ _ _ (core_mod a b hr ht) h9 hn hl hu
  obtain ⟨hp,hp'⟩ := coprime_extra N 5 p s t h6 (.inl hl) hn ht₁
  obtain ⟨hq,hq'⟩ := coprime_extra N 7 q v w h6 (.inr hu) hn hw₁
  refine ⟨?_,?_,ht₂,ht₃,hw₂,hw₃⟩
  · obtain ⟨i,j,h⟩ := center_residue a b 4034905056 ha hb hr ht (by decide)
    have h' : 5^s*p^t ≡ (2^(13+12*i.val)*3^(13+12*j.val))%4034905056 +
        (4034905056-1) [MOD 4034905056] := by
      rw [← hl]
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hn,add_assoc, show 4034905056-1+1 = (4034905056 : ℕ) by decide,
        add_comm _ 4034905056, ← mul_one 4034905056]
      exact h.trans Nat.ModEq.modulus_mul_add.symm
    obtain ⟨d,e,hd,hd',he⟩ := invert_power p 5 s t _ _ hp hp' ht₂ ht₃
      (by decide : 4034905056 ∣ 20174525280) (by decide) h'
    exact (table_left i j d hd hd' e).trans
      ((show _ = p%4034905056 from he).le.trans (Nat.mod_le _ _))
  · obtain ⟨i,j,h⟩ := center_residue a b 2882075040 ha hb hr ht (by decide)
    have h' := h.add_right 1
    rw [hu] at h'
    obtain ⟨d,e,hd,hd',he⟩ := invert_power q 7 v w _ _ hq hq' hw₂ hw₃
      (by decide : 2882075040 ∣ 20174525280) (by decide) h'
    exact (table_right i j d hd hd' e).trans
      ((show _ = q%2882075040 from he).le.trans (Nat.mod_le _ _))

/-
Prime cofactor, lifting and edge lemmas by @harvitronix, including the
cofactor observation credited in the original to team note #444900.
Source: https://github.com/lefttosolve2/open-math-agents/pull/115154
https://github.com/lefttosolve2/open-math-agents/blob/bec0ac9335534621702e055bc24c39a0fce3e3cf/reductions/oeis-a064708.R1.H1.R2.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
private lemma growth (t n : ℕ) (ht : 3 ≤ t) (hn : 3 ≤ n) :
    n * (t + 1) + 1 < t ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [sq_nonneg (t - 3 : ℤ), Nat.mul_le_mul ht ht]
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right t (Nat.succ_le_of_lt ih),
      Nat.mul_le_mul hn ht, Nat.mul_le_mul ht ht]

private lemma smooth_dvd_linear (x : ℤ) {n u v : ℕ} (hn : Odd n)
    (hx : 6 ∣ x - 1) (h : (2 : ℤ)^u * 3^v ∣ x^n - 1) :
    (2 : ℤ)^u * 3^v ∣ (x-1) * n := by
  have h2 : (2 : ℤ)^u ∣ x^n - 1 := dvd_trans (dvd_mul_right _ _) h
  have h3 : (3 : ℤ)^v ∣ x^n - 1 := dvd_trans (dvd_mul_left _ _) h
  have e2 := emultiplicity_pow_sub_pow_of_prime (R := ℤ) Int.prime_two
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) (n := n)
    (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hn; omega))
  have e3 := Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide : Odd 3)
    (y := (1 : ℤ)) (x := x) (by omega) (by omega) n
  simp only [one_pow, Nat.cast_ofNat] at e2 e3
  rw [pow_dvd_iff_le_emultiplicity, e2] at h2
  rw [pow_dvd_iff_le_emultiplicity, e3] at h3
  have hcop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  apply hcop.pow.mul_dvd
  · exact dvd_mul_of_dvd_left (pow_dvd_iff_le_emultiplicity.mpr h2) _
  · rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul (show Prime (3 : ℤ) from Nat.prime_iff_prime_int.mp Nat.prime_three)]
    simpa only [← Int.natCast_emultiplicity 3 n, Nat.cast_ofNat] using h3

/-- The neighbors of a multiple of six that is 3-smooth cannot be nontrivial
odd powers. A negative base represents the neighbor on the smaller side. -/
theorem odd_power_obstruction (x : ℤ) {n u v : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (ht : 3 ≤ x.natAbs) (hx : 6 ∣ x - 1) :
    (x^n - 1).natAbs ≠ 2^u * 3^v := by
  intro he
  have hd : (2 : ℤ)^u * 3^v ∣ x^n - 1 := by
    rw [← Int.natAbs_dvd_natAbs, he]
    simp [Int.natAbs_mul]
  have hd' := smooth_dvd_linear x hn hx hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_mul] at hd'
  have hne : x - 1 ≠ 0 := by
    rintro hz
    have : x = 1 := by omega
    simp [this] at ht
  have hpos : 0 < (x - 1).natAbs * n :=
    Nat.mul_pos (Int.natAbs_pos.mpr hne) (by omega)
  have hle := Nat.le_of_dvd hpos hd'
  have hbig := growth _ _ ht hn3
  have hlow := Int.natAbs_add_le (x^n - 1) 1
  have hsmall := Int.natAbs_sub_le x 1
  simp [Int.natAbs_pow] at hlow hle hsmall
  have := Nat.mul_le_mul_right n hsmall
  rw [Nat.mul_comm n] at hbig
  omega

private lemma odd_pow_mod_six (x : ℤ) {n : ℕ} (hn : Odd n) :
    x^n ≡ x [ZMOD 6] := by
  have cube : x^3 ≡ x [ZMOD 6] := by
    change x^3 % 6 = x % 6
    rw [← ((Int.mod_modEq x 6).pow 3 : (x % 6)^3 % 6 = x^3 % 6)]
    have h₁ := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
    generalize x % 6 = r at *
    interval_cases r <;> decide
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    exact (ih.mul_right _).trans (by simpa [pow_succ, mul_comm, mul_assoc] using cube)

/-- Both signs, stated over natural numbers. -/
theorem not_odd_power_neighbor {u v y n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hy : 3 ≤ y) (hn : Odd n) (hn3 : 3 ≤ n) :
    y^n ≠ 2^u * 3^v + 1 ∧ y^n + 1 ≠ 2^u * 3^v := by
  have h₆ : (6 : ℤ) ∣ 2^u * 3^v := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    exact ⟨2^u * 3^v, by simp only [pow_succ]; ring⟩
  constructor
  · intro e
    have e' : (y : ℤ)^n - 1 = 2^u * 3^v := by
      have : (y : ℤ)^n = 2^u * 3^v + 1 := by exact_mod_cast e
      omega
    have hx := (odd_pow_mod_six (y : ℤ) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (y : ℤ) hn hn3 (by simpa) (by rw [← e'] at h₆; omega)
    rw [e']; simp [Int.natAbs_mul]
  · intro e
    have e' : (y : ℤ)^n + 1 = 2^u * 3^v := by exact_mod_cast e
    have en : (-(y : ℤ))^n - 1 = -(2^u * 3^v) := by rw [hn.neg_pow]; omega
    have hx := (odd_pow_mod_six (-(y : ℤ)) hn).dvd
    apply odd_power_obstruction (u := u) (v := v) (-(y : ℤ)) hn hn3 (by simpa) (by rw [← e'] at h₆; rw [hn.neg_pow] at hx; omega)
    rw [en]; simp [Int.natAbs_mul]

private lemma square_bound {y u v : ℕ} (hy : Odd y) (e : y^2 = 2^u * 3^v + 1) :
    y ≤ 17 := by
  obtain ⟨t, rfl⟩ := hy
  have h : 4*t*(t+1) = 2^u*3^v := by nlinarith
  obtain ⟨i,j,h₁⟩ := smooth_dvd (a := u) (b := v) (d := t) (by rw [← h]; exact ⟨4*(t+1), by ring⟩)
  obtain ⟨k,l,h₂⟩ := smooth_dvd (a := u) (b := v) (d := t+1) (by rw [← h]; exact dvd_mul_left _ _)
  have hsmall := consec (h₁ ▸ h₂ : 2^i*3^j+1 = 2^k*3^l)
  omega

/-- Beyond the last square exception, a neighbor of a 3-smooth multiple
of six with just one distinct prime factor is itself prime. -/
theorem prime_neighbor {z u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 289 < z)
    (near : z = 2^u*3^v+1 ∨ z+1 = 2^u*3^v) (hc : z.primeFactors.card = 1) :
    z.Prime := by
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpow := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpow
  have htwo : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hthree : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have hzodd : Odd z := by rw [Nat.odd_iff]; rcases near with h | h <;> omega
  have hn0 : n ≠ 0 := by intro h; simp [h] at hpow; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn0).mp (hpow ▸ hzodd)
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hpodd; omega
  by_cases hn1 : n = 1
  · simpa [hpow, hn1] using hp
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn
  · have hsq : z = (p^m)^2 := by rw [hpow, hm, pow_add, sq]
    rcases near with he | he
    · have small := square_bound (hpodd.pow) (hsq.symm.trans he)
      have := Nat.pow_le_pow_left small 2
      omega
    · have hmod : (p^m)^2 % 3 ≠ 2 := by
        rw [Nat.pow_mod]
        have h := Nat.mod_lt (p^m) (by decide : 0 < 3)
        generalize p^m % 3 = r at *
        interval_cases r <;> decide
      omega
  · have obs := not_odd_power_neighbor hu hv hp3 hn (by obtain ⟨t, ht⟩ := hn; omega)
    rcases near with he | he <;> rw [hpow] at he <;> tauto

private lemma prime_of_run_term {c z u v : ℕ}
    (hc : c = 2 ∨ c = 3 ∨ c = 4) (hu : 0 < u) (hv : 0 < v)
    (hz : 289 < z) (near : z = 2^u*3^v + 1 ∨ z+1 = 2^u*3^v)
    (hcard : (c*z).primeFactors.card = 2) : z.Prime := by
  have ht : 2 ∣ 2^u * 3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
  have hh : 3 ∣ 2^u * 3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 hv.ne') _
  have h₂ : Nat.Coprime z 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have h₃ : Nat.Coprime z 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (by rcases near with h | h <;> omega)).symm
  have hcop : Nat.Coprime z c := by
    rcases hc with rfl | rfl | rfl
    · exact h₂
    · exact h₃
    · exact h₂.mul_right h₂
  apply prime_neighbor hu hv hz near
  exact pp_of_coprime_mul (Nat.mul_comm z c) hcop (by omega) (by omega) hcard

/-- Extract the primes at the two positions c below and c above a center N. -/
private lemma window_pair {a b u v c : ℕ} (hc : c = 2 ∨ c = 3)
    (hu : 0 < u) (hv : 0 < v) (hlarge : 290 < 2^u*3^v)
    (heq : 2^a*3^b = c*(2^u*3^v))
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    (2^u*3^v-1).Prime ∧ (2^u*3^v+1).Prime := by
  have hh : c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have hminus := hw (5-c) (by omega)
  have hplus := hw (5+c) (by omega)
  rw [heq] at hminus hplus
  have h₁ : c*(2^u*3^v-1) = c*(2^u*3^v)-5+(5-c) := by
    rcases hc with rfl | rfl <;> omega
  have h₂ : c*(2^u*3^v+1) = c*(2^u*3^v)-5+(5+c) := by
    rcases hc with rfl | rfl <;> omega
  exact ⟨prime_of_run_term hh hu hv (by omega) (Or.inr (by omega)) (h₁ ▸ hminus),
    prime_of_run_term hh hu hv (by omega) (Or.inl rfl) (h₂ ▸ hplus)⟩

private lemma halves {a b : ℕ} (ha : 13 ≤ a) (hb : 0 < b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/2-1).Prime ∧ (N/2+1).Prime ∧ (N/4-1).Prime := by
  obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a-2, by omega⟩
  let t := 2^u*3^b
  have ht : 290 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ u by omega)
    have h' := Nat.le_mul_of_pos_right (2^u) (pow_pos (by decide : 0 < 3) b)
    change 290 < 2^u*3^b
    omega
  have hN : 2^(u+2)*3^b = 4*t := by dsimp [t]; ring
  have hhalf : 2^(u+1)*3^b = 2*t := by dsimp [t]; ring
  have hpair := window_pair (c := 2) (u := u+1) (v := b) (Or.inl rfl)
    (by omega) hb (by omega) (by rw [hN,hhalf]; omega) hw
  have hcard := hw 1 (by decide)
  rw [hN] at hcard
  have hcard' : (4*(t-1)).primeFactors.card = 2 := by
    rwa [show 4*(t-1) = 4*t-5+1 by omega]
  have hq := prime_of_run_term (c := 4) (u := u) (v := b) (by decide)
    (by omega) hb (z := t-1) (by omega) (Or.inr (by change t-1+1=t; omega)) hcard'
  rw [hhalf] at hpair
  dsimp only
  rw [hN, show 4*t/2=2*t by omega, show 4*t/4=t by omega]
  exact ⟨hpair.1,hpair.2,hq⟩

private lemma thirds {a b : ℕ} (ha : 0 < a) (hb : 13 ≤ b)
    (hw : ∀ i < 9, (2^a*3^b - 5 + i).primeFactors.card = 2) :
    let N := 2^a*3^b
    (N/3-1).Prime ∧ (N/3+1).Prime := by
  obtain ⟨v, rfl⟩ : ∃ v, b = v+1 := ⟨b-1, by omega⟩
  have hN : 2^a*3^(v+1) = 3*(2^a*3^v) := by ring
  have hlarge : 290 < 2^a*3^v := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ v by omega)
    have h' := Nat.le_mul_of_pos_left (3^v) (pow_pos (by decide : 0 < 2) a)
    omega
  have hh := window_pair (c := 3) (u := a) (v := v) (Or.inr rfl)
    ha (by omega) hlarge hN hw
  simpa [hN] using hh

/-- With b = 1 the term N-3 also forces a Mersenne prime. -/
private lemma mersenne_edge {a : ℕ} (ha : 13 ≤ a) (hr : a % 12 = 1)
    (hw : ∀ i < 9, (2^a*3^1 - 5 + i).primeFactors.card = 2) :
    (2^a-1).Prime := by
  let z := 2^a-1
  have hlow : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
  have he : z + 1 = 2^a := by dsimp [z]; omega
  have h4 : 4 ∣ 2^a := pow_dvd_pow 2 (show 2 ≤ a by omega)
  have hmod : (2:ℕ)^a % 3 = 2 := by
    obtain ⟨k,hk⟩ : Odd a := Nat.odd_iff.mpr (by omega)
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^2)]
    norm_num
  have hcop : z.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have hw' := hw 2 (by decide)
  rw [pow_one, show 2^a*3-5+2 = z*3 by omega] at hw'
  have hc := pp_of_coprime_mul (rfl : z*3 = _) hcop (by omega) (by decide) hw'
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpw := pow_of_card_one hp (Nat.minFac_dvd z) (by omega) hc
  let n := z.factorization p
  change z = p^n at hpw
  have hn : n ≠ 0 := by intro e; simp [e] at hpw; omega
  have hpodd : Odd p := (Nat.odd_pow_iff hn).mp (hpw ▸ Nat.odd_iff.mpr (by omega))
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | hodd
  · have hs : z = (p^k)^2 := by rw [hpw,hk,pow_add,sq]
    have hm : (p^k)^2 % 4 ≠ 3 := by
      rw [Nat.pow_mod]
      have h := Nat.mod_lt (p^k) (by decide : 0 < 4)
      generalize p^k % 4 = r at *
      interval_cases r <;> decide
    omega
  · have e : (-(p : ℤ))^n - 1 = -(2:ℤ)^a := by
      rw [hodd.neg_pow]
      have : (p : ℤ)^n + 1 = 2^a := by exact_mod_cast hpw ▸ he
      omega
    have htwo := emultiplicity_pow_sub_pow_of_prime Int.prime_two
      (x := -(p:ℤ)) (y := 1) (by obtain ⟨k,hk⟩ := hpodd; omega)
      (by obtain ⟨k,hk⟩ := hpodd; omega) (n := n)
      (by exact_mod_cast (show ¬ 2 ∣ n by obtain ⟨k,hk⟩ := hodd; omega))
    simp only [one_pow,e,emultiplicity_neg] at htwo
    have hd : (2:ℤ)^a ∣ -(p:ℤ)-1 := by
      rw [pow_dvd_iff_le_emultiplicity, ← htwo, ← pow_dvd_iff_le_emultiplicity]
    have hd' : 2^a ∣ p+1 := by
      rw [← Int.natAbs_dvd_natAbs, show -(p:ℤ)-1 = -((p:ℤ)+1) by ring] at hd
      simpa only [Int.natAbs_neg, Int.natAbs_pow, show (2:ℤ).natAbs = 2 by decide, Int.natAbs_natCast, ← Nat.cast_one (R := ℤ), ← Nat.cast_add] using hd
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hd'
    have hge := Nat.le_of_dvd (show 0 < z by omega) (Nat.minFac_dvd z)
    change p ≤ z at hge
    have : z = p := by omega
    change z.Prime
    exact this ▸ hp


/-- An odd base-three repunit with a composite index cannot be a prime power. -/
theorem prime_index {b p s : ℕ} (hb : 2 ≤ b) (hbodd : Odd b)
    (hp : p.Prime) (hpodd : Odd p) (he : 3^b-1 = 2*p^s) : b.Prime := by
  refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨hb, ?_⟩
  rintro ⟨m,n,hm,hn,rfl⟩
  have hm2 : 2 ≤ m := by by_contra! hh; interval_cases m <;> simp_all
  have hn2 : 2 ≤ n := by by_contra! hh; interval_cases n <;> simp_all
  have hnodd : Odd n := (Nat.odd_mul.mp hbodd).2
  have hn3 : 3 ≤ n := by obtain ⟨k,hk⟩ := hnodd; omega
  let x := 3^m
  have hx : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) hm2
  have hxodd : Odd x := (by decide : Odd 3).pow
  have ex : x^n-1 = 2*p^s := by simpa [x, pow_mul] using he
  obtain ⟨t,ht⟩ := hxodd
  have hex : x-1 = 2*t := by omega
  have htd := Nat.sub_one_dvd_pow_sub_one x n
  rw [ex, hex] at htd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) htd)
  have hk0 : k ≠ 0 := by intro e; simp [e] at hk; omega
  have hpx : p ∣ x-1 := by rw [hex,hk]; exact dvd_mul_of_dvd_right (dvd_pow_self p hk0) _
  have hx1 : 1 ≤ x := by omega
  have hpx' : ¬ p ∣ x := by
    intro hd
    have hd' : p ∣ x - (x-1) := Nat.dvd_sub hd hpx
    rw [show x-(x-1)=1 by omega] at hd'
    exact hp.not_dvd_one hd'
  have : Fact p.Prime := ⟨hp⟩
  have heval := padicValNat.pow_sub_pow hpodd (show 1 < x by omega) hpx hpx' (n := n) (by omega)
  simp only [one_pow] at heval
  have hxpos : x-1 ≠ 0 := by omega
  have hnp : n ≠ 0 := by omega
  have hepos : x^n-1 ≠ 0 := by rw [ex]; exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ hp.ne_zero)
  have hd : p^s ∣ x^n-1 := ex ▸ dvd_mul_left _ _
  rw [padicValNat_dvd_iff_le hepos, heval, ← padicValNat.mul hxpos hnp,
    ← padicValNat_dvd_iff_le (Nat.mul_ne_zero hxpos hnp)] at hd
  have hcop : Nat.Coprime 2 (p^s) := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨k,hk⟩ := hpodd; omega : ¬2 ∣ p)).pow_right s
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ (x-1)*n by rw [hex]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hd
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv
  have hlarge := growth x n (by omega) hn3
  have hcmp := Nat.mul_le_mul_right n (show x-1 ≤ x+1 by omega)
  rw [Nat.mul_comm n] at hlarge
  omega

/-- On the a = 1 edge, the putative run forces the exponent b to be prime. -/
theorem boundary_prime {b : ℕ} (hb : 13 ≤ b) (hr : b % 12 = 1)
    (hw : ∀ i < 9, (2*3^b-5+i).primeFactors.card = 2) : b.Prime := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have hmod : 3^b % 4 = 3 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3^2)]
    norm_num
  have hbig : 27 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ b by omega)
  let t := (3^b-1)/2
  have ht : 3^b - 1 = 2*t := by dsimp [t]; omega
  have hodd : Odd t := Nat.odd_iff.mpr (by omega)
  have hcop : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hcard := hw 3 (by decide)
  rw [show 2*3^b-5+3 = t*4 by omega] at hcard
  have hc := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl (hcop.mul_right hcop)
    (by omega) (by decide) hcard
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he := OMA.R_oeis_a064708_R1.pow_of_card_one hp (Nat.minFac_dvd t) (by omega) hc
  have hd : p ∣ t := Nat.minFac_dvd _
  have hpo : Odd p := by
    rw [Nat.odd_iff]
    by_contra! hf
    have : 2 ∣ p := by omega
    have := this.trans hd
    obtain ⟨k,hk⟩ := hodd; omega
  exact prime_index (by omega) ho hp hpo (ht.trans (congrArg (2*·) he))


/-- A prime divisor of an odd prime-index repunit has full order unless
it divides the base minus one. A repeated divisor is Wieferich. -/
private lemma order_and_lift {x : ℤ} {b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hx : ¬ (q:ℤ) ∣ x-1) (h : (q:ℤ) ∣ x^b-1) :
    b ∣ q-1 ∧ ((q:ℤ)^2 ∣ x^b-1 → (q:ℤ)^2 ∣ x^(q-1)-1) := by
  have : Fact b.Prime := ⟨hb⟩
  have : Fact q.Prime := ⟨hq⟩
  have cast_one (m : ℕ) (y : ℤ) : (y : ZMod m) = 1 ↔ (m:ℤ) ∣ y-1 := by
    rw [← Int.cast_one (R := ZMod m), ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨fun h => (dvd_neg.mp (by simpa only [neg_sub] using h)), fun h => (dvd_neg.mp (by simpa only [neg_sub] using h))⟩
  have hpow : (x : ZMod q)^b = 1 := by simpa using (cast_one q (x^b)).mpr h
  have hord := orderOf_eq_prime hpow (mt (cast_one q x).mp hx)
  have hne : (x : ZMod q) ≠ 0 := by
    intro hz
    simp [hz,zero_pow hb.ne_zero] at hpow
  have hd : b ∣ q-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne
  refine ⟨hd, fun hh => ?_⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul]
  exact dvd_trans hh (sub_one_dvd_pow_sub_one _ _)

private lemma signed_lift {b q k base : ℕ} (hb : b.Prime) (hb' : Odd b)
    (hq : q.Prime) (evenq : Even (q-1)) (hk : 0 < k) (x : ℤ)
    (hs : ¬ (q:ℤ) ∣ x-1) (hd : (q:ℤ)^k ∣ x^b-1)
    (hsign : x^(q-1) = (base:ℤ)^(q-1)) :
    2*b ∣ q-1 ∧ (k = 1 ∨ base^(q-1) ≡ 1 [MOD q^2]) := by
  have ⟨horder,hwie⟩ := order_and_lift hb hq hs ((dvd_pow_self (q:ℤ) hk.ne').trans hd)
  refine ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hb'.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp evenq) horder, ?_⟩
  by_cases h : k = 1
  · exact Or.inl h
  right
  have hdiv := hwie ((pow_dvd_pow (q:ℤ) (show 2 ≤ k by omega)).trans hd)
  rw [hsign] at hdiv
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_of_dvd
  push_cast
  exact (show (q:ℤ)^2 ∣ 1 - (base:ℤ)^(q-1) by simpa only [neg_sub] using dvd_neg.mpr hdiv)

/-- If either normalized repunit is composite and a prime power, its
unique prime divisor is a base-three Wieferich prime congruent to 1 mod 2b. -/
theorem repunit_alternative {b q k : ℕ} (hb : b.Prime) (hb' : Odd b)
    (hq : q.Prime) (hq' : Odd q) (hk : 0 < k)
    (he : 3^b-1 = 2*q^k ∨ 3^b+1 = 4*q^k) :
    2*b ∣ q-1 ∧ (k = 1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
  have hq2 : q ≠ 2 := by obtain ⟨m,hm⟩ := hq'; omega
  have evenq := hq.even_sub_one hq2
  have hneg : ¬ (q:ℤ) ∣ (-3:ℤ)-1 := by
    intro h
    change (q:ℤ) ∣ -(4:ℤ) at h
    have : (q:ℤ) ∣ 4 := dvd_neg.mp h
    have h4 : q ∣ 2^2 := by exact_mod_cast this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h4))
  have hpos : ¬ (q:ℤ) ∣ (3:ℤ)-1 := by
    intro h
    change (q:ℤ) ∣ (2:ℤ) at h
    have : q ∣ 2 := by exact_mod_cast h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  rcases he with he | he
  · apply signed_lift hb hb' hq evenq hk 3 hpos _ rfl
    have hn : 0 < (3:ℕ)^b := by positivity
    have he' : (3:ℤ)^b - 1 = 2*(q:ℤ)^k := by
      have eqn : (3:ℤ)^b = 2*(q:ℤ)^k+1 := by exact_mod_cast (show 3^b = 2*q^k+1 by omega)
      omega
    rw [he']; exact dvd_mul_left _ _
  · apply signed_lift hb hb' hq evenq hk (-3) hneg _ (evenq.neg_pow _)
    have he' : (3:ℤ)^b+1 = 4*(q:ℤ)^k := by exact_mod_cast he
    rw [hb'.neg_pow]
    exact ⟨-4, by linarith⟩

private lemma odd_prime_power {t d : ℕ} (ht : 1 < t) (ho : Odd t)
    (hd : d = 4 ∨ d = 8) (hc : (t*d).primeFactors.card = 2) :
    ∃ q k : ℕ, q.Prime ∧ Odd q ∧ 0 < k ∧ t = q^k := by
  have h₂ : t.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).symm
  have hcop : t.Coprime d := by
    rcases hd with rfl | rfl
    · exact h₂.pow_right 2
    · exact h₂.pow_right 3
  have hcard := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl hcop ht (by omega) hc
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have eqn := OMA.R_oeis_a064708_R1.pow_of_card_one hq (Nat.minFac_dvd t) (by omega) hcard
  have hk : t.factorization q ≠ 0 := by intro h; simp [h] at eqn; omega
  exact ⟨q,_,hq,(Nat.odd_pow_iff hk).mp (eqn ▸ ho),Nat.pos_of_ne_zero hk,eqn⟩

/-- Both base-three repunits forced by the a=1 edge are prime powers.
Any repeated prime factor must be base-three Wieferich. -/
theorem boundary_repunits {b : ℕ} (hb : b.Prime) (hb₁ : 13 ≤ b) (hr : b % 12 = 1)
    (hw : ∀ i < 9, (2*3^b-5+i).primeFactors.card = 2) :
    ∀ t ∈ ({(3^b-1)/2,(3^b+1)/4} : Finset ℕ),
      ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ t = q^k ∧ 2*b ∣ q-1 ∧
        (k = 1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have big : 27 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ b by omega)
  have hm : 3^b % 8 = 3 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (3^2)]
    norm_num
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  have finish {d : ℕ} (hd : d = 4 ∨ d = 8) (hcard : (t*d).primeFactors.card = 2)
      (ht' : 1 < t) (hot : Odd t) (he : 3^b-1=2*t ∨ 3^b+1=4*t) :
      ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ t=q^k ∧ 2*b ∣ q-1 ∧
        (k=1 ∨ 3^(q-1) ≡ 1 [MOD q^2]) := by
    obtain ⟨q,k,hq,hqo,hk,eqn⟩ := odd_prime_power ht' hot hd hcard
    exact ⟨q,k,hq,hk,eqn,repunit_alternative hb ho hq hqo hk (eqn ▸ he)⟩
  rcases ht with rfl | rfl
  · apply finish (Or.inl (rfl : 4=4))
    · simpa only [show 2*3^b-5+3=(3^b-1)/2*4 by omega] using hw 3 (by decide)
    · omega
    · rw [Nat.odd_iff]; omega
    · left; omega
  · apply finish (Or.inr (rfl : 8=8))
    · simpa only [show 2*3^b-5+7=(3^b+1)/4*8 by omega] using hw 7 (by decide)
    · omega
    · rw [Nat.odd_iff]; omega
    · right; omega

/-- The remaining odd cofactor of N+3 on the binary edge is either prime
or a power of a base-two Wieferich prime. -/
theorem binary_edge {a : ℕ} (ha : a.Prime) (ha₁ : 13 ≤ a) (hr : a % 12 = 1)
    (hw : ∀ i < 9, (2^a*3-5+i).primeFactors.card = 2) :
    ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ (2^a+1)/3 = q^k ∧ 2*a ∣ q-1 ∧
      (k=1 ∨ 2^(q-1) ≡ 1 [MOD q^2]) := by
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  have hm : 2^a % 9 = 2 := by
    rw [show a = 6*(a/6)+1 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^6)]
    norm_num
  have big : 16 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ a by omega)
  have htwo := dvd_pow_self 2 (show a ≠ 0 by omega)
  let t := (2^a+1)/3
  have he : 2^a+1 = 3*t := by dsimp [t]; omega
  have ht : 1 < t := by omega
  have h3 : ¬3 ∣ t := by omega
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hc := hw 8 (by decide)
  rw [show 2^a*3-5+8=t*9 by omega] at hc
  have hc' := OMA.R_oeis_a064708_R1.pp_of_coprime_mul rfl (hcop.pow_right 2) ht (by decide) hc
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ t := Nat.minFac_dvd _
  have hq3 : q ≠ 3 := by rintro h; exact h3 (h ▸ hd)
  have hq2 : q ≠ 2 := by rintro h; have : 2 ∣ t := h ▸ hd; omega
  have eqn := OMA.R_oeis_a064708_R1.pow_of_card_one hq hd (by omega) hc'
  let k := t.factorization q
  change t=q^k at eqn
  have hk : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    simp [hzero] at eqn
    omega
  refine ⟨q,k,hq,hk,eqn,signed_lift ha ho hq (hq.even_sub_one hq2) hk (-2) ?_ ?_ ((hq.even_sub_one hq2).neg_pow _)⟩
  · intro h
    change (q:ℤ) ∣ -(3:ℤ) at h
    have : q ∣ 3 := by exact_mod_cast dvd_neg.mp h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)
  · rw [ho.neg_pow]
    have ez : (2:ℤ)^a+1 = 3*(q:ℤ)^k := by exact_mod_cast (he.trans (congrArg (3*·) eqn))
    exact ⟨-3, by linarith⟩

-- End of lemmas from PR 115154.

lemma neighbor_coprime {a b c p s t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 3 ≤ c) (hp : 1 ≤ p) (hs : 0 < s) (ht : t%2 ≠ 0)
    (h : c^s*p^t+1 = 2^a*3^b ∨ c^s*p^t = 2^a*3^b+1) : s.Coprime t := by
  let g := Nat.gcd s t
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hgt : g ∣ t := Nat.gcd_dvd_right _ _
  have hodd : Odd g := Nat.odd_iff.mpr (by
    by_contra! e
    have h2 : 2 ∣ g := by omega
    exact ht (Nat.mod_eq_zero_of_dvd (h2.trans hgt)))
  change g = 1
  by_contra hn
  have h3 : 3 ≤ g := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨u,hu⟩ := hgs
  obtain ⟨v,hv⟩ := hgt
  have hu' : 1 ≤ u := by by_contra! e; rw [show u = 0 by omega,mul_zero] at hu; omega
  have hy : 3 ≤ c^u*p^v := by
    have he := Nat.pow_le_pow_right (by omega : 0 < c) hu'
    rw [pow_one] at he
    exact (hc.trans he).trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨hplus,hminus⟩ := not_odd_power_neighbor ha hb hy hodd h3
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm u g,mul_comm v g,← hu,← hv] at hplus hminus
  tauto

lemma adjacent_data (a b : ℕ) (ha : a%12 = 1) (hb : b%12 = 1)
    (hw : ∀ i < 9, (2^a*3^b-5+i).primeFactors.card = 2) :
    let N := 2^a*3^b
    ∃ p q s t v w : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 5 ∧ q ≠ 7 ∧
      0 < s ∧ 0 < t ∧ 0 < v ∧ 0 < w ∧ N-1 = 5^s*p^t ∧ N+1 = 7^v*q^w := by
  intro N
  have hn : 6 ≤ N := N_ge (by omega) (by omega)
  have h := core_mod a b ha hb
  have hd : 5 ∣ N-1 := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (by decide : 5 ∣ 455)).sub (by omega : 1 ≤ N)
      (by decide : 1 ≤ 6) (Nat.ModEq.refl 1))
  have he : 7 ∣ N+1 := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (by decide : 7 ∣ 455)).add_right 1)
  obtain ⟨p,s,t,hp,hp5,hs,ht,hl⟩ := split_two (by omega : N-1 ≠ 0)
    (by decide : Nat.Prime 5) hd (by rw [← show N-5+4 = N-1 by omega]; exact hw 4 (by decide))
  obtain ⟨q,v,w,hq,hq7,hv,hw',hr⟩ := split_two (by omega : N+1 ≠ 0)
    (by decide : Nat.Prime 7) he (by rw [← show N-5+6 = N+1 by omega]; exact hw 6 (by decide))
  exact ⟨p,q,s,t,v,w,hp,hq,hp5,hq7,hs,ht,hv,hw',hl,hr⟩

/-- For the ternary edge the two extra exponents avoid multiples of three. -/
def H1 : Prop := ∀ b p q s t v w : ℕ, 13 ≤ b → b % 12 = 1 → b.Prime →
  let N := 2*3^b
  (N/3-1).Prime → (N/3+1).Prime →
  (∀ z ∈ ({(3^b-1)/2,(3^b+1)/4} : Finset ℕ),
    ∃ r k : ℕ, r.Prime ∧ 0 < k ∧ z=r^k ∧ 2*b ∣ r-1 ∧ (k=1 ∨ 3^(r-1) ≡ 1 [MOD r^2])) →
  p.Prime → q.Prime → p ≠ 5 → q ≠ 7 → 0 < s → 0 < v →
  t%3 ≠ 0 → w%3 ≠ 0 → N-1 = 5^s*p^t → N+1 = 7^v*q^w →
  (N-5).primeFactors.card ≠ 2 ∨ (N-4).primeFactors.card ≠ 2

/-- For the binary edge the extra exponents are odd and each pair of
exponents in the adjacent factorizations is coprime. -/
def H2 : Prop := ∀ a p q s t v w : ℕ, 13 ≤ a → a % 12 = 1 → a.Prime →
  let N := 2^a*3
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (2^a-1).Prime →
  (∃ r k : ℕ, r.Prime ∧ 0 < k ∧ (2^a+1)/3=r^k ∧ 2*a ∣ r-1 ∧
    (k=1 ∨ 2^(r-1) ≡ 1 [MOD r^2])) →
  p.Prime → q.Prime → p ≠ 5 → q ≠ 7 → 0 < s → 0 < v →
  t%2 ≠ 0 → w%2 ≠ 0 → s.Coprime t → v.Coprime w →
  N-1 = 5^s*p^t → N+1 = 7^v*q^w → (N-5).primeFactors.card ≠ 2

/-- The ordinary interior case requires two additional primes in
the adjacent factorizations besides the five mandatory primes. -/
def H3 : Prop := ∀ a b p q s v : ℕ, 13 ≤ a → 13 ≤ b → a%12 = 1 → b%12 = 1 →
  let N := 2^a*3^b
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (N/3-1).Prime → (N/3+1).Prime →
  p.Prime → q.Prime → 6787 ≤ p → 152833 ≤ q → 0 < s → 0 < v →
  N-1 = 5^s*p → N+1 = 7^v*q → (N-5).primeFactors.card ≠ 2

/-- In the other interior case at least one of the extra primes
occurs to the fifth power or higher. -/
def H4 : Prop := ∀ a b p q s t v w : ℕ, 13 ≤ a → 13 ≤ b → a%12 = 1 → b%12 = 1 →
  let N := 2^a*3^b
  (N/2-1).Prime → (N/2+1).Prime → (N/4-1).Prime → (N/3-1).Prime → (N/3+1).Prime →
  p.Prime → q.Prime → 6787 ≤ p → 152833 ≤ q → 0 < s → 0 < v →
  t%2 ≠ 0 → w%2 ≠ 0 → t%3 ≠ 0 → w%3 ≠ 0 → s.Coprime t → v.Coprime w →
  (5 ≤ t ∨ 5 ≤ w) → 5*6787^5 ≤ N →
  N-1 = 5^s*p^t → N+1 = 7^v*q^w → (N-5).primeFactors.card ≠ 2

lemma high_bound {N p q s t v w : ℕ} (hp : 6787 ≤ p) (hq : 152833 ≤ q)
    (hs : 0 < s) (hv : 0 < v) (hl : N-1 = 5^s*p^t) (hr : N+1 = 7^v*q^w)
    (h : 5 ≤ t ∨ 5 ≤ w) : 5*6787^5 ≤ N := by
  rcases h with ht|hw
  · have he := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<5) (show 1 ≤ s from hs))
      ((Nat.pow_le_pow_left hp 5).trans (Nat.pow_le_pow_right (by omega : 0 < p) ht))
    omega
  · have he := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<7) (show 1 ≤ v from hv))
      ((Nat.pow_le_pow_left hq 5).trans (Nat.pow_le_pow_right (by omega : 0 < q) hw))
    omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064708_R1.H1 := by
  intro leftEdge rightEdge simple repeated a b ha hb hw
  obtain ⟨p,q,s,t,v,w,hp,hq,hp5,hq7,hs,ht,hv,hw',hl,hr⟩ := adjacent_data a b ha hb hw
  have hn := N_ge (a := a) (b := b) (by omega) (by omega)
  have h0 : (2^a*3^b-5).primeFactors.card = 2 := hw 0 (by decide)
  by_cases ha1 : a = 1
  · subst a
    by_cases hb1 : b = 1
    · subst b
      norm_num at h0
    have hb' : 13 ≤ b := by omega
    have h9 : 9 ∣ 2^1*3^b := dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ b)) _
    obtain ⟨ht₃,hw₃⟩ := exponent_three _ _ _ _ _ _ _ (core_mod 1 b ha hb) h9 (by omega) hl hr
    obtain ⟨h₁,h₂⟩ := thirds (by decide : 0 < 1) hb' hw
    have hbp := boundary_prime hb' hb hw
    rcases leftEdge b p q s t v w hb' hb hbp h₁ h₂ (boundary_repunits hbp hb' hb hw)
      hp hq hp5 hq7 hs hv ht₃ hw₃ hl hr with h|h
    · exact h h0
    · apply h
      have h1 := hw 1 (by decide)
      rw [show 2^1*3^b-5+1 = 2^1*3^b-4 by omega,pow_one] at h1
      exact h1
  have ha' : 13 ≤ a := by omega
  have h8 : 8 ∣ 2^a*3^b := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ a)) _
  obtain ⟨ht₂,hw₂⟩ := exponent_two _ _ _ _ _ _ _ (core_mod a b ha hb) h8 (by omega) hl hr
  have hst := neighbor_coprime (a := a) (b := b) (by omega) (by omega) (by decide : 3 ≤ 5)
    hp.pos hs ht₂ (.inl (by omega))
  have hvw := neighbor_coprime (a := a) (b := b) (by omega) (by omega) (by decide : 3 ≤ 7)
    hq.pos hv hw₂ (.inr hr.symm)
  obtain ⟨h₁,h₂,h₃⟩ := halves ha' (by omega) hw
  by_cases hb1 : b = 1
  · subst b
    have hm := mersenne_edge ha' ha hw
    have hap := (Nat.prime_of_pow_sub_one_prime (by omega) hm).2
    exact rightEdge a p q s t v w ha' ha hap h₁ h₂ h₃ hm (binary_edge hap ha' ha hw)
      hp hq hp5 hq7 hs hv ht₂ hw₂ hst hvw hl hr h0
  have hb' : 13 ≤ b := by omega
  obtain ⟨h₄,h₅⟩ := thirds (by omega) hb' hw
  obtain ⟨hp',hq',_,ht₃,_,hw₃⟩ := lower_bounds a b p q s t v w ha' hb' ha hb ht hw' hl hr
  by_cases large : 5 ≤ t ∨ 5 ≤ w
  · exact repeated a b p q s t v w ha' hb' ha hb h₁ h₂ h₃ h₄ h₅ hp hq hp' hq' hs hv
      ht₂ hw₂ ht₃ hw₃ hst hvw large (high_bound hp' hq' hs hv hl hr large) hl hr h0
  rw [show t = 1 by omega,pow_one] at hl
  rw [show w = 1 by omega,pow_one] at hr
  exact simple a b p q s v ha' hb' ha hb h₁ h₂ h₃ h₄ h₅ hp hq hp' hq' hs hv hl hr h0

end OMA.R_oeis_a064708_R1_H1_R3
