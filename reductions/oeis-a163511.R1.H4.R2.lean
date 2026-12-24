import OMAReductions.R_oeis_a163511_R1

/-!
# A sixth-root test for perfect powers in the binary walk

Prior work used the multiplicative orbit of x+1 in finite fields (desk note
1422959 and PR 197680). Here the possible p-th powers have order dividing
six when q = 6p+1 is prime. The factorization of X^6-1 gives a uniform
obstruction at such q when 2^p = 1 and 3^p = -1.
-/

namespace OMA.R_oeis_a163511_R1_H4_R2

private theorem invariant {p q x : ℕ} (hp : 0 < p) (h2 : (2 : ZMod q)^p = 1)
    (hx : Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1)) x) : ((x : ZMod q)+1)^p = 3^p := by
  have hseed : (2 : ZMod q)*(2^(p-1)+1) = 3 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel hp, h2]
    ring
  induction hx with
  | refl =>
    push_cast
    rw [← hseed, mul_pow, h2, one_mul]
  | tail h s ih =>
    rcases s with rfl | rfl
    · push_cast
      rw [show 2*(_ : ZMod q)+1+1 = 2*(_+1) by ring, mul_pow, h2, one_mul]
      exact ih
    · push_cast
      simpa only [h2, one_mul] using ih

private theorem sixth_inj {K : Type*} [CommMonoid K] {p : ℕ}
    (hmod : (p*p)%6 = 1) {u v : K} (hu : u^6 = 1) (hv : v^6 = 1)
    (he : u^p = v^p) : u = v := by
  have hr : p*p = 6*((p*p)/6)+1 := by omega
  have f (a : K) (h : a^6 = 1) : (a^p)^p = a := by
    rw [← pow_mul, hr, pow_succ, pow_mul, h, one_pow, one_mul]
  rw [← f u hu, ← f v hv, he]

/-- In a prime field of order 6p+1 with 2^p=1 and 3^p=-1, a walk member
cannot be a p-th power. The test works for arbitrarily large p. -/
theorem sixPrimeObstruction {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q = 6*p+1)
    (hprime : q.Prime) (h2 : (2 : ZMod q)^p = 1) (h3 : (3 : ZMod q)^p = -1)
    (n : ℕ) : ¬ Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1)) (n^p) := by
  have : Fact q.Prime := ⟨hprime⟩
  have odd := hp.odd_of_ne_two (by omega)
  have hnot3 : ¬ 3 ∣ p := fun d => by
    rcases (Nat.dvd_prime hp).mp d with h | h <;> omega
  have hpmod : p % 6 = 1 ∨ p % 6 = 5 := by
    obtain ⟨k,hk⟩ := odd
    omega
  have hmod : (p*p)%6 = 1 := by
    rw [Nat.mul_mod]
    rcases hpmod with h | h <;> rw [h]
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro eq
    have hzero : (2 : ZMod q) = 0 := by linear_combination -eq
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  intro hwalk
  let x : ZMod q := (n : ZMod q)^p
  have horb : (x+1)^p = -1 := by
    simpa [x, h3] using invariant hp.pos h2 hwalk
  by_cases hn : (n : ZMod q) = 0
  · simp [x, hn, hp.ne_zero] at horb
    exact hneg horb.symm
  have hx : x^6 = 1 := by
    dsimp [x]
    rw [← pow_mul, show p*6 = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hfac : (x-1)*(x+1)*(x^2+x+1)*(x^2-x+1) = 0 := by
    linear_combination hx
  rcases mul_eq_zero.mp hfac with ha | h6
  · rcases mul_eq_zero.mp ha with h | hprim
    · rcases mul_eq_zero.mp h with h | h
      · have he : x = 1 := by linear_combination h
        rw [he, one_add_one_eq_two, h2] at horb
        exact hneg horb.symm
      · rw [h, zero_pow hp.ne_zero] at horb
        exact one_ne_zero (neg_eq_zero.mp horb.symm)
    · have hcube : x^3 = 1 := by linear_combination (x-1)*hprim
      have hsum : x+1 = -(x^2) := by linear_combination hprim
      have hminus := horb
      rw [hsum, odd.neg_pow] at hminus
      have hsq : x^2 = 1 := by
        apply sixth_inj hmod (by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]) (by simp)
        simpa using congrArg Neg.neg hminus
      have he : x = 1 := by linear_combination hcube - x*hsq
      rw [he, one_add_one_eq_two, h2] at horb
      exact hneg horb.symm
  · have hsq : (x+1)^2 = 3*x := by linear_combination h6
    have heq : ((x+1)^p)^2 = (3*x)^p := by rw [← pow_mul, Nat.mul_comm, pow_mul, hsq]
    rw [horb, mul_pow, h3] at heq
    have hxneg : x^p = (-1 : ZMod q)^p := by
      rw [odd.neg_one_pow]
      linear_combination heq
    have he : x = -1 := sixth_inj hmod hx (by norm_num) hxneg
    rw [he, neg_add_cancel, zero_pow hp.ne_zero] at horb
    exact one_ne_zero (neg_eq_zero.mp horb.symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
/-- All the exponents below 5000 found by the sixth-root test. -/
theorem checkedExponents {p : ℕ}
    (member : p ∈ [73,233,397,557,601,1013,2897,3181,3457,3593,4001,4801,4933]) (n : ℕ) :
    ¬ Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1)) (n^p) := by
  have cert : p.Prime ∧ 3 < p ∧ (6*p+1).Prime ∧
      2^p ≡ 1 [MOD 6*p+1] ∧ (6*p+1) ∣ 3^p+1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by norm_num, by decide +kernel, by decide +kernel⟩
  obtain ⟨hp, hl, hq, ha, hb⟩ := cert
  have h2 : (2 : ZMod (6*p+1))^p = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have h3 : (3 : ZMod (6*p+1))^p = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    push_cast at h
    linear_combination h
  exact sixPrimeObstruction hp hl rfl hq h2 h3 n

def H1 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → 7 ≤ p →
    p ∉ [2,3,7,11,19,23,29,37,41,43] → ¬ (6*p+1).Prime → ¬ Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1)) (n^p)

def H2 : Prop := ∀ n p : ℕ, 0 < n → p.Prime → 7 ≤ p →
    p ∉ [2,3,7,11,19,23,29,37,41,43] → (6*p+1).Prime →
    ((2 : ZMod (6*p+1))^p ≠ 1 ∨ (3 : ZMod (6*p+1))^p ≠ -1) → ¬ Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 2^p*u) (2^(p-1)) (n^p)

theorem main : H1 → H2 → OMA.R_oeis_a163511_R1.H4 := by
  intro composite residual n p hn hp low previous
  by_cases hq : (6*p+1).Prime
  · by_cases h2 : (2 : ZMod (6*p+1))^p = 1
    · by_cases h3 : (3 : ZMod (6*p+1))^p = -1
      · exact sixPrimeObstruction hp (by omega) rfl hq h2 h3 n
      · exact residual n p hn hp low previous hq (Or.inr h3)
    · exact residual n p hn hp low previous hq (Or.inl h2)
  · exact composite n p hn hp low previous hq

end OMA.R_oeis_a163511_R1_H4_R2
