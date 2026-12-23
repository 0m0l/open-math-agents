import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1
import Mathlib.Tactic

-- Credit: @Pampasgras

/-! The parent used fixed prime moduli. Here the prime square 25 works even
for nonzero nonunit residues, using composite odd parts. The extra factor
25 makes the initial bound 2 * 65^6 affordable. Each further unsuccessful
modulus multiplies the available budget by at least 131, while doubling
the modulus costs only 64. Both remaining questions concern primes alone. -/

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table (n : ℕ) (h : ¬ 25 ∣ n) :
    ∃ v e : ℕ, v % 2 = 1 ∧ 2^(e+1)*v < 6115722811 ∧
      (2^(e+1)*v) % 25 = n % 25 ∧ 2^e*v.totient % 30 = 12 := by
  have cert : ∀ i : Fin 25, i.val ≠ 0 →
    let z := ([(1,0),(9,5),(19,2),(7,1),(117,8),(195,1),(13,8),(19,6),
      (67,9),(39,7),(35,3),(9,1),(19,10),(37,9),(129,3),(95,0),(9,9),
      (21,0),(7,9),(117,4),(45,3),(27,10),(21,4),(7,5),(39,3)] :
        List (ℕ × ℕ))[i.val]?.getD (0,0)
    z.1 % 2 = 1 ∧ 2^(z.2+1)*z.1 < 6115722811 ∧
      (2^(z.2+1)*z.1) % 25 = i.val ∧ 2^z.2*z.1.totient % 30 = 12 := by decide +kernel
  let i : Fin 25 := ⟨n%25,Nat.mod_lt _ (by decide)⟩
  exact ⟨_,_,cert i (fun e => h (Nat.dvd_of_mod_eq_zero e))⟩

/-- Bertrand-type estimate for the progression 1 mod 10. -/
def H1 : Prop := ∀ r : ℕ, 131 ≤ r → r.Prime → r % 10 = 1 →
  ∃ s : ℕ, r < s ∧ s < 2*r ∧ s.Prime ∧ s % 10 = 1

/-- Explicit least prime bound in the indicated classes modulo 30r.
The cutoff is part of the hypothesis, not inferred from an asymptotic. -/
def H2 : Prop := ∀ r : ℕ, 131 ≤ r → r.Prime → r % 10 = 1 →
  ∀ a : ℕ, 0 < a → a < r →
    ∃ q : ℕ, q.Prime ∧ q % 30 = 13 ∧ (2*q) % r = a ∧ q ≤ (r/2)^6

theorem missing_modulus {n : ℕ} (h : H1) (hn : 0 < n) (hd : 25*6115722811 ∣ n) :
    ∃ r : ℕ, 131 ≤ r ∧ r.Prime ∧ r % 10 = 1 ∧ ¬ r ∣ n ∧ 2*(r/2)^6 < n := by
  by_contra fail
  have grow (k : ℕ) : ∃ r m : ℕ, k ≤ r ∧ 131 ≤ r ∧ r.Prime ∧ r % 10 = 1 ∧
      m ∣ n ∧ 2*(r/2)^6 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p < r := by
    induction k with
    | zero =>
      refine ⟨131, 25*6115722811, by decide, by decide, by decide, by decide, hd,
        by decide, ?_⟩
      intro p hp hpm
      change p ∣ 25*11*31*41*61*71*101 at hpm
      simp only [hp.dvd_mul] at hpm
      rcases hpm with (((((a|a)|a)|a)|a)|a)|a <;>
        have := Nat.le_of_dvd (by decide) a <;> omega
    | succ k ih =>
      obtain ⟨r,m,hk,hr,pr,hr1,hm,hm6,small⟩ := ih
      have dr : r ∣ n := by
        by_contra nd
        exact fail ⟨r,hr,pr,hr1,nd,hm6.trans_le (Nat.le_of_dvd hn hm)⟩
      have co := pr.coprime_iff_not_dvd.mpr (fun d => (small r pr d).false)
      obtain ⟨s,hrs,hs,ps,hs1⟩ := h r hr pr hr1
      refine ⟨s,r*m,by omega,by omega,ps,hs1,co.mul_dvd_of_dvd_of_dvd dr hm,?_,?_⟩
      · calc
          2*(s/2)^6 ≤ 2*(2*(r/2))^6 := by gcongr; omega
          _ = 64*(2*(r/2)^6) := by ring
          _ < 64*m := by omega
          _ ≤ r*m := Nat.mul_le_mul_right _ (by omega)
      · intro p hp d
        rcases hp.dvd_mul.mp d with d|d
        · exact (Nat.le_of_dvd pr.pos d).trans_lt hrs
        · exact (small p hp d).trans hrs
  obtain ⟨r,m,hk,_,_,_,hm,hm6,_⟩ := grow (n+1)
  have := Nat.le_of_dvd hn hm
  have hpow : r/2 ≤ (r/2)^6 := Nat.le_self_pow (by decide) _
  omega

private theorem supply {n : ℕ} (gap : H1) (least : H2) (hn : 0 < n)
    (hd : 6115722811 ∣ n) :
    ∃ v e : ℕ, v % 2 = 1 ∧ 2^(e+1)*v < n ∧
      10 ∣ (n - 2^(e+1)*v).totient ∧ 2^e*v.totient % 30 = 12 := by
  by_cases h : 25 ∣ n
  · have co : Nat.Coprime 25 6115722811 := by decide +kernel
    obtain ⟨r,hr,pr,hr1,nd,lt⟩ := missing_modulus gap hn (co.mul_dvd_of_dvd_of_dvd h hd)
    clear co h hd
    have ne : n % r ≠ 0 := fun eq => nd (Nat.dvd_of_mod_eq_zero eq)
    obtain ⟨q,pq,hq,eq,b⟩ := least r hr pr hr1 (n%r) (Nat.pos_of_ne_zero ne) (Nat.mod_lt n pr.pos)
    have d : r ∣ n - 2*q := Nat.ModEq.dvd' (show 2*q ≡ n [MOD r] from eq)
    have ten : 10 ∣ r.totient := by
      rw [Nat.totient_prime pr, Nat.dvd_iff_mod_eq_zero]
      omega
    refine ⟨q,0,by omega,(Nat.mul_le_mul_left 2 b).trans_lt lt,
      ten.trans (Nat.totient_dvd_of_dvd d),?_⟩
    rw [Nat.totient_prime pq, pow_zero, one_mul]
    omega
  · obtain ⟨v,e,odd,lt,eq,t⟩ := table n h
    have d : 25 ∣ n - 2^(e+1)*v := Nat.ModEq.dvd' (show 2^(e+1)*v ≡ n [MOD 25] from eq)
    exact ⟨v,e,odd,lt.trans_le (Nat.le_of_dvd hn hd),
      (by decide +kernel : 10 ∣ Nat.totient 25).trans (Nat.totient_dvd_of_dvd d),t⟩

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro gap least n hn ho hd
  obtain ⟨v,e,hv,lt,⟨a,ha⟩,ht⟩ := supply gap least (Nat.zero_lt_of_lt hn) hd
  clear hd
  let u := n - 2^(e+1)*v
  refine ⟨(3*u.totient + 2^e*v.totient)/30,u,v,e,?_,Nat.odd_iff.mpr hv,
    Nat.sub_add_cancel lt.le,Or.inl ?_⟩
  · rw [Nat.odd_iff] at ho ⊢
    dsimp [u]
    rw [pow_succ, mul_right_comm] at lt ⊢
    omega
  · change u.totient = 10*a at ha
    omega

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1
