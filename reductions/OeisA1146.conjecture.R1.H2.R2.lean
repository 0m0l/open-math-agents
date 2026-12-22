import OMAReductions.R_OeisA1146_conjecture_R1

-- Reduction OeisA1146.conjecture.R1.H2.R2 of step OeisA1146.conjecture.R1.H2
-- Credit: @Falcury

/-
Three bounded Mersenne lcms for Hasler's congruence. A proper factor of
k²+1 congruent to 1 mod d, for d dividing k, forces d³ ≤ k². The bound
uses the complementary factor and the square in k². Prime powers are
retained by taking an lcm of Mersenne numbers, not a radical.
-/

namespace OMA.R_OeisA1146_conjecture_R1_H2_R2

open OMA.Hasler

lemma pred_cap {k p d : ℕ} (hk : 1 < k) (hp : 1 < p)
    (h : p ∣ k-1) (hd : d ∣ k) (hr : d ∣ p-1) : d^2 ≤ k := by
  obtain ⟨c,hc⟩ := h
  have he : k = p*c+1 := by omega
  have hcpos : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have he' : (p-1)*c + (c+1) = k := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right c hp.le
    omega
  have hd' : d ∣ c+1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hr c)).mp (by rw [he']; exact hd)
  have h1 := Nat.le_of_dvd (by omega : 0 < p-1) hr
  have h2 := Nat.le_of_dvd (by omega : 0 < c+1) hd'
  have h3 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
  nlinarith [Nat.mul_le_mul_right c (show d+1 ≤ p by omega),
    Nat.mul_le_mul_left (d+1) (show d ≤ c+1 by omega)]

lemma complementary {m p c d : ℕ} (hp : 1 < p) (h : m+1 = p*c)
    (hd : d ∣ m) (hr : d ∣ p-1) : d ∣ c-1 := by
  have hpc : c ≤ p*c := by simpa using Nat.mul_le_mul_right c hp.le
  have he : c-1 = m - (p-1)*c := by rw [Nat.sub_mul, one_mul]; omega
  rw [he]
  exact Nat.dvd_sub hd (dvd_mul_of_dvd_left hr c)

lemma succ_cap {m p d : ℕ} (hp : p.Prime) (hn : ¬ (m+1).Prime)
    (h : p ∣ m+1) (hd : d ∣ m) (hr : d ∣ p-1) : d^2 + 2*d ≤ m := by
  obtain ⟨c,hc⟩ := h
  have hc1 : 1 < c := by
    by_contra! he
    interval_cases c
    · simp at hc
    · rw [mul_one] at hc; exact hn (hc.symm ▸ hp)
  have hp1 := hp.one_lt
  have h1 := Nat.le_of_dvd (by omega : 0 < p-1) hr
  have h2 := Nat.le_of_dvd (by omega : 0 < c-1) (complementary hp1 hc hd hr)
  nlinarith [Nat.mul_le_mul (show d+1 ≤ p by omega) (show d+1 ≤ c by omega)]

/-- The extra power of d comes from d dividing a+b after cancellation. -/
lemma square_cap {k p d : ℕ} (hk : 1 < k) (hp : p.Prime) (hn : ¬ (k^2+1).Prime)
    (h : p ∣ k^2+1) (hd : d ∣ k) (hr : d ∣ p-1) : d^3 ≤ k^2 := by
  obtain ⟨c,hc⟩ := h
  have hc1 : 1 < c := by
    by_contra! he
    interval_cases c
    · simp at hc
    · rw [mul_one] at hc; exact hn (hc.symm ▸ hp)
  have hp1 := hp.one_lt
  have hc' := complementary hp1 hc (hd.trans (dvd_pow_self k (by decide : 2 ≠ 0))) hr
  have hd0 := Nat.pos_of_dvd_of_pos hd (show 0 < k by omega)
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hc'
  have ha0 : 1 ≤ a := by by_contra! h; simp [show a = 0 by omega] at ha; omega
  have hb0 : 1 ≤ b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
  have eq : k^2 = d*(d*(a*b)+(a+b)) := by
    rw [show p = d*a+1 by omega, show c = d*b+1 by omega] at hc
    nlinarith only [hc]
  have dab : d ∣ a+b := by
    obtain ⟨t,ht⟩ := hd
    have e : d*(a*b)+(a+b) = d*t^2 := by
      apply mul_left_cancel₀ hd0.ne'
      rw [← eq, ht]
      ring
    exact (Nat.dvd_add_right (dvd_mul_right d (a*b))).mp (by rw [e]; exact dvd_mul_right d (t^2))
  have hs := Nat.le_of_dvd (by omega : 0 < a+b) dab
  have hab : d ≤ a*b+1 := by
    have hprod := Nat.mul_le_mul_left (a-1) hb0
    rw [mul_one, Nat.sub_mul, one_mul] at hprod
    have := Nat.mul_le_mul_right b ha0
    omega
  have he : d*d ≤ d*(a*b)+(a+b) := by
    nlinarith only [hs,Nat.mul_le_mul_left d hab]
  rw [eq, pow_succ', sq]
  exact Nat.mul_le_mul_left _ he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c42791cfa93119b3cbf8759080a63b497537a761/reductions/OeisA1146.conjecture.R1.lean#L37-L68 (via LTS Wiki)
-- Localize the parent proof so each of the three tests stands on its own.
private theorem avoid_predecessor {p a : ℕ} (hp : p.Prime) (ha : 0<a) (hd : p∣a) : ¬p∣a-1 := by
  intro hh
  have hx := Nat.dvd_sub hd hh
  rw [show a-(a-1)=1 by omega] at hx
  exact hp.not_dvd_one hx

lemma local_power {k p j : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hpd : p^j ∣ k^4-1) (hm : p^j ∣ 2^k-1) : p^j ∣ 2^(k.gcd (p-1))-1 := by
  cases j with
  | zero => simp
  | succ j =>
    have hp0 : p∣p^(j+1) := by rw [pow_succ]; exact dvd_mul_left p _
    have hd := hp0.trans hpd
    have h2 := hm
    have hkp : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hpk =>
      avoid_predecessor hp (by positivity : 0<k^4) (hpk.trans (dvd_pow_self k (by decide : 4≠0))) hd)).symm
    have hp2 : 2≠p := by
      rintro rfl
      exact avoid_predecessor Nat.prime_two (by positivity) (dvd_pow_self 2 (by omega : k≠0)) (hp0.trans h2)
    have hbase := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2).pow_right (j+1)
    have heu := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide) : 1 ≤ 2^(p^(j+1)).totient)).mp
      (Nat.ModEq.pow_totient hbase).symm
    have hg := Nat.dvd_gcd h2 heu
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
    apply hg.trans
    apply (mersenneIff _ _).mpr
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hdT := Nat.gcd_dvd_right k (p^(j+1)).totient
    have hcop := (hkp.pow_right j).of_dvd_left (Nat.gcd_dvd_left k (p^(j+1)).totient)
    apply hcop.dvd_of_dvd_mul_left
    rwa [← Nat.totient_prime_pow_succ hp j]

/-- All the local prime powers are covered, even if a Wieferich prime occurs. -/
lemma pool {k m : ℕ} (hk : 1 < k) (pass : m ∣ 2^k-1) (hm : m ∣ k^4-1)
    (P : ℕ → Prop) [DecidablePred P]
    (cap : ∀ p : ℕ, p.Prime → p ∣ m → P (k.gcd (p-1))) :
    m ∣ (k.divisors.filter P).lcm (fun d => 2^d-1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  by_cases hz : j = 0
  · simp [hz]
  have hd := (dvd_pow_self p hz).trans hj
  exact (local_power hk hp (hj.trans hm) (hj.trans pass)).trans
    (Finset.dvd_lcm (f := fun d : ℕ => 2^d-1)
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by omega⟩, cap p hp hd⟩))

lemma pool_back {k : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (k.divisors.filter P).lcm (fun d => 2^d-1) ∣ 2^k-1 := by
  apply Finset.lcm_dvd
  intro d hd
  exact (mersenneIff _ _).mpr (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1

lemma pool_iff {k m : ℕ} (hk : 1 < k) (hm : m ∣ k^4-1)
    (P : ℕ → Prop) [DecidablePred P]
    (cap : ∀ p : ℕ, p.Prime → p ∣ m → P (k.gcd (p-1))) :
    m ∣ 2^k-1 ↔ m ∣ (k.divisors.filter P).lcm (fun d => 2^d-1) :=
  ⟨fun h => pool hk h hm P cap, fun h => h.trans (pool_back P)⟩

/-- Only in the prime case do we need to test the two signs at half exponent. -/
def H1 : Prop :=
  ∀ e u : ℕ, 2 ≤ e → 1 < u → Odd u →
    let k := 2^e*u
    (∀ q : ℕ, q.Prime → q < 1093 → ¬ q^2 ∣ k^4-1) →
    (3 ∣ k ∨ ∀ p ∈ ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ),
      ¬ p ∣ k^4-1) →
    k-1 ∣ (k.divisors.filter (fun d => d^2 ≤ k)).lcm (fun d => 2^d-1) →
    ((k+1).Prime ∨ k+1 ∣ (k.divisors.filter (fun d => d^2 + 2*d ≤ k)).lcm
      (fun d => 2^d-1)) →
    (k^2+1).Prime →
    ¬ k^2+1 ∣ 2^(k/2)-1 ∧ ¬ k^2+1 ∣ 2^(k/2)+1

/-- On the composite side, only divisors of k with cube at most k² are needed. -/
def H2 : Prop :=
  ∀ e u : ℕ, 2 ≤ e → 1 < u → Odd u →
    let k := 2^e*u
    (∀ q : ℕ, q.Prime → q < 1093 → ¬ q^2 ∣ k^4-1) →
    (3 ∣ k ∨ ∀ p ∈ ([7,13,19,37,61,67,73,79,97,103,139,151,163,181,193,199] : List ℕ),
      ¬ p ∣ k^4-1) →
    k-1 ∣ (k.divisors.filter (fun d => d^2 ≤ k)).lcm (fun d => 2^d-1) →
    ((k+1).Prime ∨ k+1 ∣ (k.divisors.filter (fun d => d^2 + 2*d ≤ k)).lcm
      (fun d => 2^d-1)) →
    ¬ (k^2+1).Prime →
    ¬ k^2+1 ∣ (k.divisors.filter (fun d => d^3 ≤ k^2)).lcm (fun d => 2^d-1)

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R1.H2 := by
  intro primeCase compositeCase e u he hu huodd
  let k := 2^e*u
  intro k' hs hc
  have hk : 1 < k := by
    have : 1 ≤ 2^e := Nat.one_le_two_pow
    dsimp [k]
    nlinarith
  by_contra! h
  have pass : k^4-1 ∣ 2^k-1 := (localIff hk).mpr (by
    intro p j hp hd
    by_cases hz : j = 0
    · simp [hz]
    exact h p j hp (by omega) hd)
  have heq : k^4-1 = (k-1)*(k+1)*(k^2+1) := by
    have h4 : 1 ≤ k^4 := Nat.one_le_pow _ _ (by omega)
    zify [hk.le,h4]
    ring
  have hd1 : k-1 ∣ k^4-1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hd2 : k+1 ∣ k^4-1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd3 : k^2+1 ∣ k^4-1 := by rw [heq]; exact dvd_mul_left _ _
  have hpred := pool hk (hd1.trans pass) hd1 (fun d => d^2 ≤ k)
    (fun p hp hd => pred_cap hk hp.one_lt hd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hsucc : (k+1).Prime ∨ k+1 ∣
      (k.divisors.filter (fun d => d^2 + 2*d ≤ k)).lcm (fun d => 2^d-1) := by
    by_cases hn : (k+1).Prime
    · exact Or.inl hn
    exact Or.inr (pool hk (hd2.trans pass) hd2 (fun d => d^2 + 2*d ≤ k)
      (fun p hp hd => succ_cap hp hn hd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
  by_cases hn : (k^2+1).Prime
  · obtain ⟨neg,pos⟩ := primeCase e u he hu huodd hs hc hpred hsucc hn
    have even : 2 ∣ k := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : e ≠ 0)) _
    have hex : (2:ℕ)^k-1 = (2^(k/2)-1)*(2^(k/2)+1) := by
      let t : ℕ := 2^(k/2)
      have ht : 1 ≤ t := Nat.one_le_two_pow
      have ht2 : 2^k = t^2 := by
        dsimp [t]
        rw [← pow_mul, Nat.div_mul_cancel even]
      rw [ht2]
      have ht' : 1 ≤ t^2 := Nat.one_le_pow _ _ ht
      change t^2-1 = (t-1)*(t+1)
      zify [ht,ht']
      ring
    have hd := hd3.trans pass
    rw [hex] at hd
    exact (hn.dvd_mul.mp hd).elim neg pos
  · exact compositeCase e u he hu huodd hs hc hpred hsucc hn
      (pool hk (hd3.trans pass) hd3 (fun d => d^3 ≤ k^2)
        (fun p hp hd => square_cap hk hp hn hd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))

end OMA.R_OeisA1146_conjecture_R1_H2_R2

