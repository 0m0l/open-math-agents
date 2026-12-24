import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R3 of step PerfectNumbers.odd_perfect_number_conjecture.R2.H2
-- Credit: @connoranderson

/-!
# Recovering the special prime by Euclidean division

Write s for the odd square left after removing Euler's special prime power.
Put T = σ(s) and D = 2s - T. The special prime and reduced cofactor are
forced by one division, q = (2s - 1) / D and R = 2s - qD = gcd(s,T).
The positive remainder R is at most D. When R = D, this is the classical
deficient-perfect case. The strict case forces a block of four geometric
terms to divide the gap and a fifth power to divide the reduced numerator.

The two remaining questions involve only the odd square. The converse
in exact_split verifies that together they are equivalent to excluding
odd perfect numbers. Neither question is settled here.
-/

open Finset Nat

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R3

lemma geom_four {p : ℕ} (ho : Odd p) (k : ℕ) :
    (∑ i ∈ range k, p^i) % 4 = if p%4=1 then k%4 else k%2 := by
  have hodd := Nat.odd_iff.mp ho
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ, Nat.add_mod, Nat.mul_mod, ih]
    split
    · rw [show p % 4 = 1 by omega]
      omega
    · rw [show p % 4 = 3 by omega]
      rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with hk|hk <;> rw [hk] <;> omega

lemma square_and_special (n : ℕ) (ho : Odd n) :
    ((∑ i ∈ n.divisors, i) % 2 = 1 → IsSquare n) ∧
    ((∑ i ∈ n.divisors, i) % 4 = 2 →
      ∃ p e s : ℕ, p.Prime ∧ p%4 = 1 ∧ e%4 = 1 ∧ p.Coprime s ∧
        IsSquare s ∧ n = p^e*s) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    rw [show (∑ i ∈ (1:ℕ).divisors, i) = 1 by decide]
    exact ⟨fun _ => ⟨1, rfl⟩, by omega⟩
  | prime_pow_mul a p e hp hpa he ih =>
    have hcop := hp.coprime_iff_not_dvd.mpr hpa
    have hodd : Odd p := Nat.not_even_iff_odd.mp fun h =>
      Nat.not_even_iff_odd.mpr ho.of_mul_left (Nat.even_pow.mpr ⟨h,he.ne'⟩)
    have ha := ho.of_mul_right
    obtain ⟨ih1,ih2⟩ := ih ha
    rw [(hcop.pow_left e).sum_divisors_mul, Nat.sum_divisors_prime_pow
      (f := fun i => i) hp]
    let P := ∑ i ∈ range (e+1), p^i
    let A := ∑ i ∈ a.divisors, i
    have hf : P%4 = if p%4 = 1 then (e+1)%4 else (e+1)%2 := geom_four hodd (e+1)
    have hs : P%2 = 1 → IsSquare (p^e) := by
      intro h
      have he2 : e%2 = 0 := by split at hf <;> omega
      obtain ⟨k,hk⟩ := Nat.even_iff.mpr he2
      exact ⟨p^k, by rw [hk, pow_add]⟩
    constructor
    · intro h
      change (P*A)%2 = 1 at h
      rw [Nat.mul_mod] at h
      have hp2 : P%2 = 1 := by
        by_contra! hf'
        rw [show P%2 = 0 by omega] at h
        simp at h
      rw [hp2, Nat.one_mul, Nat.mod_mod] at h
      exact (hs hp2).mul (ih1 h)
    · intro h
      change (P*A)%4 = 2 at h
      rw [Nat.mul_mod] at h
      have cases4 : (P%4 = 2 ∧ A%2 = 1) ∨ (P%2 = 1 ∧ A%4 = 2) := by
        have hchk : ∀ x y : Fin 4, x.val*y.val%4 = 2 →
            (x.val = 2 ∧ y.val%2 = 1) ∨ (x.val%2 = 1 ∧ y.val = 2) := by decide
        have hv := hchk ⟨P%4,by omega⟩ ⟨A%4,by omega⟩ h
        dsimp only at hv
        omega
      rcases cases4 with ⟨hp4,ha2⟩|⟨hp2,ha4⟩
      · exact ⟨p,e,a,hp,by split at hf <;> omega,by split at hf <;> omega,hcop,ih1 ha2,rfl⟩
      obtain ⟨q,j,s,hq,hq4,hj,hqs,hsq,rfl⟩ := ih2 ha4
      have hqp : q ≠ p := by
        intro heq
        subst q
        exact hpa (dvd_mul_of_dvd_left (dvd_pow_self _ (show j ≠ 0 by omega)) _)
      exact ⟨q,j,p^e*s,hq,hq4,hj,(((Nat.coprime_primes hq hp).mpr hqp).pow_right e).mul_right hqs,
        (hs hp2).mul hsq, by ring⟩

lemma recover {p e s T : ℕ} (hp : p.Prime) (hp4 : p%4=1) (he4 : e%4=1)
    (hT : 0 < T) (heq : (∑ i ∈ range (e+1), p^i)*T = 2*(p^e*s)) :
    let D := 2*s-T
    let R := 2*s-p*D
    T < 2*s ∧ (2*s-1)/D = p ∧ R = Nat.gcd s T ∧
      T = p^e*R ∧ D = (∑ i ∈ range e, p^i)*R ∧ 0 < R := by
  intro D R
  let K := ∑ i ∈ range e, p^i
  let G := ∑ i ∈ range (e+1), p^i
  have he : 0 < e := by omega
  have hp0 := hp.pos
  have hpe : 0 < p^e := by positivity
  have hK : 0 < K := by
    have h := single_le_sum (s := range e) (f := fun i => p^i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr he)
    rw [pow_zero] at h
    exact h
  have hG : G = p^e+K := geom_sum_succ'
  have hG' : G = p*K+1 := geom_sum_succ
  change G*T = _ at heq
  have hEq : p^e*T + K*T = p^e*(2*s) := by
    rw [← Nat.add_mul, ← hG, heq]
    ring
  have hlt : T < 2*s := Nat.lt_of_mul_lt_mul_left
    (show p^e*T < p^e*(2*s) by rw [← hEq]; exact Nat.lt_add_of_pos_right (by positivity))
  have hKT : K*T = p^e*D := by
    unfold D
    rw [Nat.mul_sub, ← hEq, Nat.add_sub_cancel_left]
  have hn : p^e*(p*D) + T = p^e*(2*s) := by
    calc
      _ = (p*K+1)*T := by rw [Nat.mul_left_comm (p^e) p D, ← hKT]; ring
      _ = _ := by rw [← hG', heq]; ring
  have hlow : p*D < 2*s := Nat.lt_of_mul_lt_mul_left
    (show p^e*(p*D) < p^e*(2*s) by rw [← hn]; omega)
  have hr : 0 < R := by unfold R; omega
  have ht : T = p^e*R := by
    unfold R
    rw [Nat.mul_sub, ← hn, Nat.add_sub_cancel_left]
  have hd : D = K*R := by
    apply Nat.eq_of_mul_eq_mul_left hpe
    rw [← hKT, ht]
    ring
  have hg : R = Nat.gcd s T := by
    have heven : Even G := by
      have hodd : Odd p := Nat.odd_iff.mpr (by omega)
      have hgm : G%4 = 2 := by
        unfold G
        rw [geom_four hodd, if_pos hp4]
        omega
      exact Nat.even_iff.mpr (by omega)
    obtain ⟨l,hl⟩ := heven
    have hs : s = l*R := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [show 2*s = T+D by unfold D; omega, ht,hd,← Nat.add_mul,← hG,hl]
      ring
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (by rw [hs]; exact dvd_mul_left _ _) (by rw [ht]; exact dvd_mul_left _ _)
    · have h1 := Nat.gcd_dvd_left s T
      have h2 := Nat.gcd_dvd_right s T
      exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right
        (Nat.dvd_sub (dvd_mul_of_dvd_right h1 _) h2) _)
  have hle : R ≤ D := by
    rw [hd]
    exact Nat.le_mul_of_pos_left _ hK
  have hq : (2*s-1)/D = p := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      unfold R at hle
      omega
  exact ⟨hlt,hq,hg,ht,hd,hr⟩

lemma block_four (p k : ℕ) :
    (1+p+p^2+p^3) ∣ ∑ i ∈ range (4*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp only [pow_add, ← Finset.mul_sum]
    rw [show (∑ i ∈ range 4, p^i) = 1+p+p^2+p^3 by
      simp [sum_range_succ, add_assoc]]
    exact dvd_mul_left _ _

lemma strict_block {p e R D : ℕ} (hp : 0 < p) (he : e%4 = 1) (hr : 0 < R)
    (hd : D = (∑ i ∈ range e, p^i)*R) (hne : e ≠ 1) :
    R < D ∧ p*(1+p+p^2+p^3)*R ∣ D-R := by
  let k := e/4
  have hk : e = 4*k+1 := by unfold k; omega
  have h : 0 < ∑ i ∈ range (4*k), p^i := by
    have hpos := (single_le_sum (s := range (4*k)) (f := fun i => p^i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < 4*k by omega)))
    rw [pow_zero] at hpos
    exact hpos
  rw [hd, hk, geom_sum_succ, Nat.add_mul, Nat.one_mul]
  constructor
  · exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.mul_pos hp h) hr)
  rw [Nat.add_sub_cancel]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left p (block_four p k)) _

/-- Conversely the arithmetic test reconstructs a perfect extension. -/
lemma extension {p e s : ℕ} (hp : p.Prime) (hc : p.Coprime s) (hs : 0 < s)
    (hlt : (∑ i ∈ s.divisors, i) < 2*s) :
    let T := ∑ i ∈ s.divisors, i
    let D := 2*s-T
    T = p^e*(2*s-p*D) → (p^e*s).Perfect := by
  intro T D h
  have hp0 := hp.pos
  have hT : 0 < T := by
    unfold T
    rw [← ArithmeticFunction.sigma_one_apply]
    exact ArithmeticFunction.sigma_pos 1 s hs.ne'
  let K := ∑ i ∈ range e, p^i
  have hgap : T + D = 2*s := by unfold D; exact Nat.add_sub_of_le hlt.le
  have hgeom : p*K+1 = p^e+K :=
    (geom_sum_succ (x := p) (n := e)).symm.trans geom_sum_succ'
  have hident : p*(K*T) + T = p^e*T + K*T := by
    rw [← Nat.mul_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, hgeom, Nat.add_mul]
  have hmul : p^e*(2*s) = p^e*T + p^e*D := by rw [← hgap, Nat.mul_add]
  rw [Nat.mul_sub, Nat.mul_left_comm (p^e) p D] at h
  have haux : (p-1)*(K*T) = (p-1)*(p^e*D) := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul]
    omega
  have hKT := Nat.eq_of_mul_eq_mul_left (by have := hp.one_lt; omega : 0 < p-1) haux
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity), (hc.pow_left e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow (f := fun i => i) hp, geom_sum_succ']
  change (p^e+K)*T = 2*(p^e*s)
  rw [Nat.add_mul, hKT, ← hmul]
  ring

/-- Integral case. An odd deficient-perfect square cannot have a coprime prime
quotient of its divisor sum by its deficiency. -/
def H1 : Prop :=
  ∀ s : ℕ, Odd s → IsSquare s →
    let T := ∑ i ∈ s.divisors, i
    let D := 2*s-T
    T < 2*s → D ∣ s → (T/D).Coprime s → ¬ (T/D).Prime

/-- Strict remainder case. Detect a second prime in the reduced divisor sum
after two fast divisibility tests on the square. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → IsSquare s →
    let T := ∑ i ∈ s.divisors, i
    let D := 2*s-T
    let q := (2*s-1)/D
    let R := 2*s-q*D
    T < 2*s → R = Nat.gcd s T → R < D → q.Prime → q%4=1 → q.Coprime s →
    q^5 ∣ T/R → q*(1+q+q^2+q^3)*R ∣ D-R →
    ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ T/R

theorem exclude (h1 : H1) (h2 : H2) (n : ℕ) (hn : n.Perfect) (ho : Odd n) : False := by
  have hsig := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hn4 : (∑ i ∈ n.divisors, i)%4 = 2 := by
    rw [hsig]
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨p,e,s,hp,hp4,he4,hc,hsq,rfl⟩ := (square_and_special n ho).2 hn4
  have hs := ho.of_mul_right
  have hspos : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at hs)
  rw [(hc.pow_left e).sum_divisors_mul, Nat.sum_divisors_prime_pow
    (f := fun i => i) hp] at hsig
  let T := ∑ i ∈ s.divisors, i
  let D := 2*s-T
  let R := 2*s-p*D
  have hT : 0 < T := by
    unfold T
    rw [← ArithmeticFunction.sigma_one_apply]
    exact ArithmeticFunction.sigma_pos 1 s hspos.ne'
  obtain ⟨hlt,hq,hg,ht,hd,hr⟩ := recover hp hp4 he4 hT hsig
  change R = Nat.gcd s T at hg
  have hv : T/R = p^e := Nat.div_eq_of_eq_mul_left hr ht
  by_cases he : e = 1
  · have hd' : D = R := by simpa [he] using hd
    have hdvd : D ∣ s := by rw [hd',hg]; exact Nat.gcd_dvd_left _ _
    have hval : T/D = p := by rw [hd', hv, he, pow_one]
    have h := h1 s hs hsq hlt hdvd
    change (T/D).Coprime s → ¬(T/D).Prime at h
    rw [hval] at h
    exact h hc hp
  have hb := strict_block hp.pos he4 hr hd he
  have h5 : p^5 ∣ T/R := by
    rw [hv]
    exact pow_dvd_pow _ (by omega)
  have h := h2 s hs hsq
  dsimp only at h
  rw [hq] at h
  obtain ⟨r,hpr,hne,hdv⟩ := h hlt hg hb.1 hp hp4 hc h5 hb.2
  change r ∣ T/R at hdv
  rw [hv] at hdv
  exact hne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hdv))

/-- If the reduced divisor sum has no other prime factor, it is a power of p. -/
lemma only_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : ¬ ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ r ∣ a) : ∃ e : ℕ, a = p^e := by
  have h1 : a / p^(a.factorization p) = 1 := by
    by_contra hc
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hc
    refine h ⟨r,hr,?_,dvd_trans hd (Nat.ordCompl_dvd a p)⟩
    intro he
    subst r
    exact (Nat.not_dvd_ordCompl hp ha.ne') hd
  refine ⟨a.factorization p, ?_⟩
  have h2 := Nat.ordProj_mul_ordCompl_eq_self a p
  rw [h1, Nat.mul_one] at h2
  exact h2.symm

/-- The two questions together are equivalent to exclusion of odd perfect numbers. -/
lemma exact_split : (H1 ∧ H2) ↔ (∀ n : ℕ, n.Perfect → Odd n → False) := by
  constructor
  · exact fun h => exclude h.1 h.2
  intro hnone
  constructor
  · intro s ho _ T D hlt hd hc hp
    have hs := Nat.pos_of_ne_zero (by intro hz; simp [hz] at ho : s ≠ 0)
    have he : T+D = 2*s := Nat.add_sub_of_le hlt.le
    have ht : D ∣ T := (Nat.dvd_add_iff_left (dvd_refl D)).mpr
      (by rw [he]; exact dvd_mul_of_dvd_right hd _)
    have hTd : T/D * D = T := Nat.div_mul_cancel ht
    have hoD : Odd D := by
      obtain ⟨u,hu⟩ := hd
      have hv : Odd (D*u) := by rw [← hu]; exact ho
      exact hv.of_mul_left
    have hoT : Odd T := by
      rw [Nat.odd_iff] at hoD ⊢
      omega
    have hop : Odd (T/D) := Nat.Odd.of_mul_left (show Odd (T/D * D) by rw [hTd]; exact hoT)
    apply hnone ((T/D)^1*s) _ (hop.pow.mul ho)
    apply (extension (e := 1) hp hc hs hlt)
    change T = (T/D)^1*(2*s-T/D*D)
    rw [pow_one, hTd]
    exact hTd.symm
  · intro s ho _ T D p R hlt hg _ hp hp4 hc _ _
    by_contra hn
    have hs := Nat.pos_of_ne_zero (by intro hz; simp [hz] at ho : s ≠ 0)
    have hT : 0 < T := by
      unfold T
      rw [← ArithmeticFunction.sigma_one_apply]
      exact ArithmeticFunction.sigma_pos 1 s hs.ne'
    have hr : R ∣ T := by rw [hg]; exact Nat.gcd_dvd_right _ _
    have hR : 0 < R := Nat.pos_of_dvd_of_pos hr hT
    have hv : 0 < T/R := Nat.div_pos (Nat.le_of_dvd hT hr) hR
    obtain ⟨e,he⟩ := only_prime hp hv hn
    have hop : Odd p := Nat.odd_iff.mpr (by omega)
    apply hnone (p^e*s) _ (hop.pow.mul ho)
    apply (extension (e := e) hp hc hs hlt)
    change T = p^e*R
    rw [← he, Nat.div_mul_cancel hr]

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2.H2 := by
  intro h1 h2 n hn _
  by_contra h
  exact exclude h1 h2 n hn (Nat.not_even_iff_odd.mp h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R3
