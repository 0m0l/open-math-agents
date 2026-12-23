import FormalConjectures.ErdosProblems.«699»
import Mathlib.Data.Nat.Choose.Lucas

/-!
# First exceptional columns and reduced fractions

Credit: @aptimass

Write the upper column fraction as j/n = s/b in lowest terms. The denominator
b divides the upper binomial coefficient, and n-1 divides that coefficient
times s*(b-s). At lower index two these facts force b to be a power of two
and n-1 to divide s*(b-s). At the middle column b=2 and s=1, so n-1 itself
divides the upper coefficient. In particular every even middle-column failure
at index three lies in the family n=3^k+1.

In the other rows descend in the lower index, then in the upper index. A
first failing lower index is prime, and its predecessor was witnessed by
that very prime. A preceding upper-column witness must divide the new column.
-/

namespace OMA.R_Erdos699_erdos_szekeres_strengthening_R2

private theorem dvd_choose_iff_of_lt_prime {n k p : ℕ} (hp : p.Prime) (hk : k < p) :
    p ∣ n.choose k ↔ n % p < k := by
  let : Fact p.Prime := ⟨hp⟩
  have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  simp only [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right, mul_one] at e
  rw [Nat.dvd_iff_mod_eq_zero, show n.choose k % p = (n % p).choose k % p from e,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hd
    by_contra! h
    have ha : p ∣ (n % p).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial h]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    exact (Nat.not_le_of_gt (Nat.mod_lt n hp.pos)) (hp.dvd_factorial.mp ha)
  · intro h
    simp [Nat.choose_eq_zero_of_lt h]

private theorem index_one {n i j : ℕ} (hs : i = 1)
    (hij : i < j) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ (n.choose i).gcd (n.choose j) := by
  have hnc : ¬ (n.choose i).Coprime (n.choose j) := by
    intro hc
    have hd : n.choose i ∣ n.choose j * j.choose i := by
      rw [Nat.choose_mul (n := n) hij.le]
      exact Nat.dvd_mul_right _ _
    have hle := Nat.le_of_dvd (Nat.choose_pos hij.le) (hc.dvd_of_dvd_mul_left hd)
    have hpos := Nat.choose_pos (by omega : i-1 ≤ j)
    have hstep := Nat.choose_succ_left j i (by omega)
    have hmono := Nat.choose_le_choose i (by omega : j+1 ≤ n)
    omega
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  exact ⟨p, hp, by have := hp.two_le; omega, Nat.dvd_gcd ha hb⟩

private theorem index_dvd (n k : ℕ) : n ∣ n.choose k * k := by
  cases n <;> cases k <;> try simp
  rename_i n k
  rw [← Nat.add_one_mul_choose_eq]
  exact Nat.dvd_mul_right _ _

private theorem row_divisibilities {n j b s m : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j)
    (hm : 0 < m) (hbn : n = b*m) (hsj : j = s*m) (hc : b.Coprime s) :
    b ∣ n.choose j ∧ n-1 ∣ n.choose j * (s*(b-s)) := by
  constructor
  · apply hc.dvd_of_dvd_mul_right
    apply (Nat.mul_dvd_mul_iff_left hm).mp
    simpa only [hbn, hsj, mul_assoc, mul_left_comm, mul_comm] using index_dvd n j
  · have h₁ := Nat.add_one_mul_choose_eq (n-1) (j-1)
    have h₂ := Nat.choose_mul_succ_eq (n-2) (j-1)
    rw [show n-1+1=n by omega, show j-1+1=j by omega] at h₁
    rw [show n-2+1=n-1 by omega, show n-1-(j-1)=n-j by omega] at h₂
    have hd : n-1 ∣ n.choose j * (j*(n-j)) := by
      refine ⟨n*(n-2).choose (j-1), ?_⟩
      rw [←mul_assoc, ←h₁, mul_assoc, ←h₂]
      ring
    have hcop : (n-1).Coprime m := by
      apply Nat.Coprime.coprime_dvd_right (show m ∣ n from hbn ▸ dvd_mul_left _ _)
      exact (Nat.coprime_self_sub_left (by omega : 1 ≤ n)).mpr (by simp)
    apply (hcop.mul_right hcop).dvd_of_dvd_mul_right
    have hr : n-j = (b-s)*m := by rw [Nat.mul_sub_right_distrib, ←hbn, ←hsj]
    rw [hr] at hd
    simpa only [hsj, mul_comm, mul_assoc, mul_left_comm] using hd

private theorem factor_of_predecessor {n i q : ℕ} (hi : 2 ≤ i) (hqn : q ∣ n-1)
    (hq : q.Prime) (hiq : i < q) : q ∣ n.choose i := by
  apply (dvd_choose_iff_of_lt_prime hq hiq).mpr
  by_cases hn : n = 0
  · simp [hn]; omega
  obtain ⟨k,hk⟩ := hqn
  have hf : n = 1 + q*k := by omega
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < q)]
  omega

private theorem dvd_choose_of_residue {n j q e : ℕ} (hq : q.Prime) (hj : j ≤ n)
    (he : 0 < e) (hr : n % q^e < j % q^e) : q ∣ n.choose j := by
  have hc : q^e ≤ j % q^e + (n-j) % q^e := by
    by_contra! h
    have ht := Nat.add_mod j (n-j) (q^e)
    rw [Nat.add_sub_of_le hj, Nat.mod_eq_of_lt h] at ht
    exact (not_le_of_gt hr) (ht ▸ Nat.le_add_right _ _)
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hq hj (b := max e (Nat.log q n) + 1) (by omega)]
  exact (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, hc⟩⟩).ne'

private theorem index_two {n j A : ℕ} (tail : ∀ a m s : ℕ, A < a → 0 < m → (2^a).Coprime s →
    2 < s*m → 2*s ≤ 2^a → 2^a*m-1 ∣ s*(2^a-s) →
    ∃ q e : ℕ, q.Prime ∧ 2 < q ∧ (q ∣ 2^a*m ∨ q ∣ 2^a*m-1) ∧
      0 < e ∧ (2^a*m) % q^e < (s*m) % q^e)
    (hN : (2^A)^2+1 < n) (hj : 2 < j) (hh : j ≤ n/2) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ (n.choose 2).gcd (n.choose j) := by
  by_contra bad
  have exclude {q : ℕ} (hq : q.Prime) (hl : 2 < q) (hr : n % q < 2) :
      ¬ q ∣ n.choose j := fun hd => bad ⟨q,hq,hl,Nat.dvd_gcd
        ((dvd_choose_iff_of_lt_prime hq hl).mpr hr) hd⟩
  obtain ⟨b,s,hc,hbn,hsj⟩ := Nat.exists_coprime n j
  let m := n.gcd j
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ (by omega)
  change n = b*m at hbn
  change j = s*m at hsj
  have hs : 2*s ≤ b := by
    apply (Nat.le_of_mul_le_mul_right (c := m) _ hm)
    rw [mul_assoc, ←hsj, ←hbn]
    omega
  have hs0 : 0 < s := by by_contra! h; simp [show s = 0 by omega] at hsj; omega
  obtain ⟨db,dp⟩ := row_divisibilities (by omega) (by omega) hm hbn hsj hc
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (show b ≠ 0 by omega) (p := 2)
    (fun {q} hq hd => by
      by_contra h
      have hl := hq.two_le
      have dn : q ∣ n := hd.trans (hbn ▸ dvd_mul_right _ _)
      exact exclude hq (by omega) (by rw [Nat.mod_eq_zero_of_dvd dn]; decide) (hd.trans db))
  let a := b.primeFactorsList.length
  change b = 2^a at hpow
  have ha : 0 < a := by by_contra! h; simp [show a = 0 by omega] at hpow; omega
  have heven : 2 ∣ n := (dvd_pow_self 2 ha.ne').trans (hpow ▸ (hbn ▸ dvd_mul_right _ _))
  have cop : (n-1).Coprime (n.choose j) := by
    by_contra h
    obtain ⟨q,hq,hd,hj'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hl : 2 < q := by
      have := hq.two_le
      by_contra! hle
      obtain rfl : q = 2 := by omega
      omega
    exact bad ⟨q,hq,hl,Nat.dvd_gcd (factor_of_predecessor (by decide) hd hq hl) hj'⟩
  have divides := cop.dvd_of_dvd_mul_left dp
  have habove : A < a := by
    by_contra! h
    have hb : b ≤ 2^A := hpow ▸ Nat.pow_le_pow_right (by decide) h
    have hsize := Nat.le_of_dvd (Nat.mul_pos hs0 (by omega : 0 < b-s)) divides
    have hbound := Nat.mul_le_mul (show s ≤ 2^A by omega) (show b-s ≤ 2^A by omega)
    rw [←sq] at hbound
    omega
  rw [hpow] at hbn hs hc divides
  obtain ⟨q,e,hq,hl,hd,he,hr⟩ := tail a m s habove hm hc (hsj ▸ hj) hs (hbn ▸ divides)
  rw [←hbn] at hd hr
  rw [←hsj] at hr
  have hu := dvd_choose_of_residue hq (by omega : j ≤ n) he hr
  rcases hd with hd|hd
  · exact exclude hq hl (by rw [Nat.mod_eq_zero_of_dvd hd]; decide) hu
  · exact bad ⟨q,hq,hl,Nat.dvd_gcd (factor_of_predecessor (by decide) hd hq hl) hu⟩

private theorem middle_three {j n K : ℕ} (hcen : n = 2*j) (hj : 3 < j) (hN : 3^K+1 < n)
    (tail : ∀ k : ℕ, K < k → ∃ q e : ℕ, q.Prime ∧ 3 < q ∧
      (q ∣ 3^k+1 ∨ q ∣ 3^k-1) ∧ 0 < e ∧ q^e ≤ 2*(((3^k+1)/2) % q^e)) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ (n.choose 3).gcd (n.choose j) := by
  by_contra bad
  have hd := (row_divisibilities (by omega : 2 ≤ n) (by omega : 1 ≤ j)
    (by omega : 0 < j) hcen (show j = 1*j by simp) (by decide : Nat.Coprime 2 1)).2
  have hrow : n-1 ∣ n.choose j := by simpa using hd
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n-1 ≠ 0) (p := 3)
    (fun {q} hq hdiv => by
      by_contra h
      have hl : 3 < q := by
        have := hq.two_le
        by_contra! hle
        obtain rfl : q=2 := by omega
        omega
      exact bad ⟨q,hq,hl,Nat.dvd_gcd (factor_of_predecessor (by decide) hdiv hq hl)
        (hdiv.trans hrow)⟩)
  let k := (n-1).primeFactorsList.length
  change n-1 = 3^k at hpow
  have hk : K < k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  obtain ⟨q,e,hq,hl,hdiv,he,hcarry⟩ := tail k hk
  have heq : 3^k+1 = n := by omega
  rw [heq, show n/2 = j by omega] at hcarry
  have hu : q ∣ n.choose j := by
    apply Nat.dvd_of_factorization_pos
    rw [show n=j+j by omega, Nat.factorization_choose' hq
      (b := max e (Nat.log q (j+j))+1) (by omega)]
    exact (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, by omega⟩⟩).ne'
  apply bad
  refine ⟨q,hq,hl,Nat.dvd_gcd ((dvd_choose_iff_of_lt_prime hq hl).mpr ?_) hu⟩
  rcases hdiv with hd|hd
  · rw [heq] at hd
    rw [Nat.mod_eq_zero_of_dvd hd]
    decide
  · obtain ⟨d,hd⟩ := hd
    have hn : n = 2 + q*d := by omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 < q)]
    decide

/-- At index two bound the dyadic denominator exponent beyond which a carry
occurs for an odd prime factor of the row or its predecessor. -/
def H1 : Prop := ∃ A : ℕ, ∀ a m s : ℕ, A < a → 0 < m → (2^a).Coprime s →
    2 < s*m → 2*s ≤ 2^a → 2^a*m-1 ∣ s*(2^a-s) →
    ∃ q e : ℕ, q.Prime ∧ 2 < q ∧ (q ∣ 2^a*m ∨ q ∣ 2^a*m-1) ∧
      0 < e ∧ (2^a*m) % q^e < (s*m) % q^e

/-- In the even central family at index three, bound the exponents beyond
which doubling the half-row has a carry for a prime of one of the neighbors. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K < k →
    ∃ q e : ℕ, q.Prime ∧ 3 < q ∧ (q ∣ 3^k+1 ∨ q ∣ 3^k-1) ∧ 0 < e ∧
      q^e ≤ 2*(((3^k+1)/2) % q^e)

/-- At remaining odd prime lower indices the reduced denominator is smooth,
and every larger prime power in the row predecessor divides s*(b-s). -/
def H3 : Prop := ∃ N : ℕ, ∀ n p j b s m : ℕ, N < n → p.Prime → 3 ≤ p →
    p < j → j ≤ n/2 → (p ≠ 3 ∨ 2*j ≠ n) →
    n = b*m → j = s*m → b.Coprime s →
    (∀ q : ℕ, q.Prime → q ∣ b → q ≤ p) →
    (∀ q e : ℕ, q.Prime → p < q → q^e ∣ n-1 → q^e ∣ s*(b-s)) →
    p ∣ n.choose j → n % p < p-1 →
    (j = p+1 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ n % q < p ∧ q ∣ n.choose j

theorem main : H1 → H2 → H3 → type_of% @Erdos699.erdos_szekeres_strengthening := by
  classical
  rintro ⟨A,htwo⟩ ⟨K,hcentral⟩ ⟨N,hother⟩
  let bound := max N (max ((2^A)^2+1) (3^K+1))
  let rows := Finset.range (bound+1)
  refine ⟨rows ×ˢ (rows ×ˢ rows), ?_⟩
  intro n i j hi hij hj hn
  have big : bound < n := by
    by_contra! h
    exact hn (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show n < bound+1 by omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show i < bound+1 by omega),
        Finset.mem_range.mpr (show j < bound+1 by omega)⟩⟩)
  have hbN : N < n := (le_max_left _ _).trans_lt big
  have hbA : (2^A)^2+1 < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt big
  have hbK : 3^K+1 < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt big
  suffices allColumns : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n/2 →
      ∃ q : ℕ, q.Prime ∧ i < q ∧ q ∣ (n.choose i).gcd (n.choose j) from
    allColumns i j hi hij hj
  clear hn hj hij hi j i
  intro i
  induction i using Nat.strong_induction_on with
  | h i lower =>
    intro j
    induction j using Nat.strong_induction_on with
    | h j upper =>
      intro hi hij hj
      by_cases one : i=1
      · exact index_one one hij hj
      by_cases two : i=2
      · subst i
        exact index_two htwo hbA hij hj
      obtain ⟨p,hp,hl,hd⟩ := lower (i-1) (by omega) j (by omega) (by omega) hj
      have hpi := (dvd_choose_iff_of_lt_prime hp hl).mp (hd.trans (Nat.gcd_dvd_left _ _))
      have hpj := hd.trans (Nat.gcd_dvd_right _ _)
      by_cases he : p=i
      · subst i
        by_cases center : p=3 ∧ 2*j=n
        · obtain ⟨rfl,heq⟩ := center
          exact middle_three heq.symm hij hbK hcentral
        by_contra bad
        have exclude {q : ℕ} (hq : q.Prime) (hl : p < q) (hr : n % q < p) :
            ¬ q ∣ n.choose j := fun hd => bad ⟨q,hq,hl,Nat.dvd_gcd
              ((dvd_choose_iff_of_lt_prime hq hl).mpr hr) hd⟩
        obtain ⟨b,s,hcop,hbn,hsj⟩ := Nat.exists_coprime n j
        let m := n.gcd j
        have hm : 0 < m := Nat.gcd_pos_of_pos_left _ (by omega)
        obtain ⟨db,dp⟩ := row_divisibilities (by omega) (by omega) hm hbn hsj hcop
        have smooth (q : ℕ) (hq : q.Prime) (hd : q ∣ b) : q ≤ p := by
          by_contra! hl
          have dn : q ∣ n := hd.trans (hbn ▸ dvd_mul_right _ _)
          exact exclude hq hl (by rw [Nat.mod_eq_zero_of_dvd dn]; omega) (hd.trans db)
        have powers (q e : ℕ) (hq : q.Prime) (hl : p < q) (hd : q^e ∣ n-1) :
            q^e ∣ s*(b-s) := by
          by_cases he : e=0
          · simp [he]
          have hdq := (dvd_pow_self q he).trans hd
          have hc : q.Coprime (n.choose j) := hq.coprime_iff_not_dvd.mpr
            (fun h => bad ⟨q,hq,hl,Nat.dvd_gcd (factor_of_predecessor (by omega) hdq hq hl) h⟩)
          exact (hc.pow_left e).dvd_of_dvd_mul_left (hd.trans dp)
        have step : j=p+1 ∨ ∃ r : ℕ, r.Prime ∧ p < r ∧ r ∣ j ∧ n % r < p ∧ ¬ r ∣ n.choose j := by
          by_cases h : j=p+1
          · exact Or.inl h
          obtain ⟨r,hr,hlr,hprev⟩ := upper (j-1) (by omega) hi (by omega) (by omega)
          have hrp := (dvd_choose_iff_of_lt_prime hr hlr).mp (hprev.trans (Nat.gcd_dvd_left _ _))
          have h₁ := dvd_mul_of_dvd_left (hprev.trans (Nat.gcd_dvd_right _ _)) (n-(j-1))
          rw [← Nat.choose_succ_right_eq, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₁
          have h₂ := exclude hr hlr hrp
          exact Or.inr ⟨r,hr,hlr,(hr.dvd_mul.mp h₁).resolve_left h₂,hrp,h₂⟩
        obtain ⟨q,hq,hlq,hr,hcol⟩ := hother n p j b s m hbN hp (by omega) hij hj
          (by tauto) hbn hsj hcop smooth powers hpj hpi step
        exact exclude hq hlq hr hcol
      · have hlt : i < p := by omega
        exact ⟨p,hp,hlt,Nat.dvd_gcd ((dvd_choose_iff_of_lt_prime hp hlt).mpr (by omega)) hpj⟩

end OMA.R_Erdos699_erdos_szekeres_strengthening_R2
