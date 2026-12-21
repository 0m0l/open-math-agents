import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2
import Mathlib

-- Credit: Doğa Özden (@dogaozden) for the multiplicative function G and prime-power congruence.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA245211.conjecture.R2.H4.R1.H1.lean (via LTS Wiki)
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! `G(n) = Σ_{d ∣ n} d τ(d)` is multiplicative with `G(p^e) ≡ 1 (mod p)`. -/

noncomputable def OMA.A245211.G : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ζ

lemma OMA.A245211.G_apply (n : ℕ) : OMA.A245211.G n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  unfold OMA.A245211.G
  rw [← natCoe_nat ζ, coe_mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

lemma OMA.A245211.G_mult : OMA.A245211.G.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

lemma OMA.A245211.G_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ X, OMA.A245211.G (p ^ e) = 1 + p * X := by
  rw [OMA.A245211.G_apply, Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
  refine ⟨∑ i ∈ range e, p ^ i * (i + 2), ?_⟩
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.divisors_one, Finset.card_singleton,
    one_mul]
  rw [Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp, pow_succ]
  ring

namespace Pair245211
open OMA.A245211

private def F (p a : ℕ) := ∑ j ∈ range (a+1), p^j * (j+1)

private lemma Gpow {p : ℕ} (hp : p.Prime) (a : ℕ) : G (p^a) = F p a := by
  rw [G_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.Embedding.coeFn_mk, ← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

private lemma Fzero (p : ℕ) : F p 0 = 1 := by simp [F]

private lemma Fsucc (p a : ℕ) : F p (a+1) = F p a + p^(a+1)*(a+2) := by
  simp only [F, Finset.sum_range_succ]

private lemma lower (p a : ℕ) : (a+1)*p^a ≤ F p a := by
  cases a with
  | zero => simp [Fzero]
  | succ a => rw [Fsucc, mul_comm, show a+1+1=a+2 by omega]; omega

private lemma strict {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : (a+1)*p^a < F p a := by
  cases a with
  | zero => omega
  | succ a =>
    have pos : 0 < (a+1)*p^a := by positivity
    have := lower p a
    rw [Fsucc, mul_comm, show a+1+1=a+2 by omega]
    omega

private lemma closed (p a : ℕ) (hp : 2 ≤ p) :
    F p a * (p-1)^2 + (a+2)*p*p^a = (a+1)*p^2*p^a + 1 := by
  have h : (p-1)^2 + 2*p = p^2+1 := by
    have u : p-1+1 = p := by omega
    nlinarith
  induction a with
  | zero => simpa [Fzero] using h
  | succ a ih =>
    rw [Fsucc, pow_succ]
    linear_combination ih + p^a*p*(a+2)*h

private lemma lowerPrime {p q a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (eq : F p a * F q b = ((a+1)*(b+1)+1)*p^a*q^b) : a*(b+1) < p := by
  have pos : 0 < F p a := lt_of_lt_of_le (by positivity) (lower p a)
  have lt := Nat.mul_lt_mul_of_pos_left (strict (by omega : 0 < q) hb) pos
  rw [eq, ← mul_assoc] at lt
  have ht := Nat.lt_of_mul_lt_mul_right lt
  cases a with
  | zero => omega
  | succ a =>
    rw [Fsucc, pow_succ] at ht
    have le := Nat.mul_le_mul_right (b+1) (lower p a)
    suffices (a+1)*(b+1)*p^a < p*p^a from Nat.lt_of_mul_lt_mul_right this
    nlinarith only [le, ht]

private lemma coprimeF {q : ℕ} (hq : q.Prime) (b : ℕ) : Nat.Coprime (q^b) (F q b) := by
  obtain ⟨x,hx⟩ := G_prime_pow hq b
  rw [← Gpow hq, hx]
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_add_mul_left_right]
  simp

private lemma boundB {p q a b u v : ℕ} (hp : 2 ≤ p) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b) (ql : b*(a+1) < q)
    (hu : F p a = u*q^b) (hv : F q b = v*p^a) (uv : u*v = (a+1)*(b+1)+1) : b ≤ 3 := by
  have hq : 2 ≤ q := by omega
  have hR : (a+2)*p < (a+1)*p^2 := by
    have : 2*p ≤ p^2 := by nlinarith
    nlinarith
  let R := (a+1)*p^2 - (a+2)*p
  have hRf : R + (a+2)*p = (a+1)*p^2 := Nat.sub_add_cancel hR.le
  have hC : F p a * (p-1)^2 = R*p^a + 1 := by
    linear_combination closed p a hp + p^a*hRf.symm
  have hD : q^b ∣ R + v*(q-1)^2 := by
    have first : R*p^a + 1 ≡ 0 [MOD q^b] := by
      rw [← hC, hu, Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have second : v*p^a*(q-1)^2 ≡ 1 [MOD q^b] := by
      rw [← hv]
      have h := closed q b hq
      have h₁ : (b+2)*q*q^b ≡ 0 [MOD q^b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have h₂ : (b+1)*q^2*q^b + 1 ≡ 0 + 1 [MOD q^b] :=
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).add_right _
      rw [← h] at h₂
      exact (by simpa using ((Nat.ModEq.refl _).add h₁).symm.trans h₂)
    rw [← Nat.modEq_zero_iff_dvd]
    calc
      _ = R*1 + v*(q-1)^2 := by ring
      _ ≡ R*(v*p^a*(q-1)^2) + v*(q-1)^2 [MOD q^b] := (second.symm.mul_left _).add_right _
      _ = (R*p^a+1)*(v*(q-1)^2) := by ring
      _ ≡ 0 [MOD q^b] := by simpa using first.mul_right (v*(q-1)^2)
  have pos : 0 < R := Nat.sub_pos_of_lt hR
  have hle := Nat.le_of_dvd (by positivity : 0 < R + v*(q-1)^2) hD
  by_contra! high
  have vbound : v ≤ (a+1)*(b+1)+1 := Nat.le_of_dvd (by positivity) (uv ▸ dvd_mul_left v u)
  have haq : a+1 < q := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb) ql
  have sum : (a+1)+v < q^2 := by nlinarith
  have big := Nat.pow_le_pow_right (by omega : 0 < q) (show 4 ≤ b by omega)
  have p2 := Nat.mul_le_mul_left (a+1) (Nat.pow_le_pow_left pq.le 2)
  have q2 := Nat.mul_le_mul_left v (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
  have small := Nat.mul_lt_mul_of_pos_right sum (by positivity : 0 < q^2)
  nlinarith only [small, p2, q2, hle, big, hRf, Nat.zero_le ((a+2)*p)]

private lemma twiceOdd {x : ℕ} (h : Odd x) : 2*x ≡ 2 [MOD 4] := by
  rw [Nat.odd_iff] at h
  unfold Nat.ModEq
  omega

private lemma oddSq {x : ℕ} (h : Odd x) : x^2 ≡ 1 [MOD 4] := by
  obtain ⟨m,rfl⟩ := h
  rw [show (2*m+1)^2 = 4*(m^2+m)+1 by ring]
  unfold Nat.ModEq
  omega

private lemma twiceF {p : ℕ} (hp : Odd p) (a : ℕ) :
    2*F p a ≡ (a+1)*(a+2) [MOD 4] := by
  induction a with
  | zero => rw [Fzero]
  | succ a ih =>
    rw [Fsucc, mul_add, ← mul_assoc 2 (p^(a+1))]
    convert ih.add ((twiceOdd (show Odd (p^(a+1)) from hp.pow)).mul_right (a+2)) using 1
    ring

private lemma noTwo {p q a : ℕ} (hp : Odd p) (hq : Odd q)
    (eq : F p a * F q 2 = ((a+1)*(2+1)+1)*p^a*q^2) : False := by
  have hf : F q 2 ≡ 2 [MOD 4] := by
    have h := oddSq hq
    have j := twiceOdd hq
    rw [show F q 2 = 1+2*q+3*q^2 by norm_num [F, sum_range_succ]; ring]
    unfold Nat.ModEq at *
    omega
  have r := twiceOdd (show Odd (p^a) from hp.pow)
  have e : (a+1)*(a+2) ≡ (a+1)*(2+1)+1 [MOD 4] := by
    calc
      _ ≡ 2*F p a [MOD 4] := (twiceF hp a).symm
      _ ≡ 2*p^a*F p a [MOD 4] := r.symm.mul_right _
      _ = p^a*F p a*2 := by ring
      _ ≡ p^a*F p a*F q 2 [MOD 4] := hf.symm.mul_left _
      _ = ((a+1)*(2+1)+1)*((p^a)^2*q^2) := by rw [mul_assoc,eq]; ring
      _ ≡ ((a+1)*(2+1)+1)*(1*1) [MOD 4] :=
        ((oddSq (show Odd (p^a) from hp.pow)).mul (oddSq hq)).mul_left _
      _ = _ := by ring
  rw [show (a+1)*(a+2)=a^2+3*a+2 by ring] at e
  rcases Nat.even_or_odd a with ha | ha
  · obtain ⟨m,hm⟩ := ha
    rw [show a^2=4*m^2 by rw [hm];ring] at e
    unfold Nat.ModEq at e
    omega
  · have t := oddSq ha
    unfold Nat.ModEq at *
    omega

private lemma noThree {p q a : ℕ} (hp : Odd p) (hq : Odd q)
    (uv : ∃ u v, u*v=(a+1)*(3+1)+1 ∧ F q 3 = v*p^a) : False := by
  obtain ⟨u,v,h,e⟩ := uv
  have odd : Odd (u*v) := by rw [h,Nat.odd_iff]; omega
  have hf : Even (F q 3) := by
    rw [show F q 3 = 1+2*q+3*q^2+4*q^3 by norm_num [F, sum_range_succ]; ring]
    have q2 := Nat.odd_iff.mp (show Odd (q^2) from hq.pow)
    rw [Nat.even_iff]
    omega
  -- p is odd as well.
  rw [e] at hf
  exact (Nat.not_even_iff_odd.mpr (Nat.odd_mul.mp odd).2) ((Nat.even_mul.mp hf).resolve_right
    (Nat.not_even_iff_odd.mpr (show Odd (p^a) from hp.pow)))

private lemma noOne {p q a u v : ℕ} (hp : 2 ≤ p)
    (ha : 2 ≤ a) (pl : a*(1+1) < p)
    (hu : F p a = u*q^1) (hv : F q 1 = v*p^a) (uv : u*v=(a+1)*(1+1)+1) : False := by
  rw [pow_one] at hu
  rw [show F q 1 = 1+2*q by norm_num [F, sum_range_succ]; ring] at hv
  have rel : 2*F p a + u = (2*a+3)*p^a := by
    rw [hu,show 2*a+3=u*v by omega, mul_assoc u v, ← hv]
    ring
  have uBound : u ≤ 2*a+3 := by
    exact Nat.le_of_dvd (by omega : 0<2*a+3) (by rw [show 2*a+3=u*v by omega]; exact dvd_mul_right _ _)
  have cut : 2*p^a ≤ u*(p-1)^2 + 2 := by
    have po : (2*a+1)*(p-1) ≤ p*(p-1) := Nat.mul_le_mul_right _ (by omega)
    have m : (p-1)^2 + 2*p = p^2+1 := by
      have z : p-1+1=p := by omega
      nlinarith
    have d : 2 + 2*(a+1)*p^2 ≤ (2*a+3)*(p-1)^2 + 2*(a+2)*p := by
      have y := Nat.mul_le_mul_right (p-1) (show 2*a ≤ p-1 by omega)
      have z : p-1+1=p := by omega
      nlinarith [congrArg (fun x : ℕ => a*x) m,congrArg (fun x : ℕ => a*x) z]
    have X := Nat.mul_le_mul_right (p^a) d
    have Z := Nat.mul_le_mul_right ((p-1)^2) rel.le
    have Y := Nat.mul_le_mul_right ((p-1)^2) rel.ge
    nlinarith only [X,Y,closed p a hp]
  have up := Nat.mul_le_mul_right ((p-1)^2) (show u ≤ p+2 by omega)
  have sq : (p-1)^2 ≤ p^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have up' := Nat.mul_le_mul_left (p+2) sq
  have small : a < 3 := by
    by_contra! hh
    have big := Nat.pow_le_pow_right (by omega : 0<p) hh
    have h5 : 5 ≤ p := by omega
    nlinarith [Nat.mul_le_mul_right (p^2) h5]
  have h2 : a=2 := by omega
  subst a
  rw [show F p 2=1+2*p+3*p^2 by norm_num [F, sum_range_succ];ring] at rel
  have cases := (Nat.dvd_prime Nat.prime_seven).mp (show u∣7 from ⟨v,uv.symm⟩)
  have le : p ≤ 5 := by nlinarith
  have pe : p=5 := by omega
  rw [pe] at rel
  norm_num at rel
  omega

private lemma pair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (ha : 0 < a) (hb : 0 < b)
    (hns : ¬ Squarefree (p^a*q^b))
    (eq : F p a * F q b = ((a+1)*(b+1)+1)*p^a*q^b) : False := by
  have pl := lowerPrime hp.two_le hq.two_le ha hb eq
  have ql := lowerPrime hq.two_le hp.two_le hb ha (by rw [mul_comm, eq]; ring)
  have hp' : Odd p := hp.odd_of_ne_two (by nlinarith)
  have hq' : Odd q := hq.odd_of_ne_two (by have := hp.two_le;omega)
  have hu0 : q^b ∣ F p a := (coprimeF hq b).dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_left _ _)
  have hv0 : p^a ∣ F q b := (coprimeF hp a).dvd_of_dvd_mul_left
    (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨u,hu⟩ := hu0
  obtain ⟨v,hv⟩ := hv0
  rw [mul_comm] at hu hv
  have pp := hp.pos
  have qp := hq.pos
  have uv : u*v = (a+1)*(b+1)+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p^a*q^b by positivity)
    rw [hu, hv] at eq
    linear_combination eq
  have bb := boundB hp.two_le pq ha hb ql hu hv uv
  interval_cases b
  · have ha' : 2 ≤ a := by
      by_contra! hh
      rw [show a=1 by omega, pow_one, pow_one] at hns
      exact hns ((Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr pq.ne)).mpr
        ⟨hp.squarefree,hq.squarefree⟩)
    exact noOne hp.two_le ha' pl hu hv uv
  · exact noTwo hp' hq' eq
  · exact noThree hp' hq' ⟨u,v,uv,hv⟩

private lemma mainPair (n : ℕ) (hn : 0 < n) (hc : n.primeFactors.card = 2)
    (hns : ¬ Squarefree n) (ha : OeisA245211.a n = n) : False := by
  obtain ⟨p,q,hpq,hpair⟩ := Finset.card_eq_two.mp hc
  have pm : p ∈ n.primeFactors := by simp [hpair]
  have qm : q ∈ n.primeFactors := by simp [hpair]
  have hp := Nat.prime_of_mem_primeFactors pm
  have hq := Nat.prime_of_mem_primeFactors qm
  let a := n.factorization p
  let b := n.factorization q
  have ap : 0 < a := hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors pm)
  have bp : 0 < b := hq.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors qm)
  have hsplit : p^a*q^b=n := by
    have h := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [hpair, Finset.prod_pair hpq] at h
    exact h.symm
  have cop : Nat.Coprime (p^a) (q^b) :=
    (((Nat.coprime_primes hp hq).mpr hpq).pow_left a).pow_right b
  have hGn : G n = n * (1 + n.divisors.card) := by
    rw [G_apply, ← Nat.insert_self_properDivisors hn.ne',
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.insert_self_properDivisors hn.ne']
    unfold OeisA245211.a at ha
    rw [ha]
    ring
  have eq : F p a * F q b = ((a+1)*(b+1)+1)*p^a*q^b := by
    rw [← hsplit, G_mult.map_mul_of_coprime cop, Gpow hp, Gpow hq,
      ← sigma_zero_apply, isMultiplicative_sigma.map_mul_of_coprime cop,
      sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hq] at hGn
    rw [hGn]
    ring
  rw [← hsplit] at hns
  rcases lt_or_gt_of_ne hpq with lt|gt
  · exact pair hp hq lt ap bp hns eq
  · exact pair hq hp gt bp ap (by rwa [mul_comm]) (by rw [mul_comm,eq];ring)

end Pair245211

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H4_R2.H1 := by
  exact Pair245211.mainPair
