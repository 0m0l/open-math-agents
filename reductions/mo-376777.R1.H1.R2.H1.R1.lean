import OMAReductions.R_mo_376777_R1_H1_R2
import Mathlib

-- Reduction mo-376777.R1.H1.R2.H1.R1 of step mo-376777.R1.H1.R2.H1
-- Credit: @minimumnz

namespace OMA.R_mo_376777_R1_H1_R2_H1_R1
open ArithmeticFunction Finset

private lemma factorW {n : ℕ} (h : 0 < n) :
    Nat.totient (n ^ 2) * sigma 1 (n ^ 2) =
      ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p - 1) *
        (p ^ (2 * n.factorization p + 1) - 1) := by
  have nz := pow_ne_zero 2 h.ne'
  rw [Nat.totient_eq_prod_factorization nz, Finsupp.prod, Nat.support_factorization,
    sigma_one_apply, Nat.sum_divisors nz, ← prod_mul_distrib, Nat.primeFactors_pow n (by decide)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  refine prod_congr rfl ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [mul_assoc, mul_comm (p - 1)]
  congr 1
  exact geom_sum_mul_of_one_le pp.one_le _

private lemma rootW {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (lt : ∀ p ∈ n.primeFactors, p < q)
    (hw : q ∣ Nat.totient (n ^ 2) * sigma 1 (n ^ 2)) :
    ∃ p ∈ n.primeFactors, (p : ZMod q) ^ (2 * n.factorization p + 1) = 1 := by
  rw [factorW hn, (Nat.prime_iff.mp hq).dvd_finsetProd_iff] at hw
  obtain ⟨p,hp,d⟩ := hw
  have pp := Nat.prime_of_mem_primeFactors hp
  refine ⟨p,hp,?_⟩
  rcases hq.dvd_mul.mp d with ha | ha
  · exact ((lt p hp).not_ge (Nat.le_of_dvd pp.pos (hq.dvd_of_dvd_pow ha))).elim
  have eq := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ p pp.pos)).mpr ha
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq.symm

private lemma ordW {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (lt : p < q) (e : (p : ZMod q) ^ (2 * n.factorization p + 1) = 1) :
    let d := orderOf (p : ZMod q)
    1 < d ∧ d ∣ q - 1 ∧ d ∣ 2 * n.factorization p + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have pp := Nat.prime_of_mem_primeFactors hp
  have nz : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => lt.not_ge (Nat.le_of_dvd pp.pos h)
  have ne : (p : ZMod q) ≠ 1 := by
    rw [← Nat.cast_one (R := ZMod q), Ne, ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt hq.one_lt]
    exact pp.ne_one
  have a := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have b := orderOf_dvd_of_pow_eq_one e
  have pos := Nat.pos_of_dvd_of_pos b (by omega)
  have n1 := mt orderOf_eq_one_iff.mp ne
  exact ⟨by omega, a, b⟩

private lemma pairW {p r q : ℕ} (hq : q.Prime) (lt : p < q) (lr : r < q)
    (ne : p ≠ r) (ep : orderOf (p : ZMod q) = 3) (er : orderOf (r : ZMod q) = 3) :
    q = p + r + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have quad (x : ZMod q) (e : orderOf x = 3) : x^2 + x + 1 = 0 := by
    have f : x ^ 3 = 1 := e ▸ pow_orderOf_eq_one x
    have g : x ≠ 1 := fun a => by simp [a] at e
    apply (mul_eq_zero.mp (show (x - 1) * (x^2 + x + 1) = 0 by linear_combination f)).resolve_left
    exact sub_ne_zero.mpr g
  have diff : (p : ZMod q) ≠ r := by
    rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lr]
  have tot : (↑(p + r + 1) : ZMod q) = 0 := by
    push_cast
    apply (mul_eq_zero.mp (show ((p : ZMod q) - r) * (p + r + 1) = 0 by
      linear_combination quad p ep - quad r er)).resolve_left (sub_ne_zero.mpr diff)
  have h := (ZMod.natCast_eq_zero_iff _ _).mp tot
  have k := Nat.le_of_dvd (by omega : 0 < p + r + 1) h
  by_contra fail
  have t := Nat.le_of_dvd (by omega : 0 < p + r + 1 - q) (Nat.dvd_sub h (dvd_refl q))
  omega

private lemma sqW {n : ℕ} (hn : 0 < n) (hs : Squarefree n) :
    Nat.totient (n ^ 2) * sigma 1 (n ^ 2) = ∏ p ∈ n.primeFactors, p * (p ^ 3 - 1) := by
  rw [factorW hn]
  refine prod_congr rfl ?_
  intro p hp
  have h := (Nat.squarefree_iff_factorization_le_one hn.ne').mp hs p
  have k : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have e : n.factorization p = 1 := by omega
  simp [e]

private lemma thirdW {p q : ℕ} (hq : q.Prime) (hp : p.Prime)
    (lt : p < q) (d : q ∣ p ^ 3 - 1) :
    orderOf (p : ZMod q) = 3 ∧ 3 ∣ q - 1 := by
  have ep : (p : ZMod q) ^ 3 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ p hp.pos)).mpr d).symm
  have mem : p ∈ p.primeFactors := by simp [hp]
  have h := ordW mem hq lt (by simpa [hp.factorization_self] using ep)
  have dv := orderOf_dvd_of_pow_eq_one ep
  have e := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv).resolve_left h.1.ne'
  exact ⟨e,e ▸ h.2.1⟩

private lemma disjW {m n p r : ℕ} (co : m.Coprime n) (hp : p ∈ m.primeFactors)
    (hr : r ∈ n.primeFactors) : p ≠ r := by
  rintro rfl
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    (co.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hr) :
      p ∣ 1)

private lemma transferW {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (eq : Nat.totient (a ^ 2) * sigma 1 (a ^ 2) = Nat.totient (b ^ 2) * sigma 1 (b ^ 2))
    (q : ℕ) (hq : q.Prime) (lt : ∀ r ∈ b.primeFactors, r < q)
    (source : q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ (2 * a.factorization p + 1) - 1) :
    ∃ r ∈ b.primeFactors, let d := orderOf (r : ZMod q)
                          d ∣ q - 1 ∧ d ∣ 2 * b.factorization r + 1 ∧
                          ((d = 3 ∧ ∀ p ∈ a.primeFactors, p < q → q ∣ p ^ 3 - 1 →
                            q = p + r + 1) ∨ (5 ≤ d ∧ 2 ≤ b.factorization r)) := by
  have dv : q ∣ Nat.totient (b ^ 2) * sigma 1 (b ^ 2) := by
    rw [← eq, factorW ha, (Nat.prime_iff.mp hq).dvd_finsetProd_iff]
    rcases source with mem | ⟨p,hp,h⟩
    · have k : a.factorization q ≠ 0 := Finsupp.mem_support_iff.mp mem
      exact ⟨q,mem,dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _⟩
    · exact ⟨p,hp,dvd_mul_of_dvd_right h _⟩
  obtain ⟨r,hr,he⟩ := rootW hb hq lt dv
  obtain ⟨pos,d1,d2⟩ := ordW hr hq (lt r hr) he
  refine ⟨r,hr,d1,d2,?_⟩
  by_cases h : orderOf (r : ZMod q) = 3
  · refine Or.inl ⟨h,?_⟩
    intro p hp lp d
    exact pairW hq lp (lt r hr) (disjW co hp hr)
      (thirdW hq (Nat.prime_of_mem_primeFactors hp) lp d).1 h
  · have bound := Nat.le_of_dvd (by omega : 0 < 2 * b.factorization r + 1) d2
    have even : ¬ 2 ∣ orderOf (r : ZMod q) := fun hh => by
      have := hh.trans d2
      omega
    right
    omega

-- Each input prime above all primes on the opposite side must be 1 mod 3.
-- Each larger prime factor of p³−1 determines its opposite partner exactly.
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → ¬ m ∣ n → m.Coprime n → Squarefree m → Squarefree n →
    (∀ a b : ℕ, (a = m ∧ b = n) ∨ (a = n ∧ b = m) →
      ∀ q : ℕ, q.Prime → (∀ r ∈ b.primeFactors, r < q) →
      (q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ 3 - 1) →
      3 ∣ q - 1 ∧ ∀ p ∈ a.primeFactors, p < q → q ∣ p ^ 3 - 1 →
        ∃ r ∈ b.primeFactors, q = p + r + 1) →
    (∏ p ∈ m.primeFactors, p * (p ^ 3 - 1)) ≠ ∏ p ∈ n.primeFactors, p * (p ^ 3 - 1)

-- Higher orders require a repeated prime and meet both divisibility tests.
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → ¬ m ∣ n → m.Coprime n → ¬ (Squarefree m ∧ Squarefree n) →
    (∀ a b : ℕ, (a = m ∧ b = n) ∨ (a = n ∧ b = m) →
      ∀ q : ℕ, q.Prime → (∀ r ∈ b.primeFactors, r < q) →
      (q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ (2 * a.factorization p + 1) - 1) →
      ∃ r ∈ b.primeFactors, let d := orderOf (r : ZMod q)
                            d ∣ q - 1 ∧ d ∣ 2 * b.factorization r + 1 ∧
                            ((d = 3 ∧ ∀ p ∈ a.primeFactors, p < q → q ∣ p ^ 3 - 1 →
                              q = p + r + 1) ∨ (5 ≤ d ∧ 2 ≤ b.factorization r))) →
    (∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p - 1) *
        (p ^ (2 * m.factorization p + 1) - 1)) ≠
    ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p - 1) *
        (p ^ (2 * n.factorization p + 1) - 1)

theorem main : H1 → H2 → OMA.R_mo_376777_R1_H1_R2.H1 := by
  intro one many m n hm l nd co eq
  have hn := hm.trans l
  have orient (a b : ℕ) (o : (a = m ∧ b = n) ∨ (a = n ∧ b = m)) :
      0 < a ∧ 0 < b ∧ a.Coprime b ∧
      Nat.totient (a ^ 2) * sigma 1 (a ^ 2) = Nat.totient (b ^ 2) * sigma 1 (b ^ 2) := by
    rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hm,hn,co,eq⟩
    · exact ⟨hn,hm,co.symm,eq.symm⟩
  by_cases s : Squarefree m ∧ Squarefree n
  · refine one m n hm l nd co s.1 s.2 ?_ (by rwa [← sqW hm s.1, ← sqW hn s.2])
    intro a b o q hq lt source
    obtain ⟨ha,hb,c,e⟩ := orient a b o
    have ss : Squarefree a ∧ Squarefree b := by
      rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact s
      · exact s.symm
    have src : q ∈ a.primeFactors ∨ ∃ p ∈ a.primeFactors, q ∣ p ^ (2 * a.factorization p + 1) - 1 := by
      rcases source with h | ⟨p,hp,d⟩
      · exact Or.inl h
      have k := (Nat.squarefree_iff_factorization_le_one ha.ne').mp ss.1 p
      have j : a.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      exact Or.inr ⟨p,hp,by simpa [show a.factorization p = 1 by omega] using d⟩
    obtain ⟨r,hr,d1,_,dis⟩ := transferW ha hb c e q hq lt src
    have u := (Nat.squarefree_iff_factorization_le_one hb.ne').mp ss.2 r
    obtain ⟨d,f⟩ := dis.resolve_right (fun z => by omega)
    exact ⟨d ▸ d1,fun p hp lp hd => ⟨r,hr,f p hp lp hd⟩⟩
  · refine many m n hm l nd co s ?_ (by rwa [← factorW hm, ← factorW hn])
    intro a b o
    obtain ⟨ha,hb,c,e⟩ := orient a b o
    exact transferW ha hb c e

end OMA.R_mo_376777_R1_H1_R2_H1_R1
