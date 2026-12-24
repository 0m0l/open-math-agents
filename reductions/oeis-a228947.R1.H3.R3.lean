import OMAReductions.R_oeis_a228947_R1

/-!
# Common prime powers among the geometric sum lengths

Reduction oeis-a228947.R1.H3.R3 of step oeis-a228947.R1.H3
Credit: @kumagi

Extend the last argument of D. Iannucci, On the Equation sigma(n) = n + phi(n),
J. Integer Sequences 20 (2017), Article 17.6.2. If every length 2 v_q(m) + 1
is a power of one odd prime l, all primes of m other than l are 1 mod l.
Counting them by a reciprocal sum and lifting the exponent forces the
length at l to be strictly larger than l. In particular this excludes
a common prime length, including the cases 3 and 5 in that article.
-/

namespace OMA.R_oeis_a228947_R1_H3_R3
open ArithmeticFunction Finset

/-- Mixed lengths, with a necessary order condition on every prime of m. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    (¬ ∃ l : ℕ, l.Prime ∧ Odd l ∧ ∀ q ∈ m.primeFactors,
      ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, q ≠ p ∧
      ((p ∣ q-1 ∧ p ∣ 2*m.factorization q+1) ∨
       (¬ p ∣ q-1 ∧ 1 < Nat.gcd (p-1) (2*m.factorization q+1)))) →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

/-- In the common prime power case, only high multiplicity at l remains. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card →
    ∀ l ∈ m.primeFactors, Odd l →
    (∀ q ∈ m.primeFactors, ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ q ∈ m.primeFactors.erase l, l ∣ q-1) →
    l < m.primeFactors.card →
    l^2 ≤ 2*m.factorization l+1 →
    (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a228947.R1.H3.R2.lean
-- The next two lemmas are from the reduction of this step by @raineyjanella22-jpg.
lemma geom_sum_mul {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range m, p ^ i) + 1 = p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ m + p ^ m = p * p ^ m := by
      calc (p - 1) * p ^ m + p ^ m = (p - 1 + 1) * p ^ m := by ring
        _ = p * p ^ m := by rw [Nat.sub_add_cancel hp]
    omega

lemma sigma_mul_totient_le_sq (n : ℕ) :
    sigma 1 n * Nat.totient n ≤ n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    have hgeom := geom_sum_mul (by linarith [hp.two_le] : 1 ≤ p) (k + 1)
    have hsig : (p - 1) * sigma 1 (p ^ k) ≤ p ^ (k + 1) := by
      rw [sigma_one_apply_prime_pow hp]
      omega
    have hphi : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
    have hexp : p ^ (k - 1) * p ^ (k + 1) = (p ^ k) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hphi]
    calc sigma 1 (p ^ k) * (p ^ (k - 1) * (p - 1))
        = p ^ (k - 1) * ((p - 1) * sigma 1 (p ^ k)) := by ring
      _ ≤ p ^ (k - 1) * p ^ (k + 1) := Nat.mul_le_mul_left _ hsig
      _ = (p ^ k) ^ 2 := hexp
  | coprime a b _ _ hcop ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop]
    calc (sigma 1 a * sigma 1 b) * (Nat.totient a * Nat.totient b)
        = (sigma 1 a * Nat.totient a) * (sigma 1 b * Nat.totient b) := by ring
      _ ≤ a ^ 2 * b ^ 2 := Nat.mul_le_mul ha hb
      _ = (a * b) ^ 2 := by ring

lemma product_lower (S : Finset ℕ) (h : ∀ p ∈ S, 1 ≤ p) :
    1 - (∑ p ∈ S, (p:ℚ)⁻¹) ≤ ∏ p ∈ S, (1 - (p:ℚ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast h p (mem_insert_self _ _)
    have hn : 0 ≤ 1 - (p:ℚ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    have hs : 0 ≤ ∑ q ∈ S, (q:ℚ)⁻¹ := by positivity
    rw [prod_insert hp, sum_insert hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih fun q hq => h q (mem_insert_of_mem hq)) hn)
    nlinarith [mul_nonneg hs (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℚ) ≤ _))]

lemma sparse_sum {l : ℕ} (hl : 5 ≤ l) (ho : Odd l) (S : Finset ℕ)
    (hc : S.card+1 ≤ l)
    (h : ∀ q ∈ S, 1 < q ∧ Odd q ∧ l ∣ q-1) :
    (∑ q ∈ S, (q:ℚ)⁻¹) ≤ 13/60 := by
  let b (q : ℕ) : ℚ := 2 + (if q = 2*l+1 then 4 else 0) + (if q = 4*l+1 then 1 else 0)
  have he (q : ℕ) (hq : q ∈ S) : 12*(l:ℚ) * (q:ℚ)⁻¹ ≤ b q := by
    obtain ⟨hq1,hodd,k,hk⟩ := h q hq
    have hev : Even (l*k) := by rw [← hk,Nat.even_iff]; have := Nat.odd_iff.mp hodd; omega
    have hev' : Even k := (Nat.even_mul.mp hev).resolve_left (by rw [Nat.even_iff]; have := Nat.odd_iff.mp ho; omega)
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : (0:ℚ) < q)]
    by_cases h2 : q = 2*l+1
    · simp [b,h2,show l ≠ 0 by omega]
      linarith
    by_cases h4 : q = 4*l+1
    · simp [b,h4,show l ≠ 0 by omega]
      linarith
    have hk6 : 6 ≤ k := by
      by_contra! hlt
      have : k = 0 ∨ k = 2 ∨ k = 4 := by have := Nat.even_iff.mp hev'; omega
      rcases this with rfl|rfl|rfl <;> omega
    have h6 : 6*l ≤ q := by have := Nat.mul_le_mul_left l hk6; omega
    simp [b,h2,h4]
    exact_mod_cast (show 12*l ≤ 2*q by omega)
  have hsum : (12*(l:ℚ)) * (∑ q ∈ S, (q:ℚ)⁻¹) ≤ 2*S.card + 5 := by
    rw [Finset.mul_sum]
    apply le_trans (sum_le_sum he)
    simp only [b,sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
    split_ifs <;> linarith
  have hL : (5:ℚ) ≤ l := by exact_mod_cast hl
  have hC : (S.card:ℚ)+1 ≤ l := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 12*l by linarith)
  linarith

lemma many_primes {l m : ℕ} (ho : Odd m) (hk : 4 ≤ m.primeFactors.card)
    (heq : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) (hlo : Odd l)
    (hl : l ∈ m.primeFactors)
    (h : ∀ q ∈ m.primeFactors.erase l, l ∣ q-1) : l < m.primeFactors.card := by
  by_contra! hc
  have hl5 : 5 ≤ l := by have := Nat.odd_iff.mp hlo; omega
  let S := m.primeFactors.erase l
  have hs : ∀ q ∈ S, 1 < q ∧ Odd q ∧ l ∣ q-1 := by
    intro q hq
    have hmem := (mem_erase.mp hq).2
    have hp := Nat.prime_of_mem_primeFactors hmem
    refine ⟨hp.one_lt,hp.odd_of_ne_two ?_,h q hq⟩
    intro ht
    have h2 := Nat.dvd_of_mem_primeFactors hmem
    rw [ht] at h2
    have := Nat.even_iff.mp (even_iff_two_dvd.mpr h2)
    have := Nat.odd_iff.mp ho
    omega
  have hsum := sparse_sum hl5 hlo S (by
    have he : S.card+1 = m.primeFactors.card := card_erase_add_one hl
    omega) hs
  have hp : (47:ℚ)/60 ≤ ∏ q ∈ S, (1 - (q:ℚ)⁻¹) := by
    apply le_trans _ (product_lower S (fun q hq => (hs q hq).1.le))
    linarith
  have hlr : (5:ℚ) ≤ l := by exact_mod_cast hl5
  have hil : (4:ℚ)/5 ≤ 1 - (l:ℚ)⁻¹ := by
    have : (l:ℚ)⁻¹ ≤ (5:ℚ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 5) hlr
    linarith
  have hratio : (47:ℚ)/75 * ↑(m^2 : ℕ) ≤ ↑(Nat.totient (m^2)) := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      ← mul_prod_erase _ _ hl,mul_comm ((47:ℚ)/75)]
    exact mul_le_mul_of_nonneg_left
      (le_trans (by norm_num : (47:ℚ)/75 ≤ 4/5*(47/60))
        (mul_le_mul hil hp (by norm_num) (by linarith))) (by positivity)
  have hmul := sigma_mul_totient_le_sq (m^2)
  rw [heq] at hmul
  have hcast : ((↑(m^2 : ℕ) : ℚ) + ↑(Nat.totient (m^2))) * ↑(Nat.totient (m^2)) ≤
      (↑(m^2 : ℕ) : ℚ)^2 := by exact_mod_cast hmul
  have hm : 0 < m := ho.pos
  have hx : (0:ℚ) < ↑(m^2 : ℕ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hratio hx.le,
    mul_le_mul hratio hratio (by positivity) (by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a228947.R1.H3.R1.lean (rickmanelius)
lemma totient_sq (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma sigma_prod (m : ℕ) (hm : m ≠ 0) :
    sigma 1 (m^2) = ∏ q ∈ m.primeFactors, (∑ i ∈ range (2*m.factorization q+1), q^i) := by
  have h : m^2 = ∏ q ∈ m.primeFactors, q^(2*m.factorization q) := by
    have H := Nat.prod_primeFactors_pow_factorization (pow_ne_zero 2 hm)
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.factorization_pow] at H
    simpa only [Finsupp.smul_apply,smul_eq_mul] using H
  rw [h, isMultiplicative_sigma.map_prod _ _ (by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _)]
  exact prod_congr rfl fun q hq => sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)

lemma order_test {p q d : ℕ} (hp : p.Prime) (hq : 1 < q) (hd : 0 < d)
    (h : p ∣ ∑ i ∈ range d, q^i) :
    q ≠ p ∧ ((p ∣ q-1 ∧ p ∣ d) ∨ (¬p ∣ q-1 ∧ 1 < Nat.gcd (p-1) d)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at hz
  have he : (q:ZMod p)^d = 1 := by
    have H := _root_.geom_sum_mul (q:ZMod p) d
    rw [hz,zero_mul] at H
    exact sub_eq_zero.mp H.symm
  have hn : (q:ZMod p) ≠ 0 := by
    intro h0
    rw [h0,zero_pow hd.ne'] at he
    exact zero_ne_one he
  refine ⟨fun eq => hn ((ZMod.natCast_eq_zero_iff q p).mpr (by rw [eq])),?_⟩
  by_cases hu : (q:ZMod p) = 1
  · left
    constructor
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq.le,hu,Nat.cast_one, sub_self]
    · rw [← ZMod.natCast_eq_zero_iff]
      simpa [hu] using hz
  right
  refine ⟨fun hdv => hu (sub_eq_zero.mp ?_),?_⟩
  · have hh := (ZMod.natCast_eq_zero_iff _ p).mpr hdv
    rwa [Nat.cast_sub hq.le,Nat.cast_one] at hh
  · have ha := orderOf_dvd_iff_pow_eq_one.mpr he
    have hb := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hn)
    have hdiv := Nat.dvd_gcd hb ha
    have hne : orderOf (q:ZMod p) ≠ 1 := mt orderOf_eq_one_iff.mp hu
    have hpos := Nat.pos_of_dvd_of_pos ha hd
    exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) hdiv)

lemma donors (m : ℕ) (hm : m ≠ 0)
    (heq : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    ∀ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, q ≠ p ∧
      ((p ∣ q-1 ∧ p ∣ 2*m.factorization q+1) ∨
       (¬ p ∣ q-1 ∧ 1 < Nat.gcd (p-1) (2*m.factorization q+1))) := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp
  have hd : p ∣ sigma 1 (m^2) := by
    rw [heq,totient_sq,sq]
    exact dvd_add (dvd_mul_of_dvd_left hpm _) (dvd_mul_of_dvd_left hpm _)
  rw [sigma_prod m hm,hp'.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q,hq,hdq⟩ := hd
  exact ⟨q,hq,order_test hp' (Nat.prime_of_mem_primeFactors hq).one_lt (by omega) hdq⟩

lemma geom_valuation {l q d : ℕ} (hl : l.Prime) (ho : Odd l) (hq : 1 < q)
    (hd : 0 < d) (h : l ∣ q-1) :
    (∑ i ∈ range d, q^i).factorization l = d.factorization l := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hx : ¬ l ∣ q := by
    intro hdv
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right h).mpr (by rwa [Nat.sub_add_cancel hq.le]))
  have hval := padicValNat.pow_sub_pow ho hq h hx hd.ne'
  rw [one_pow, ← geom_sum_mul_of_one_le hq.le, ← Nat.factorization_def _ hl,
    ← Nat.factorization_def _ hl, ← Nat.factorization_def _ hl] at hval
  have hpos : 0 < ∑ i ∈ range d, q^i :=
    sum_pos (fun i _ => pow_pos (by omega) i) (nonempty_range_iff.mpr hd.ne')
  rw [Nat.factorization_mul hpos.ne' (by omega),Finsupp.add_apply] at hval
  omega

lemma val_add {l a b : ℕ} (hl : l.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : a.factorization l < b.factorization l) :
    (a+b).factorization l = a.factorization l := by
  have h1 := (hl.pow_dvd_iff_le_factorization hb.ne').mpr
    (show a.factorization l + 1 ≤ b.factorization l from h)
  apply le_antisymm
  · by_contra! hg
    have h2 := (hl.pow_dvd_iff_le_factorization (by omega : a+b ≠ 0)).mpr
      (show a.factorization l + 1 ≤ (a+b).factorization l from hg)
    have := (hl.pow_dvd_iff_le_factorization ha.ne').mp ((Nat.dvd_add_iff_left h1).mpr h2)
    omega
  · rw [← hl.pow_dvd_iff_le_factorization (by omega : a+b ≠ 0)]
    exact dvd_add ((hl.pow_dvd_iff_le_factorization ha.ne').mpr le_rfl)
      ((hl.pow_dvd_iff_le_factorization hb.ne').mpr h.le)

lemma rhs_valuation {l m : ℕ} (hl : l.Prime) (hm : 0 < m)
    (hk : 4 ≤ m.primeFactors.card)
    (h : ∀ q ∈ m.primeFactors.erase l, l ∣ q-1) :
    (m^2 + Nat.totient (m^2)).factorization l = 2*m.factorization l := by
  let R := ∏ p ∈ m.primeFactors, p
  let B := ∏ p ∈ m.primeFactors, (p-1)
  have hR : 0 < R := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hB : 0 < B := prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hr : R.factorization l ≤ 1 := by
    dsimp [R]
    rw [Nat.factorization_prod_apply (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    apply le_trans (sum_le_sum (g := fun p => if p = l then 1 else 0) ?_)
    · simp; split <;> omega
    intro p hp
    split
    · next he => rw [he,hl.factorization_self]
    · next he =>
        rw [Nat.factorization_eq_zero_of_not_dvd (mt
          (Nat.prime_dvd_prime_iff_eq hl (Nat.prime_of_mem_primeFactors hp)).mp (Ne.symm he))]
  have hb : 2 ≤ B.factorization l := by
    apply (hl.pow_dvd_iff_le_factorization hB.ne').mp
    have hc : 2 ≤ (m.primeFactors.erase l).card := by
      by_cases ht : l ∈ m.primeFactors
      · rw [card_erase_of_mem ht]; omega
      · rw [erase_eq_of_notMem ht]; omega
    apply dvd_trans (pow_dvd_pow l hc)
    rw [← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ h).trans
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
  have he : (m^2 + Nat.totient (m^2))*R = m^2*(R+B) := by
    rw [add_mul,mul_add]
    have hu := Nat.totient_mul_prod_primeFactors (m^2)
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0)] at hu
    exact congrArg (m^2*R + ·) hu
  have hv := congrArg (fun n : ℕ => n.factorization l) he
  rw [Nat.factorization_mul (by positivity) hR.ne',
    Nat.factorization_mul (by positivity : m^2 ≠ 0) (by omega : R+B ≠ 0),
    Finsupp.add_apply,Finsupp.add_apply,val_add hl hR hB (by omega),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hv
  omega

lemma sum_rule {l m : ℕ} (hl : l.Prime) (hlo : Odd l) (hm : 0 < m)
    (hk : 4 ≤ m.primeFactors.card)
    (h : ∀ q ∈ m.primeFactors.erase l, l ∣ q-1)
    (he : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    (∑ q ∈ m.primeFactors.erase l, (2*m.factorization q+1).factorization l) =
      2*m.factorization l := by
  let G (q : ℕ) := ∑ i ∈ range (2*m.factorization q+1), q^i
  have hv := rhs_valuation hl hm hk h
  rw [← he, sigma_prod m hm.ne'] at hv
  change (∏ q ∈ m.primeFactors, G q).factorization l = _ at hv
  have hg (q : ℕ) (hq : q ∈ m.primeFactors) : G q ≠ 0 :=
    (sum_pos (fun i _ => pow_pos (Nat.prime_of_mem_primeFactors hq).pos i)
      (nonempty_range_iff.mpr (by omega))).ne'
  have hz : (G l).factorization l = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (order_test hl hl.one_lt (by positivity) hd).1 rfl
  rw [Nat.factorization_prod_apply hg] at hv
  rw [← hv]
  have hs : (∑ q ∈ m.primeFactors.erase l, (G q).factorization l) =
      ∑ q ∈ m.primeFactors, (G q).factorization l := by
    apply sum_subset (erase_subset _ _)
    intro q hq hnq
    by_cases heq : q = l
    · rwa [heq]
    · exact (hnq (mem_erase.mpr ⟨heq,hq⟩)).elim
  rw [← hs]
  exact sum_congr rfl fun q hq => (geom_valuation hl hlo
    (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).one_lt (by omega) (h q hq)).symm

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1.H3 := by
  intro hmixed hcommon m ho hk he
  have hm := ho.pos
  have hd := donors m hm.ne' he
  by_cases h : ∃ l : ℕ, l.Prime ∧ Odd l ∧ ∀ q ∈ m.primeFactors,
      ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a
  swap
  · exact hmixed m ho hk h hd he
  obtain ⟨l,hl,hlo,hpow⟩ := h
  have hres : ∀ p ∈ m.primeFactors.erase l, l ∣ p-1 := by
    intro p hp
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    obtain ⟨q,hq,_,hdiv⟩ := hd p hp'
    obtain ⟨a,_,ha⟩ := hpow q hq
    rw [ha] at hdiv
    rcases hdiv with ⟨_,hdv⟩|⟨_,hgt⟩
    · exact (hne ((Nat.prime_dvd_prime_iff_eq hpr hl).mp (hpr.dvd_of_dvd_pow hdv))).elim
    by_contra hn
    have hcop := (hl.coprime_iff_not_dvd.mpr hn).symm.pow_right a
    rw [hcop.gcd_eq_one] at hgt
    omega
  have hsum := sum_rule hl hlo hm hk hres he
  have hcount : (m.primeFactors.erase l).card ≤ 2*m.factorization l := by
    rw [← hsum]
    calc
      _ = ∑ _q ∈ m.primeFactors.erase l, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        obtain ⟨a,ha,hq'⟩ := hpow q (mem_erase.mp hq).2
        rw [hq',Nat.factorization_pow_self hl]
        exact ha
  have hlm : l ∈ m.primeFactors := by
    by_contra hn
    have hnd : ¬l ∣ m := fun hdl => hn (Nat.mem_primeFactors.mpr ⟨hl,hdl,hm.ne'⟩)
    rw [erase_eq_of_notMem hn,Nat.factorization_eq_zero_of_not_dvd hnd] at hcount
    omega
  have hcard := many_primes ho hk he hlo hlm hres
  have helarge : l^2 ≤ 2*m.factorization l+1 := by
    obtain ⟨a,ha,hq⟩ := hpow l hlm
    rw [card_erase_of_mem hlm] at hcount
    rw [hq]
    apply Nat.pow_le_pow_right hl.pos
    by_contra! hlt
    have ha1 : a = 1 := by omega
    rw [ha1,pow_one] at hq
    omega
  exact hcommon m ho hk l hlm hlo hpow hres hcard helarge hsum he

end OMA.R_oeis_a228947_R1_H3_R3
