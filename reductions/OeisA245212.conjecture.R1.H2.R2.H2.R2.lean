import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2

-- Reduction OeisA245212.conjecture.R1.H2.R2.H2.R2 of step OeisA245212.conjecture.R1.H2.R2.H2
-- Credit: @kumagi

/-!
# Explicit height on fixed prime supports

This formalizes the fixed-support argument in Yi Yu, 3 December 2026,
https://zenodo.org/records/24770356 . Here the search has a uniform
integer bound with one iteration per prime. The local estimates and
product comparisons are carried out without division.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R2


open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open private OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_function
  OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul
  OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power
  OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted_gt
  OMA.R_OeisA245212_conjecture_R1_H2_R2.geom2
  OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted2
  from OMAReductions.R_OeisA245212_conjecture_R1_H2_R2

lemma sigma_le (b : ℕ) : σ 1 b ≤ b*b.divisors.card := by
  rw [sigma_one_apply]
  calc
    _ ≤ ∑ _d ∈ b.divisors, b := sum_le_sum fun _ hd => Nat.divisor_le hd
    _ = _ := by simp [mul_comm]

lemma sigma_lt {b : ℕ} (hb : 1 < b) : σ 1 b < b*b.divisors.card := by
  rw [sigma_one_apply]
  calc
    _ < ∑ _d ∈ b.divisors, b := sum_lt_sum (fun _ hd => Nat.divisor_le hd)
      ⟨1,Nat.one_mem_divisors.mpr (by omega),hb⟩
    _ = _ := by simp [mul_comm]

lemma sigma_pos {b : ℕ} (hb : 0 < b) : 0 < σ 1 b := by
  rw [sigma_one_apply]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨b,Nat.mem_divisors_self b hb.ne',hb⟩

lemma moment_bounds {b : ℕ} (hb : 0 < b) :
    0 < (∑ d ∈ b.divisors, d*d.divisors.card) ∧
      (∑ d ∈ b.divisors, d*d.divisors.card) ≤ b^3 := by
  constructor
  · exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hb.ne',by simp⟩
  calc
    _ ≤ ∑ _d ∈ b.divisors, b*b := sum_le_sum fun d hd =>
      Nat.mul_le_mul (Nat.divisor_le hd) ((Nat.card_divisors_le_self d).trans (Nat.divisor_le hd))
    _ = b.divisors.card*(b*b) := by simp
    _ ≤ b*(b*b) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self b)
    _ = _ := by ring

lemma local_bounds {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e) < 2*p^e ∧
    (p-1)*(∑ d ∈ (p^e).divisors, d*d.divisors.card) + σ 1 (p^e) =
      p*(p^e*(p^e).divisors.card) := by
  rw [OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power p e hp, sigma_one_apply_prime_pow hp, Nat.divisors_prime_pow hp,
    card_map, card_range]
  have hp2 := hp.two_le
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [sum_range_succ _ (e+1), sum_range_succ _ (e+1)]
    constructor
    · have := (ih.1.trans_le (Nat.mul_le_mul_right (p^e) hp2))
      rw [pow_succ']
      omega
    have hprod : (p-1)*p^(e+1)*(e+1+1) + p^(e+1)*(e+1+1) =
        p*p^(e+1)*(e+1+1) := by
      have : p-1+1=p := by omega
      nlinarith only [congrArg (fun t : ℕ => t*p^(e+1)*(e+1+1)) this]
    rw [Nat.mul_add (p-1)]
    have h := ih.2
    rw [pow_succ' p e] at hprod ⊢
    linarith only [h,hprod]

/-- A singleton limiting equality cannot occur at an odd prime. -/
lemma no_resonance {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (hc : p.Coprime b)
    (he : p * σ 1 b = 2 * (b * b.divisors.card)) : p = 2 ∧ b = 1 := by
  by_cases h : p = 2
  · subst p
    refine ⟨rfl,?_⟩
    by_contra hne
    have := sigma_lt (show 1 < b by omega)
    omega
  have hdiv : p ∣ b.divisors.card := by
    have h2 := (Nat.coprime_primes hp Nat.prime_two).mpr h
    exact hc.dvd_of_dvd_mul_left (h2.dvd_of_dvd_mul_left ⟨_,he.symm⟩)
  rw [Nat.card_divisors hb.ne'] at hdiv
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨e,r,hqr,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' q prime.ne_one
  have cop := prime.coprime_iff_not_dvd.mpr hqr
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro hz; simp [hz] at eqn; omega)
  have heq : b.factorization q = e := by
    rw [eqn,Nat.factorization_mul (pow_ne_zero _ prime.ne_zero) hr.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hqr,add_zero,
      Nat.Prime.factorization_pow prime]
    simp
  rw [heq] at hpq
  have hpe := Nat.le_of_dvd (by omega) hpq
  rw [eqn,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
    (cop.pow_left e).card_divisors_mul,Nat.divisors_prime_pow prime,card_map,card_range] at he
  have hlt : σ 1 (q^e)*σ 1 r < 2*q^e*(r*r.divisors.card) :=
    (Nat.mul_lt_mul_of_pos_right (local_bounds prime e).1 (sigma_pos hr)).trans_le
      (Nat.mul_le_mul_left _ (sigma_le r))
  have hk := Nat.mul_lt_mul_of_pos_left hlt hp.pos
  have hs := Nat.mul_le_mul_right (2*q^e*(r*r.divisors.card)) hpe
  nlinarith only [hk,hs,he]

/-- A product estimate for the combined deficit, linear in the
number of factors rather than exponential. -/
lemma deficit {s : Finset ℕ} (X U : ℕ → ℕ) (L : ℕ)
    (hle : ∀ p ∈ s, U p ≤ X p)
    (h : ∀ p ∈ s, L*X p ≤ L*U p + 2*X p) :
    L * s.prod X ≤ L * s.prod U + 2*s.card*s.prod X := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs := ih (fun i hi => hle i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi))
    have a := Nat.mul_le_mul_left (U p) hs
    have b := Nat.mul_le_mul_right (s.prod X) (h p (mem_insert_self ..))
    have c := Nat.mul_le_mul_right (2*s.card*s.prod X) (hle p (mem_insert_self ..))
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp]
    linarith only [a,b,c]

lemma small_product {s : Finset ℕ} (hs : s.Nonempty) (Y T : ℕ → ℕ) (L : ℕ)
    (hle : ∀ p ∈ s, Y p ≤ T p)
    (h : ∀ p ∈ s, L*Y p ≤ 2*T p) :
    L*s.prod Y ≤ 2*s.prod T := by
  obtain ⟨p,hp⟩ := hs
  rw [← mul_prod_erase _ _ hp,← mul_prod_erase s T hp,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul (h p hp)
    (prod_le_prod (fun i _ => Nat.zero_le _) (fun i hi => hle i (mem_of_mem_erase hi)))

/-- Integer form of the branching argument. The limiting main term
is K times the product of primes. The target is B. -/
lemma branch {s : Finset ℕ} (hs : s.Nonempty)
    (U Y T : ℕ → ℕ) (B K V L : ℕ)
    (hK : 0 < K) (hp : ∀ p ∈ s, 1 ≤ p)
    (hy : ∀ p ∈ s, 0 < Y p) (ht : ∀ p ∈ s, 0 < T p)
    (hyt : ∀ p ∈ s, Y p ≤ T p) (hid : ∀ p ∈ s, U p + Y p = p*T p)
    (hsmall : ∀ p ∈ s, L*Y p ≤ 2*T p)
    (hL : 2*V < L) (hL' : 2*s.card*K*(∏ p ∈ s, p) < L)
    (eqn : B*s.prod T = K*s.prod U + V*s.prod Y) :
    ∃ p ∈ s, s = {p} ∧ B = K*p ∧ K = V := by
  let X := fun p => p*T p
  have hmx : ∀ p ∈ s, U p ≤ X p := fun p h => by unfold X; rw [← hid p h]; omega
  have htx : ∀ p ∈ s, T p ≤ X p := fun p h => Nat.le_mul_of_pos_left _ (hp p h)
  have hprod : s.prod X = (∏ p ∈ s, p)*s.prod T := prod_mul_distrib
  have hpos : 0 < s.prod T := prod_pos ht
  have hu : s.prod U ≤ s.prod X := prod_le_prod (fun _ _ => Nat.zero_le _) hmx
  rcases lt_trichotomy B (K*(∏ p ∈ s, p)) with hl|he|hg
  · have hdef := deficit X U L hmx (by
      intro p h
      have h1 : L*Y p ≤ 2*X p := (hsmall p h).trans (Nat.mul_le_mul_left _ (htx p h))
      rw [show X p = U p + Y p from (hid p h).symm,Nat.mul_add] at h1 ⊢
      omega)
    rw [hprod] at hdef
    have ha := Nat.mul_le_mul_left K hdef
    have hb := Nat.mul_le_mul_right (L*s.prod T) (Nat.succ_le_of_lt hl)
    have hc := Nat.mul_lt_mul_of_pos_right hL' hpos
    have hd := Nat.mul_le_mul_left L (show K*s.prod U ≤ B*s.prod T by omega)
    exfalso
    linarith only [ha,hb,hc,hd]
  · have hbal : K*s.prod X = K*s.prod U + V*s.prod Y := by rw [hprod,← mul_assoc,← he,eqn]
    obtain ⟨p,hp'⟩ := hs
    rw [← mul_prod_erase s X hp',← mul_prod_erase s U hp',
      ← mul_prod_erase s Y hp',show X p = U p + Y p from (hid p hp').symm] at hbal
    have hsub : (s.erase p).prod U ≤ (s.erase p).prod X :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => hmx i (mem_of_mem_erase hi))
    have hk : K*(s.erase p).prod X = V*(s.erase p).prod Y ∨
        K*(s.erase p).prod X < V*(s.erase p).prod Y := by
      apply eq_or_lt_of_le
      apply Nat.le_of_mul_le_mul_left _ (hy p hp')
      linarith only [hbal,Nat.mul_le_mul_left (K*U p) hsub]
    by_cases hne : (s.erase p).Nonempty
    · have hyt' := small_product hne Y T L (fun i hi => hyt i (mem_of_mem_erase hi))
        (fun i hi => hsmall i (mem_of_mem_erase hi))
      have htx' : (s.erase p).prod T ≤ (s.erase p).prod X :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => htx i (mem_of_mem_erase hi))
      have ha := htx'.trans ((Nat.le_mul_of_pos_left _ hK).trans (le_of_eq_or_lt hk))
      have hb := Nat.mul_le_mul_left L ha
      have hc := Nat.mul_le_mul_left V hyt'
      have hd := Nat.mul_lt_mul_of_pos_right hL
        (show 0 < (s.erase p).prod T from prod_pos fun i hi => ht i (mem_of_mem_erase hi))
      exfalso
      linarith only [hb,hc,hd]
    have hzero := not_nonempty_iff_eq_empty.mp hne
    have hsingle : s = {p} := by rw [← insert_erase hp',hzero]; rfl
    refine ⟨p,hp',hsingle,by simpa [hsingle] using he,?_⟩
    rw [hzero] at hbal
    simp only [prod_empty,mul_one] at hbal
    apply Nat.eq_of_mul_eq_mul_right (hy p hp')
    linarith only [hbal]
  have h1 := small_product hs Y T L hyt hsmall
  rw [hprod] at hu
  have ha := Nat.mul_le_mul_left K hu
  have hb := Nat.mul_le_mul_right (s.prod T) (Nat.succ_le_of_lt hg)
  have h2 : s.prod T ≤ V*s.prod Y := by linarith only [ha,hb,eqn]
  exfalso
  linarith only [Nat.mul_le_mul_left L h2, Nat.mul_le_mul_left V h1,
    Nat.mul_lt_mul_of_pos_right hL hpos]

/-- At every nonempty stage some exponent is bounded in terms of
the already chosen part b and the size and product of the remaining
support. This also covers the case where the limiting coefficient
is exactly the target. -/
lemma bounded_choice {n b : ℕ} {s : Finset ℕ} (e : ℕ → ℕ)
    (hb : 0 < b) (hs : s.Nonempty) (hp : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, Nat.Coprime p b) (hn : n = b * ∏ p ∈ s, p^(e p))
    (hnp : ∀ j : ℕ, n ≠ 2^j)
    (he : (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card) :
    ∃ p ∈ s, e p ≤ 2*s.card*(∏ q ∈ s, q)*b^3 := by
  obtain ⟨F,hF,hval⟩ := OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_function
  let f := fun p => p^(e p)
  let T := fun p => f p * (f p).divisors.card
  let U := fun p => (p-1)*F (f p)
  let Y := fun p => σ 1 (f p)
  let W := ∏ p ∈ s, (p-1)
  let P := ∏ p ∈ s, p
  let L := 2*s.card*P*b^3 + 1
  have hcp : b.Coprime (s.prod f) := Nat.coprime_prod_right_iff.mpr
    fun p h => (hc p h).symm.pow_right _
  have hpair : (s : Set ℕ).Pairwise (Function.onFun Nat.Coprime f) := by
    intro p h q h' hn'
    exact ((Nat.coprime_primes (hp p h) (hp q h')).mpr hn').pow _ _
  have hta : n*n.divisors.card = (b*b.divisors.card)*s.prod T := by
    have h := (isMultiplicative_id.pmul (isMultiplicative_sigma (k := 0))).map_prod f s hpair
    simp only [pmul_apply,id_apply,sigma_zero_apply] at h
    change n = b*s.prod f at hn
    rw [hn,hcp.card_divisors_mul]
    change (s.prod f)*(s.prod f).divisors.card = s.prod T at h
    rw [← h]
    ring
  have hfu : s.prod U = W * ∏ p ∈ s, F (f p) := prod_mul_distrib
  have eqn : (2*(b*b.divisors.card)*W)*s.prod T =
      F b*s.prod U + (W*σ 1 b)*s.prod Y := by
    have hfn : F n = F b * ∏ p ∈ s, F (f p) := by
      rw [hn,hF.map_mul_of_coprime hcp,hF.map_prod f s hpair]
    have hsn : σ 1 n = σ 1 b * s.prod Y := by
      rw [hn,isMultiplicative_sigma.map_mul_of_coprime hcp,isMultiplicative_sigma.map_prod f s hpair]
    rw [← hval n,hfn,hsn,mul_assoc 2,hta] at he
    rw [hfu]
    linear_combination W*he.symm
  have hfb : 0 < F b ∧ F b ≤ b^3 := by rw [hval]; exact moment_bounds hb
  have hsb : σ 1 b ≤ b^3 := by
    apply (sigma_le b).trans
    apply (Nat.mul_le_mul_left _ (Nat.card_divisors_le_self b)).trans
    rw [← sq]
    exact Nat.pow_le_pow_right hb (by decide)
  have hpw : W ≤ P := prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.sub_le _ _
  have hL : 2*(W * σ 1 b) < L := by
    have h := Nat.mul_le_mul hpw hsb
    have h' := Nat.le_mul_of_pos_left (P*b^3) (card_pos.mpr hs)
    unfold L
    rw [mul_assoc,mul_assoc]
    omega
  have hL' : 2*s.card*F b*(∏ p ∈ s, p) < L := by
    have h := Nat.mul_le_mul_left (2*s.card*P) hfb.2
    change 2*s.card*F b*P < 2*s.card*P*b^3 + 1
    nlinarith only [h]
  have hy : ∀ p ∈ s, 0 < Y p := fun p h => sigma_pos (pow_pos (hp p h).pos _)
  have hyt : ∀ p ∈ s, Y p ≤ T p := fun p _ => sigma_le _
  have hid : ∀ p ∈ s, U p + Y p = p*T p := by
    intro p h
    unfold U Y T f
    rw [hval]
    exact (local_bounds (hp p h) _).2
  by_contra! hlarge
  have hsmall : ∀ p ∈ s, L*Y p ≤ 2*T p := by
    intro p h
    have hl : L ≤ e p + 1 := (Nat.succ_le_of_lt (hlarge p h)).trans (Nat.le_succ _)
    have hu : Y p ≤ 2*f p := (local_bounds (hp p h) (e p)).1.le
    apply (Nat.mul_le_mul hl hu).trans
    unfold T f
    rw [Nat.divisors_prime_pow (hp p h),card_map,card_range]
    exact le_of_eq (by ring)
  obtain ⟨p,hpm,honly,heq,hfv⟩ := branch hs U Y T _ _ _ L hfb.1
    (fun p h => (hp p h).pos) hy (fun p h => (hy p h).trans_le (hyt p h))
    hyt hid hsmall hL hL' eqn
  have hw : 0 < W := prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).one_lt
  have hr : p*σ 1 b = 2*(b*b.divisors.card) := by
    apply Nat.eq_of_mul_eq_mul_left hw
    linarith only [heq,congrArg (fun a : ℕ => a*p) hfv]
  obtain ⟨hp2,hb1⟩ := no_resonance hb (hp p hpm) (hc p hpm) hr
  exact hnp (e 2) (by rw [hn,honly,prod_singleton,hp2,hb1,one_mul])

lemma height_aux {n b P r : ℕ} (hP : 0 < P) (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : s.card ≤ r) (hprod : (∏ p ∈ s, p) ≤ P)
    (hb : 0 < b) (hp : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, Nat.Coprime p b) (hn : n = b * ∏ p ∈ s, p^(e p))
    (hnp : ∀ j : ℕ, n ≠ 2^j)
    (he : (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card) :
    n ≤ (fun t : ℕ => t*P^(2*r*P*t^3))^[s.card] b := by
  let step := fun t : ℕ => t*P^(2*r*P*t^3)
  have hmono : Monotone step := fun i j hij =>
    Nat.mul_le_mul hij (Nat.pow_le_pow_right hP (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij 3)))
  induction s using Finset.strongInductionOn generalizing b
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simp at hn
      simp [hn]
    obtain ⟨p,hpm,he'⟩ := bounded_choice e hb h hp hc hn hnp he
    have hr := hp p hpm
    have hrest : (∏ q ∈ s.erase p, q) ≤ ∏ q ∈ s, q :=
      prod_le_prod_of_subset_of_one_le (erase_subset _ _) (fun _ _ => Nat.zero_le _)
        (fun q hq _ => (hp q hq).pos)
    have hbase : p ≤ P := by
      apply le_trans _ hprod
      rw [← mul_prod_erase s (fun t => t) hpm]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun q hq => (hp q (mem_of_mem_erase hq)).pos)
    have bound : b*p^(e p) ≤ step b := by
      apply Nat.mul_le_mul_left
      apply (Nat.pow_le_pow_left hbase _).trans
      exact Nat.pow_le_pow_right hP (he'.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hprod)))
    have hcop : ∀ q ∈ s.erase p, Nat.Coprime q (b*p^(e p)) := by
      intro q hq
      obtain ⟨hne,hm⟩ := mem_erase.mp hq
      exact (hc q hm).mul_right (((Nat.coprime_primes (hp q hm) hr).mpr hne).pow_right _)
    have hnext : n = b*p^(e p)*(∏ q ∈ s.erase p, q^e q) := by
      rw [hn,← mul_prod_erase s (fun q => q^e q) hpm,mul_assoc]
    have hrec := ih (s.erase p) (erase_ssubset hpm) ((card_le_card (erase_subset _ _)).trans hs)
      (hrest.trans hprod) (Nat.mul_pos hb (pow_pos hr.pos _))
      (fun q hq => hp q (mem_of_mem_erase hq)) hcop hnext
    change n ≤ step^[s.card] b
    rw [← card_erase_add_one hpm,Function.iterate_succ_apply]
    exact hrec.trans ((hmono.iterate _) bound)

/-- A uniform height bound from the radical and number of prime
divisors only. No exponents are used in the bound. -/
lemma fixed_support {n : ℕ} (hn : 0 < n) (hnp : ∀ j : ℕ, n ≠ 2^j)
    (he : (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card) :
    let P := ∏ p ∈ n.primeFactors, p
    let r := n.primeFactors.card
    n ≤ (fun t : ℕ => t*P^(2*r*P*t^3))^[r] 1 := by
  exact height_aux (prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos)
    n.primeFactors n.factorization le_rfl le_rfl (by decide : 0 < 1)
    (fun _ => Nat.prime_of_mem_primeFactors) (fun p _ => Nat.coprime_one_right _)
    (by rw [one_mul]; exact Nat.prod_primeFactors_pow_factorization hn.ne') hnp he

/-- The remaining test with at most one odd prime of multiplicity
one. For a given support both the interval and the tests are finite. -/
def H1 : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → 2 ∈ s →
  let P := ∏ p ∈ s, p
  let r := s.card
  let M := (fun t : ℕ => t*P^(2*r*P*t^3))^[r] 1
  ∀ n ∈ Icc 1 M, n.primeFactors = s → (∀ j : ℕ, n ≠ 2^j) →
    (s.filter fun p => p ≠ 2 ∧ n.factorization p = 1).card ≤ 1 →
    (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n ≠ 2*n*n.divisors.card

/-- For two distinct odd primes of multiplicity one, only the smaller
divisors of one explicit integer have to be tested at a given cofactor b.
Both primes are recovered by division. -/
def H2 : Prop := ∀ b : ℕ, 0 < b → Even b →
  let T := b*b.divisors.card
  let F := ∑ d ∈ b.divisors, d*d.divisors.card
  let S := σ 1 b
  let L := 8*T - (4*F+S)
  let B := 2*F+S
  let D := B^2 + L*(F+S)
  0 < L → ∀ u ∈ D.divisors, u^2 < D →
    let v := D/u
    let p := (u+B)/L
    let q := (v+B)/L
    L ∣ u+B → L ∣ v+B → p.Coprime b → q.Coprime b →
      ¬ (p.Prime ∧ q.Prime)

/-- Complete the product and locate its smaller factor. -/
lemma factor_pair {p q T F S : ℕ} (hp : 0 < p) (hpq : p < q)
    (hS : 0 < S)
    (he : F*(2*p+1)*(2*q+1) + S*(p+1)*(q+1) = 8*T*p*q) :
    let L := 8*T-(4*F+S)
    let B := 2*F+S
    let D := B^2 + L*(F+S)
    0 < L ∧ ∃ u ∈ D.divisors, u^2 < D ∧ u+B=L*p ∧ D/u+B=L*q := by
  let L := 8*T-(4*F+S)
  let B := 2*F+S
  let D := B^2 + L*(F+S)
  have hB : 0 < B := by unfold B; omega
  have hD : 0 < D := by unfold D; positivity
  have hlt : 4*F+S < 8*T := by
    by_contra! h
    have hl := Nat.mul_le_mul_right (p*q) h
    have h0 : 0 < (2*F+S)*(p+q) := by positivity
    linarith only [hl,he,h0,hS,Nat.zero_le F]
  have hL : 0 < L := Nat.sub_pos_of_lt hlt
  have hc : L+(4*F+S) = 8*T := Nat.sub_add_cancel hlt.le
  have balance : L*p*q = B*(p+q)+(F+S) := by
    unfold B
    linarith only [he,congrArg (fun a => a*p*q) hc]
  have hpl : B < L*p := by
    by_contra! h
    have hh := Nat.mul_le_mul_right q h
    linarith only [hh,balance,Nat.zero_le (B*p),Nat.zero_le F,hS]
  have hmul := Nat.mul_lt_mul_of_pos_left hpq hL
  let u := L*p-B
  let v := L*q-B
  have hu : u+B = L*p := Nat.sub_add_cancel hpl.le
  have hv : v+B = L*q := Nat.sub_add_cancel (hpl.trans hmul).le
  have hu0 : 0 < u := by omega
  have huv : u < v := by omega
  have heq : D = u*v := by
    have eq : (u+B)*(v+B) = L*B*(p+q)+L*(F+S) := by
      rw [hu,hv]
      linear_combination L*balance
    have aux : u+v+B+B = L*(p+q) := by rw [mul_add]; omega
    unfold D
    linarith only [eq,congrArg (fun a => B*a) aux]
  exact ⟨hL,u,Nat.mem_divisors.mpr ⟨⟨v,heq⟩,hD.ne'⟩,
    by change u^2 < D; rw [heq,sq]; exact Nat.mul_lt_mul_of_pos_left huv hu0,
    hu,by change D/u+B=L*q; rw [heq,Nat.mul_div_cancel_left _ hu0]; exact hv⟩

lemma prime_moment {p : ℕ} (hp : p.Prime) :
    (∑ d ∈ p.divisors, d*d.divisors.card) = 2*p+1 ∧ σ 1 p = p+1 ∧ p.divisors.card = 2 := by
  have hf := OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power p 1 hp
  have hs := sigma_one_apply_prime_pow (i := 1) hp
  have ht := Nat.divisors_prime_pow hp 1
  rw [pow_one] at hf hs ht
  refine ⟨?_,?_,by rw [ht,card_map,card_range]⟩
  · rw [hf]
    simp [sum_range_succ]
    ring
  rw [hs]
  simp [sum_range_succ,add_comm]

lemma remove_two (h : H2) {n p q b : ℕ} (hb : 0 < b) (heven : Even b)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hc : p.Coprime b) (hc' : q.Coprime b) (hn : n = b*p*q)
    (he : (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card) : False := by
  let F := ∑ d ∈ b.divisors, d*d.divisors.card
  let S := σ 1 b
  let T := b*b.divisors.card
  let B := 2*F+S
  let L := 8*T-(4*F+S)
  let D := B^2+L*(F+S)
  have hcq := hc'.symm.mul_left ((Nat.coprime_primes hp hq).mpr hpq.ne)
  obtain ⟨fp,sp,tp⟩ := prime_moment hp
  obtain ⟨fq,sq',tq⟩ := prime_moment hq
  rw [hn,OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul _ _ hcq,
    OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul _ _ hc.symm,
    isMultiplicative_sigma.map_mul_of_coprime hcq,isMultiplicative_sigma.map_mul_of_coprime hc.symm,
    hcq.card_divisors_mul,hc.symm.card_divisors_mul,fp,fq,sp,sq',tp,tq] at he
  have eq : F*(2*p+1)*(2*q+1)+S*(p+1)*(q+1)=8*T*p*q := by
    rw [show 8*T*p*q = 2*(b*p*q)*(b.divisors.card*2*2) by unfold T; ring]
    exact he
  obtain ⟨hl,u,hu,hu',hup,hvq⟩ := factor_pair hp.pos hpq (sigma_pos hb) eq
  have ht := h b hb heven hl u hu hu'
  change L ∣ u+B → L ∣ D/u+B → ((u+B)/L).Coprime b → ((D/u+B)/L).Coprime b →
    ¬ (((u+B)/L).Prime ∧ ((D/u+B)/L).Prime) at ht
  change u+B=L*p at hup
  change D/u+B=L*q at hvq
  rw [hup,hvq,Nat.mul_div_cancel_left _ hl,Nat.mul_div_cancel_left _ hl] at ht
  exact ht (dvd_mul_right _ _) (dvd_mul_right _ _) hc hc' ⟨hp,hq⟩

lemma resolve (few : H1) (pairs : H2) {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hnp : ∀ j : ℕ, n ≠ 2^j)
    (he : (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2*n*n.divisors.card) :
    False := by
  let s := n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p = 1
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,heven.two_dvd,hn.ne'⟩
  by_cases h : s.card ≤ 1
  · exact few n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) two n
      (mem_Icc.mpr ⟨hn,fixed_support hn hnp he⟩) rfl hnp h he
  have ordered : ∃ p ∈ s, ∃ q ∈ s, p < q := by
    obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (by omega : 1 < s.card)
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ⟨p,hp,q,hq,hl⟩
    exact ⟨q,hq,p,hp,hl⟩
  obtain ⟨p,hp,q,hq,hlt⟩ := ordered
  obtain ⟨hpn,hne,hep⟩ := mem_filter.mp hp
  obtain ⟨hqn,hne',heq⟩ := mem_filter.mp hq
  have pp := Nat.prime_of_mem_primeFactors hpn
  have pq := Nat.prime_of_mem_primeFactors hqn
  have cop := (Nat.coprime_primes pp pq).mpr hlt.ne
  obtain ⟨b,hb⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpn)
    (Nat.dvd_of_mem_primeFactors hqn)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hb; omega)
  have h2 := ((Nat.coprime_primes Nat.prime_two pp).mpr hne.symm).mul_right
    ((Nat.coprime_primes Nat.prime_two pq).mpr hne'.symm)
  have ev : Even b := even_iff_two_dvd.mpr (h2.dvd_of_dvd_mul_left
    (by rw [← hb]; exact heven.two_dvd))
  have hcop : p.Coprime b := pp.coprime_iff_not_dvd.mpr fun hpb => by
    obtain ⟨i,hi⟩ := hpb
    have hd : p^2 ∣ n := ⟨q*i, by rw [hb,hi]; ring⟩
    have := (pp.pow_dvd_iff_le_factorization hn.ne').mp hd
    omega
  have hcop' : q.Coprime b := pq.coprime_iff_not_dvd.mpr fun hqb => by
    obtain ⟨i,hi⟩ := hqb
    have hd : q^2 ∣ n := ⟨p*i, by rw [hb,hi]; ring⟩
    have := (pq.pow_dvd_iff_le_factorization hn.ne').mp hd
    omega
  exact remove_two pairs hb0 ev pp pq hlt hcop hcop' (by rw [hb]; ring) he

/-- Recover the original divisor identity from the quotient in the
assigned step. The floor condition justifies natural subtraction. -/
lemma recover {m k : ℕ} (ho : Odd m) (hm : 1 < m)
    (hk : k = (m*m.divisors.card-σ 1 m) /
      ((∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card))
    (h : let x := m*m.divisors.card-σ 1 m
         let y := (∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card
         2^(k+1)*(x-k*y) = x+y) :
    (∑ d ∈ (2^k*m).divisors, d*d.divisors.card)+σ 1 (2^k*m) =
      2*(2^k*m)*(2^k*m).divisors.card := by
  let A := m*m.divisors.card
  let F := ∑ d ∈ m.divisors, d*d.divisors.card
  let S := σ 1 m
  let x := A-S
  let y := F-A
  have hx : x+S=A := Nat.sub_add_cancel (sigma_le _)
  have hy : y+A=F := Nat.sub_add_cancel (OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted_gt m hm).le
  have hky : k*y ≤ x := by change k=x/y at hk; rw [hk]; exact Nat.div_mul_le_self _ _
  change 2^(k+1)*(x-k*y)=x+y at h
  have hbal := congrArg (fun t : ℕ => 2^(k+1)*t) (Nat.sub_add_cancel hky)
  rw [mul_add,h] at hbal
  have hc := (Nat.coprime_two_left.mpr ho).pow_left k
  have hcard : ((2:ℕ)^k).divisors.card = k+1 := by
    rw [Nat.divisors_prime_pow Nat.prime_two,card_map,card_range]
  rw [OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul _ _ hc,
    OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power 2 k Nat.prime_two,
    OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted2,
    isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow Nat.prime_two,
    hc.card_divisors_mul,hcard]
  have geo := OMA.R_OeisA245212_conjecture_R1_H2_R2.geom2 k
  have rhs : 2*(2^k*m)*((k+1)*m.divisors.card) = 2^(k+1)*(k+1)*A := by
    unfold A
    rw [pow_succ]
    ring
  rw [rhs]
  change (k*2^(k+1)+1)*F + (∑ j ∈ range (k+1), 2^j)*S = _
  rw [← hy,← hx]
  linarith only [hbal,congrArg (fun t : ℕ => t*S) geo]

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2.H2 := by
  intro few pairs m ho hm _
  let x := m*m.divisors.card-σ 1 m
  let y := (∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card
  let k := x/y
  change 1 ≤ k → 2^(k+1)*(x-k*y) ≠ x+y
  intro hk h
  have hnp : ∀ j : ℕ, 2^k*m ≠ 2^j := by
    intro j he
    have hd : m ∣ 2^j := ⟨2^k, by rw [← he,mul_comm]⟩
    have hc := (Nat.coprime_two_right.mpr ho).pow_right j
    exact hm.ne' (hc.eq_one_of_dvd hd)
  have heven : Even (2^k*m) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  exact resolve few pairs (by positivity) heven hnp (recover ho hm rfl h)

end OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R2
