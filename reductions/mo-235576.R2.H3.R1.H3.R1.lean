import OMAReductions.R_mo_235576_R2_H3_R1

-- Reduction mo-235576.R2.H3.R1.H3.R1 of step mo-235576.R2.H3.R1.H3
-- Credit: @Qwert-ly
-- The isolated square forces (q+1)*n^2 = q*sigma(n^2)+1. Recover q
-- from the prime divisors alone. In two cases recover at least half
-- the complete components, rounded down, by modular inversion. In the
-- remaining case recover every exponent from the support by a product
-- comparison that is also valid after deleting a component.
-- For four distinct prime factors the certificates exclude
-- q = 3, 5, 7 for every choice of positive exponents.
-- For five at q = 3 they force 5 to be the smallest prime.
-- If both complementary blocks have integral quotients, one of
-- them already solves the equation with the same q. For the least
-- possible n with at least four primes, that block comprises the
-- first three complete prime powers. All other splits satisfy a
-- quantitative bound on the two deficits. Linearization modulo
-- common divisors of pairwise products also gives a parity test.
-- In the comparable case each component square is at most (k*N)^(2^k).
-- For the two-prime argument and the height bound, compare
-- I. A. N. Shnoudi, On the Almost Perfect Number Conjecture,
-- Theorems 6.1, 6.2 and 11.8A, https://doi.org/10.5281/zenodo.23674490.

namespace OMA.R_mo_235576_R2_H3_R1_H3_R1

open ArithmeticFunction

-- For odd k, c consists of one more complete component than the
-- omitted factor. The inverse recovers X = N*y^2, and its top r primes
-- by value recover W = y^2 because every prime of y exceeds N.
def H1 : Prop :=
  ∀ c : ℕ, 1 < c → 3 ≤ c.primeFactors.card →
    let S := sigma 1 (c^2)
    let X := ZMod.val (((c : ZMod S)^2)⁻¹)
    let r := c.primeFactors.card - 1
    let P := X.primeFactors.filter (fun p => (X.primeFactors.filter (p < ·)).card < r)
    let W := ∏ p ∈ P, p ^ X.factorization p
    let N := X / W
    let n := W.sqrt*c
    let k := c.primeFactors.card + r
    4 ≤ N → (N-1).Prime → N < c.minFac → N < W.minFac →
    W.primeFactors.card = r → IsSquare W → Nat.Coprime W c →
    (∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤ (k*N)^(2^k)) →
    ((N-1) ∣ n-1 ∨ (N-1) ∣ n+1) →
    (let R := ∏ p ∈ n.primeFactors, p
     let F := ∏ p ∈ n.primeFactors, (p-1)
     let D := (N-1)*R-N*F
     N-1 = R/(R-F) ∧ 0 < D ∧ (n.minFac+1)*D < R-F ∧
       ∃ p ∈ n.primeFactors, ((p^n.factorization p)^2+p)*D < R) →
    (let E := OMA.S_mo_235576.properSigmaSq
     ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      ((N-1)*E x+(y^2-1).gcd (E y)+1 ≤ x^2 ∧
        ¬ (E x ∣ x^2-1 ∧ E y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ N*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ N*y^2 < x.minFac)) →
    (let w := fun p => OMA.S_mo_235576.properSigmaSq (p^n.factorization p)
     ∀ d : ℕ, (∀ p ∈ n.primeFactors, ∀ t ∈ n.primeFactors, p ≠ t → d ∣ w p*w t) →
       d ∣ ∑ p ∈ n.primeFactors, (p-N)*w p) →
    (let v := fun p => padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)
     ∀ m, (∀ p ∈ n.primeFactors, m ≤ v p) →
       Even (n.primeFactors.filter (fun p => v p = m)).card) →
    k*(2*(k*(N-1))+k+1) < 2*(∑ p ∈ n.primeFactors, p) →
    4*(N-1)+(k-1)^2+3 < (n.primeFactors.sup id - n.minFac)^2 →
    ((2*(N-1)+1)*(2*n.minFac-3) < 4*k*(N-1)^2 ∧
      2*k*N^2 < (2*(N-1)+1)*(n.primeFactors.sup id+1)) →
    (k = 5 → N = 4 → n.minFac = 5) →
    N*X < c^2 → k * (X*c^2) ≤ (k*N) ^ ((2^k-k)*2^k) →
    X*c^2 / S ≠ (N-1)*sigma 1 W

-- An equal split where modular inversion recovers the level as well.
def H2 : Prop :=
  ∀ c : ℕ, 1 < c → 2 ≤ c.primeFactors.card →
    let S := sigma 1 (c^2)
    let X := ZMod.val (((c : ZMod S)^2)⁻¹)
    let r := c.primeFactors.card
    let P := X.primeFactors.filter (fun p => (X.primeFactors.filter (p < ·)).card < r)
    let W := ∏ p ∈ P, p ^ X.factorization p
    let N := X / W
    let n := W.sqrt*c
    let k := 2*r
    4 ≤ N → (r = 2 → 12 ≤ N) → (N-1).Prime → N < c.minFac → N < W.minFac →
    W.primeFactors.card = r → IsSquare W → Nat.Coprime W c →
    (∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤ (k*N)^(2^k)) →
    ((N-1) ∣ n-1 ∨ (N-1) ∣ n+1) →
    (let R := ∏ p ∈ n.primeFactors, p
     let F := ∏ p ∈ n.primeFactors, (p-1)
     let D := (N-1)*R-N*F
     N-1 = R/(R-F) ∧ 0 < D ∧ (n.minFac+1)*D < R-F ∧
       ∃ p ∈ n.primeFactors, ((p^n.factorization p)^2+p)*D < R) →
    (let E := OMA.S_mo_235576.properSigmaSq
     ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      ((N-1)*E x+(y^2-1).gcd (E y)+1 ≤ x^2 ∧
        ¬ (E x ∣ x^2-1 ∧ E y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ N*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ N*y^2 < x.minFac)) →
    (let w := fun p => OMA.S_mo_235576.properSigmaSq (p^n.factorization p)
     ∀ d : ℕ, (∀ p ∈ n.primeFactors, ∀ t ∈ n.primeFactors, p ≠ t → d ∣ w p*w t) →
       d ∣ ∑ p ∈ n.primeFactors, (p-N)*w p) →
    (let v := fun p => padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)
     ∀ m, (∀ p ∈ n.primeFactors, m ≤ v p) →
       Even (n.primeFactors.filter (fun p => v p = m)).card) →
    k*(2*(k*(N-1))+k+1) < 2*(∑ p ∈ n.primeFactors, p) →
    4*(N-1)+(k-1)^2+3 < (n.primeFactors.sup id - n.minFac)^2 →
    ((2*(N-1)+1)*(2*n.minFac-3) < 4*k*(N-1)^2 ∧
      2*k*N^2 < (2*(N-1)+1)*(n.primeFactors.sup id+1)) →
    X < c^2 → k * (X*c^2) ≤ (k*N) ^ ((2^k-k)*2^k) →
    X*c^2 / S ≠ (N-1)*sigma 1 W

-- For the remaining even case no exponents are free. P is the radical,
-- F its totient, and D the positive gap between two integer products.
-- Each exponent is the integer logarithm of the same cutoff, with a
-- different base. The last test uses just products of integers.
def H3 : Prop :=
  ∀ s : Finset ℕ, 4 ≤ s.card → Even s.card → (∀ p ∈ s, Nat.Prime p) →
    let k := s.card
    let P := ∏ p ∈ s, p
    let F := ∏ p ∈ s, (p-1)
    let q := P/(P-F)
    let D := q*P-(q+1)*F
    let U := ((q+1)*P-1)/D
    let n := ∏ p ∈ s, p^Nat.log (p^2) U
    q.Prime → 3 ≤ q → (k = 4 → 11 ≤ q) → s = n.primeFactors → q+1 < n.minFac →
    0 < D → (n.minFac+1)*D < P-F →
    (∃ p ∈ s, ((p^n.factorization p)^2+p)*D < P) →
    (∀ p ∈ s, q*P ≤ p*(p^n.factorization p)^2*D) →
    (q ∣ n-1 ∨ q ∣ n+1) →
    (let E := OMA.S_mo_235576.properSigmaSq
     ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      (q*E x+(y^2-1).gcd (E y)+1 ≤ x^2 ∧
        ¬ (E x ∣ x^2-1 ∧ E y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac)) →
    (let w := fun p => OMA.S_mo_235576.properSigmaSq (p^n.factorization p)
     ∀ d : ℕ, (∀ p ∈ s, ∀ t ∈ s, p ≠ t → d ∣ w p*w t) →
       d ∣ ∑ p ∈ s, (p-(q+1))*w p) →
    (let v := fun p => padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)
     ∀ m, (∀ p ∈ s, m ≤ v p) → Even (s.filter (fun p => v p = m)).card) →
    k*(2*(k*q)+k+1) < 2*(∑ p ∈ s, p) →
    4*q+(k-1)^2+3 < (s.sup id - n.minFac)^2 →
    (∀ p ∈ s, ∀ r ∈ s, (p^n.factorization p)^2 ≤ (q+1)*(r^n.factorization r)^2) →
    (∀ p ∈ s, (p^n.factorization p)^2 ≤ (k*(q+1))^(2^k)) →
    2*n.factorization (s.sup id) ≤ k →
    k*((q+1)*n^2) ≤ (k*(q+1))^((2^k-k)*2^k) →
    (q+1)*n^2*F ≠ q*(∏ p ∈ s, (p*(p^n.factorization p)^2-1))+F

-- The set of prime divisors determines the quotient. In fact it
-- determines a positive integer gap that bounds a complete component.
namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- A weighted comparison with the Euler product at infinity. Each
-- individual gap p*X - (p-1)*S is exactly 1.
lemma weight_products (s : Finset ℕ) (a : ℕ → ℕ) (M : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ M ≤ p * properSigmaSq (p^a p)) :
    let P := ∏ p ∈ s, p
    let F := ∏ p ∈ s, (p-1)
    let W := ∏ p ∈ s, (p^a p)^2
    let S := ∏ p ∈ s, sigma 1 ((p^a p)^2)
    W ≤ S ∧ F*S ≤ P*W ∧ (M+1)*P*W ≤ (M*F+P)*S := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    obtain ⟨hpr,hm⟩ := hp p (Finset.mem_insert_self ..)
    obtain ⟨hws,hfw,hw⟩ := ih fun r hr => hp r (Finset.mem_insert_of_mem hr)
    dsimp only
    rw [Finset.prod_insert hps,Finset.prod_insert hps,Finset.prod_insert hps,
      Finset.prod_insert hps]
    let P := ∏ r ∈ s, r
    let F := ∏ r ∈ s, (r-1)
    let W := ∏ r ∈ s, (r^a r)^2
    let S := ∏ r ∈ s, sigma 1 ((r^a r)^2)
    let X := (p^a p)^2
    let T := sigma 1 X
    have hx : X ≤ T := by dsimp [T,X]; rw [parts]; omega
    have ht : (p-1)*T+1 = p*X := sigma_sq_ident hpr
    have hm' : M+1+(p-1)*T ≤ p*T := by
      have he : T = X + properSigmaSq (p^a p) := parts _
      nlinarith only [hm,ht,congrArg (fun z => p*z) he]
    change W ≤ S at hws
    change F*S ≤ P*W at hfw
    change (M+1)*P*W ≤ (M*F+P)*S at hw
    change X*W ≤ T*S ∧ ((p-1)*F)*(T*S) ≤ (p*P)*(X*W) ∧
      (M+1)*(p*P)*(X*W) ≤ (M*((p-1)*F)+p*P)*(T*S)
    refine ⟨Nat.mul_le_mul hx hws,?_,?_⟩
    · have hh := Nat.mul_le_mul (show (p-1)*T ≤ p*X by omega) hfw
      nlinarith only [hh]
    · have h1 := Nat.mul_le_mul_left ((p-1)*T) hw
      have h2 := Nat.mul_le_mul_left ((M+1)*P) hws
      have h3 := Nat.mul_le_mul_right (P*S) hm'
      have h4 := congrArg (fun z => (M+1)*P*W*z) ht
      nlinarith only [h1,h2,h3,h4]

lemma weight_gap {n q M : ℕ} (hn : 1 < n) (ho : Odd q) (hlow : 2 < n.minFac)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hm : ∀ p ∈ n.primeFactors, M ≤ p * properSigmaSq (p^n.factorization p)) :
    let P := ∏ p ∈ n.primeFactors, p
    let F := ∏ p ∈ n.primeFactors, (p-1)
    (q+1)*F < q*P ∧ M*(q*P-(q+1)*F) < P := by
  let P := ∏ p ∈ n.primeFactors, p
  let F := ∏ p ∈ n.primeFactors, (p-1)
  have hnn : n ≠ 0 := by omega
  have hw : (∏ p ∈ n.primeFactors, (p^n.factorization p)^2) = n^2 := by
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hnn]
  have hs : (∏ p ∈ n.primeFactors, sigma 1 ((p^n.factorization p)^2)) = sigma 1 (n^2) := by
    conv_rhs => rw [← hw]
    symm
    apply isMultiplicative_sigma.map_prod
    intro p hp r hr hne
    have hpr := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ hpr)
  have h := weight_products n.primeFactors n.factorization M
    fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,hm p hp⟩
  dsimp only at h
  rw [hw,hs] at h
  obtain ⟨_,h1,h2⟩ := h
  change F * sigma 1 (n^2) ≤ P*n^2 at h1
  change (M+1)*P*n^2 ≤ (M*F+P)*sigma 1 (n^2) at h2
  have hp : 0 < P := Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have hlt : F < P := by
    apply Finset.prod_lt_prod (fun _ h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt)
      (fun p _ => Nat.sub_le p 1)
    have hpp := Nat.minFac_prime hn.ne'
    exact ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨hpp,Nat.minFac_dvd n,hnn⟩,
      by have := hpp.pos; omega⟩
  have hpn : P ≤ n := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hnn]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm'
    obtain ⟨hpr,hd,h0⟩ := Nat.mem_primeFactors.mp hm'
    exact Nat.le_self_pow (hpr.factorization_pos_of_dvd h0 hd).ne' _
  have hf : F < n^2 := (hlt.trans_le hpn).trans_le (Nat.le_self_pow (by decide) _)
  have hpos : (q+1)*F < q*P := by
    by_contra! ht
    have hl : q*P+1 ≤ (q+1)*F ∨ q*P = (q+1)*F := by omega
    rcases hl with hl | hl
    · nlinarith only [Nat.mul_le_mul_right (n^2) hl,Nat.mul_le_mul_left q h1,
        congrArg (fun u => F*u) hb,hf]
    · have hpo : Odd P := by
        apply Finset.prod_induction (fun p : ℕ => p) (fun t : ℕ => Odd t) (fun _ _ ha hb => ha.mul hb)
          (by decide)
        intro p h
        obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
        have := Nat.minFac_le_of_dvd hp.two_le hd
        exact Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
      exact Nat.not_even_iff_odd.mpr (ho.mul hpo) (hl.symm ▸ ho.add_one.mul_right F)
  change (q+1)*F < q*P ∧ M*(q*P-(q+1)*F) < P
  refine ⟨hpos,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := n^2)
  have h3 := congrArg (fun u => M*u*n^2) (Nat.sub_add_cancel hpos.le)
  nlinarith only [Nat.mul_le_mul_left q h2,congrArg (fun u => (M*F+P)*u) hb,h3,hp,
    Nat.zero_le (M*F)]

lemma minimum_weight {p n : ℕ} (hp : p ∈ n.primeFactors) :
    (p^n.factorization p)^2 + p ≤ p * properSigmaSq (p^n.factorization p) := by
  obtain ⟨hpr,hd,h0⟩ := Nat.mem_primeFactors.mp hp
  have h1 := prime_geom hpr (n.factorization p)
  have h2 := Nat.pow_le_pow_left
    (Nat.le_self_pow (hpr.factorization_pos_of_dvd h0 hd).ne' p) 2
  have h3 : p-1+1=p := Nat.sub_add_cancel hpr.one_lt.le
  have he : p+1 ≤ properSigmaSq (p^n.factorization p) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hpr.one_lt)
    nlinarith only [h1,h2,congrArg (fun z => z*p) h3,h3]
  nlinarith only [he,h1,congrArg (fun z => z * properSigmaSq (p^n.factorization p)) h3]

theorem decode_support {n q : ℕ} (hn : 1 < n) (ho : Odd q) (h3 : 3 ≤ q)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    let P := ∏ p ∈ n.primeFactors, p
    let F := ∏ p ∈ n.primeFactors, (p-1)
    let D := q*P-(q+1)*F
    q = P / (P-F) ∧ 0 < D ∧ (n.minFac+1)*D < P-F ∧
      ∃ p ∈ n.primeFactors, ((p^n.factorization p)^2+p)*D < P := by
  let P := ∏ p ∈ n.primeFactors, p
  let F := ∏ p ∈ n.primeFactors, (p-1)
  let D := q*P-(q+1)*F
  have hmin : q < n.minFac := by
    apply least_bound hn
    rw [parts] at hb
    have : 0 < n^2 := by positivity
    nlinarith only [hb,Nat.sub_add_cancel this]
  have hne : n.primeFactors.Nonempty := ⟨n.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hn.ne',Nat.minFac_dvd n,by omega⟩⟩
  obtain ⟨p,hp,hlo⟩ := Finset.exists_min_image n.primeFactors
    (fun p => p * properSigmaSq (p^n.factorization p)) hne
  obtain ⟨hpos,hsmall⟩ := weight_gap hn ho (by omega) hb hlo
  have hd : 0 < D := Nat.sub_pos_of_lt hpos
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_right D (minimum_weight hp)) hsmall
  obtain ⟨hpr,hdiv,h0⟩ := Nat.mem_primeFactors.mp hp
  have hl := Nat.minFac_le_of_dvd hpr.two_le hdiv
  have hW := Nat.pow_le_pow_left
    (hl.trans (Nat.le_self_pow (hpr.factorization_pos_of_dvd h0 hdiv).ne' p)) 2
  have hbnd : (q+1)*(n.minFac+1)*D < P := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right D ?_) hs
    nlinarith only [hW,hl,Nat.mul_le_mul_right (n.minFac+1) (show q+1 ≤ n.minFac from hmin)]
  have hFP : F < P := by
    change (q+1)*F < q*P at hpos
    by_contra! he
    nlinarith only [hpos,Nat.mul_le_mul_left q he,Nat.zero_le F]
  have heq : (q+1)*(P-F) = P+D := by
    have hD : D+(q+1)*F = q*P := Nat.sub_add_cancel hpos.le
    nlinarith only [hD,congrArg (fun z => (q+1)*z) (Nat.sub_add_cancel hFP.le)]
  have hr : (n.minFac+1)*D < P-F := by
    apply Nat.lt_of_mul_lt_mul_left (a := q+1)
    rw [← mul_assoc,heq]
    exact hbnd.trans_le (Nat.le_add_right ..)
  have hd' : D < P-F := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hr
  exact ⟨(Nat.div_eq_of_lt_le (by nlinarith only [heq, hd']) (by omega :
    P < (q+1)*(P-F))).symm,hd,hr,p,hp,hs⟩

end LevelSq

-- Peeling off complete components preserves the general equation
-- B*W = A*S+1. The two estimates below squeeze one exponent.
namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma outer_bound {s : Finset ℕ} {a : ℕ → ℕ} {A B : ℕ}
    (hne : s.Nonempty) (hp : ∀ p ∈ s, Nat.Prime p ∧ 0 < a p)
    (hb : B*(∏ p ∈ s, (p^a p)^2) = A*(∏ p ∈ s, sigma 1 ((p^a p)^2))+1) :
    B * (∏ p ∈ s, (p-1)) ≤ A * (∏ p ∈ s, p) := by
  let F := ∏ p ∈ s, (p-1)
  let P := ∏ p ∈ s, p
  let W := ∏ p ∈ s, (p^a p)^2
  let S := ∏ p ∈ s, sigma 1 ((p^a p)^2)
  have hfs : F*S ≤ P*W :=
    (weight_products s a 0 fun p h => ⟨(hp p h).1,Nat.zero_le _⟩).2.1
  have hw : F < W := by
    have less : ∀ p ∈ s, p-1 < (p^a p)^2 := by
      intro p h
      obtain ⟨hpr,hpa⟩ := hp p h
      exact (Nat.sub_lt hpr.pos (by decide : 0 < 1)).trans_le
        ((Nat.le_self_pow hpa.ne' _).trans (Nat.le_self_pow (by decide) _))
    obtain ⟨t,ht⟩ := hne
    exact Finset.prod_lt_prod (fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt)
      (fun p h => (less p h).le) ⟨t,ht,less t ht⟩
  change B*W = A*S+1 at hb
  change B*F ≤ A*P
  by_contra! h
  have h1 : A*P+1 ≤ B*F := h
  nlinarith only [Nat.mul_le_mul_right W h1,Nat.mul_le_mul_left A hfs,
    congrArg (fun z => F*z) hb,hw]

lemma drop_slot {s : Finset ℕ} {a : ℕ → ℕ} {A B p : ℕ}
    (hp : p ∈ s)
    (hb : B*(∏ r ∈ s, (r^a r)^2) = A*(∏ r ∈ s, sigma 1 ((r^a r)^2))+1) :
    B*(p^a p)^2*(∏ r ∈ s.erase p, (r^a r)^2) =
      A*sigma 1 ((p^a p)^2)*(∏ r ∈ s.erase p, sigma 1 ((r^a r)^2))+1 := by
  rw [mul_assoc B,mul_assoc A,
    Finset.mul_prod_erase s (fun r => (r^a r)^2) hp,
    Finset.mul_prod_erase s (fun r => sigma 1 ((r^a r)^2)) hp]
  exact hb

-- Each pending component has a lower bound, even if it is not minimal.
lemma slot_floor {s : Finset ℕ} {a : ℕ → ℕ} {A B : ℕ} (hk : 2 ≤ s.card)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ 0 < a p)
    (hb : B*(∏ p ∈ s, (p^a p)^2) = A*(∏ p ∈ s, sigma 1 ((p^a p)^2))+1)
    {p : ℕ} (h : p ∈ s) :
    let P := ∏ r ∈ s, r
    let F := ∏ r ∈ s, (r-1)
    A*P ≤ p*(p^a p)^2*(A*P-B*F) := by
  have hrest : (s.erase p).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem h]
    omega
  have hu := outer_bound hrest (fun r hr => hp r (Finset.mem_of_mem_erase hr))
    (drop_slot h hb)
  let P := ∏ r ∈ s.erase p, r
  let F := ∏ r ∈ s.erase p, (r-1)
  let X := (p^a p)^2
  let T := sigma 1 X
  change B*X*F ≤ A*T*P at hu
  have he : (p-1)*T+1=p*X := sigma_sq_ident (hp p h).1
  dsimp only
  rw [← Finset.mul_prod_erase s (fun r => r) h,
    ← Finset.mul_prod_erase s (fun r => r-1) h]
  change A*(p*P) ≤ p*X*(A*(p*P)-B*((p-1)*F))
  have hh : A*(p*P) ≤ A*(p*P)-B*((p-1)*F)+B*((p-1)*F) := by omega
  nlinarith only [Nat.mul_le_mul_left (p*(p-1)) hu, Nat.mul_le_mul_left (p*X) hh,
    congrArg (fun z => A*P*p*z) he]

-- Compare the smallest full power to the same integer gap.
lemma slot_ceiling {s : Finset ℕ} {a : ℕ → ℕ} {A B : ℕ}
    (hp : ∀ p ∈ s, Nat.Prime p ∧ 0 < a p)
    (hb : B*(∏ p ∈ s, (p^a p)^2) = A*(∏ p ∈ s, sigma 1 ((p^a p)^2))+1)
    {p : ℕ} (h : p ∈ s) (hl : ∀ r ∈ s, p^a p ≤ r^a r) :
    let P := ∏ r ∈ s, r
    let F := ∏ r ∈ s, (r-1)
    (p^a p)^2 * (A*P-B*F) < (B-A)*P := by
  let P := ∏ r ∈ s, r
  let F := ∏ r ∈ s, (r-1)
  let W := ∏ r ∈ s, (r^a r)^2
  let S := ∏ r ∈ s, sigma 1 ((r^a r)^2)
  let M := (p^a p)^2
  have hv : ∀ r ∈ s, Nat.Prime r ∧ M ≤ r*properSigmaSq (r^a r) := by
    intro r hr
    obtain ⟨hpr,ha⟩ := hp r hr
    refine ⟨hpr,(Nat.pow_le_pow_left (hl r hr) 2).trans ?_⟩
    have he := prime_geom hpr (a r)
    have h1 : r-1+1=r := Nat.sub_add_cancel hpr.one_lt.le
    have h2 := Nat.pow_le_pow_left (Nat.le_self_pow ha.ne' r) 2
    have hpos : 0 < properSigmaSq (r^a r) := by
      by_contra! h0
      rw [show properSigmaSq (r^a r) = 0 by omega,mul_zero] at he
      nlinarith [hpr.two_le]
    nlinarith only [hpos,he,congrArg (fun z => z*properSigmaSq (r^a r)) h1]
  have hw : (M+1)*P*W ≤ (M*F+P)*S := (weight_products s a M hv).2.2
  have hpf : B*F ≤ A*P := outer_bound ⟨p,h⟩ hp hb
  have hP : 0 < P := Finset.prod_pos fun r hr => (hp r hr).1.pos
  change B*W = A*S+1 at hb
  change M*(A*P-B*F) < (B-A)*P
  apply Nat.lt_of_mul_lt_mul_right (a := W)
  have h1 := congrArg (fun z => M*z*W) (Nat.sub_add_cancel hpf)
  have h2 := Nat.mul_le_mul_right (P*W) (show B ≤ B-A+A by omega)
  nlinarith only [h1,h2,hP,Nat.zero_le (M*F),Nat.mul_le_mul_left A hw,
    congrArg (fun z => (M*F+P)*z) hb]

end LevelSq
namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- The same cutoff works for every component close enough to the minimum.
-- In particular, it recovers the minimum from its base, without guessing
-- its exponent. No ordering on the other components is required.
lemma forced_slot {s : Finset ℕ} {a : ℕ → ℕ} {A B : ℕ}
    (hk : 2 ≤ s.card) (hA : 0 < A) (hB : B ≤ 2*A)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ 0 < a p)
    (hb : B*(∏ p ∈ s, (p^a p)^2) = A*(∏ p ∈ s, sigma 1 ((p^a p)^2))+1)
    {p : ℕ} (h : p ∈ s) (hl : ∀ r ∈ s, (B-A)*(p^a p)^2 ≤ B*(r^a r)^2) :
    let P := ∏ r ∈ s, r
    let F := ∏ r ∈ s, (r-1)
    a p = Nat.log (p^2) ((B*P-1)/(A*P-B*F)) := by
  let P := ∏ r ∈ s, r
  let F := ∏ r ∈ s, (r-1)
  let G := A*P-B*F
  let X := (p^a p)^2
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image s (fun t => t^a t) ⟨p,h⟩
  let Y := (r^a r)^2
  have hc : Y*G < (B-A)*P := slot_ceiling hp hb hr hmin
  have hf : A*P ≤ p*X*G := slot_floor hk hp hb h
  have hP : 0 < P := Finset.prod_pos fun i hi => (hp i hi).1.pos
  have hg : 0 < G := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at hf
    exact (Nat.mul_pos hA hP).not_ge hf
  have hD : 0 < B-A := Nat.pos_of_ne_zero fun he => by rw [he,zero_mul] at hc; omega
  have hu : X*G < B*P := by
    have hm : (B-A)*X ≤ B*Y := hl r hr
    apply Nat.lt_of_mul_lt_mul_left (a := B-A)
    nlinarith only [Nat.mul_le_mul_right G hm,Nat.mul_lt_mul_of_pos_left hc
      (show 0 < B by omega)]
  have hl' : B*P ≤ X*p^2*G := by
    have hbp := hB.trans (Nat.mul_le_mul_right A (hp p h).1.two_le)
    nlinarith only [Nat.mul_le_mul_right P hbp,Nat.mul_le_mul_left p hf]
  change a p = Nat.log (p^2) ((B*P-1)/G)
  have heq : (p^2)^(a p) = X := by rw [← pow_mul,mul_comm 2,pow_mul]
  symm
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_div_iff_mul_le hg,heq]
    omega
  · rw [Nat.div_lt_iff_lt_mul hg,pow_succ,heq]
    omega

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma support_form {n q : ℕ} (hn : 1 < n)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    (q+1)*(∏ p ∈ n.primeFactors, (p^n.factorization p)^2) =
      q*(∏ p ∈ n.primeFactors, sigma 1 ((p^n.factorization p)^2))+1 := by
  have hnn : n ≠ 0 := by omega
  have hw : (∏ p ∈ n.primeFactors, (p^n.factorization p)^2) = n^2 := by
    rw [Finset.prod_pow,← Nat.prod_primeFactors_pow_factorization hnn]
  have hs : (∏ p ∈ n.primeFactors, sigma 1 ((p^n.factorization p)^2)) = sigma 1 (n^2) := by
    conv_rhs => rw [← hw]
    symm
    apply isMultiplicative_sigma.map_prod
    intro p hp r hr hne
    have hpr := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ hpr)
  rw [hw,hs]
  exact hb

lemma positive_on_support {n p : ℕ} (h : p ∈ n.primeFactors) :
    p.Prime ∧ 0 < n.factorization p := by
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp h
  exact ⟨hp,hp.factorization_pos_of_dvd h0 hd⟩

theorem comparable_decode {n q : ℕ} (hn : 1 < n) (hq : Odd q) (h3 : 3 ≤ q)
    (hk : 2 ≤ n.primeFactors.card)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hc : ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      (p^n.factorization p)^2 ≤ (q+1)*(r^n.factorization r)^2) :
    let s := n.primeFactors
    let P := ∏ p ∈ s, p
    let F := ∏ p ∈ s, (p-1)
    let Q := P/(P-F)
    let U := ((Q+1)*P-1)/(Q*P-(Q+1)*F)
    q = Q ∧ n = ∏ p ∈ s, p^Nat.log (p^2) U := by
  have he := (decode_support hn hq h3 hb).1
  dsimp only
  refine ⟨he,?_⟩
  rw [← he]
  apply (Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)).trans
  refine Finset.prod_congr rfl fun p hp => ?_
  congr 1
  apply forced_slot hk (by omega : 0 < q) (by omega : q+1 ≤ 2*q)
    (a := n.factorization) (fun t ht => positive_on_support ht) (support_form hn hb) hp
  intro r hr
  rw [Nat.add_sub_cancel_left,one_mul]
  exact hc p hp r hr

lemma support_identity {n q : ℕ} (hn : 1 < n)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    let F := ∏ p ∈ n.primeFactors, (p-1)
    (q+1)*n^2*F = q*(∏ p ∈ n.primeFactors,
      (p*(p^n.factorization p)^2-1))+F := by
  let F := ∏ p ∈ n.primeFactors, (p-1)
  let S := ∏ p ∈ n.primeFactors, sigma 1 ((p^n.factorization p)^2)
  have hs : (q+1)*n^2 = q*S+1 := by
    have h := support_form hn hb
    rw [Finset.prod_pow,← Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)] at h
    exact h
  have he : (∏ p ∈ n.primeFactors, (p*(p^n.factorization p)^2-1)) = F*S := by
    dsimp only [F,S]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    rw [← sigma_sq_ident (Nat.prime_of_mem_primeFactors h),Nat.add_sub_cancel]
  dsimp only
  rw [he,hs]
  dsimp only [F]
  ring

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

variable {p a c q : ℕ}

lemma recover_balance (hp : p.Prime) (hcop : Nat.Coprime (p ^ a) c)
    (h : ((p : ℤ) ^ a) ^ 2 * ((p : ℤ) * q * (sigma 1 (c ^ 2) : ℤ) -
      ((q : ℤ) + 1) * ((p : ℤ) - 1) * (c : ℤ) ^ 2) =
      (q : ℤ) * (sigma 1 (c ^ 2) : ℤ) - ((p : ℤ) - 1)) :
    (q + 1) * (p ^ a * c) ^ 2 = q * sigma 1 ((p ^ a * c) ^ 2) + 1 := by
  rw [sigma_mul_coprime_sq hcop, mul_pow]
  have hpn : (p : ℤ) - 1 ≠ 0 := by have := hp.one_lt; omega
  zify
  apply mul_left_cancel₀ hpn
  linear_combination -h - (q : ℤ) * (sigma 1 (c ^ 2) : ℤ) * geometric_int hp a

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma card_split {p a z : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hc : Nat.Coprime (p ^ a) z) :
    (p ^ a * z).primeFactors.card = z.primeFactors.card + 1 := by
  rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
      Nat.primeFactors_prime_pow ha.ne' hp, Finset.card_singleton, Nat.add_comm]

lemma peel {n : ℕ} (hn : 1 < n) :
    ∃ a z : ℕ, 0 < a ∧ 0 < z ∧ (z = 1 ∨ n.minFac < z.minFac) ∧
      Nat.Coprime (n.minFac ^ a) z ∧ n = n.minFac ^ a * z ∧ z < n ∧
      n.primeFactors.card = z.primeFactors.card + 1 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨a,z,hfree,hz⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) n.minFac hp.ne_one
  have ha : 0 < a := by
    by_contra! he
    have : n = z := by simpa [show a = 0 by omega] using hz
    exact hfree (this ▸ Nat.minFac_dvd n)
  have hzpos : 0 < z := Nat.pos_of_ne_zero fun h => by simp [h] at hz; omega
  have hc := (hp.coprime_iff_not_dvd.mpr hfree).pow_left a
  have hzlt : z < n := by
    conv_rhs => rw [hz]
    exact lt_mul_of_one_lt_left hzpos (one_lt_pow' hp.one_lt ha.ne')
  refine ⟨a,z,ha,hzpos,?_,hc,hz,hzlt,?_⟩
  · by_cases h1 : z = 1
    · exact Or.inl h1
    have hdiv : z ∣ n := ⟨n.minFac ^ a, by rw [mul_comm]; exact hz⟩
    have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime h1).two_le ((Nat.minFac_dvd z).trans hdiv)
    exact Or.inr (lt_of_le_of_ne hle fun he => hfree (he ▸ Nat.minFac_dvd z))
  · exact (congrArg (fun b : ℕ => b.primeFactors.card) hz).trans (card_split hp ha hc)

lemma min_power_bounds {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (p*p+p+1) * (p ^ a) ^ 2 ≤ p*p * sigma 1 ((p ^ a) ^ 2) ∧
    p * sigma 1 ((p ^ a) ^ 2) ≤ p * (p ^ a) ^ 2 + sigma 1 ((p ^ a) ^ 2) := by
  have hlow := sigma_sq_ge (p := p) (m0 := 1) (m := a) hp ha
  rw [sigma_sq_one hp, pow_one, pow_two p] at hlow
  have hupp := sigma_sq_ident (p := p) (m := a) hp
  have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  refine ⟨hlow, ?_⟩
  nlinarith only [hupp, congrArg (fun x => x * sigma 1 ((p ^ a) ^ 2)) h1]

lemma sigma_upper {n t : ℕ} (hn : 0 < n) (ht : n = 1 ∨ t ≤ n.minFac) :
    t * sigma 1 (n ^ 2) ≤ t * n ^ 2 + n.primeFactors.card * sigma 1 (n ^ 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨a,z,ha,hz,hmin,hcop,heq,hlt,hcard⟩ := peel (show 1 < n by omega)
    have hp := Nat.minFac_prime h1
    have htp := ht.resolve_left h1
    have hsub := ih z hlt hz (hmin.imp_right fun h => le_trans htp h.le)
    have h1p := (min_power_bounds hp ha).2
    have hbase := parts (n.minFac ^ a)
    have h2p : t * sigma 1 ((n.minFac ^ a) ^ 2) ≤
        t * (n.minFac ^ a) ^ 2 + sigma 1 ((n.minFac ^ a) ^ 2) := by
      rw [hbase, Nat.mul_add] at h1p ⊢
      exact Nat.add_le_add_left (le_trans (Nat.mul_le_mul_right _ htp)
        (Nat.le_of_add_le_add_left h1p)) _
    have hzsig : (n.minFac ^ a) ^ 2 ≤ sigma 1 ((n.minFac ^ a) ^ 2) := by omega
    rw [hcard, heq, sigma_mul_coprime_sq hcop, mul_pow]
    nlinarith only [Nat.mul_le_mul_right (sigma 1 (z ^ 2)) h2p,
      Nat.mul_le_mul_left ((n.minFac ^ a) ^ 2) hsub,
      Nat.mul_le_mul_right (z.primeFactors.card * sigma 1 (z ^ 2)) hzsig]

lemma sigma_lower {n : ℕ} (hn : 1 < n) :
    (n.minFac*n.minFac + n.minFac + 1) * n ^ 2 ≤
      n.minFac*n.minFac * sigma 1 (n ^ 2) := by
  obtain ⟨a,z,ha,_,_,hcop,heq,_,_⟩ := peel hn
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have low := (min_power_bounds hp ha).1
  have hz : z ^ 2 ≤ sigma 1 (z ^ 2) := by rw [parts]; omega
  have h := Nat.mul_le_mul_right (z ^ 2) low
  have hj := Nat.mul_le_mul_left (n.minFac * n.minFac * sigma 1 ((n.minFac ^ a) ^ 2)) hz
  conv_lhs => rhs; rw [heq, mul_pow]
  conv_rhs => rhs; rw [heq, sigma_mul_coprime_sq hcop]
  nlinarith only [h,hj]

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- An entry (p,w,s) stands for the choice of some exponent e ≥ k,
-- with current lower endpoint w = p^(2k) and s = σ(w).
-- S and W are the two products at the actual exponents.
section
variable {R : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Prop}
variable (hnil : ∀ S W, R [] S W ↔ S = 1 ∧ W = 1)
variable (hcons : ∀ p w s v S W, R ((p,w,s)::v) S W ↔
    ∃ k e U V : ℕ, Nat.Prime p ∧ 0 < k ∧ k ≤ e ∧
      w = (p ^ k) ^ 2 ∧ s = sigma 1 ((p ^ k) ^ 2) ∧
      R v U V ∧ S = sigma 1 ((p ^ e) ^ 2) * U ∧ W = (p ^ e) ^ 2 * V)

include hcons in
lemma reorder {u v : List (ℕ × ℕ × ℕ)} (h : u.Perm v) :
    ∀ {S W}, R u S W → R v S W := by
  induction h with
  | nil => exact fun h => h
  | cons x _ ih =>
    obtain ⟨p,w,s⟩ := x
    intro S W h
    obtain ⟨k,e,U,V,hp,hk,he,hw,hs,hr,hS,hW⟩ := (hcons ..).mp h
    exact (hcons ..).mpr ⟨k,e,U,V,hp,hk,he,hw,hs,ih hr,hS,hW⟩
  | swap x y l =>
    obtain ⟨p,w,s⟩ := y
    obtain ⟨q,a,b⟩ := x
    intro S W h
    obtain ⟨k,e,U,V,hp,hk,he,hw,hs,hr,rfl,rfl⟩ := (hcons ..).mp h
    obtain ⟨j,d,X,Y,hq,hj,hd,ha,hb,hxy,rfl,rfl⟩ := (hcons ..).mp hr
    refine (hcons ..).mpr ⟨j,d,_,_,hq,hj,hd,ha,hb,
      (hcons ..).mpr ⟨k,e,X,Y,hp,hk,he,hw,hs,hxy,rfl,rfl⟩, ?_, ?_⟩ <;> ring
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

lemma put_perm (t : ℕ × ℕ × ℕ) (u : List (ℕ × ℕ × ℕ)) :
    (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) t).Perm (t::u) := by
  induction u generalizing t with
  | nil => exact List.Perm.refl _
  | cons y u ih =>
    rw [List.foldr_cons]
    split
    · exact List.Perm.cons _ (ih y)
    · exact (List.Perm.cons y (ih t)).trans (List.Perm.swap t y u)

include hnil hcons in
lemma box_bounds {u : List (ℕ × ℕ × ℕ)} {S W : ℕ} (h : R u S W) :
    0 < S ∧ 0 < W ∧ 0 < (u.map (fun x => x.2.1)).prod ∧
    0 < (u.map (fun x => x.1 - 1)).prod ∧
    (u.map (fun x => x.2.2)).prod * W ≤ (u.map (fun x => x.2.1)).prod * S ∧
    S * (u.map (fun x => x.1 - 1)).prod ≤ W * (u.map Prod.fst).prod ∧
    (u.map (fun x => x.1 - 1)).prod ≤ W ∧
    ((u.map (fun x => x.1 - 1)).prod = W → u = []) := by
  induction u generalizing S W with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (hnil _ _).mp h
    simp
  | cons x u ih =>
    obtain ⟨p,w,s⟩ := x
    obtain ⟨k,e,U,V,hp,hk,he,rfl,rfl,hr,rfl,rfl⟩ := (hcons ..).mp h
    obtain ⟨hU,hV,hwl,hpl,hlo,hhi,hP,_⟩ := ih hr
    have hp0 := hp.pos
    have hp1 := hp.one_lt
    have hsig : 0 < sigma 1 ((p ^ e) ^ 2) := by rw [parts]; positivity
    have hpp : 0 < p - 1 := by omega
    have hw : p - 1 < (p ^ e) ^ 2 := by
      have hpow := Nat.le_self_pow (show e ≠ 0 by omega) p
      exact lt_of_lt_of_le (Nat.sub_lt hp0 Nat.one_pos)
        (hpow.trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _))
    have hPw := lt_of_le_of_lt (Nat.mul_le_mul_left (p-1) hP) (Nat.mul_lt_mul_of_pos_right hw hV)
    simp only [List.map_cons, List.prod_cons]
    refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_,
      hPw.le, fun heq => (hPw.ne heq).elim⟩
    · have hl := Nat.mul_le_mul (sigma_sq_ge hp he) hlo
      convert hl using 1 <;> ring
    · have hh := Nat.mul_le_mul (sigma_sq_lt (m := e) hp).le hhi
      convert hh using 1 <;> ring

end

lemma extend_power {p k : ℕ} (hp : p.Prime) :
    (p ^ (k + 1)) ^ 2 = p*p*(p ^ k) ^ 2 ∧
    sigma 1 ((p ^ (k + 1)) ^ 2) = p*p*sigma 1 ((p ^ k) ^ 2) + p + 1 := by
  constructor
  · ring
  · have hn : (p : ℤ) - 1 ≠ 0 := by have := hp.one_lt; omega
    zify
    apply mul_left_cancel₀ hn
    linear_combination geometric_int hp (k+1) - (p : ℤ)^2 * geometric_int hp k

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- Sandwich the missing factor's abundancy by the two endpoint products.
lemma products {A B S W s w Q P X Y : ℕ}
    (hw : 0 < w)
    (hl : s * W ≤ w * S) (hu : S * P ≤ W * Q)
    (h : B * W * Y = A * S * X + 1) :
    A * s * X < B * w * Y ∧ B * P * W * Y ≤ A * Q * W * X + P := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := W)
    have h1 := Nat.mul_le_mul_left (A * X) hl
    have h2 := Nat.mul_lt_mul_of_pos_right (show A * S * X < B * W * Y by omega) hw
    nlinarith only [h1,h2]
  · have h1 := Nat.mul_le_mul_left (A * X) hu
    have h2 := congrArg (fun z => z * P) h
    nlinarith only [h1,h2]

lemma prime_lower {a b n : ℕ} (h : a * sigma 1 (n ^ 2) < b * n ^ 2) :
    a < b ∧ (1 < n → b / (b - a) ≤ n.minFac) := by
  have hpart : n ^ 2 ≤ sigma 1 (n ^ 2) := by rw [parts]; omega
  have hab : a < b := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.mul_le_mul_left a hpart) h)
  refine ⟨hab, fun hn => ?_⟩
  let t := n.minFac
  have hp : 0 < t := (Nat.minFac_prime (show n ≠ 1 by omega)).pos
  have ht : a * (t*t + t + 1) < b * (t*t) := by
    have l := Nat.mul_le_mul_left a (sigma_lower hn)
    have u := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hp hp)
    apply Nat.lt_of_mul_lt_mul_right (a := n^2)
    dsimp [t] at *
    nlinarith only [l,u]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (show 0 < b-a by omega)]
  change b < (t+1)*(b-a)
  by_contra! hcontra
  rw [Nat.mul_sub_left_distrib] at hcontra
  have hr : b*t ≤ a*(t+1) := by
    rw [Nat.add_mul, Nat.one_mul] at hcontra
    rw [Nat.mul_comm b, Nat.mul_comm a]
    omega
  nlinarith only [ht, Nat.mul_le_mul_right t hr, Nat.zero_le a]

lemma prime_upper {L R P W n : ℕ} (hn : 0 < n) (hW : 0 < W) (hPW : P ≤ W)
    (hgap : R < L) (h : L * W * n ^ 2 ≤ R * W * sigma 1 (n ^ 2) + P) :
    (n = 1 ∧ P = W) ∨ (1 < n ∧ n.minFac ≤ n.primeFactors.card * L / (L - R)) := by
  by_cases h1 : n = 1
  · subst n
    simp at h
    refine Or.inl ⟨rfl, ?_⟩
    have := Nat.mul_le_mul_right W (show R + 1 ≤ L by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine Or.inr ⟨by omega, ?_⟩
  rw [Nat.le_div_iff_mul_le (show 0 < L-R by omega)]
  let t := n.minFac
  let X := sigma 1 (n ^ 2)
  let m := n.primeFactors.card
  have hsmall : t < X := by
    have hle : t ≤ n := Nat.le_of_dvd hn (Nat.minFac_dvd n)
    have hle' : n ^ 2 ≤ X := by dsimp [X]; rw [parts]; omega
    have hn' : 1 < n := by omega
    exact hle.trans_lt ((show n < n ^ 2 by nlinarith only [hn']).trans_le hle')
  have hacc : t * X ≤ t * n ^ 2 + m * X := sigma_upper hn (Or.inr le_rfl)
  have h1' := Nat.mul_le_mul_left (L * W) hacc
  have h2' := Nat.mul_le_mul_left t h
  have h3' := lt_of_le_of_lt (Nat.mul_le_mul_left t hPW) (Nat.mul_lt_mul_of_pos_right hsmall hW)
  change L * W * n ^ 2 ≤ R * W * X + P at h
  change t * (L-R) ≤ m * L
  by_contra! hbad
  rw [Nat.mul_sub_left_distrib] at hbad
  have hl : m*L+t*R+1 ≤ t*L := by omega
  have h4 := Nat.mul_le_mul_right (X*W) hl
  change t * (L * W * n ^ 2) ≤ t * (R * W * X + P) at h2'
  nlinarith only [h1',h2',h3',h4]

lemma wheel {p : ℕ} (hp : p.Prime) (hl : 4 < p) :
    (p == 5 || p == 7 || p == 11 || p == 13 || p.gcd 30030 == 1) = true := by
  by_cases h : p ∣ 30030
  · rw [show 30030 = 2 * 3 * 5 * 7 * 11 * 13 by decide] at h
    simp only [hp.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three,
      Nat.dvd_prime (by decide : Nat.Prime 5), Nat.dvd_prime (by decide : Nat.Prime 7),
      Nat.dvd_prime (by decide : Nat.Prime 11), Nat.dvd_prime (by decide : Nat.Prime 13)] at h
    simp only [Bool.or_eq_true, beq_iff_eq]
    omega
  · have hcop : p.gcd 30030 = 1 := hp.coprime_iff_not_dvd.mpr h
    simp [hcop]

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- At an upper bound h for the next prime, the factor contributed by
-- its square is at least (h*h+h+1)/(h*h), even at larger exponents.
lemma cut_bound {n h c d : ℕ} (hn : 1 < n) (hh : n.minFac ≤ h)
    (hlo : c * sigma 1 (n ^ 2) < d * n ^ 2) :
    c*(h*h+h+1) < d*(h*h) := by
  let t := n.minFac
  have ht : 0 < t := (Nat.minFac_prime hn.ne').pos
  have ht2 : 0 < t*t := Nat.mul_pos ht ht
  have hh2 := Nat.mul_pos (ht.trans_le hh) (ht.trans_le hh)
  have hh' : t ≤ h := hh
  have hm : (h*h+h+1) * (t*t) ≤ (t*t+t+1)*(h*h) := by
    nlinarith only [Nat.mul_le_mul hh' hh',Nat.mul_le_mul_left (t*h) hh']
  have hmon : (h*h+h+1)*n^2 ≤ (h*h)*sigma 1 (n^2) := by
    apply Nat.le_of_mul_le_mul_left _ ht2
    have he := Nat.mul_le_mul_left (h*h) (sigma_lower hn)
    dsimp [t] at *
    nlinarith only [he,Nat.mul_le_mul_right (n^2) hm]
  apply Nat.lt_of_mul_lt_mul_right (a := n^2)
  nlinarith only [Nat.mul_le_mul_left c hmon,Nat.mul_lt_mul_of_pos_left hlo hh2]

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- If the level is twice a square, 2 must itself be a square modulo
-- every divisor of the right-hand product. Apply the supplement to
-- quadratic reciprocity to that divisor, without factoring it.
lemma eight_test {a n d T : ℕ} (hb : 2*a^2*n^2 = T+1) (hd : d ∣ T) :
    d%8 = 1 ∨ d%8 = 7 := by
  obtain ⟨m,rfl⟩ := hd
  have ho : d%2 = 1 := by
    by_contra! h
    obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero (show d%2 = 0 by omega)
    rw [hz, mul_assoc, mul_assoc] at hb
    omega
  have hi : (2 : ZMod d)*((a : ZMod d)*n)^2 = 1 := by
    have he := congrArg (fun u : ℕ => (u : ZMod d)) hb
    push_cast at he
    rw [ZMod.natCast_self,zero_mul,zero_add] at he
    rw [mul_pow,← mul_assoc]
    exact he
  have hs : IsSquare ((2 : ℤ) : ZMod d) := by
    refine ⟨(2 : ZMod d)*(a*n),?_⟩
    push_cast
    linear_combination -2 * hi
  by_contra h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one _ hs
  rw [jacobiSym.at_two (Nat.odd_iff.mpr ho),ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega : ¬d%2 = 0),if_neg h]

lemma coprime_test {a b x y : ℕ} (h : b*y = a*x+1) : a.gcd b = 1 := by
  have h1 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) x
  have h2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) y
  rw [h] at h2
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h1).mpr h2)

-- If q and n are prime to 3, then the component sums are too.
lemma three_test {q n : ℕ} (hn3 : n%3 ≠ 0)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) (hq3 : q%3 ≠ 0) :
    ¬ 3 ∣ q * sigma 1 (n ^ 2) := by
  intro hd
  have hs : n^2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h1 | h2
    · rw [h1]
    · rw [h2]
  have hr : (q+1)*n^2 % 3 = 1 := by
    rw [hb, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  rw [Nat.mul_mod, hs, Nat.mul_one, Nat.mod_mod] at hr
  omega

lemma wide_wheel {p : ℕ} (hp : p.Prime) (hl : 4 < p) :
    (p.gcd 31610054640417607788145206291543662493274686990 == 1 ||
      (decide (p ≤ 113) && (p == 5 || p == 7 || p == 11 || p == 13 || p.gcd 30030 == 1))) = true := by
  rw [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases h : p ≤ 113
  · exact Or.inr ⟨h,wheel hp hl⟩
  apply Or.inl
  refine hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp (hd.trans ?_)))
  decide

lemma eight_small {q n d : ℕ} (hq : q = 7 ∨ q = 17 ∨ q = 31)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) (hd : d ∣ q*sigma 1 (n^2)) :
    d%8 = 1 ∨ d%8 = 7 := by
  obtain ⟨a,ha⟩ : ∃ a : ℕ, q+1 = 2*a^2 := by
    rcases hq with rfl | rfl | rfl
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  rw [ha] at hb
  exact eight_test hb hd

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma interval_data {A B l m n S W : ℕ} {u : List (ℕ × ℕ × ℕ)}
    (hn : 0 < n) (hmin : n = 1 ∨ l < n.minFac) (hm : m = n.primeFactors.card)
    (hb : B * W * n ^ 2 = A * S * sigma 1 (n ^ 2) + 1)
    (hbox : 0 < S ∧ 0 < W ∧ 0 < (u.map (fun x => x.2.1)).prod ∧
      0 < (u.map (fun x => x.1 - 1)).prod ∧
      (u.map (fun x => x.2.2)).prod * W ≤ (u.map (fun x => x.2.1)).prod * S ∧
      S * (u.map (fun x => x.1 - 1)).prod ≤ W * (u.map Prod.fst).prod ∧
      (u.map (fun x => x.1 - 1)).prod ≤ W ∧
      ((u.map (fun x => x.1 - 1)).prod = W → u = [])) :
    let a := A * (u.map (fun x => x.2.2)).prod
    let b := B * (u.map (fun x => x.2.1)).prod
    let D := A * (u.map (fun x => x.1)).prod
    let L := B * (u.map (fun x => x.1 - 1)).prod
    let lo := max (l+1) (b/(b-a))
    let hi := m*L/(L-D)
    a < b ∧ a * sigma 1 (n^2) < b * n^2 ∧ (D < L → (n = 1 ∧ u = [] ∧ m = 0) ∨
      (1 < n ∧ 0 < m ∧ lo ≤ n.minFac ∧ n.minFac ≤ hi)) := by
  obtain ⟨_,hW,hw,_,hl,hu,hPW,hstrict⟩ := hbox
  obtain ⟨low,up⟩ := products hw hl hu hb
  obtain ⟨hab,hlo⟩ := prime_lower low
  subst m
  refine ⟨hab, low, fun hgap => ?_⟩
  rcases prime_upper hn hW hPW hgap up with ⟨rfl,h⟩ | ⟨hn1,hhi⟩
  · exact Or.inl ⟨rfl,hstrict h,by simp⟩
  · have hc : 0 < n.primeFactors.card := by
      obtain ⟨_,_,_,_,_,_,_,_,heq⟩ := peel hn1
      omega
    exact Or.inr ⟨hn1,hc,max_le (hmin.resolve_left (by omega)) (hlo hn1),hhi⟩

lemma fold_member {α : Type} {u : List α} {P : α → Prop} (h : u.foldr (fun x r => P x ∧ r) True)
    {x : α} (hx : x ∈ u) : P x := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    rw [List.foldr_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

-- Discard a trial prime immediately when its square alone gives too much,
-- or the upper bound for its successor is already too small.
lemma keep_next {A B l m n S W w s : ℕ} {u : List (ℕ × ℕ × ℕ)}
    (hn : 0 < n) (hmin : n = 1 ∨ l < n.minFac) (hm : m = n.primeFactors.card)
    (hb : B * W * n ^ 2 = A * S * sigma 1 (n ^ 2) + 1)
    (hbox : let v := (l,w,s)::u
      0 < S ∧ 0 < W ∧ 0 < (v.map (fun x => x.2.1)).prod ∧
      0 < (v.map (fun x => x.1 - 1)).prod ∧
      (v.map (fun x => x.2.2)).prod * W ≤ (v.map (fun x => x.2.1)).prod * S ∧
      S * (v.map (fun x => x.1 - 1)).prod ≤ W * (v.map Prod.fst).prod ∧
      (v.map (fun x => x.1 - 1)).prod ≤ W ∧
      ((v.map (fun x => x.1 - 1)).prod = W → v = [])) :
    let c := A * (u.map (fun x => x.2.2)).prod * s
    let d := B * (u.map (fun x => x.2.1)).prod * w
    let V := A * (u.map Prod.fst).prod * l
    let T := B * (u.map (fun x => x.1 - 1)).prod * (l-1)
    let h := m*T/(T-V)
    (decide (c < d) && (decide (T ≤ V) ||
      (decide (0 < m) && decide (l < h) && decide (c*(h*h+h+1) < d*(h*h))))) = true := by
  have h := interval_data (u := (l,w,s)::u) hn hmin hm hb hbox
  dsimp only at h
  dsimp only
  rw [Nat.mul_right_comm A _ s, Nat.mul_right_comm B _ w,
      Nat.mul_right_comm A _ l, Nat.mul_right_comm B _ (l-1)]
  rw [mul_assoc A s _, mul_assoc B w _, mul_assoc A l _, mul_assoc B (l-1) _]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨h.1, or_iff_not_imp_left.mpr fun hbad => ?_⟩
  rcases h.2.2 (lt_of_not_ge hbad) with ⟨_,hx,_⟩ | ⟨hn1,hm1,_,hhi⟩
  · contradiction
  exact ⟨⟨hm1, (hmin.resolve_left hn1.ne').trans_le hhi⟩, cut_bound hn1 hhi h.2.1⟩

-- A finite tree is checked by three rules. Rule f closes an impossible
-- interval. Rule j lists all possible next prime bases. Rule s separates
-- a single exponent from the whole infinite tail of larger exponents.
lemma certificate {q k n : ℕ} (hq : 3 ≤ q) (hn : 1 < n) (hmin : q+1 < n.minFac)
    {l₀ z₀ : ℕ} {u₀ : List (ℕ × ℕ × ℕ)}
    (hl₀ : 4 ≤ l₀) (hz₀ : 0 < z₀) (hm₀ : z₀ = 1 ∨ l₀ < z₀.minFac)
    (hk : z₀.primeFactors.card = k)
    (hb₀ : (u₀ = [] ∧ n = z₀) ∨
      (u₀ = [(5,25,31)] ∧ ∃ a : ℕ, 0 < a ∧ n = 5^a*z₀ ∧ Nat.Coprime (5^a) z₀))
    (tree : ∀
    (Q : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (_f : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)},
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       if u.isEmpty && m == 0 then !(B == A+1)
       else decide ((q%3 ≠ 0 ∧ A%3 = 0) ∨
         ((q = 7 ∨ q = 17 ∨ q = 31) ∧ A%8 ≠ 1 ∧ A%8 ≠ 7) ∨ A.gcd B ≠ 1) || decide (b ≤ a) || (decide (R < L) && (m == 0 || decide (hi < lo)))) = true → Q A B l m u)
    (_j : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)} (ts : List ℕ),
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       decide (R < L) && decide (0 < m) &&
         (((List.range' ((lo+4)/6*6+1) ((hi+5)/6-(lo+4)/6) 6 ++
          List.range' (lo/6*6+5) ((hi+1)/6-lo/6) 6)).filter (fun t =>
           (t.gcd 31610054640417607788145206291543662493274686990 == 1 ||
            (decide (t ≤ 113) && (t == 5 || t == 7 || t == 11 || t == 13 || t.gcd 30030 == 1))) &&
           (let c := a*(t*t+t+1)
            let d := b*(t*t)
            let V := R*t
            let T := L*(t-1)
            let h := (m-1)*T/(T-V)
            decide (c < d) && (decide (T ≤ V) ||
              (decide (0 < m-1) && decide (t < h) &&
                decide (c*(h*h+h+1) < d*(h*h)))))) == ts)) = true →
      ts.foldr (fun t r => Q A B t (m-1)
        (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
          if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
          (fun x => [x])
          (let w := t*t
           let s := w+t+1
           if ((q%3 ≠ 0 ∧ s%3 = 0) ∨ ((q = 7 ∨ q = 17 ∨ q = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
               ∨ s.gcd (q+1) ≠ 1)
           then (t,w*w,w*s+t+1) else (t,w,s))) ∧ r) True → Q A B l m u)
    (_s : ∀ {A B l m p w z : ℕ} {u : List (ℕ × ℕ × ℕ)},
      Q (A*z) (B*w) l m u →
      Q A B l m (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) (p,p*p*w,p*p*z+p+1)) →
      Q A B l m ((p,w,z)::u)), Q q (q+1) l₀ k u₀) :
    (q+1) * n ^ 2 ≠ q * sigma 1 (n ^ 2) + 1 := by
  let R := fun (u : List (ℕ × ℕ × ℕ)) =>
    u.foldr (fun x (r : ℕ → ℕ → Prop) S W =>
      ∃ k e U V : ℕ, Nat.Prime x.1 ∧ 0 < k ∧ k ≤ e ∧
        x.2.1 = (x.1 ^ k) ^ 2 ∧ x.2.2 = sigma 1 ((x.1 ^ k) ^ 2) ∧
        r U V ∧ S = sigma 1 ((x.1 ^ e) ^ 2) * U ∧ W = (x.1 ^ e) ^ 2 * V)
      (fun S W => S = 1 ∧ W = 1)
  have hnil : ∀ S W, R [] S W ↔ S = 1 ∧ W = 1 := fun _ _ => Iff.rfl
  have hcons : ∀ p w s v S W, R ((p,w,s)::v) S W ↔
      ∃ k e U V : ℕ, Nat.Prime p ∧ 0 < k ∧ k ≤ e ∧
        w = (p ^ k) ^ 2 ∧ s = sigma 1 ((p ^ k) ^ 2) ∧
        R v U V ∧ S = sigma 1 ((p ^ e) ^ 2) * U ∧ W = (p ^ e) ^ 2 * V :=
    fun _ _ _ _ _ _ => Iff.rfl
  let Q := fun (A B l m : ℕ) (u : List (ℕ × ℕ × ℕ)) =>
    ∀ S W y : ℕ, R u S W → 0 < y → 4 ≤ l → (y = 1 ∨ l < y.minFac) →
      m = y.primeFactors.card → B * W * y ^ 2 = A * S * sigma 1 (y ^ 2) + 1 →
      A * S * sigma 1 (y ^ 2) = q * sigma 1 (n ^ 2) → False
  intro h
  have hn3 : n%3 ≠ 0 := by
    intro hmod
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have hres (d : ℕ) (hd : d ∣ q*sigma 1 (n^2)) :
      ¬ ((q%3 ≠ 0 ∧ d%3 = 0) ∨ ((q = 7 ∨ q = 17 ∨ q = 31) ∧ d%8 ≠ 1 ∧ d%8 ≠ 7)
        ∨ d.gcd (q+1) ≠ 1) := by
    rintro (⟨hq3,ha3⟩ | ⟨hq8,ha1,ha7⟩ | hbad)
    · exact three_test hn3 h hq3 ((Nat.dvd_of_mod_eq_zero ha3).trans hd)
    · exact (eight_small hq8 h hd).elim ha1 ha7
    obtain ⟨x,hx⟩ := hd
    rw [hx] at h
    exact hbad (coprime_test h)
  suffices hroot : Q q (q+1) l₀ k u₀ by
    rcases hb₀ with ⟨rfl,rfl⟩ | ⟨rfl,a,ha,rfl,hcop⟩
    · exact hroot 1 1 _ ((hnil ..).mpr ⟨rfl,rfl⟩) hz₀ hl₀ hm₀ hk.symm
        (by simpa only [Nat.mul_one] using h) (by simp)
    · refine hroot (sigma 1 ((5^a)^2)) ((5^a)^2) z₀ ?_ hz₀ hl₀ hm₀ hk.symm ?_ ?_
      · refine (hcons ..).mpr ⟨1,a,1,1,by decide,by decide,ha,by decide,?_,
          (hnil ..).mpr ⟨rfl,rfl⟩,mul_one _ |>.symm,mul_one _ |>.symm⟩
        rw [sigma_sq_one (by decide : Nat.Prime 5)]
        decide
      · rw [sigma_mul_coprime_sq hcop,mul_pow] at h
        nlinarith only [h]
      · rw [sigma_mul_coprime_sq hcop, mul_assoc]
  refine tree Q ?_ ?_ ?_
  · intro A B l m u hcheck S W y hr hy _ hymin hm hb hkeep
    obtain ⟨hab,_,hgap⟩ := interval_data hy hymin hm hb (box_bounds hnil hcons hr)
    dsimp only at hcheck
    split at hcheck
    · rename_i hzero
      have hu : u = [] := by simpa using (Bool.and_eq_true _ _).mp hzero |>.1
      have hm0 : m = 0 := by simpa using (Bool.and_eq_true _ _).mp hzero |>.2
      subst u
      obtain ⟨rfl,rfl⟩ := (hnil ..).mp hr
      have hy1 : y = 1 := by
        by_contra hne
        obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := peel (show 1 < y by omega)
        omega
      subst y
      simp at hb
      simp [hb] at hcheck
    · rename_i hne
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
      rcases hcheck with (hbad | hbad) | ⟨hlt,hbad⟩
      · have hdiv : A ∣ q*sigma 1 (n^2) := by
          rw [← hkeep,mul_assoc]
          exact dvd_mul_right _ _
        rcases hbad with h3 | h8 | hg
        · exact hres A hdiv (Or.inl h3)
        · exact hres A hdiv (Or.inr (Or.inl h8))
        rw [mul_assoc B,mul_assoc A] at hb
        exact hg (coprime_test hb)
      · exact hab.not_ge hbad
      rcases hgap hlt with ⟨_,hu,h0⟩ | ⟨_,hmpos,hlo,hhi⟩
      · simp [hu,h0] at hne
      · exact hbad.elim (fun h0 => hmpos.ne' h0) (fun hh => (not_lt.mpr (hlo.trans hhi)) hh)
  · intro A B l m u ts hcheck hsub S W y hr hy hl hymin hm hb hkeep
    obtain ⟨_,_,hgap⟩ := interval_data hy hymin hm hb (box_bounds hnil hcons hr)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨hlt,hmp⟩,hts⟩ := hcheck
    rcases hgap hlt with ⟨_,_,h0⟩ | ⟨hy1,_,hlo,hhi⟩
    · omega
    have hp := Nat.minFac_prime (show y ≠ 1 by omega)
    have hlp := hymin.resolve_left (show y ≠ 1 by omega)
    obtain ⟨a,z,ha,hz,hzmin,hcop,hfac,_,hcard⟩ := peel hy1
    let p := y.minFac
    have hslot : R ((p,p*p,p*p+p+1)::u)
        (sigma 1 ((p ^ a) ^ 2) * S) ((p ^ a) ^ 2 * W) := by
      refine (hcons ..).mpr ⟨1,a,S,W,hp,by decide,ha,?_,?_,hr,rfl,rfl⟩
      · rw [pow_one, pow_two]
      · rw [sigma_sq_one hp, pow_two]
    have hbz : B * ((p ^ a) ^ 2 * W) * z^2 =
        A * (sigma 1 ((p ^ a) ^ 2) * S) * sigma 1 (z^2) + 1 := by
      rw [hfac, sigma_mul_coprime_sq hcop, mul_pow] at hb
      dsimp [p]
      nlinarith only [hb]
    have hmem : y.minFac ∈ ts := by
      rw [← hts, List.mem_filter]
      refine ⟨?_, (Bool.and_eq_true _ _).mpr ⟨wide_wheel hp (lt_of_le_of_lt hl hlp), ?_⟩⟩
      · rw [List.mem_append, List.mem_range', List.mem_range']
        generalize max (l+1) _ = lo at hlo ⊢
        have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
        have hp3 : y.minFac%3 ≠ 0 := by
          intro hd
          have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)
          omega
        rcases (show y.minFac%6 = 1 ∨ y.minFac%6 = 5 by omega) with h1 | h5
        · exact Or.inl ⟨y.minFac/6-(lo+4)/6, by omega, by omega⟩
        · exact Or.inr ⟨y.minFac/6-lo/6, by omega, by omega⟩
      · exact keep_next (l := p) (m := m-1) (u := u) (w := p*p) (s := p*p+p+1)
          hz hzmin (by omega) hbz (box_bounds hnil hcons hslot)
    have hnew : R ((let w := p*p
                     let s := w+p+1
                     if ((q%3 ≠ 0 ∧ s%3 = 0) ∨ ((q = 7 ∨ q = 17 ∨ q = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
                         ∨ s.gcd (q+1) ≠ 1)
                     then (p,w*w,w*s+p+1) else (p,w,s))::u)
        (sigma 1 ((p^a)^2)*S) ((p^a)^2*W) := by
      dsimp only
      split
      · rename_i hwrong
        have ha2 : 2 ≤ a := by
          by_contra! hlt
          obtain rfl : a = 1 := by omega
          refine hres (p*p+p+1) ?_ hwrong
          rw [← hkeep,hfac,sigma_mul_coprime_sq hcop,sigma_sq_one hp,pow_two p]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        refine (hcons ..).mpr ⟨2,a,S,W,hp,by decide,ha2,?_,?_,hr,rfl,rfl⟩
        · rw [pow_two p, pow_two]
        · rw [(extend_power (k := 1) hp).2, sigma_sq_one hp,pow_two p]
      · exact hslot
    have hchild := fold_member hsub hmem
    refine hchild _ _ z (reorder hcons (put_perm _ _).symm hnew)
      hz (by omega) hzmin (by omega) hbz ?_
    rw [hfac, sigma_mul_coprime_sq hcop] at hkeep
    dsimp [p]
    nlinarith only [hkeep]
  · intro A B l m p w s u heq hmore S W y hr hy hl hymin hm hb hkeep
    obtain ⟨a,e,U,V,hp,ha,he,rfl,rfl,hu,rfl,rfl⟩ := (hcons ..).mp hr
    rcases eq_or_lt_of_le he with rfl | hlt
    · exact heq U V y hu hy hl hymin hm (by nlinarith only [hb]) (by nlinarith only [hkeep])
    · refine hmore _ _ y (reorder hcons (put_perm _ _).symm ?_) hy hl hymin hm hb hkeep
      obtain ⟨hw,hs⟩ := extend_power (k := a) hp
      exact (hcons ..).mpr ⟨a+1,e,U,V,hp,by omega,hlt,hw.symm,hs.symm,hu,rfl,rfl⟩

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma one_side {x y q : ℕ} (hc : Nat.Coprime x y)
    (hb : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1) :
    q * properSigmaSq x < x^2 ∧
    (x^2 - q*properSigmaSq x) * y^2 = q*sigma 1 (x^2)*properSigmaSq y + 1 := by
  rw [sigma_mul_coprime_sq hc,parts y,mul_pow] at hb
  have h : x^2*y^2 = q*properSigmaSq x*y^2 + (q*sigma 1 (x^2)*properSigmaSq y + 1) := by
    rw [parts x] at hb ⊢
    nlinarith only [hb]
  refine ⟨Nat.lt_of_mul_lt_mul_right (a := y^2) ?_,?_⟩
  · omega
  · rw [Nat.sub_mul,h,Nat.add_sub_cancel_left]

-- The congruence in either direction is useful, including for composite x.
lemma gcd_transfer {X E T F : ℕ} (hX : 0 < X) (hF : 0 < F)
    (h : F*X = T*E+1) :
    (F-1).gcd E = (X-1).gcd E := by
  have side {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a*b = T*E+1) :
      (a-1).gcd E ∣ (b-1).gcd E := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right ..)
    have hv : (a-1)*b+(b-1) = T*E := by
      rw [Nat.sub_mul,Nat.one_mul,he]
      have hle : b ≤ a*b := Nat.le_mul_of_pos_left b ha
      omega
    have hd : (a-1).gcd E ∣ (a-1)*b+(b-1) := by
      rw [hv]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)).mpr hd
  exact Nat.dvd_antisymm (side hF hX h) (side hX hF (by rw [mul_comm]; exact h))

lemma complementary_gcd {x y q : ℕ} (hc : Nat.Coprime x y)
    (hb : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1) :
    (y^2-q*properSigmaSq y-1).gcd (properSigmaSq x) =
      (x^2-1).gcd (properSigmaSq x) := by
  obtain ⟨hx,_⟩ := one_side hc hb
  obtain ⟨hy,h⟩ := one_side hc.symm (q := q) (by rwa [mul_comm y x])
  exact gcd_transfer (by omega) (Nat.sub_pos_of_lt hy) h

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- The two-prime argument of Shnoudi extends to integral blocks.
-- Compare Theorems 6.1 and 6.2. Here odd q permits
-- a shorter last step. The two integers w and C*(N+1)+3*q have
-- opposite parity, while C^2 is smaller than w.
-- If a block itself has an integral quotient p-1, then it is
-- either the prime p or large enough to have proper sum ≥ p^3.
lemma integral_size {x p : ℕ} (hx : 1 < x) (hp : 1 < p)
    (he : x^2 = (p-1)*properSigmaSq x+1) :
    p+1 ≤ properSigmaSq x ∧ (properSigmaSq x < p^3 → x = p ∧ x.Prime) := by
  have h1 : x^2-1 = (p-1)*properSigmaSq x := by omega
  have hmin := least_bound hx h1
  have hpx : p ≤ x := by have := Nat.minFac_le (by omega : 0 < x); omega
  refine ⟨Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < p-1),?_⟩
  · nlinarith only [he,Nat.pow_le_pow_left hpx 2,
      congrArg (fun z => z*(p+1)) (Nat.sub_add_cancel hp.le)]
  intro hs
  by_cases hxpr : x.Prime
  · have hq := pure_quotient (power := 1) hxpr (by decide)
      (show (x^1)^2-1 = (p-1)*properSigmaSq (x^1) by simpa using h1)
    exact ⟨by omega,hxpr⟩
  have hbig : p^2 ≤ x :=
    (Nat.pow_le_pow_left (by omega : p ≤ x.minFac) 2).trans (Nat.minFac_sq_le_self (by omega) hxpr)
  nlinarith only [Nat.pow_le_pow_left hbig 2,Nat.mul_le_mul_left (p-1) hs.le,he,
    congrArg (fun z => z*p^3) (Nat.sub_add_cancel hp.le),
    one_lt_pow' hp (by decide : (3 : ℕ) ≠ 0)]

lemma squarefree_two_odd {p r q C w : ℕ} (hp : Odd p) (hr : Odd r)
    (hq : Odd q) (hw : w = p+r-1) (hw0 : 1 ≤ p+r)
    (hc : C+p*r = (q+1)*w) (hc0 : 0 < C) (hc2 : C^2 < w)
    (hb : (q+1)*(p^2*r^2) = q*((p^2+p+1)*(r^2+r+1))+1) : False := by
  have hpol : (p*r)^2 = q*((p*r)*w+w^2+3*w+3)+1 := by
    rw [hw]
    zify [hw0] at hb ⊢
    linear_combination hb
  let A := C*(q+1+1)+3*q
  have hpt : w^2+C^2 = A*w+(3*q+1) := by
    dsimp only [A]
    zify at hpol hc ⊢
    linear_combination hpol + ((C : ℤ)-p*r-w)*hc
  have hC : Odd C := by
    have := Nat.odd_iff.mp (hp.mul hr)
    have := Nat.even_iff.mp (hq.add_one.mul_right w)
    exact Nat.odd_iff.mpr (by omega)
  have hne : A ≠ w := by
    have hqc : Odd (q+1+1) := by have := Nat.odd_iff.mp hq; exact Nat.odd_iff.mpr (by omega)
    have := Nat.odd_iff.mp (hC.mul hqc)
    have := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).mul hq)
    have := Nat.odd_iff.mp hp
    have := Nat.odd_iff.mp hr
    dsimp only [A]
    omega
  have hA : 3*q+1 ≤ A := by
    have : 0 < C*(q+1+1) := by positivity
    dsimp only [A]
    omega
  rcases lt_or_gt_of_ne hne with hlow | hhigh
  · nlinarith only [Nat.mul_le_mul_right w hlow,hA,hlow,hpt,Nat.zero_le (C^2)]
  · nlinarith only [Nat.mul_le_mul_right w hhigh,hc2,hpt,Nat.zero_le (3*q+1)]

lemma short_side {a b s t C : ℕ} (h : C*(s*t) = a*s+b*t) (hc : 0 < C)
    (ht : a < t) : s ≤ b*(a+1) := by
  by_contra! hbad
  have hs : b < s := by nlinarith only [hbad,Nat.zero_le (b*a)]
  have hbound := Nat.le_mul_of_pos_left (s*t) hc
  have hmul := Nat.mul_le_mul_right (s-b) ht
  nlinarith only [h,hbound,hmul,hbad,congrArg (fun x => x*(a+1)) (Nat.sub_add_cancel hs.le),
    congrArg (fun x => x*t) (Nat.sub_add_cancel hs.le)]

set_option maxHeartbeats 600000 in
lemma no_two_integral {p r q x y : ℕ}
    (hq : Odd q) (h3 : 3 ≤ q) (hlo : q+1 < p) (hpr : p ≤ r)
    (hx : 1 < x) (hy : 1 < y) (hcpr : Nat.Coprime x y)
    (hpx : x^2 = (p-1)*properSigmaSq x+1) (hry : y^2 = (r-1)*properSigmaSq y+1)
    (he : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1) : False := by
  have hp : 1 < p := by omega
  have hr : 1 < r := by omega
  rw [sigma_mul_coprime_sq hcpr,mul_pow] at he
  let s := properSigmaSq x
  let t := properSigmaSq y
  let w := p+r-1
  let A := p-(q+1)
  let B := r-(q+1)
  have hA : A+(q+1) = p := by dsimp [A]; omega
  have hB : B+(q+1) = r := by dsimp [B]; omega
  have hw : w+1 = p+r := by dsimp [w]; omega
  obtain ⟨hsp,hs⟩ := integral_size hx hp hpx
  obtain ⟨htr,ht⟩ := integral_size hy hr hry
  change p+1 ≤ s at hsp
  change r+1 ≤ t at htr
  have hbal : (q+1)*w*(s*t) = p*r*(s*t)+(A*s+B*t) := by
    rw [parts,parts,hpx,hry] at he
    dsimp only [A,B,s,t,w]
    zify [show 1 ≤ p+r by omega,show q+1 ≤ r by omega,hlo.le,
      hp.le,hr.le] at he ⊢
    linear_combination -he
  have hst : 0 < s*t := Nat.mul_pos (by omega) (by omega)
  have hC0 : p*r < (q+1)*w := by
    apply Nat.lt_of_mul_lt_mul_right (a := s*t)
    rw [hbal]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _)
  let C := (q+1)*w-p*r
  have hC : 0 < C := Nat.sub_pos_of_lt hC0
  have hcw : C+p*r = (q+1)*w := Nat.sub_add_cancel hC0.le
  have hz : C*(s*t) = A*s+B*t := by
    dsimp only [C]
    rw [Nat.sub_mul,hbal,Nat.add_sub_cancel_left]
  have hrel : A*r+C = (q+1)*(p-1) := by
    nlinarith only [hcw,congrArg (fun x => x*r) hA,congrArg (fun x => (q+1)*x) hw,
      congrArg (fun x => (q+1)*x) (Nat.sub_add_cancel hp.le)]
  have ha1 : A < q+1 := by
    by_contra! h
    nlinarith only [hrel,hC,Nat.mul_le_mul h (by omega : p-1 ≤ r)]
  have hrp : r < p^2 := by
    nlinarith only [hrel,hC,Nat.le_mul_of_pos_left r (by omega : 0 < A),
      Nat.mul_le_mul hlo.le (Nat.sub_le p 1)]
  have hc1 : C*(p+1) < r := by
    have hh : C*(p+1) ≤ A+B := by
      apply Nat.le_of_mul_le_mul_right _ hst
      rw [mul_right_comm, hz]
      nlinarith only [Nat.mul_le_mul_left (A*s) (by omega : p+1 ≤ t),
        Nat.mul_le_mul_left (B*t) hsp]
    omega
  have hc2 : C^2 < w := by
    have hc3 : C < p := by
      by_contra! hh
      nlinarith only [hc1,hrp,Nat.mul_le_mul_right (p+1) hh,Nat.zero_le p]
    nlinarith only [hc1,Nat.mul_le_mul_left C (show C ≤ p+1 by omega),show r ≤ w by omega]
  have hpa : x = p ∧ x.Prime := by
    apply hs
    have hl := short_side hz hC (by omega)
    have hlt := Nat.mul_lt_mul_of_pos_right (show B < p^2 by omega) (by omega : 0 < A+1)
    have hhh : p^2*(A+1) ≤ p^3 := by
      rw [pow_succ p 2]
      exact Nat.mul_le_mul_left (p^2) (by omega)
    exact hl.trans_lt (hlt.trans_le hhh)
  have hrb : y = r ∧ y.Prime := by
    apply ht
    have hs1 : s = p+1 := by
      dsimp only [s]
      have hh := sigma_sq_one hpa.2
      rw [pow_one] at hh
      rw [properSigmaSq,hh,hpa.1]
      omega
    have hlt : B < C*s := by
      apply Nat.lt_of_mul_lt_mul_right (a := t)
      rw [mul_assoc C s,hz]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) (by omega))
    have hl : t ≤ A*s := by nlinarith only [hz,Nat.mul_le_mul_right t hlt]
    nlinarith only [hl,Nat.mul_le_mul (by omega : A ≤ r-1) (by omega : s ≤ r+1),
      congrArg (fun u => u*(r+1)) (Nat.sub_add_cancel hr.le),
      Nat.pow_lt_pow_right (show 1 < r by omega) (by decide : (2:ℕ) < 3)]
  obtain ⟨rfl,hxp⟩ := hpa
  obtain ⟨rfl,hyp⟩ := hrb
  have h1 := sigma_sq_one hxp
  have h2 := sigma_sq_one hyp
  rw [pow_one] at h1 h2
  rw [h1,h2] at he
  exact squarefree_two_odd (Nat.odd_iff.mpr (hxp.eq_two_or_odd.resolve_left (by omega)))
    (Nat.odd_iff.mpr (hyp.eq_two_or_odd.resolve_left (by omega))) hq rfl (by omega)
      hcw hC hc2 he

-- The only way a split can give two integral quotients is by
-- reproducing the unit equation on one of the two blocks.
lemma integral_split {q x y : ℕ} (hq : Odd q) (h3 : 3 ≤ q)
    (hx : 1 < x) (hy : 1 < y) (hc : Nat.Coprime x y)
    (hb : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1)
    (hxl : q*properSigmaSq x < x^2) (hyl : q*properSigmaSq y < y^2)
    (hxd : properSigmaSq x ∣ x^2-1) (hyd : properSigmaSq y ∣ y^2-1) :
    x^2 = q*properSigmaSq x+1 ∨ y^2 = q*properSigmaSq y+1 := by
  obtain ⟨u,hu⟩ := hxd
  obtain ⟨v,hv⟩ := hyd
  rw [mul_comm] at hu hv
  have he : x^2 = u*properSigmaSq x+1 := by omega
  have hf : y^2 = v*properSigmaSq y+1 := by omega
  by_contra! hno
  have hqu : q < u := by
    by_contra! h
    have := Nat.mul_le_mul_right (properSigmaSq x) h
    omega
  have hqv : q < v := by
    by_contra! h
    have := Nat.mul_le_mul_right (properSigmaSq y) h
    omega
  rcases le_total u v with h | h
  · exact no_two_integral (p := u+1) (r := v+1) hq h3 (by omega) (by omega)
      hx hy hc he hf hb
  · exact no_two_integral (p := v+1) (r := u+1) hq h3 (by omega) (by omega)
      hy hx hc.symm hf he (by rw [mul_comm y x]; exact hb)

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma lower_odd_level {Q m : ℕ} (hQ : Odd Q) (h3 : 3 ≤ Q) (hm : 1 < m)
    (hb : m^2 - 1 = Q*properSigmaSq m) : Q+1 < m.minFac ∧ ¬ IsPrimePow m := by
  have h := least_bound hm hb
  have hodd := Nat.odd_iff.mp hQ
  have hl : Q+1 < m.minFac := by
    rcases (Nat.minFac_prime hm.ne').eq_two_or_odd with hh | hh <;> omega
  refine ⟨hl,?_⟩
  intro hpp
  obtain ⟨p,a,hp,ha,he⟩ := (isPrimePow_nat_iff m).mp hpp
  have heq := pure_quotient hp ha (he ▸ hb)
  have := hp.two_le
  rcases hp.eq_two_or_odd with hh | hh <;> omega

-- A block of deficit 1 forces an independent equation on the complement
-- at the much larger level (q+1)*x^2. Nothing says its quotient is prime.
lemma inherited_unit {x y q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hx : 1 < x) (hy : 1 < y) (hc : Nat.Coprime x y)
    (hb : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1)
    (hd : x^2-q*properSigmaSq x = 1) :
    (q+1)*x^2 = q*sigma 1 (x^2)+1 ∧
    y^2 - 1 = ((q+1)*x^2-1)*properSigmaSq y ∧
    (q+1)*x^2 < y.minFac ∧ ¬ IsPrimePow y := by
  have he : (q+1)*x^2 = q*sigma 1 (x^2)+1 := by
    have h : x^2 = q*properSigmaSq x+1 := by omega
    rw [parts]
    nlinarith only [h]
  have hsmall := (one_side hc hb).2
  rw [hd,one_mul] at hsmall
  have hlarge : 3 ≤ q*sigma 1 (x^2) := by
    have hs : 0 < sigma 1 (x^2) := by rw [parts]; positivity
    exact hq3.trans (Nat.le_mul_of_pos_right _ hs)
  have ho : Odd (q*sigma 1 (x^2)) := by
    have heven := Nat.even_iff.mp (hq.add_one.mul_right (x^2))
    exact Nat.odd_iff.mpr (by omega)
  have heq : y^2-1 = q*sigma 1 (x^2)*properSigmaSq y := by omega
  rw [he,Nat.add_sub_cancel]
  exact ⟨rfl,heq,lower_odd_level ho hlarge hy heq⟩

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma at_least_three {Q m : ℕ} (hQ : Odd Q) (h3 : 3 ≤ Q) (hm : 1 < m)
    (hb : m^2 - 1 = Q*properSigmaSq m) : 3 ≤ m.primeFactors.card := by
  obtain ⟨hmin,hnp⟩ := lower_odd_level hQ h3 hm hb
  obtain ⟨a,z,ha,hz,hzm,_,he,_,hc⟩ := peel hm
  have hp := Nat.minFac_prime hm.ne'
  have hz1 : 1 < z := by
    by_contra! h
    apply hnp
    rw [show z = 1 by omega,mul_one] at he
    exact (isPrimePow_nat_iff m).mpr ⟨_,_,hp,ha,he.symm⟩
  obtain ⟨b,t,hb',ht,_,_,he',_,hc'⟩ := peel hz1
  by_contra! hsmall
  have ht1 : t = 1 := by
    by_contra hne
    obtain ⟨_,_,_,_,_,_,_,_,hn⟩ := peel (show 1 < t by omega)
    omega
  have hbal : (Q+1)*m^2 = Q*sigma 1 (m^2)+1 := by
    have heq : m^2 = Q*properSigmaSq m+1 := by
      have : 0 < m^2 := by positivity
      omega
    rw [parts]
    nlinarith only [heq]
  rw [ht1,mul_one] at he'
  have hs : m = m.minFac^a * z.minFac^b := he.trans (congrArg (m.minFac^a * ·) he')
  rw [hs] at hbal
  have hr := Nat.minFac_prime hz1.ne'
  have hpr := hzm.resolve_left hz1.ne'
  have hcpr := Nat.Coprime.pow a b ((Nat.coprime_primes hp hr).mpr hpr.ne)
  exact no_two_integral hQ h3 hmin hpr.le (one_lt_pow' hp.one_lt ha.ne')
    (one_lt_pow' hr.one_lt hb'.ne') hcpr (prime_geom hp a) (prime_geom hr b) hbal

-- If both blocks have integral quotients, one must have quotient q.
-- The converse says that the other block has quotient (q+1)*x^2-1.
lemma chain_iff {q x y : ℕ} (hq : Odd q) (h3 : 3 ≤ q)
    (hx : 1 < x) (hy : 1 < y) (hc : Nat.Coprime x y)
    (hb : (q+1)*(x*y)^2 = q*sigma 1 ((x*y)^2)+1) :
    (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1) ↔
      x^2 = q*properSigmaSq x+1 ∨ y^2 = q*properSigmaSq y+1 := by
  have hb' : (q+1)*(y*x)^2 = q*sigma 1 ((y*x)^2)+1 := by rw [mul_comm y x]; exact hb
  constructor
  · rintro ⟨h1,h2⟩
    exact integral_split hq h3 hx hy hc hb (one_side hc hb).1 (one_side hc.symm hb').1 h1 h2
  rintro (h|h)
  · have hr := (inherited_unit hq h3 hx hy hc hb (by omega)).2.1
    rw [hr,h,Nat.add_sub_cancel]
    exact ⟨dvd_mul_left ..,dvd_mul_left ..⟩
  · have hr := (inherited_unit hq h3 hy hx hc.symm hb' (by omega)).2.1
    rw [hr,h,Nat.add_sub_cancel]
    exact ⟨dvd_mul_left ..,dvd_mul_left ..⟩

-- If x is a unitary divisor of a least putative example at this
-- quotient and itself attains the level, x comprises exactly three
-- initial primes. All other primes exceed (q+1)*x^2.
lemma chain_shape {n q x y : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hsmall : ∀ x < n, 1 < x → 4 ≤ x.primeFactors.card → (q+1)*x^2 ≠ q*sigma 1 (x^2)+1)
    (hx : 1 < x) (hy : 1 < y) (he : n = x*y) (hc : Nat.Coprime x y)
    (hd : x^2 = q*properSigmaSq x+1) :
    x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac := by
  have hlt : x < n := by rw [he]; exact lt_mul_of_one_lt_right (by omega) hy
  rw [he] at hb
  obtain ⟨hsmallx,hy',hgt,_⟩ := inherited_unit hq hq3 hx hy hc hb (by omega)
  have hx3 := at_least_three hq hq3 hx (show x^2 - 1 = q*properSigmaSq x by omega)
  have hx4 : ¬ 4 ≤ x.primeFactors.card := fun h => hsmall x hlt hx h hsmallx
  have hq' : Odd ((q+1)*x^2-1) := by
    have := Nat.even_iff.mp (hq.add_one.mul_right (x^2))
    have : 0 < (q+1)*x^2 := by positivity
    exact Nat.odd_iff.mpr (by omega)
  have h3' : 3 ≤ (q+1)*x^2-1 := by
    have := Nat.le_mul_of_pos_right (q+1) (by positivity : 0 < x^2)
    omega
  exact ⟨by omega,at_least_three hq' h3' hy hy',hgt⟩

lemma strict_gap {n q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hsmall : ∀ x < n, 1 < x → 4 ≤ x.primeFactors.card → (q+1)*x^2 ≠ q*sigma 1 (x^2)+1) :
    ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      (q*properSigmaSq x+(y^2-1).gcd (properSigmaSq y)+1 ≤ x^2 ∧
        ¬ (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac) := by
  intro x y hx hy he hc
  have hb' := hb
  rw [he] at hb'
  have hpos := (one_side hc hb').1
  by_cases h : properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1
  · rcases (chain_iff hq hq3 hx hy hc hb').mp h with h1|h2
    · exact Or.inr (Or.inl (chain_shape hq hq3 hb hsmall hx hy he hc h1))
    · exact Or.inr (Or.inr (chain_shape hq hq3 hb hsmall hy hx (he.trans (mul_comm ..)) hc.symm h2))
  have hd : x^2-q*properSigmaSq x ≠ 1 := by
    intro hd
    exact h ((chain_iff hq hq3 hx hy hc hb').mpr (Or.inl (by omega)))
  have hg := complementary_gcd (q := q) hc.symm (by rw [mul_comm y x]; exact hb')
  have hdiv : (y^2-1).gcd (properSigmaSq y) ∣ x^2-q*properSigmaSq x-1 := by
    rw [← hg]
    exact Nat.gcd_dvd_left ..
  have := Nat.le_of_dvd (by omega) hdiv
  exact Or.inl ⟨by omega,h⟩

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma least_constrained {n q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 < n)
    (hk : 4 ≤ n.primeFactors.card) (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    ∃ z : ℕ, 1 < z ∧ q+1 < z.minFac ∧ 4 ≤ z.primeFactors.card ∧
      (q+1)*z^2 = q*sigma 1 (z^2)+1 ∧
      ∀ x y : ℕ, 1 < x → 1 < y → z = x*y → Nat.Coprime x y →
      (q*properSigmaSq x+(y^2-1).gcd (properSigmaSq y)+1 ≤ x^2 ∧
        ¬ (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac) := by
  classical
  have hex : ∃ z : ℕ, 1 < z ∧ 4 ≤ z.primeFactors.card ∧
      (q+1)*z^2 = q*sigma 1 (z^2)+1 := ⟨n,hn,hk,hb⟩
  let z := Nat.find hex
  obtain ⟨hz,hr,he⟩ := Nat.find_spec hex
  have hmin : q+1 < z.minFac := by
    apply (lower_odd_level hq hq3 hz ?_).1
    rw [parts] at he
    have he' : z^2 = q*properSigmaSq z+1 := by dsimp [z]; nlinarith only [he]
    exact (congrArg (· - 1) he').trans (Nat.add_sub_cancel ..)
  refine ⟨z,hz,hmin,hr,he,strict_gap hq hq3 he ?_⟩
  exact fun x hx hx1 hx4 heq => Nat.find_min hex hx ⟨hx1,hx4,heq⟩

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma geometric_two {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 0 < a) :
    0 < properSigmaSq (p^a) ∧ padicValNat 2 (properSigmaSq (p^a)) =
      padicValNat 2 (p+1) + padicValNat 2 a := by
  have he : p^(a*2)-1 = (p-1) * properSigmaSq (p^a) := by
    rw [pow_mul,prime_geom hp,Nat.add_sub_cancel]
  have hw : 0 < properSigmaSq (p^a) := by
    have hpow := one_lt_pow' hp.one_lt (show a*2 ≠ 0 by omega)
    by_contra! hu
    rw [show properSigmaSq (p^a) = 0 by omega,Nat.mul_zero] at he
    omega
  refine ⟨hw,?_⟩
  have hnd : ¬ 2 ∣ p := by simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using ho
  have h := padicValNat.pow_two_sub_one (n := a*2) hp.one_lt hnd
    (by omega) ⟨a,by omega⟩
  rw [he, padicValNat.mul (by have := hp.two_le; omega) hw.ne',
    padicValNat.mul ha.ne' (by decide : (2:ℕ) ≠ 0), padicValNat_self] at h
  omega

-- Only pairwise products need vanish modulo d. At each prime the valuation
-- of d can be as high as the sum of the two least valuations.
lemma linear_product {R : Type} [CommRing R] (s : Finset ℕ) (f : ℕ → R)
    (h : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → f p*f r = 0) :
    (∏ p ∈ s, (1 + f p)) = 1 + ∑ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hz : f p * ∑ r ∈ s, f r = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun r hr =>
        h p (Finset.mem_insert_self ..) r (Finset.mem_insert_of_mem hr)
          (fun he => hp (he ▸ hr))
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ih (by
      intro a ha b hb
      exact h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))]
    linear_combination hz

lemma support_linear {n d q : ℕ} (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hpairs : ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      d ∣ properSigmaSq (p^n.factorization p) * properSigmaSq (r^n.factorization r)) :
    d ∣ ∑ p ∈ n.primeFactors, (p-(q+1))*properSigmaSq (p^n.factorization p) := by
  let s := n.primeFactors
  let w (p : ℕ) := properSigmaSq (p^n.factorization p)
  have hmin' : ∀ p ∈ s, q+1 < p := by
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hmin.trans_le (Nat.minFac_le_of_dvd hpp.two_le hd)
  have hx : (∏ p ∈ s, (p^n.factorization p)^2) = n^2 := by
    rw [Finset.prod_pow]
    exact congrArg (fun t : ℕ => t^2) (Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)).symm
  have hs : (∏ p ∈ s, sigma 1 ((p^n.factorization p)^2)) = sigma 1 (n^2) := by
    conv_rhs => rw [← hx]
    symm
    apply isMultiplicative_sigma.map_prod
    intro p hp r hr hne
    have hpr := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ hpr)
  have hf (g : ℕ → ZMod d) :
      (∏ p ∈ s, (1+g p * (w p : ZMod d))) = 1+∑ p ∈ s, g p * (w p : ZMod d) := by
    apply linear_product s (fun p => g p * w p)
    intro p hp r hr hne
    have hz := (ZMod.natCast_eq_zero_iff _ d).mpr (hpairs p hp r hr hne)
    rw [Nat.cast_mul] at hz
    change ((w p : ZMod d) * w r) = 0 at hz
    rw [mul_mul_mul_comm,hz,mul_zero]
  have hX : (n : ZMod d)^2 = 1+∑ p ∈ s, ((p : ZMod d)-1) * w p := by
    rw [← hf (fun p => (p : ZMod d)-1),← Nat.cast_pow,← hx,Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [prime_geom hpp, Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpp.one_lt.le,Nat.cast_one, add_comm]
  have hS : (sigma 1 (n^2) : ZMod d) = 1+∑ p ∈ s, (p : ZMod d)*w p := by
    rw [← hf (fun p => (p : ZMod d)),← hs,Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [parts,prime_geom hpp,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub hpp.one_lt.le,Nat.cast_one]
    dsimp [w]
    ring
  have hh := congrArg (Nat.cast : ℕ → ZMod d) hb
  push_cast at hh
  rw [hX,hS] at hh
  apply (ZMod.natCast_eq_zero_iff _ d).mp
  rw [Nat.cast_sum]
  have htotal :
      (∑ p ∈ s, (↑((p-(q+1))*w p) : ZMod d)) =
        ((q : ZMod d)+1) * (∑ p ∈ s, ((p : ZMod d)-1)*w p) -
        (q : ZMod d) * (∑ p ∈ s, (p : ZMod d)*w p) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_mul,Nat.cast_sub (hmin' p hp).le,Nat.cast_add,Nat.cast_one]
    ring
  rw [htotal]
  linear_combination hh

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma count_low (s : Finset ℕ) (f v : ℕ → ℕ) (m : ℕ)
    (h : ∀ p ∈ s, 0 < f p ∧ padicValNat 2 (f p) = v p ∧ m ≤ v p)
    (hsum : 2^m*2 ∣ ∑ p ∈ s, f p) :
    Even (s.filter (fun p => v p = m)).card := by
  have step (p : ℕ) (hp : p ∈ s) :
      f p ≡ (if v p = m then 2^m else 0) [MOD 2^m*2] := by
    obtain ⟨hf,hv,hm⟩ := h p hp
    split
    · rename_i he
      obtain ⟨z,hz⟩ := (padicValNat_dvd_iff_le hf.ne').mpr (hm.trans_eq hv.symm)
      have hno : ¬ 2 ∣ z := by
        intro hz2
        have hd : 2^(m+1) ∣ f p := by
          rw [hz,pow_succ]
          exact Nat.mul_dvd_mul_left _ hz2
        have := (padicValNat_dvd_iff_le hf.ne').mp hd
        omega
      have hone : z ≡ 1 [MOD 2] := by
        change z % 2 = 1 % 2
        omega
      rw [hz]
      simpa only [mul_one] using hone.mul_left' (2^m)
    · rename_i hne
      rw [Nat.modEq_zero_iff_dvd,← pow_succ]
      exact (padicValNat_dvd_iff_le hf.ne').mpr (by omega)
  have he : (∑ p ∈ s, f p) ≡
      ∑ p ∈ s, (if v p = m then 2^m else 0) [MOD 2^m*2] := by
    exact Nat.ModEq.sum step
  have hprod := (Nat.modEq_zero_iff_dvd).mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hsum))
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hprod
  rw [mul_comm (s.filter (fun p => v p = m)).card] at hprod
  exact even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (by positivity) hprod)

lemma minimum_even {n q m : ℕ} (hq : Odd q) (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1)
    (hm : ∀ p ∈ n.primeFactors, m ≤ padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)) :
    Even (n.primeFactors.filter (fun p =>
      padicValNat 2 (p+1) + padicValNat 2 (n.factorization p) = m)).card := by
  let w (p : ℕ) := properSigmaSq (p^n.factorization p)
  let v (p : ℕ) := padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)
  have hqpos : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have proof (p : ℕ) (hp : p ∈ n.primeFactors) :
      q+1 < p ∧ Odd p ∧ 0 < w p ∧ padicValNat 2 (w p) = v p := by
    obtain ⟨hpp,hd,h0⟩ := Nat.mem_primeFactors.mp hp
    have hle := hmin.trans_le (Nat.minFac_le_of_dvd hpp.two_le hd)
    have ho := Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left (by omega))
    exact ⟨hle,ho,geometric_two hpp ho (hpp.factorization_pos_of_dvd h0 hd)⟩
  refine count_low n.primeFactors (fun p => (p-(q+1))*w p) v m ?_ ?_
  · intro p hp
    obtain ⟨hl,ho,hw,hv⟩ := proof p hp
    have hno : ¬ 2 ∣ p-(q+1) := by
      have := Nat.odd_iff.mp hq
      have := Nat.odd_iff.mp ho
      omega
    refine ⟨Nat.mul_pos (by omega) hw,?_,hm p hp⟩
    rw [padicValNat.mul (by omega) hw.ne',padicValNat.eq_zero_of_not_dvd hno,zero_add,hv]
  · apply support_linear hn hmin hb
    intro p hp r hr _
    obtain ⟨_,_,hw,hv⟩ := proof p hp
    obtain ⟨_,ho,hw',hv'⟩ := proof r hr
    have hr1 : 1 ≤ padicValNat 2 (r+1) :=
      (padicValNat_dvd_iff_le (by omega : r+1 ≠ 0)).mp
        (by rw [pow_one]; exact even_iff_two_dvd.mp ho.add_one)
    have hr2 : 2^1 ∣ w r := (padicValNat_dvd_iff_le hw'.ne').mpr
      (by rw [hv']; dsimp [v]; omega)
    rw [pow_one] at hr2
    exact Nat.mul_dvd_mul ((padicValNat_dvd_iff_le hw.ne').mpr ((hm p hp).trans_eq hv.symm)) hr2

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- Explicit bound for an arbitrary number of primes. Compare Shnoudi,
-- On the Almost Perfect Number Conjecture, Theorem 11.8A. Keeping the
-- additive 1 in the prime bound and using p*w for the exponent bound
-- permits the base k*(q+1). Accounting for a pending prime a second
-- time when settling its exponent saves k*2^k from the exponent 4^k.
lemma odd_sigma_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (e : ℕ) :
    Odd (sigma 1 ((p ^ e) ^ 2)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [(extend_power hp).2]
    have h : Even (p*p*sigma 1 ((p ^ e) ^ 2) + p) := ((ho.mul ho).mul ih).add_odd ho
    exact h.add_one

lemma event_products {u : List (ℕ × ℕ × ℕ)}
    (hv : ∀ x ∈ u, 2 ≤ x.1 ∧ Odd x.1 ∧ x.1 ≤ x.2.1 ∧ Odd x.2.2 ∧
      (x.1-1)*x.2.2+1 = x.1*x.2.1) :
    let S := (u.map (fun x => x.2.2)).prod
    let W := (u.map (fun x => x.2.1)).prod
    let P := (u.map (fun x => x.1-1)).prod
    let Q := (u.map (fun x => x.1)).prod
    0 < W ∧ 0 < P ∧ Odd Q ∧ P ≤ W ∧ (P = W → u = []) ∧ S*P ≤ W*Q ∧
    ∀ F : ℕ, (∀ x ∈ u, F ≤ x.1*x.2.1) → F*(W*Q) ≤ F*(S*P) + u.length*(W*Q) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    obtain ⟨p,w,s⟩ := x
    rw [List.forall_mem_cons] at hv
    obtain ⟨⟨hp,hop,hw,_,he⟩,hv⟩ := hv
    dsimp only at hp hop hw he
    obtain ⟨hW,hP,ho,hpw,_,hSP,hF⟩ := ih hv
    have hpm : 0 < p-1 := by omega
    have hw' : 0 < w := by omega
    have hstrict := lt_of_le_of_lt (Nat.mul_le_mul_left (p-1) hpw)
      (Nat.mul_lt_mul_of_pos_right (show p-1 < w by omega) hW)
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨Nat.mul_pos hw' hW, Nat.mul_pos hpm hP, hop.mul ho, hstrict.le,
      fun h => (hstrict.ne h).elim, ?_, ?_⟩
    · have hs : (p-1)*s ≤ p*w := by omega
      convert Nat.mul_le_mul hs hSP using 1 <;> ring
    · intro F hf
      rw [List.forall_mem_cons] at hf
      dsimp only at hf
      have hb := Nat.mul_le_mul_left ((p-1)*s) (hF F hf.2)
      let M := (u.map (fun x => x.2.1)).prod * (u.map (fun x => x.1)).prod
      have ha := Nat.mul_le_mul_right M hf.1
      have h0 := Nat.zero_le (u.length*M)
      have hel := congrArg (fun z => F*z*M) he
      have her := congrArg (fun z => u.length*z*M) he
      dsimp only [M] at ha h0 hel her
      nlinarith only [hb,ha,h0,hel,her]

lemma small_event {L D A S P W Q : ℕ} {u : List (ℕ × ℕ × ℕ)}
    (hL : 0 < L) (hD : L < D) (hd : D = A*Q) (h : A*S*P < L*W)
    (hpos : 0 < u.length)
    (hF : ∀ F : ℕ, (∀ x ∈ u, F ≤ x.1*x.2.1) →
      F*(W*Q) ≤ F*(S*P) + u.length*(W*Q)) :
    ∃ x ∈ u, x.1*x.2.1 < u.length*(L+1) := by
  by_contra! hnone
  let F := u.length*(L+1)
  have hf : 0 < F := by dsimp [F]; positivity
  have hl := Nat.mul_le_mul_left A (hF F hnone)
  have hh := Nat.mul_lt_mul_of_pos_left h hf
  have hbound : D ≤ (L+1)*(D-L) := by
    have hsub : D-L+L = D := Nat.sub_add_cancel hD.le
    have hDL : 1 ≤ D-L := by omega
    nlinarith only [hsub, Nat.mul_le_mul_left L hDL]
  have hr := Nat.mul_le_mul_left (u.length*W) hbound
  have he := congrArg (fun v => (u.length * W) * (L+1) * v) (Nat.sub_add_cancel hD.le)
  dsimp [F] at hl hh
  subst D
  nlinarith only [hl,hh,hr,he]

end LevelSq

namespace LevelSq

-- For the decreasing list of outstanding bases p, store the product
-- of (p-1) with successive exponents 1,2,4,... . Removing any one
-- entry can then cost at most its own (p-1) raised to 2^(length-1).
lemma saved_cap {u : List (ℕ × ℕ × ℕ)} {p : ℕ}
    (hu : ∀ x ∈ u, x.1 ≤ p) :
    (p-1) * u.foldr (fun x a => (x.1-1)*a^2) 1 ≤ (p-1)^(2^u.length) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.forall_mem_cons] at hu
    rw [List.length_cons, List.foldr_cons, pow_succ 2, pow_mul]
    have h := Nat.pow_le_pow_left (ih hu.2) 2
    rw [mul_pow,pow_two (p-1)] at h
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hu.1 _))).trans h

lemma saved_erase {u : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ}
    (hs : u.Pairwise fun a b => b.1 ≤ a.1)
    (hx : x ∈ u) :
    u.foldr (fun y a => (y.1-1)*a^2) 1 ≤
      (u.erase x).foldr (fun y a => (y.1-1)*a^2) 1 * (x.1-1)^(2^(u.erase x).length) := by
  induction u with
  | nil => simp at hx
  | cons y u ih =>
    rw [List.pairwise_cons] at hs
    by_cases he : y = x
    · subst y
      rw [List.erase_cons_head, List.foldr_cons, pow_two, ← mul_assoc, mul_comm _ ((x.1-1) ^ _)]
      exact Nat.mul_le_mul_right _ (saved_cap hs.1)
    · have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      rw [List.erase_cons_tail (by simp [he]), List.length_cons, List.foldr_cons,
        List.foldr_cons, pow_succ 2, pow_mul, mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih hs.2 hx') 2)

-- r counts unselected primes and t outstanding exponents. The
-- remaining exponent in the bound is (2^(r+t)-r)*2^r.
lemma saving_index (r t : ℕ) : 2^(r+t) ≤ (2^(r+t)-r)*2^r := by
  have hr : r+1 ≤ 2^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  have hrt : r+1 ≤ 2^(r+t) := hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := Nat.mul_le_mul_left (2^(r+t)-r) hr
  rw [Nat.mul_add,Nat.mul_one] at h
  have h1 := Nat.le_mul_of_pos_left r (show 0 < 2^(r+t)-r by omega)
  omega

lemma choose_index (r t : ℕ) :
    (2^(r+(t+1))-r)*2^r + ((2^(r+(t+1))-r)*2^r - 2^(r+1)) =
      (2^(r+1+t)-(r+1))*2^(r+1) := by
  have h : r+2 ≤ 2^(r+(t+1)) := by
    have hj (j : ℕ) : j+1 ≤ 2^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    exact (show r+2 ≤ r+(t+1)+1 by omega).trans (hj _)
  rw [show r+1+t = r+(t+1) by omega, pow_succ 2 r, mul_comm (2^r) 2, ← Nat.sub_mul,
    ← Nat.add_mul, ← mul_assoc]
  congr 1
  omega

lemma choose_step {r t X M P z : ℕ} (hz : 0 < z) (hle : z ≤ M)
    (h : X * (z*P^2)^(2^(r+1)) ≤ (M*z)^((2^(r+(t+1))-r)*2^r)) :
    X * P^(2^(r+1+1)) ≤ M^((2^(r+1+t)-(r+1))*2^(r+1)) := by
  let a := (2^(r+(t+1))-r)*2^r
  let b := 2^(r+1)
  have hba : b ≤ a := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega :
    r+1 ≤ r+(t+1))).trans (saving_index r (t+1))
  have hi : a+(a-b) = (2^(r+1+t)-(r+1))*2^(r+1) := choose_index r t
  change X * (z*P^2)^b ≤ (M*z)^a at h
  rw [mul_pow,mul_pow,← pow_mul, mul_comm 2 b,mul_comm (z^b),← mul_assoc,
    show z^a = z^(a-b)*z^b by rw [← pow_add, Nat.sub_add_cancel hba],← mul_assoc] at h
  rw [pow_succ 2 (r+1),← hi,pow_add M a (a-b)]
  exact (Nat.le_of_mul_le_mul_right h (by positivity)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

lemma settle_step {r t X M P Y V z : ℕ} (hM : 0 < M) (hz : 0 < z)
    (hcost : Y*z^2 ≤ M^2) (hrem : P ≤ V*z^(2^t))
    (h : X*V^(2^(r+1)) ≤ Y^((2^(r+t)-r)*2^r)) :
    X*P^(2^(r+1)) ≤ M^((2^(r+(t+1))-r)*2^r) := by
  let a := (2^(r+t)-r)*2^r
  let b := 2^(r+1)
  have hi : (2^t)*b ≤ 2*a := by
    dsimp [b]
    rw [pow_succ 2 r,← mul_assoc,← pow_add,add_comm t r,mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (saving_index r t)
  have hi' : 2*a ≤ (2^(r+(t+1))-r)*2^r := by
    dsimp [a]
    rw [← add_assoc, pow_succ 2 (r+t), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    X*P^b ≤ X*(V*z^(2^t))^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrem _)
    _ = X*V^b * z^((2^t)*b) := by rw [mul_pow,← pow_mul,mul_assoc]
    _ ≤ Y^a * z^(2*a) := Nat.mul_le_mul h (Nat.pow_le_pow_right hz hi)
    _ = (Y*z^2)^a := by rw [mul_pow,pow_mul z 2 a]
    _ ≤ (M^2)^a := Nat.pow_le_pow_left hcost _
    _ = M^(2*a) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hM hi'

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- There are two events per as-yet unknown prime (select a base, then
-- assign its exponent), and one per prime waiting for its exponent.
-- A is odd and B even. Consequently the two integer products used to
-- decide which event to take can never be equal.
-- At the first exponent event, the same estimate gives a bound
-- with exponent 2^k for at least one entire prime power.
set_option maxHeartbeats 2300000 in
lemma cost_bound (d : ℕ) {k A B n : ℕ} {u : List (ℕ × ℕ × ℕ)}
    (hA : Odd A) (hB : Even B) (hn : 0 < n) (hmin : n = 1 ∨ 2 < n.minFac)
    (hsort : u.Pairwise fun x y => y.1 ≤ x.1)
    (head : ∀ x ∈ u, n = 1 ∨ x.1 ≤ n.minFac)
    (hc : 2 * n.primeFactors.card + u.length = d)
    (hk : n.primeFactors.card + u.length ≤ k)
    (hv : ∀ x ∈ u, 2 ≤ x.1 ∧ Odd x.1 ∧ x.1 ≤ x.2.1 ∧ Odd x.2.2 ∧
      (x.1-1)*x.2.2+1 = x.1*x.2.1)
    (hb : B * (u.map (fun x => x.2.1)).prod * n ^ 2 =
      A * (u.map (fun x => x.2.2)).prod * sigma 1 (n ^ 2) + 1) :
    k * (B * (u.map (fun x => x.2.1)).prod * n ^ 2) *
        (u.foldr (fun x a => (x.1-1)*a^2) 1) ^ (2^(n.primeFactors.card+1)) ≤
      (k * (B * (u.map (fun x => x.1-1)).prod)) ^ ((2^(n.primeFactors.card + u.length)-n.primeFactors.card)*2^n.primeFactors.card) ∧
    (0 < d → ∀ T : ℕ,
      (∀ p ∈ n.primeFactors, T ≤ (p-1)*(p^n.factorization p)^2) →
      (∀ x ∈ u, T ≤ (x.1-1)*x.2.1) →
      T ≤ (k*(B*(u.map (fun x => x.1-1)).prod))^(2^n.primeFactors.card)) := by
  induction d generalizing A B n u with
  | zero =>
    have hnil : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hn1 : n = 1 := by
      by_contra hne
      obtain ⟨_,_,_,_,_,_,_,_,hnum⟩ := peel (show 1 < n by omega)
      omega
    simp [hn1,hnil]
  | succ d ih =>
    let S := (u.map (fun x => x.2.2)).prod
    let W := (u.map (fun x => x.2.1)).prod
    let P := (u.map (fun x => x.1-1)).prod
    let Q := (u.map (fun x => x.1)).prod
    let L := B*P
    let D := A*Q
    have hBpos : 0 < B := by
      by_contra! hzero
      simp [show B = 0 by omega] at hb
    obtain ⟨hW,hP,hQ,hPW,hstrict,hup,hF⟩ := event_products hv
    have hL : 0 < L := Nat.mul_pos hBpos hP
    have ho : Odd D := hA.mul hQ
    have he : Even L := hB.mul_right P
    have hne : D ≠ L := fun h => Nat.not_even_iff_odd.mpr ho (h ▸ he)
    rcases lt_or_gt_of_ne hne with hgap | hgap
    · have hupper := (products (by decide : 0 < 1) (show 0 * W ≤ 1*S by simp)
        hup hb).2
      have hupper' : L*W*n^2 ≤ D*W*sigma 1 (n^2)+P := hupper
      rcases prime_upper hn hW hPW hgap hupper' with ⟨hn1,hEq⟩ | ⟨hn1,ht⟩
      · have hz := hstrict hEq
        simp [hn1,hz] at hc
      obtain ⟨a,z,ha,hz,hzmin,hcop,hfac,_,hcard⟩ := peel hn1
      let p := n.minFac
      let w := (p ^ a) ^ 2
      let s := sigma 1 w
      have hp : p.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
      have hpo : 2 < p := hmin.resolve_left (by omega)
      have hod : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
      have ht' : p ≤ k * L := ht.trans ((Nat.div_le_self _ _).trans
        (Nat.mul_le_mul_right L (by omega)))
      have hcost : k * (B * (((p,w,s)::u).map (fun x => x.1-1)).prod) =
          (k * L) * (p-1) := by
        simp only [List.map_cons, List.prod_cons]
        dsimp [L,P]
        ring
      have htop (x) (hx : x ∈ u) : x.1 ≤ p := (head x hx).resolve_left hn1.ne'
      have hso : ((p,w,s)::u).Pairwise (fun x y => y.1 ≤ x.1) :=
        List.pairwise_cons.mpr ⟨htop,hsort⟩
      have hhe : ∀ x ∈ (p,w,s)::u, z = 1 ∨ x.1 ≤ z.minFac := by
        intro x hx
        have hxp : x.1 ≤ p := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact htop x hx
        exact hzmin.imp_right (fun h => hxp.trans h.le)
      have hvc : ∀ x ∈ (p,w,s)::u, 2 ≤ x.1 ∧ Odd x.1 ∧ x.1 ≤ x.2.1 ∧ Odd x.2.2 ∧
          (x.1-1)*x.2.2+1 = x.1*x.2.1 := by
        rw [List.forall_mem_cons]
        refine ⟨⟨hp.two_le,hod,?_,odd_sigma_pow hp hod a,sigma_sq_ident hp⟩,hv⟩
        exact (Nat.le_self_pow ha.ne' p).trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)
      have hzc : z = 1 ∨ 2 < z.minFac := hzmin.imp_right (fun h => hpo.trans h)
      have hbc : B * (((p,w,s)::u).map (fun x => x.2.1)).prod * z ^ 2 =
          A * (((p,w,s)::u).map (fun x => x.2.2)).prod * sigma 1 (z ^ 2) + 1 := by
        rw [hfac, sigma_mul_coprime_sq hcop, mul_pow] at hb
        simp only [List.map_cons, List.prod_cons]
        dsimp [s,w,p]
        nlinarith only [hb]
      obtain ⟨hrec,hfirst⟩ := ih hA hB hz hzc hso hhe (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega) hvc hbc
      constructor
      case right =>
        intro _ T hlow hu
        have hlowz (r) (hr : r ∈ z.primeFactors) : T ≤ (r-1)*(r^z.factorization r)^2 := by
          have hi : r ∈ n.primeFactors := by
            rw [hfac,hcop.primeFactors_mul]
            exact Finset.mem_union_right _ hr
          have heq := hlow r hi
          rw [hfac, Nat.factorization_eq_of_coprime_right hcop
            (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hr)] at heq
          exact heq
        have hnew : T ≤ (p-1)*w := by
          have hi : p ∈ (p^a).primeFactors := by
            rw [Nat.primeFactors_prime_pow ha.ne' hp]
            exact Finset.mem_singleton_self _
          have hmem : p ∈ n.primeFactors := by
            rw [hfac,hcop.primeFactors_mul]
            exact Finset.mem_union_left _ hi
          have heq := hlow p hmem
          rw [hfac, Nat.factorization_eq_of_coprime_left hcop
            (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hi),
            Nat.factorization_pow_self hp] at heq
          exact heq
        have hr := hfirst (by omega) T hlowz (List.forall_mem_cons.mpr ⟨hnew,hu⟩)
        rw [hcost] at hr
        rw [hcard, pow_succ 2, Nat.mul_comm (2^z.primeFactors.card) 2,pow_mul]
        apply hr.trans
        exact Nat.pow_le_pow_left (by
          rw [pow_two]
          exact Nat.mul_le_mul_left _ (show p-1 ≤ k*L by omega)) _
      rw [hcost, List.length_cons, List.foldr_cons] at hrec
      have hnext := choose_step (show 0 < p-1 by omega)
        (show p-1 ≤ k*L by omega) hrec
      rw [hcard]
      conv_lhs => rw [hfac, mul_pow]
      simp only [List.map_cons, List.prod_cons] at hnext
      dsimp [L,P,w,p] at hnext
      convert hnext using 1
      ring
    · have hs : A*S*P < L*W := by
        have ha := (prime_lower (show A*S*sigma 1 (n^2) < B*W*n^2 by change B*W*n^2 = A*S*sigma 1 (n^2)+1 at hb; omega)).1
        change A*S < B*W at ha
        change 0 < P at hP
        exact (Nat.mul_lt_mul_of_pos_right ha hP).trans_eq (mul_right_comm B W P)
      have hlen : 0 < u.length := by
        by_contra! hnul
        have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
        simp [D,Q,L,P,hu] at hgap
        simp [S,W,L,P,hu] at hs
        omega
      obtain ⟨⟨p,w,s⟩,hx,hw⟩ := small_event hL hgap (show D = A*Q by rfl) hs hlen hF
      let v := u.erase (p,w,s)
      have hperm : u.Perm ((p,w,s)::v) := List.perm_cons_erase hx
      have hlen' := hperm.length_eq
      rw [List.length_cons] at hlen'
      obtain ⟨hp,_,_,hsodd,_⟩ := hv (p,w,s) hx
      dsimp only at hp hsodd hw
      have hP' := (hperm.map (fun x => x.1-1)).prod_eq
      rw [List.map_cons, List.prod_cons] at hP'
      let T := B * (v.map (fun x => x.1-1)).prod
      have hLT : L = T*(p-1) := by
        dsimp [L,P,T]
        rw [hP']
        ring
      have hw' : (p-1)*w ≤ k*L := by
        by_cases he : k ≤ w
        · have hlen : u.length ≤ k := by omega
          have hml := Nat.mul_le_mul_right (L+1) hlen
          rw [Nat.sub_mul,one_mul]
          rw [Nat.mul_add k, Nat.mul_one] at hml
          omega
        · have hT : 0 < T := Nat.pos_of_mul_pos_right (hLT ▸ hL : 0 < T*(p-1))
          have hple : p-1 ≤ L := hLT.symm ▸ Nat.le_mul_of_pos_left _ hT
          rw [mul_comm]
          exact Nat.mul_le_mul (by omega) hple
      have hcost : k * (B*w * (v.map (fun x => x.1-1)).prod) * (p-1)^2 ≤ (k*L)^2 := by
        calc
          _ = (k*L)*((p-1)*w) := by rw [hLT]; dsimp [T]; ring
          _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ hw'
      have hso : v.Pairwise (fun x y => y.1 ≤ x.1) :=
        hsort.sublist (List.erase_sublist ..)
      have hhe : ∀ x ∈ v, n = 1 ∨ x.1 ≤ n.minFac :=
        fun x hh => head x (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hh))
      have hvc : ∀ x ∈ v, 2 ≤ x.1 ∧ Odd x.1 ∧ x.1 ≤ x.2.1 ∧ Odd x.2.2 ∧
          (x.1-1)*x.2.2+1 = x.1*x.2.1 := by
        intro x hh
        exact hv x (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hh))
      rw [(hperm.map (fun x => x.2.1)).prod_eq, (hperm.map (fun x => x.2.2)).prod_eq,
        List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at hb
      have hbc : B*w * (v.map (fun x => x.2.1)).prod * n ^ 2 =
          A*s * (v.map (fun x => x.2.2)).prod * sigma 1 (n ^ 2) + 1 := by
        nlinarith only [hb]
      obtain ⟨hrec,_⟩ := ih (hA.mul hsodd) (hB.mul_right w) hn hmin hso hhe
        (by omega) (by omega) hvc hbc
      constructor
      case right =>
        intro _ T _ hu
        have hkl : 0 < k*L := Nat.mul_pos (by omega) hL
        exact ((hu _ hx).trans hw').trans (Nat.le_self_pow (by positivity) (k*L))
      have hnext := settle_step (show 0 < k*L from Nat.mul_pos (by omega) hL)
        (show 0 < p-1 by omega) hcost (saved_erase hsort hx) hrec
      rw [(hperm.map (fun x => x.2.1)).prod_eq, List.map_cons, List.prod_cons, hlen']
      change k * (B * (w * _) * n ^ 2) * _ ≤ _
      convert hnext using 1
      ring

lemma effective_bound {q n : ℕ} (hq : Odd q) (hn : 1 < n) (hmin : 2 < n.minFac)
    (hb : (q+1) * n ^ 2 = q * sigma 1 (n ^ 2) + 1) :
    let k := n.primeFactors.card
    k * ((q+1)*n^2) ≤ (k*(q+1)) ^ ((2^k-k)*2^k) ∧
    ∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤ (k*(q+1)) ^ (2^k) := by
  let k := n.primeFactors.card
  have h := cost_bound (k := k) (u := []) (2*k) hq hq.add_one
    (show 0 < n by omega) (Or.inr hmin) (by simp) (by simp) (by simp [k]) (by simp [k]) (by simp) (by simpa using hb)
  refine ⟨by simpa [k] using h.1,?_⟩
  by_contra! hbad
  have hk : 0 < k := by
    obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := peel hn
    dsimp [k]
    omega
  have hno := h.2 (by omega) ((k*(q+1))^(2^k)+1) hbad (by simp)
  simp [k] at hno

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- Take a set of complete prime powers, so the product and its complement are coprime.
lemma block_primes {n : ℕ} (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    0 < (∏ p ∈ s, p ^ n.factorization p) ∧
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨hpp,hd,hn⟩ := Nat.mem_primeFactors.mp (hs (Finset.mem_insert_self p s))
    have hpow := hpp.factorization_pos_of_dvd hn hd
    obtain ⟨hpos,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
    have hppos := pow_pos hpp.pos (n.factorization p)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hppos.ne' hpos.ne',
      Nat.primeFactors_prime_pow hpow.ne' hpp, he]
    exact ⟨Nat.mul_pos hppos hpos, by simp⟩

lemma large_block {n N : ℕ} (hmin : N < n.minFac) (s : Finset ℕ)
    (hs : s ⊆ n.primeFactors) (hs1 : 0 < s.card) :
    N < ∏ p ∈ s, p ^ n.factorization p := by
  obtain ⟨hpos,he⟩ := block_primes s hs
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hs1
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp (hs hp)
  have hpl := hmin.trans_le (Nat.minFac_le_of_dvd hpp.two_le hd)
  rw [← he] at hp
  exact hpl.trans_le (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hp).2.1)

-- A minimum product of r complete components has a disjoint competitor in
-- its complement. The complement also has at least one spare prime > N.
lemma small_half {n N r : ℕ} (hn : 1 < n) (hmin : N < n.minFac)
    (hr : 0 < r) (hk : 2*r < n.primeFactors.card) :
    ∃ y c : ℕ, 0 < y ∧ 1 < c ∧ n = y*c ∧ Nat.Coprime y c ∧
      y.primeFactors.card = r ∧ c.primeFactors.card = n.primeFactors.card-r ∧
      N*y < c ∧ N < y.minFac ∧ N < c.minFac := by
  let f := fun p : ℕ => p ^ n.factorization p
  obtain ⟨s,hsub,hbest⟩ := (n.primeFactors.powersetCard r).exists_min_image
    (fun t => t.prod f) (Finset.powersetCard_nonempty.mpr (by omega))
  obtain ⟨hs,hsc⟩ := Finset.mem_powersetCard.mp hsub
  let t := n.primeFactors \ s
  have ht : t ⊆ n.primeFactors := Finset.sdiff_subset
  have htc : t.card = n.primeFactors.card - r :=
    (Finset.card_sdiff_of_subset hs).trans (by rw [hsc])
  obtain ⟨u,hu,huc⟩ := Finset.exists_subset_card_eq (show r ≤ t.card by omega)
  have hcomp : s.prod f ≤ u.prod f :=
    hbest _ (Finset.mem_powersetCard.mpr ⟨hu.trans ht, huc⟩)
  have hv : N < (t \ u).prod f := large_block hmin _ (Finset.sdiff_subset.trans ht)
    (by rw [Finset.card_sdiff_of_subset hu]; omega)
  obtain ⟨hy,hys⟩ := block_primes s hs
  obtain ⟨hc,hct⟩ := block_primes t ht
  have hy1 : s.prod f ≠ 1 := by
    intro h
    change (s.prod f).primeFactors = s at hys
    rw [h] at hys
    simp [← hys] at hsc
    omega
  have hc1 : 1 < t.prod f := by
    have hh : t.prod f ≠ 1 := by
      intro h
      change (t.prod f).primeFactors = t at hct
      rw [h] at hct
      simp [← hct] at htc
      omega
    exact lt_of_le_of_ne hc (Ne.symm hh)
  refine ⟨s.prod f, t.prod f, hy, hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm, Finset.prod_sdiff hs]
    exact Nat.prod_primeFactors_pow_factorization (by omega)
  · rw [← Nat.disjoint_primeFactors hy.ne' hc.ne', hys, hct]
    exact Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 hp
  · rw [hys, hsc]
  · rw [hct, htc]
  · have hm := Nat.mul_lt_mul_of_pos_right hv hy
    have he : (t \ u).prod f * u.prod f = t.prod f := Finset.prod_sdiff hu
    exact hm.trans_le ((Nat.mul_le_mul_left _ hcomp).trans_eq he)
  · have hm : (s.prod f).minFac ∈ (s.prod f).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hy1,Nat.minFac_dvd _,hy.ne'⟩
    rw [hys] at hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hs hm)
    exact hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
  · have hm : (t.prod f).minFac ∈ (t.prod f).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hc1.ne',Nat.minFac_dvd _,hc.ne'⟩
    rw [hct] at hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (ht hm)
    exact hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- The top r primes by value, selected without referring to an ordering of factors.
lemma top_set {u v : Finset ℕ} (h : ∀ a ∈ u, ∀ b ∈ v, a < b) :
    (u ∪ v).filter (fun p => ((u ∪ v).filter (p < ·)).card < v.card) = v := by
  ext p
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hp,hlt⟩
    rcases hp with hp | hp
    · have hsub : v ⊆ (u ∪ v).filter (p < ·) := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_union_right u hb,h p hp b hb⟩
      exact False.elim ((Finset.card_le_card hsub).not_gt hlt)
    · exact hp
  intro hp
  refine ⟨Or.inr hp, Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_union] at ha
    exact ha.1.resolve_left fun hx => (h a hx p hp).not_gt ha.2
  · intro hsub
    exact (lt_irrefl _) (Finset.mem_filter.mp (hsub hp)).2

lemma top_product {N w : ℕ} (hN : 0 < N) (hw : 0 < w) (hmin : N < w.minFac) :
    let X := N*w
    let top := X.primeFactors.filter
      (fun p => (X.primeFactors.filter (p < ·)).card < w.primeFactors.card)
    (∏ p ∈ top, p ^ X.factorization p) = w := by
  have hlarge : ∀ p ∈ w.primeFactors, N < p := by
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hmin.trans_le (Nat.minFac_le_of_dvd hpp.two_le hd)
  have hs : ∀ a ∈ N.primeFactors, ∀ b ∈ w.primeFactors, a < b := by
    intro a ha b hb
    exact lt_of_le_of_lt (Nat.le_of_dvd hN (Nat.mem_primeFactors.mp ha).2.1) (hlarge b hb)
  dsimp only
  rw [Nat.primeFactors_mul hN.ne' hw.ne', top_set hs]
  refine Eq.trans (Finset.prod_congr rfl ?_) (Nat.prod_primeFactors_pow_factorization hw.ne').symm
  intro p hp
  have hnd : ¬ p ∣ N := fun hd => (hlarge p hp).not_ge (Nat.le_of_dvd hN hd)
  rw [Nat.factorization_mul hN.ne' hw.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]

lemma inverse_value {c X D S : ℕ} (hlt : X < S) (he : X * c^2 = D*S+1) :
    ZMod.val (((c : ZMod S) ^ 2)⁻¹) = X := by
  have hmod : (c : ZMod S) ^ 2 * X = 1 := by
    have he' := congrArg (fun u : ℕ => (u : ZMod S)) he
    push_cast at he'
    rw [ZMod.natCast_self, mul_zero, zero_add, mul_comm] at he'
    exact he'
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ hmod, ZMod.val_natCast_of_lt hlt]

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- Even before assigning exponents, replacing each geometric factor by
-- its infinite limit must make the product too large. Its integer gap
-- forces at least one component below k times the radical.
lemma radical_bounds {q n : ℕ} (hq : Odd q) (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hk : 0 < n.primeFactors.card)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    (q+1) * (∏ p ∈ n.primeFactors, (p-1)) < q * (∏ p ∈ n.primeFactors, p) ∧
    q * (∏ p ∈ n.primeFactors, (p*p+p+1)) < (q+1) * (∏ p ∈ n.primeFactors, p*p) ∧
    ∃ p ∈ n.primeFactors, (p ^ n.factorization p)^2 <
      n.primeFactors.card * ∏ t ∈ n.primeFactors, t := by
  let f := fun p : ℕ => (p ^ n.factorization p)^2
  let u := n.primeFactors.toList.map (fun p => (p,f p,sigma 1 (f p)))
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
  have hlarge : ∀ p ∈ n.primeFactors, q+1 < p := by
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hmin.trans_le (Nat.minFac_le_of_dvd hpp.two_le hd)
  have hv : ∀ x ∈ u, 2 ≤ x.1 ∧ Odd x.1 ∧ x.1 ≤ x.2.1 ∧ Odd x.2.2 ∧
      (x.1-1)*x.2.2+1 = x.1*x.2.1 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hmem := Finset.mem_toList.mp hp
    obtain ⟨hpp,hd,h0⟩ := Nat.mem_primeFactors.mp hmem
    have hl := hlarge p hmem
    have hpo := Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left (by omega))
    refine ⟨hpp.two_le,hpo,?_,odd_sigma_pow hpp hpo _,sigma_sq_ident hpp⟩
    exact (Nat.le_self_pow (hpp.factorization_pos_of_dvd h0 hd).ne' p).trans
      (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _)
  have hlen : u.length = n.primeFactors.card := by simp [u]
  have hW : (u.map (fun x => x.2.1)).prod = n^2 := by
    dsimp only [u]
    rw [List.map_map, Finset.prod_map_toList]
    change (∏ p ∈ n.primeFactors, (p ^ n.factorization p)^2) = n^2
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)]
  have hS : (u.map (fun x => x.2.2)).prod = sigma 1 (n^2) := by
    dsimp only [u]
    rw [List.map_map, Finset.prod_map_toList]
    change (∏ p ∈ n.primeFactors, sigma 1 (f p)) = sigma 1 (n^2)
    have hw : (∏ p ∈ n.primeFactors, f p) = n^2 := by
      simpa only [u, List.map_map, Finset.prod_map_toList, Function.comp_def] using hW
    conv_rhs => rw [← hw]
    symm
    apply isMultiplicative_sigma.map_prod
    intro p hp r hr hne
    have hpr := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ hpr)
  let P := (u.map (fun x => x.1-1)).prod
  let R := ∏ p ∈ n.primeFactors, p
  have hR : (u.map (fun x => x.1)).prod = R := by
    dsimp only [u]
    rw [List.map_map, Finset.prod_map_toList]
    rfl
  obtain ⟨hwp,hpp,hro,hpw,hstrict,hup,hF⟩ := event_products hv
  rw [hW] at hwp hpw hstrict hup hF
  rw [hR] at hro hup hF
  rw [hS] at hup hF
  have hpw' : P < n^2 := by
    refine lt_of_le_of_ne hpw fun h => ?_
    have he := hstrict h
    rw [he] at hlen
    simp at hlen
    omega
  have hL : 0 < (q+1)*P := Nat.mul_pos (Nat.succ_pos q) hpp
  have hgap : (q+1)*P < q*R := by
    have hne : (q+1)*P ≠ q*R :=
      fun e => Nat.not_even_iff_odd.mpr (hq.mul hro) (e ▸ hq.add_one.mul_right P)
    refine lt_of_not_ge fun h => ?_
    have hlt := lt_of_le_of_ne h (Ne.symm hne)
    have hlt' : q*R+1 ≤ (q+1)*P := hlt
    change sigma 1 (n^2)*P ≤ n^2*R at hup
    nlinarith only [Nat.mul_le_mul_right (n^2) hlt', Nat.mul_le_mul_left q hup,
      congrArg (fun z => z*P) hb, hpw']
  have hP : P = ∏ p ∈ n.primeFactors, (p-1) := by
    dsimp only [P,u]
    rw [List.map_map, Finset.prod_map_toList]
    rfl
  refine ⟨by rw [← hP]; exact hgap, ?_, ?_⟩
  · have hcomp (p : ℕ) (hp : p ∈ n.primeFactors) :
        (p*p+p+1) * f p ≤ (p*p) * sigma 1 (f p) := by
      obtain ⟨hpp,hd,hn0⟩ := Nat.mem_primeFactors.mp hp
      exact (min_power_bounds hpp (hpp.factorization_pos_of_dvd hn0 hd)).1
    have hl := Finset.prod_le_prod (s := n.primeFactors)
      (fun p _ => Nat.zero_le _) hcomp
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at hl
    dsimp only [u] at hW hS
    rw [List.map_map, Finset.prod_map_toList] at hW hS
    change (∏ p ∈ n.primeFactors, f p) = n^2 at hW
    change (∏ p ∈ n.primeFactors, sigma 1 (f p)) = sigma 1 (n^2) at hS
    rw [hW,hS] at hl
    let U := ∏ p ∈ n.primeFactors, p*p
    have hu : 0 < U := Finset.prod_pos fun p hp =>
      Nat.mul_pos (Nat.prime_of_mem_primeFactors hp).pos (Nat.prime_of_mem_primeFactors hp).pos
    apply Nat.lt_of_mul_lt_mul_right (a := n^2)
    have he := congrArg (fun t => t * U) hb
    dsimp [U] at he hu
    nlinarith only [Nat.mul_le_mul_left q hl, hu, he]
  have hs : q*sigma 1 (n^2)*P < (q+1)*P*n^2 := by
    nlinarith only [congrArg (fun z => z*P) hb,show 0 < P from hpp]
  obtain ⟨x,hx,hsm⟩ := small_event hL hgap (show q*R = q*R by rfl) hs (by omega) hF
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hmem := Finset.mem_toList.mp hp
  refine ⟨p,hmem,?_⟩
  change p * f p < u.length * ((q+1)*P+1) at hsm
  rw [hlen] at hsm
  have h1 := Nat.mul_le_mul_left n.primeFactors.card
    (show (q+1)*P+1 ≤ q*R from hgap)
  have h2 := Nat.mul_le_mul_right (n.primeFactors.card*R) (show q ≤ p by
    have := hlarge p hmem
    omega)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  change p*f p < p*(n.primeFactors.card*R)
  nlinarith only [hsm,h1,h2]

lemma peak_exponent {q n : ℕ} (hmin : q+1 < n.minFac)
    (hk : 0 < n.primeFactors.card) (heven : Even n.primeFactors.card)
    (hcap : ∀ p ∈ n.primeFactors, (p ^ n.factorization p)^2 <
      n.primeFactors.card * (q+1) * ∏ t ∈ n.primeFactors, t) :
    2 * n.factorization (n.primeFactors.sup id) ≤ n.primeFactors.card := by
  let p := n.primeFactors.sup id
  let k := n.primeFactors.card
  have hmem : p ∈ n.primeFactors := by
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup n.primeFactors (Finset.card_pos.mp hk) id
    dsimp only [p]
    rw [he]
    exact hx
  have hle : ∀ t ∈ n.primeFactors, t ≤ p :=
    fun _ ht => Finset.le_sup (f := id) ht
  have hkp : k ≤ p := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 p := fun t ht =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors ht).pos,hle t ht⟩
    simpa [k] using Finset.card_le_card hsub
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have hq := hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)
  have hR : (∏ t ∈ n.primeFactors, t) ≤ p^k := by
    simpa [k] using Finset.prod_le_prod (s := n.primeFactors) (f := id) (g := fun _ => p)
      (fun _ _ => Nat.zero_le _) hle
  have hb : (p ^ n.factorization p)^2 < p^(k+2) := by
    refine (hcap p hmem).trans_le ?_
    rw [pow_add, pow_two, Nat.mul_comm (p^k)]
    exact Nat.mul_le_mul (Nat.mul_le_mul hkp hq.le) hR
  rw [← pow_mul] at hb
  have hlt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hb
  obtain ⟨j,hj⟩ := heven
  change 2 * n.factorization p ≤ k
  change k = j + j at hj
  omega

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma bisect (f : ℕ → ℕ) {s : Finset ℕ} {j : ℕ} (hk : s.card = 2*j) :
    ∃ u v : Finset ℕ, u ∪ v = s ∧ Disjoint u v ∧ u.card = j ∧ v.card = j ∧
      u.prod f ≤ v.prod f := by
  obtain ⟨u,hu,huc⟩ := Finset.exists_subset_card_eq (show j ≤ s.card by omega)
  let v := s \ u
  have hv : u ∪ v = s := by ext x; simp [v]; grind
  have hd : Disjoint u v :=
    Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 hp
  have hvc : v.card = j := by
    rw [show v = s \ u from rfl, Finset.card_sdiff_of_subset hu]
    omega
  rcases le_total (u.prod f) (v.prod f) with h | h
  · exact ⟨u,v,hv,hd,huc,hvc,h⟩
  · exact ⟨v,u,(Finset.union_comm _ _).trans hv,hd.symm,hvc,huc,h⟩

-- Given two components whose squares differ by a factor larger than N,
-- put the smaller of them with the lighter half of the remaining bases.
lemma gap_bisection {s : Finset ℕ} {j p r N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, 0 < f x) (hk : s.card = 2*j) (hN : 0 < N)
    (hp : p ∈ s) (hr : r ∈ s) (hgap : N*(f r)^2 < (f p)^2) :
    ∃ u v : Finset ℕ, u ∪ v = s ∧ Disjoint u v ∧ u.card = j ∧ v.card = j ∧
      N*(u.prod f)^2 < (v.prod f)^2 := by
  have hne : p ≠ r := by
    rintro rfl
    exact hgap.not_ge (Nat.le_mul_of_pos_left _ hN)
  let z := (s.erase p).erase r
  have hz : z.card = 2*(j-1) := by
    dsimp [z]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hr⟩),
      Finset.card_erase_of_mem hp]
    omega
  obtain ⟨u,v,hev,hd,hu,hv,hprod⟩ := bisect f hz
  have hex : ∀ x, (x ∈ u ∨ x ∈ v) ↔ (x ≠ r ∧ x ≠ p ∧ x ∈ s) := by
    intro x
    rw [← Finset.mem_union, hev]
    simp only [z, Finset.mem_erase]
  have hr' : r ∉ u := fun h => ((hex r).mp (Or.inl h)).1 rfl
  have hp' : p ∉ v := fun h => ((hex p).mp (Or.inr h)).2.1 rfl
  have hj : 0 < j := by have := Finset.card_pos.mpr (show s.Nonempty from ⟨p,hp⟩); omega
  refine ⟨insert r u, insert p v, ?_,?_,?_,?_,?_⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    have := hex x
    grind
  · rw [Finset.disjoint_left] at hd ⊢
    intro x hx hx'
    simp only [Finset.mem_insert] at hx hx'
    have := hex x
    grind
  · rw [Finset.card_insert_of_notMem hr', hu]; omega
  · rw [Finset.card_insert_of_notMem hp', hv]; omega
  · have hu0 : 0 < u.prod f :=
      Finset.prod_pos fun p hp => hf p ((hex p).mp (Or.inl hp)).2.2
    have hg := Nat.mul_lt_mul_of_pos_right hgap (pow_pos hu0 2)
    rw [Finset.prod_insert hr', Finset.prod_insert hp', mul_pow, mul_pow, ← mul_assoc]
    exact hg.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 2))

lemma group_equal {n N j : ℕ} (hn : 1 < n) (hN : 0 < N) (hmin : N < n.minFac)
    (hj : 0 < j) (hk : n.primeFactors.card = 2*j) :
    ∃ y c : ℕ, 0 < y ∧ 1 < c ∧ n = y*c ∧ Nat.Coprime y c ∧
      y.primeFactors.card = j ∧ c.primeFactors.card = j ∧
      N < y.minFac ∧ N < c.minFac ∧ y ≤ c ∧
      (N*y^2 < c^2 ∨ ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
        (p ^ n.factorization p)^2 ≤ N*(r ^ n.factorization r)^2) := by
  let f := fun p : ℕ => p ^ n.factorization p
  have hf : ∀ p ∈ n.primeFactors, 0 < f p := by
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  let close := ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, (f p)^2 ≤ N*(f r)^2
  have hex : ∃ u v : Finset ℕ, u ∪ v = n.primeFactors ∧ Disjoint u v ∧
      u.card = j ∧ v.card = j ∧ u.prod f ≤ v.prod f ∧
      (N*(u.prod f)^2 < (v.prod f)^2 ∨ close) := by
    by_cases h : close
    · obtain ⟨u,v,huv,hd,hu,hv,hle⟩ := bisect f hk
      exact ⟨u,v,huv,hd,hu,hv,hle,Or.inr h⟩
    dsimp only [close] at h
    push Not at h
    obtain ⟨p,hp,r,hr,hgap⟩ := h
    obtain ⟨u,v,huv,hd,hu,hv,hl⟩ := gap_bisection hf hk hN hp hr hgap
    refine ⟨u,v,huv,hd,hu,hv,?_,Or.inl hl⟩
    by_contra! hbad
    exact hl.not_ge ((Nat.pow_le_pow_left hbad.le _).trans (Nat.le_mul_of_pos_left _ hN))
  obtain ⟨u,v,huv,hd,hu,hv,hle,hgap⟩ := hex
  have hus : u ⊆ n.primeFactors := by rw [← huv]; exact Finset.subset_union_left
  have hvs : v ⊆ n.primeFactors := by rw [← huv]; exact Finset.subset_union_right
  obtain ⟨hy,huy⟩ := block_primes u hus
  obtain ⟨hc,hvc⟩ := block_primes v hvs
  have hy1 : 1 < u.prod f := lt_of_le_of_lt hN (large_block hmin _ hus (by omega))
  have hc1 : 1 < v.prod f := hy1.trans_le hle
  refine ⟨u.prod f,v.prod f,hy,hc1,?_,?_,?_,?_,?_,?_,hle,hgap⟩
  · rw [← Finset.prod_union hd, huv]
    exact Nat.prod_primeFactors_pow_factorization (by omega)
  · rw [← Nat.disjoint_primeFactors hy.ne' hc.ne',huy,hvc]
    exact hd
  · rw [huy,hu]
  · rw [hvc,hv]
  · have hmf : (u.prod f).minFac ∈ (u.prod f).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hy1.ne',Nat.minFac_dvd _,hy.ne'⟩
    rw [huy] at hmf
    obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp (hus hmf)
    exact hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd')
  · have hmf : (v.prod f).minFac ∈ (v.prod f).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hc1.ne',Nat.minFac_dvd _,hc.ne'⟩
    rw [hvc] at hmf
    obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp (hvs hmf)
    exact hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd')

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma sq_min {N y : ℕ} (hy : 0 < y) (hmin : N < y.minFac) :
    N < (y^2).minFac := by
  by_cases h : y = 1
  · simpa [h] using hmin
  have hp := Nat.minFac_prime (one_lt_pow' (show 1 < y by omega) (show 2 ≠ 0 by decide)).ne'
  exact hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le (hp.dvd_of_dvd_pow (Nat.minFac_dvd _)))

lemma read_small {q y c : ℕ} (hy : 0 < y) (hc : 1 < c) (hcop : Nat.Coprime y c)
    (hmy : q+1 < y.minFac) (hsmall : (q+1)*y^2 < c^2)
    (hb : (q+1)*(y*c)^2 = q*sigma 1 ((y*c)^2)+1) :
    let S := sigma 1 (c^2)
    let X := ZMod.val (((c : ZMod S)^2)⁻¹)
    let P := X.primeFactors.filter
      (fun p => (X.primeFactors.filter (p < ·)).card < y.primeFactors.card)
    let W := ∏ p ∈ P, p ^ X.factorization p
    X = (q+1)*y^2 ∧ W = y^2 ∧ X / W = q+1 ∧ X*c^2 / S = q*sigma 1 W := by
  rw [sigma_mul_coprime_sq hcop, mul_pow, ← mul_assoc, ← mul_assoc] at hb
  have hle : c^2 ≤ sigma 1 (c^2) := by rw [parts]; omega
  have hS : 1 < sigma 1 (c^2) := (one_lt_pow' hc (show 2 ≠ 0 by decide)).trans_le hle
  have hX := inverse_value (hsmall.trans_le hle) hb
  have hy2 := pow_pos hy 2
  have hW := top_product (Nat.succ_pos q) hy2 (sq_min hy hmy)
  dsimp only at hW
  rw [Nat.primeFactors_pow _ (by decide)] at hW
  dsimp only
  rw [hX,hW,Nat.mul_div_cancel _ hy2,hb, Nat.add_comm (_ * _) 1,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hS, zero_add]
  exact ⟨rfl,rfl,rfl,rfl⟩

end LevelSq

namespace LevelSq

lemma positive_sum {k : ℕ} (u : Fin k → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (hprod : 1 < ∏ i, u i) : 0 < ∑ i, (u i - 1) := by
  apply Real.one_lt_exp_iff.mp
  rw [Real.exp_sum]
  refine hprod.trans_le (Finset.prod_le_prod (fun i _ => h0 i) fun i _ => ?_)
  simpa using Real.add_one_le_exp (u i - 1)

-- For k at least four, the distances from any one rank to the other
-- ranks sum to at least k. One of the other ranks is at distance ≥ 2.
lemma rank_distances {k : ℕ} (hk : 4 ≤ k) (i : Fin k) :
    (k : ℝ) ≤ ∑ j : Fin k, |(i.val : ℝ) - j.val| := by
  have hex : ∃ t : Fin k, t.val+2 ≤ i.val ∨ i.val+2 ≤ t.val := by
    by_cases h : 2 ≤ i.val
    · exact ⟨⟨0,by omega⟩,Or.inl h⟩
    · exact ⟨⟨k-1,by omega⟩,Or.inr (by dsimp; omega)⟩
  obtain ⟨t,ht⟩ := hex
  have hstep (j : Fin k) :
      (1 : ℝ) - (if j = i then 1 else 0) + (if j = t then 1 else 0)
        ≤ |(i.val : ℝ) - j.val| := by
    by_cases hj : j = i
    · simp [hj, show i ≠ t by omega]
    by_cases ht' : j = t
    · subst j
      rw [if_neg hj, if_pos rfl, abs_eq_max_neg]
      rcases ht with h | h
      · apply le_max_of_le_left
        have hh : (t.val : ℝ)+2 ≤ i.val := by exact_mod_cast h
        linarith
      · apply le_max_of_le_right
        have hh : (i.val : ℝ)+2 ≤ t.val := by exact_mod_cast h
        linarith
    rw [if_neg hj,if_neg ht',abs_eq_max_neg]
    rcases (show j.val+1 ≤ i.val ∨ i.val+1 ≤ j.val by omega) with h | h
    · apply le_max_of_le_left
      have hh : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
      linarith
    · apply le_max_of_le_right
      have hh : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hstep j
  simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib] using h

lemma covariance_sum {k : ℕ} (c w : Fin k → ℝ) :
    (∑ i, ∑ j, (c j-c i)*(w i-w j)) =
      2*(∑ i, c i)*(∑ i, w i) - 2*k*∑ i, c i*w i := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma covariance_positive {k : ℕ} (hk : 4 ≤ k) (c w z : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    (hinc : ∀ i j : Fin k, i < j → (j.val : ℝ)-i.val ≤ c j-c i)
    (hdec : ∀ i j : Fin k, i < j → z i+z j ≤ w i-w j)
    (hh : 0 < ∑ i, (c i*w i+z i)) : 0 < ∑ i, c i := by
  let D := fun i j : Fin k => |(i.val : ℝ) - j.val|
  have hdir (i j : Fin k) (h : i < j) :
      D i j * (z i+z j) ≤ (c j-c i)*(w i-w j) := by
    have h' : (i.val : ℝ) < j.val := by exact_mod_cast h
    dsimp only [D]
    rw [abs_of_neg (by linarith : (i.val : ℝ)-j.val < 0), neg_sub]
    exact mul_le_mul (hinc i j h) (hdec i j h) (add_nonneg (hz _) (hz _))
      ((sub_nonneg.mpr h'.le).trans (hinc i j h))
  have hd (i j : Fin k) : D i j * (z i+z j) ≤ (c j-c i)*(w i-w j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hdir i j h
    · simp [D]
    · rw [show D i j = D j i from abs_sub_comm _ _, add_comm (z i)]
      exact (hdir j i h).trans_eq (by ring)
  have hm : (k : ℝ)*(∑ i, z i) ≤ ∑ i, ∑ j, D i j*z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rank_distances hk i) (hz i)
  have he : (∑ i, ∑ j, D i j*z j) = ∑ i, ∑ j, D i j*z i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => congrArg (· * _) (abs_sub_comm _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hd i j
  simp only [mul_add, Finset.sum_add_distrib, he, covariance_sum] at hsum
  rw [Finset.sum_add_distrib] at hh
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  by_contra! hn
  have hnp := mul_nonpos_of_nonpos_of_nonneg hn
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i))
  nlinarith only [hnp, hm, hsum, mul_pos hkp hh]

end LevelSq

namespace LevelSq

-- The loss from replacing a full geometric series by its first three
-- terms is absorbed by the separation of two distinct odd primes.
lemma two_weights {x y b d : ℝ} (hx : 2 ≤ x) (hxy : x+2 ≤ y)
    (hb : 1 < b) (hbd : b ≤ d) :
    1/((b-1)*(x*x+x+1)) + 1/((d-1)*(y*y+y+1)) ≤
      (x+1)/((b-1)*(x*x+x+1)) - (y+1)/((d-1)*(y*y+y+1)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hb0 : 0 < b-1 := by linarith
  have hd0 : 0 < d-1 := by linarith
  have hbase : (y+2)*(x*x+x+1) ≤ x*(y*y+y+1) := by
    have hn : 0 ≤ x*y+2*x-1 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hn,hx]
  have he : (y+2)/((d-1)*(y*y+y+1)) ≤ x/((b-1)*(x*x+x+1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul hbase (sub_le_sub_right hbd 1) hb0.le (by positivity)
    nlinarith only [hm]
  rw [show y+2 = (y+1)+1 by ring, add_div] at he
  rw [add_div]
  linarith

lemma prime_mean {k : ℕ} (hk : 4 ≤ k) (x b : Fin k → ℝ)
    (hx : ∀ i, 2 ≤ x i) (hb : ∀ i, 1 < b i)
    (hstep : ∀ i j : Fin k, i < j → 2*((j.val : ℝ)-i.val) ≤ x j-x i)
    (hb' : ∀ i j : Fin k, b j-b i = (j.val : ℝ)-i.val)
    (hprod : 1 < ∏ i, (b i/(b i-1)) * (x i*x i/(x i*x i+x i+1))) :
    (∑ i, b i) < ∑ i, x i := by
  let c := fun i => x i-b i
  let w := fun i => (x i+1)/((b i-1)*(x i*x i+x i+1))
  let z := fun i => 1/((b i-1)*(x i*x i+x i+1))
  have hx0 : ∀ i, 0 < x i := fun i => lt_of_lt_of_le (by norm_num) (hx i)
  have hb0 : ∀ i, 0 < b i-1 := fun i => sub_pos.mpr (hb i)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    have := hx0 i
    have := hb0 i
    positivity
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    dsimp [z]
    have := hx0 i
    have := hb0 i
    positivity
  have hinc : ∀ i j : Fin k, i < j → (j.val : ℝ)-i.val ≤ c j-c i := by
    intro i j hij
    dsimp [c]
    linarith only [hstep i j hij,hb' i j]
  have hdec : ∀ i j : Fin k, i < j → z i+z j ≤ w i-w j := by
    intro i j hij
    have hs : (i.val : ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    exact two_weights (hx i) (by linarith only [hstep i j hij,hs]) (hb i)
      (by linarith only [hb' i j,hs])
  have hp := positive_sum _ (fun i => by
    have := hx0 i
    have h1 := hb0 i
    have h2 : 0 < b i := by linarith
    positivity) hprod
  have hh : 0 < ∑ i, (c i*w i+z i) := by
    refine hp.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    dsimp [c,w,z]
    have h1 := hb0 i
    have h2 := hx0 i
    field_simp
    ring
  have h := covariance_positive hk c w z hw hz hinc hdec hh
  dsimp only [c] at h
  rwa [Finset.sum_sub_distrib, sub_pos] at h

end LevelSq

namespace LevelSq

lemma shift_telescope (x : ℝ) (hx : 0 < x) (m : ℕ) :
    (∏ i ∈ Finset.range m, (x+i+1)/(x+i)) = (x+m)/x := by
  induction m with
  | zero => simp [hx.ne']
  | succ m ih =>
    rw [Finset.prod_range_succ,ih]
    push_cast
    field_simp
    ring

lemma shift_sum (x : ℝ) (m : ℕ) :
    2 * (∑ i ∈ Finset.range m, (x+i+1)) = m*(2*x+m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

-- The consecutive integers k*q+1 through k*q+k have upper factors
-- whose product is exactly the ratio (q+1)/q.
lemma comparison_slots (k q : ℕ) (hk : 0 < k) (hq : 0 < q) :
    let b := fun i : Fin k => (k : ℝ)*q+i.val+1
    (∏ i, b i/(b i-1)) = ((q : ℝ)+1)/q ∧
    2*(∑ i, b i) = (k : ℝ)*(2*(k*q)+k+1) := by
  dsimp only
  simp only [add_sub_cancel_right]
  constructor
  · rw [Fin.prod_univ_eq_prod_range (fun i => (k*(q : ℝ)+i+1)/(k*(q : ℝ)+i)),
        shift_telescope _ (by positivity)]
    field_simp
  · rw [Fin.sum_univ_eq_sum_range (fun i => (k*(q : ℝ)+i+1)), shift_sum]

lemma odd_spacing {k : ℕ} (p : Fin k → ℕ) (hmono : StrictMono p)
    (ho : ∀ i, Odd (p i)) (i j : Fin k) (hij : i < j) :
    2*((j.val : ℝ)-i.val) ≤ (p j : ℝ) - p i := by
  have aux : ∀ l : ℕ, ∀ h : l < k, i.val ≤ l → p i + 2*l ≤ p ⟨l,h⟩ + 2*i.val := by
    intro l
    induction l with
    | zero =>
      intro h hi
      have h0 : i = ⟨0,h⟩ := Fin.ext (by dsimp; omega)
      subst i
      exact le_rfl
    | succ l ih =>
      intro h hi
      by_cases hl : i.val = l+1
      · have heq : i = ⟨l+1,h⟩ := Fin.ext hl
        subst i
        exact le_rfl
      let a : Fin k := ⟨l,by omega⟩
      let b : Fin k := ⟨l+1,h⟩
      have hlt : p a < p b := hmono (show a < b from Nat.lt_succ_self _)
      have ha := Nat.odd_iff.mp (ho a)
      have hb := Nat.odd_iff.mp (ho b)
      have hh : p i + 2*l ≤ p a + 2*i.val := ih _ (by omega)
      change p i + 2*(l+1) ≤ p b + 2*i.val
      omega
  have h : p i + 2*j.val ≤ p j + 2*i.val := aux j.val j.isLt hij.le
  have hr : (p i : ℝ) + 2*j.val ≤ (p j : ℝ) + 2*i.val := by exact_mod_cast h
  linarith

end LevelSq

namespace LevelSq

-- Comparison with the two extreme weights. An interior point that is
-- r away from both endpoints saves at least min u v * r in the error.
lemma range_one {a b u v d m r : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hud : -u+r ≤ d) (hdv : d ≤ v-r) :
    a*(u+v)*d + (b-a)*min u v*r ≤ a*b*(u+v)*(d/m) + (b-a)*u*(v-d) := by
  have hm := ha.trans_le ham
  have hb := hm.trans_le hmb
  have hab := sub_nonneg.mpr (ham.trans hmb)
  have hR := add_nonneg hu hv
  rcases le_total 0 d with hd | hd
  · apply add_le_add
    · rw [← mul_div_assoc, le_div_iff₀ hm]
      nlinarith only [mul_le_mul_of_nonneg_left hmb (show 0 ≤ a*(u+v)*d by positivity)]
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left ..) hab) (by linarith) hr
        (mul_nonneg hab hu)
  · have h1 : b*(u+v)*d ≤ a*b*(u+v)*(d/m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm]
      have hx : b*(u+v)*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
      nlinarith only [mul_le_mul_of_nonpos_left ham hx]
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right u v) hab)
      (show r ≤ d+u by linarith) hr (mul_nonneg hab hv)
    nlinarith only [h1,h2]

lemma two_interior {u v k : ℝ} (hk : 4 ≤ k) (hv : 0 ≤ v)
    (hr : 3 ≤ u+v) :
    4*(k*u*v-u-2*min u v) ≤ (k*(u+v)-4)*(u+v) := by
  have h := mul_le_mul_of_nonneg_right hk (sq_nonneg (v-u))
  rcases le_total u v with hle | hle
  · rw [min_eq_left hle]
    have hv' : 1 ≤ v := by linarith
    nlinarith only [h,sq_nonneg (v-u-1),hv']
  · rw [min_eq_right hle]
    nlinarith only [h,sq_nonneg (v-u),hv]

lemma weighted_range {k : ℕ} (d m r : Fin k → ℝ) (hk : 4 ≤ (k : ℝ))
    {a b u v : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ham : ∀ i, a ≤ m i) (hmb : ∀ i, m i ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 3 ≤ u+v)
    (hr : ∀ i, 0 ≤ r i) (hsr : ∑ i, r i = 2)
    (hud : ∀ i, -u+r i ≤ d i) (hdv : ∀ i, d i ≤ v-r i)
    (hs : 1 ≤ ∑ i, d i) (ht : (∑ i, d i/m i) < 0) :
    4*a < (b-a)*(k*(u+v)-4) := by
  have hb := ha.trans_le hab
  have hR0 : 0 < u+v := by linarith
  have hba := sub_nonneg.mpr hab
  have hs1 := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    range_one ha (ham i) (hmb i) hu hv (hr i) (hud i) (hdv i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsr] at hs1
  have hs2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ a*(u+v) by positivity)
  have hs3 := mul_neg_of_pos_of_neg (show 0 < a*b*(u+v) by positivity) ht
  have hs4 := mul_le_mul_of_nonneg_left hs (mul_nonneg hba hu)
  have h1 : a*(u+v) < (b-a)*(k*u*v-u-2*min u v) := by
    nlinarith only [hs1,hs2,hs3,hs4]
  have hh := mul_le_mul_of_nonneg_left (two_interior hk hv hR) hba
  apply lt_of_mul_lt_mul_right _ hR0.le
  nlinarith only [h1,hh]

lemma spread_bound {k q L P : ℝ} (hk : 4 ≤ k)
    (hL : 1 < L) (hP : k*q+k ≤ P) (hd : 2*(k-1) ≤ P-L)
    (hr : 4*((k*q+1)*(L-1)) <
      ((k*q+k)*(P-1) - (k*q+1)*(L-1))*(k*((k*q+1-L)+(P-(k*q+k)))-4)) :
    4*q+(k-1)^2+3 < (P-L)^2 := by
  let D := P-L
  let R := D-(k-1)
  let A := L-1
  have hA : 0 < A := by dsimp [A]; linarith
  have hk0 : 0 < k := by linarith
  have hD : 0 < D := by dsimp [D]; linarith
  have hR : 3 ≤ R := by dsimp [R,D]; linarith
  have hR0 : 0 < R := by linarith
  have hkr : 0 ≤ k*R-4 := by nlinarith only [hk,hR]
  have hqA : k*q ≤ A+R := by dsimp [A,R,D]; linarith
  by_contra! hf
  change D^2 ≤ 4*q+(k-1)^2+3 at hf
  have hbase : 3*k + 4*R ≤ k*(k-1)*R := by
    have h1 : 3*k ≤ k*R := by nlinarith only [mul_le_mul_of_nonneg_left hR hk0.le]
    have h2 : 4*R ≤ k*R := mul_le_mul_of_nonneg_right hk hR0.le
    have h3 := mul_le_mul_of_nonneg_right (show 2 ≤ k-1 by linarith) (mul_pos hk0 hR0).le
    nlinarith only [h1,h2,h3]
  have hbound : k*D*R ≤ 4*A := by
    have h1 := mul_le_mul_of_nonneg_left hf hk0.le
    dsimp only [R] at hbase hqA ⊢
    nlinarith only [h1,hbase,hqA]
  have hb : (k*q+k)*(P-1)-(k*q+1)*(L-1) ≤ A*(D+(k-1))+D*(D+1) := by
    have h := mul_le_mul_of_nonneg_right hP hD.le
    dsimp only [A,D] at h ⊢
    nlinarith only [h]
  have hb' := mul_le_mul_of_nonneg_right hb hkr
  have hb'' : D*(D+1)*(k*R-4) ≤ 4*A*(D+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hbound (show 0 ≤ D+1 by positivity),
      mul_nonneg hD.le (show 0 ≤ D+1 by positivity)]
  have he : (k*q+1-L)+(P-(k*q+k)) = R := by dsimp [R,D]; ring
  rw [he] at hr
  have hmain : 4*(k*q+1)*A < A*((D+k-1)*(k*R-4)+4*(D+1)) := by
    change 4*((k*q+1)*A) < _ at hr
    nlinarith only [hr,hb',hb'']
  rw [mul_comm A] at hmain
  have hlast := lt_of_mul_lt_mul_right hmain hA.le
  dsimp only [R] at hlast
  nlinarith only [hlast,hk,mul_le_mul_of_nonneg_left hf hk0.le]

end LevelSq

namespace LevelSq

lemma upper_sum {k : ℕ} (x b : Fin k → ℝ)
    (hx : ∀ i, 1 < x i) (hb : ∀ i, 1 < b i)
    (hp : 1 < ∏ i, ((b i-1)/b i)*(x i/(x i-1))) :
    (∑ i, (x i-b i)/(b i*(x i-1))) < 0 := by
  have hs := positive_sum _ (fun i => by
    have hx1 := sub_pos.mpr (hx i)
    have hb1 := sub_pos.mpr (hb i)
    have hx0 : 0 < x i := by linarith
    have hb0 : 0 < b i := by linarith
    positivity) hp
  rw [← neg_pos,← Finset.sum_neg_distrib]
  refine hs.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hx1 := sub_pos.mpr (hx i)
  have hb0 : 0 < b i := lt_trans zero_lt_one (hb i)
  field_simp
  ring

lemma ordered_bound {k : ℕ} {q : ℝ} (hk : 4 ≤ k) (x b : Fin k → ℝ)
    (hx : ∀ i, 2 ≤ x i) (hb : ∀ i, 1 < b i)
    (hstep : ∀ i j : Fin k, i < j → 2*((j.val : ℝ)-i.val) ≤ x j-x i)
    (hslots : ∀ i : Fin k, b i = k*q+i.val+1)
    (hs : 1 ≤ ∑ i, (x i-b i)) (ht : (∑ i, (x i-b i)/(b i*(x i-1))) < 0)
    (f l : Fin k) (hf : f.val = 0) (hl : l.val+1 = k) :
    4*q+((k : ℝ)-1)^2+3 < (x l-x f)^2 := by
  have hkr : 4 ≤ (k : ℝ) := by exact_mod_cast hk
  let m := fun i => b i * (x i-1)
  let d := fun i => x i-b i
  have hbf : b f = k*q+1 := by simp [hslots,hf]
  have hbl : b l = k*q+k := by
    have he : (l.val : ℝ)+1 = k := by exact_mod_cast hl
    rw [hslots]
    linarith
  have hinc (i j : Fin k) (hij : i ≤ j) :
      x i ≤ x j ∧ b i ≤ b j ∧ d i ≤ d j ∧ m i ≤ m j := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
    have hv : (i.val : ℝ) < j.val := by exact_mod_cast hlt
    have he := hstep i j hlt
    have h1 : x i ≤ x j := by linarith
    have h2 : b i ≤ b j := by rw [hslots,hslots]; linarith
    refine ⟨h1,h2,?_,mul_le_mul h2 (sub_le_sub_right h1 _) (by linarith [hx i]) (by linarith [hb j])⟩
    dsimp only [d]
    rw [hslots,hslots]
    linarith
  have hf' (i : Fin k) : f ≤ i := by omega
  have hl' (i : Fin k) : i ≤ l := by omega
  have hm (i : Fin k) : 0 < m i :=
    mul_pos (lt_trans zero_lt_one (hb i)) (by linarith [hx i])
  have hu : 0 < -d f := by
    by_contra! h
    apply ht.not_ge
    refine Finset.sum_nonneg fun i _ => div_nonneg ?_ (hm i).le
    exact le_trans (by linarith : 0 ≤ d f) (hinc f i (hf' i)).2.2.1
  have hv : 0 < d l := by
    by_contra! h
    have h0 : (∑ i, d i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      ((hinc i l (hl' i)).2.2.1).trans h
    change 1 ≤ ∑ i, d i at hs
    linarith
  have hfl : f < l := by omega
  have hlr : (l.val : ℝ)+1 = k := by exact_mod_cast hl
  have hdx : 2*((k : ℝ)-1) ≤ x l - x f := by
    have hstep' := hstep f l hfl
    rw [hf,Nat.cast_zero] at hstep'
    linarith
  have hR : 3 ≤ -d f + d l := by
    dsimp only [d]
    linarith
  have hjump (i j : Fin k) (hij : i < j) : d i + 1 ≤ d j := by
    have hi : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    dsimp only [d]
    rw [hslots,hslots]
    linarith [hstep i j hij]
  let t : Fin k := ⟨1, by omega⟩
  let w : Fin k := ⟨2, by omega⟩
  let r := fun i : Fin k => (if i = t then (1 : ℝ) else 0) + (if i = w then 1 else 0)
  have hrr : ∑ i, r i = 2 := by
    dsimp only [r]
    rw [Finset.sum_add_distrib]
    norm_num
  have hri (i : Fin k) : 0 ≤ r i ∧ d f+r i ≤ d i ∧ d i ≤ d l-r i := by
    have ht1 : t.val = 1 := rfl
    have hw2 : w.val = 2 := rfl
    have hne : t ≠ w := by omega
    by_cases hit : i = t
    · subst i
      simp only [r, if_pos True.intro, if_neg hne]
      exact ⟨by norm_num,by linarith [hjump f t (by omega)],by linarith [hjump t l (by omega)]⟩
    by_cases hiw : i = w
    · subst i
      simp only [r, if_pos True.intro, if_neg hne.symm]
      exact ⟨by norm_num,by linarith [hjump f w (by omega)],by linarith [hjump w l (by omega)]⟩
    simp only [r, if_neg hit, if_neg hiw, add_zero, sub_zero]
    exact ⟨le_rfl,(hinc f i (hf' i)).2.2.1,(hinc i l (hl' i)).2.2.1⟩
  have h := weighted_range d m r hkr (hm f) (hinc f l (hf' l)).2.2.2
    (fun i => (hinc f i (hf' i)).2.2.2) (fun i => (hinc i l (hl' i)).2.2.2)
    hu.le hv.le hR (fun i => (hri i).1) hrr (fun i => by
      rw [neg_neg]
      exact (hri i).2.1) (fun i => (hri i).2.2) hs ht
  have hP : k*q+k ≤ x l := by dsimp only [d] at hv; linarith
  apply spread_bound hkr (by linarith [hx f]) hP hdx
  dsimp only [m,d] at h
  rw [hbf,hbl, neg_sub] at h
  exact h

end LevelSq

namespace LevelSq

lemma compare_products {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (p : Fin k → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hl : q * (∏ i, (p i*p i+p i+1)) < (q+1) * (∏ i, p i*p i))
    (hu : (q+1) * (∏ i, (p i-1)) < q * (∏ i, p i)) :
    let x := fun i => (p i : ℝ)
    let b := fun i : Fin k => (k : ℝ)*q+i.val+1
    (1 < ∏ i, (b i/(b i-1)) * (x i*x i/(x i*x i+x i+1))) ∧
    (1 < ∏ i, ((b i-1)/b i) * (x i/(x i-1))) := by
  let x := fun i => (p i : ℝ)
  let b := fun i : Fin k => (k : ℝ)*q+i.val+1
  have hxr (i) : 2 ≤ x i := by dsimp [x]; exact_mod_cast hp i
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hx1 (i) : 0 < x i-1 := by linarith [hxr i]
  have hx0 (i) : 0 < x i := by linarith [hxr i]
  have hpos : 0 < ∏ i, (x i*x i+x i+1) := by
    refine Finset.prod_pos fun i _ => ?_
    have := hx0 i
    positivity
  have hc : (q : ℝ) * (∏ i, (x i*x i+x i+1)) < (q+1 : ℝ) * (∏ i, x i*x i) := by
    dsimp [x]
    exact_mod_cast hl
  have hd : (q+1 : ℝ) * (∏ i, (x i-1)) < (q : ℝ) * (∏ i, x i) := by
    have hx : (∏ i, (x i-1)) = ∏ i, (↑(p i-1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hp i
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hx]
    dsimp [x]
    exact_mod_cast hu
  have hb : (∏ i, b i/(b i-1)) = ((q : ℝ)+1)/q := (comparison_slots k q hk hq).1
  have hb' : (∏ i, (b i-1)/b i) = (q : ℝ)/(q+1) := by
    have he := congrArg Inv.inv hb
    rw [← Finset.prod_inv_distrib] at he
    simpa only [inv_div] using he
  constructor
  · change 1 < ∏ i, (b i/(b i-1)) * (x i*x i/(x i*x i+x i+1))
    rw [Finset.prod_mul_distrib,hb,Finset.prod_div_distrib,div_mul_div_comm,
      lt_div_iff₀ (by positivity), one_mul]
    exact hc
  · have hpos' : 0 < ∏ i, (x i-1) := Finset.prod_pos fun i _ => hx1 i
    change 1 < ∏ i, ((b i-1)/b i) * (x i/(x i-1))
    rw [Finset.prod_mul_distrib,hb',Finset.prod_div_distrib,div_mul_div_comm,
      lt_div_iff₀ (by positivity), one_mul]
    exact hd

end LevelSq

namespace LevelSq

-- At least one unit of excess over the sum of the comparison progression
-- is necessary, but the inversely weighted sum has the opposite sign.
lemma progression {k q : ℕ} (hk : 4 ≤ k) (hq : 3 ≤ q)
    (p : Fin k → ℕ) (hp : ∀ i, 2 ≤ p i) (ho : ∀ i, Odd (p i)) (hmono : StrictMono p)
    (hlow : q * (∏ i, (p i*p i+p i+1)) < (q+1) * (∏ i, p i*p i))
    (hupp : (q+1) * (∏ i, (p i-1)) < q * (∏ i, p i))
    (f l : Fin k) (hf : f.val = 0) (hl : l.val+1 = k) :
    k*(2*(k*q)+k+1) < 2*(∑ i, p i) ∧ 4*q+(k-1)^2+3 < (p l - p f)^2 := by
  let x := fun i => (p i : ℝ)
  let b := fun i : Fin k => (k : ℝ)*q+i.val+1
  have hk0 : 0 < k := by omega
  have hq0 : 0 < q := by omega
  have hx (i) : 2 ≤ x i := by dsimp [x]; exact_mod_cast hp i
  have hb (i) : 1 < b i := by
    have h : 0 < (k : ℝ)*q+i.val := by positivity
    dsimp only [b]
    linarith
  have hstep := odd_spacing p hmono ho
  have ht (i j : Fin k) : b j-b i = (j.val : ℝ)-i.val := by dsimp [b]; ring
  obtain ⟨hprod1,hprod2⟩ := compare_products hk0 hq0 p hp hlow hupp
  have hm := prime_mean hk x b hx hb hstep ht hprod1
  constructor
  · have he : 2*(∑ i, b i) = (k : ℝ)*(2*(k*q)+k+1) :=
      (comparison_slots k q hk0 hq0).2
    have hh := he.symm.trans_lt (mul_lt_mul_of_pos_left hm (by norm_num : (0 : ℝ) < 2))
    dsimp only [x] at hh
    exact_mod_cast hh
  have hsum : 1 ≤ ∑ i, (x i-b i) := by
    have h : (∑ i : Fin k, (k*q+i.val+1)) < ∑ i, p i := by
      dsimp [b,x] at hm
      exact_mod_cast hm
    have hh : (∑ i, b i) + 1 ≤ ∑ i, x i := by
      dsimp [b,x]
      exact_mod_cast Nat.succ_le_of_lt h
    rw [Finset.sum_sub_distrib]
    linarith
  have hneg := upper_sum x b (fun i => lt_of_lt_of_le (by norm_num) (hx i)) hb hprod2
  have hr := ordered_bound hk x b hx hb hstep (fun _ => rfl) hsum hneg f l hf hl
  have hfl : p f ≤ p l := hmono.monotone (by omega)
  have hr' : 4*(q : ℝ)+((↑(k-1 : ℕ) : ℝ))^2+3 < (↑(p l-p f : ℕ) : ℝ)^2 := by
    rw [Nat.cast_sub hfl,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    exact hr
  exact_mod_cast hr'

end LevelSq

namespace LevelSq

-- Two endpoint estimates. Compare the square of each factor with a
-- telescoping ratio on the progression of odd integers starting at
-- the minimum, or ending at the maximum, of the support.
lemma left_factor {p d : ℕ} (hp : 2 ≤ p) (hd : d+3 ≤ 2*p) :
    d*p^2 ≤ (d+4)*(p-1)^2 := by
  have h := Nat.mul_le_mul_right (2*(p-1)+1) hd
  have he : p = (p-1)+1 := by omega
  set a := p-1
  rw [he] at h ⊢
  nlinarith only [h]

lemma right_factor {p t : ℕ} (hp : 2 ≤ p) (ht : p+1 ≤ t) :
    t*(p*p)^2 ≤ (t-2)*(p*p+p+1)^2 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ht
  have he : t-2 = a+1+b := by omega
  rw [he,hb,ha]
  ring_nf
  omega

lemma left_product (s : Finset ℕ) (d : ℕ)
    (hp : ∀ p ∈ s, 2 ≤ p ∧ Odd p ∧ d+3 ≤ 2*p) :
    d*(∏ p ∈ s, p)^2 ≤ (d+4*s.card)*(∏ p ∈ s, (p-1))^2 := by
  induction s using Finset.induction_on_min generalizing d with
  | empty => simp
  | insert p s hlt ih =>
    have hps : p ∉ s := fun h => (hlt p h).false
    obtain ⟨hp2,hpo,hpd⟩ := hp p (Finset.mem_insert_self ..)
    have hs : ∀ t ∈ s, 2 ≤ t ∧ Odd t ∧ d+4+3 ≤ 2*t := by
      intro t ht
      obtain ⟨ht2,hto,_⟩ := hp t (Finset.mem_insert_of_mem ht)
      refine ⟨ht2,hto,?_⟩
      have := hlt t ht
      rw [Nat.odd_iff] at hpo hto
      omega
    rw [Finset.prod_insert hps,Finset.prod_insert hps,Finset.card_insert_of_notMem hps,
      mul_pow,mul_pow,show d+4*(s.card+1) = d+4+4*s.card by omega]
    have h1 := Nat.mul_le_mul_right ((∏ t ∈ s, t)^2) (left_factor hp2 hpd)
    have h2 := Nat.mul_le_mul_left ((p-1)^2) (ih (d+4) hs)
    nlinarith only [h1,h2]

lemma right_product (s : Finset ℕ) (v : ℕ)
    (hp : ∀ p ∈ s, 2 ≤ p ∧ Odd p ∧ p+1 ≤ v) :
    v*(∏ p ∈ s, p*p)^2 + 2*s.card*(∏ p ∈ s, (p*p+p+1))^2 ≤
      v*(∏ p ∈ s, (p*p+p+1))^2 := by
  induction s using Finset.induction_on_max generalizing v with
  | empty => simp
  | insert p s hlt ih =>
    have hps : p ∉ s := fun h => (hlt p h).false
    obtain ⟨hp2,hpo,hpv⟩ := hp p (Finset.mem_insert_self ..)
    have hs : ∀ t ∈ s, 2 ≤ t ∧ Odd t ∧ t+1 ≤ v-2 := by
      intro t ht
      obtain ⟨ht2,hto,_⟩ := hp t (Finset.mem_insert_of_mem ht)
      refine ⟨ht2,hto,?_⟩
      have := hlt t ht
      rw [Nat.odd_iff] at hpo hto
      omega
    rw [Finset.prod_insert hps,Finset.prod_insert hps,Finset.card_insert_of_notMem hps,
      mul_pow,mul_pow]
    have h1 := Nat.mul_le_mul_right ((∏ t ∈ s, t*t)^2) (right_factor hp2 hpv)
    have h2 := Nat.mul_le_mul_left ((p*p+p+1)^2) (ih (v-2) hs)
    have h3 := congrArg (fun w => w*(p*p+p+1)^2*(∏ t ∈ s, (t*t+t+1))^2)
      (show v-2+2 = v by omega)
    nlinarith only [h1,h2,h3]

lemma endpoints {q n : ℕ} (hmin : 2 < n.minFac)
    (hu : (q+1) * (∏ p ∈ n.primeFactors, (p-1)) < q * (∏ p ∈ n.primeFactors, p))
    (hl : q * (∏ p ∈ n.primeFactors, (p*p+p+1)) < (q+1) * (∏ p ∈ n.primeFactors, p*p)) :
    let s := n.primeFactors
    (2*q+1)*(2*n.minFac-3) < 4*s.card*q^2 ∧
    2*s.card*(q+1)^2 < (2*q+1)*(s.sup id+1) := by
  let s := n.primeFactors
  have hp (p) (h : p ∈ s) : 2 ≤ p ∧ Odd p ∧ n.minFac ≤ p ∧ p ≤ s.sup id := by
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hh := Nat.minFac_le_of_dvd hpp.two_le hd
    exact ⟨hpp.two_le,Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left (by omega)),hh,
      Finset.le_sup (f := id) h⟩
  constructor
  · let d := 2*n.minFac-3
    have hd : 0 < d := by dsimp [d]; omega
    have h := left_product s d (by
      intro p h
      obtain ⟨h2,ho,hle,_⟩ := hp p h
      exact ⟨h2,ho,by dsimp [d]; omega⟩)
    have h1 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)) hd
    have h2 := Nat.mul_le_mul_left (q^2) h
    apply Nat.lt_of_mul_lt_mul_right (a := (∏ p ∈ s, (p-1))^2)
    dsimp only [s,d] at *
    nlinarith only [h1,h2]
  · let v := s.sup id+1
    have h := right_product s v (by
      intro p h
      obtain ⟨h2,ho,_,hle⟩ := hp p h
      exact ⟨h2,ho,Nat.succ_le_succ hle⟩)
    have h1 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0))
      (show 0 < v from Nat.succ_pos _)
    have h2 := Nat.mul_le_mul_left ((q+1)^2) h
    apply Nat.lt_of_mul_lt_mul_right (a := (∏ p ∈ s, (p*p+p+1))^2)
    dsimp only [v,s] at *
    nlinarith only [h1,h2]

end LevelSq

namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

-- No bound on the exponents is used. The prime support must
-- satisfy a sum bound and a span bound, and straddle the level k*q.
lemma spacing {n q : ℕ} (hq : 3 ≤ q) (hoq : Odd q) (hn : 1 < n)
    (hmin : q+1 < n.minFac) (hk : 4 ≤ n.primeFactors.card)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) :
    let s := n.primeFactors
    let k := s.card
    k*(2*(k*q)+k+1) < 2*(∑ p ∈ s, p) ∧ 4*q+(k-1)^2+3 < (s.sup id - n.minFac)^2 ∧
    ((2*q+1)*(2*n.minFac-3) < 4*k*q^2 ∧
      2*k*(q+1)^2 < (2*q+1)*(s.sup id+1)) ∧
    ∃ p ∈ s, (p ^ n.factorization p)^2 < k * ∏ t ∈ s, t := by
  let s := n.primeFactors
  let k := s.card
  let p : Fin k ↪o ℕ := s.orderEmbOfFin rfl
  have hk4 : 4 ≤ k := hk
  let f : Fin k := ⟨0,by omega⟩
  let l : Fin k := ⟨k-1,by omega⟩
  have hf : f.val = 0 := rfl
  have hl : l.val+1 = k := by dsimp [l]; omega
  have hm (i : Fin k) : p i ∈ n.primeFactors := s.orderEmbOfFin_mem rfl i
  have hmap (g : ℕ → ℕ) : (∏ a ∈ s, g a) = ∏ i, g (p i) := by
    have h := Finset.prod_map Finset.univ p.toEmbedding g
    rw [show Finset.univ.map p.toEmbedding = s from s.map_orderEmbOfFin_univ rfl] at h
    exact h
  have hsum : (∑ a ∈ s, a) = ∑ i, p i := by
    have h := Finset.sum_map Finset.univ p.toEmbedding id
    rw [show Finset.univ.map p.toEmbedding = s from s.map_orderEmbOfFin_univ rfl] at h
    exact h
  have hex (t : ℕ) (ht : t ∈ s) : ∃ i, p i = t := by
    have h : t ∈ Finset.univ.image p := by
      rw [show Finset.univ.image p = s from s.image_orderEmbOfFin_univ rfl]
      exact ht
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact ⟨i,he⟩
  have hp (i : Fin k) : 2 ≤ p i := (Nat.prime_of_mem_primeFactors (hm i)).two_le
  have hodd (i : Fin k) : Odd (p i) := by
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp (hm i)
    have hle := Nat.minFac_le_of_dvd hp'.two_le hd
    exact Nat.odd_iff.mpr (hp'.eq_two_or_odd.resolve_left (by omega))
  have hfirst : p f = n.minFac := by
    have hnf : n.minFac ∈ s :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n, by omega⟩
    obtain ⟨i,hpi⟩ := hex _ hnf
    exact le_antisymm ((p.monotone (show f ≤ i by omega)).trans_eq hpi)
      (Nat.minFac_le_of_dvd (hp f) (Nat.mem_primeFactors.mp (hm f)).2.1)
  have hlast : p l = s.sup id := by
    refine le_antisymm (Finset.le_sup (f := id) (hm l)) (Finset.sup_le ?_)
    intro t ht
    obtain ⟨i,rfl⟩ := hex _ ht
    exact p.monotone (by omega)
  obtain ⟨hu,hd,hsmall⟩ := radical_bounds hoq hn hmin (by omega) hb
  have hend := endpoints (by omega : 2 < n.minFac) hu hd
  rw [hmap (fun x => x-1),hmap (fun x => x)] at hu
  rw [hmap (fun x => x*x+x+1),hmap (fun x => x*x)] at hd
  obtain ⟨hs,hr⟩ := progression hk4 hq p hp hodd p.strictMono hd hu f l hf hl
  rw [← hsum] at hs
  rw [hfirst,hlast] at hr
  exact ⟨hs,hr,hend,hsmall⟩

end LevelSq

-- In these proof terms, r is reflexivity at true. The kernel thereby
-- evaluates each integer comparison. Local abbreviations e and o are
-- the cases of j with zero and one surviving trial prime respectively.
-- The abbreviation h closes the empty conjunction.
namespace LevelSq
open ArithmeticFunction

-- q = 3, exactly 4 distinct primes. This proof block uses
-- 63 endpoint exclusions, 399 prime lists and 187 exponent splits.
section
variable
    (Q : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (f : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)},
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       if u.isEmpty && m == 0 then !(B == A+1)
       else decide ((3%3 ≠ 0 ∧ A%3 = 0) ∨
         ((3 = 7 ∨ 3 = 17 ∨ 3 = 31) ∧ A%8 ≠ 1 ∧ A%8 ≠ 7) ∨ A.gcd B ≠ 1) || decide (b ≤ a) || (decide (R < L) && (m == 0 || decide (hi < lo)))) = true → Q A B l m u)
    (j : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)} (ts : List ℕ),
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       decide (R < L) && decide (0 < m) &&
         (((List.range' ((lo+4)/6*6+1) ((hi+5)/6-(lo+4)/6) 6 ++
          List.range' (lo/6*6+5) ((hi+1)/6-lo/6) 6)).filter (fun t =>
           (t.gcd 31610054640417607788145206291543662493274686990 == 1 ||
            (decide (t ≤ 113) && (t == 5 || t == 7 || t == 11 || t == 13 || t.gcd 30030 == 1))) &&
           (let c := a*(t*t+t+1)
            let d := b*(t*t)
            let V := R*t
            let T := L*(t-1)
            let h := (m-1)*T/(T-V)
            decide (c < d) && (decide (T ≤ V) ||
              (decide (0 < m-1) && decide (t < h) &&
                decide (c*(h*h+h+1) < d*(h*h)))))) == ts)) = true →
      ts.foldr (fun t r => Q A B t (m-1)
        (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
          if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
          (fun x => [x])
          (let w := t*t
           let s := w+t+1
           if ((3%3 ≠ 0 ∧ s%3 = 0) ∨ ((3 = 7 ∨ 3 = 17 ∨ 3 = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
               ∨ s.gcd (3+1) ≠ 1)
           then (t,w*w,w*s+t+1) else (t,w,s))) ∧ r) True → Q A B l m u)
    (s : ∀ {A B l m p w z : ℕ} {u : List (ℕ × ℕ × ℕ)},
      Q (A*z) (B*w) l m u →
      Q A B l m (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) (p,p*p*w,p*p*z+p+1)) →
      Q A B l m ((p,w,z)::u))
include f j s

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_4 : Q 3 4 4 4 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (j [7,13,5,11] r ⟨(s (j [13,19,11,17] r ⟨(s (j [19,31,23] r ⟨(s (f r) (e r)), (e r), (e r), h⟩) (j [19,23]
  r ⟨(s (f r) (e r)), (e r), h⟩)), (e r), (s (f r) (s (j [31,29] r ⟨(e r), (e r), h⟩) (j [31,29] r ⟨(e r),
  (e r), h⟩))), (o 19 r (e r)), h⟩) (s (j [13,19,11,17] r ⟨(s (j [19,23] r ⟨(s (e r) (f r)), (e r), h⟩) (o
  23 r (e r))), (j [23] r ⟨(j [29] r ⟨(s (f r) (s (f r) (s (f r) (f r)))), h⟩), h⟩), (s (f r) (s (j
  [31,29,41] r ⟨(e r), (s (e r) (e r)), (e r), h⟩) (j [31,29] r ⟨(e r), (s (e r) (e r)), h⟩))), (j [19] r
  ⟨(j [53] r ⟨(s (f r) (s (s (f r) (f r)) (f r))), h⟩), h⟩), h⟩) (j [13,19,11,17] r ⟨(s (j [19,23] r ⟨(s (s
  (e r) (s (f r) (e r))) (f r)), (e r), h⟩) (o 23 r (e r))), (j [23] r ⟨(j [29] r ⟨(s (f r) (s (f r) (f
  r))), h⟩), h⟩), (s (j [31,29] r ⟨(e r), (s (e r) (e r)), h⟩) (s (j [31,29] r ⟨(e r), (s (e r) (e r)), h⟩)
  (j [31,29] r ⟨(e r), (s (e r) (e r)), h⟩))), (j [19] r ⟨(j [53] r ⟨(s (s (f r) (s (f r) (f r))) (f r)),
  h⟩), h⟩), h⟩))), (e r), (s (j [19,31,37,17,23,29,41] r ⟨(s (j [61,59] r ⟨(e r), (s (e r) (e r)), h⟩) (j
  [61,67,59,71] r ⟨(s (e r) (e r)), (e r), (s (e r) (e r)), (e r), h⟩)), (s (f r) (o 43 r (e r))), (e r), (s
  (j [97,83,89,101] r ⟨(e r), (s (e r) (e r)), (s (e r) (e r)), (e r), h⟩) (s (o 89 r (s (e r) (e r))) (j
  [97,103,89] r ⟨(e r), (o 457 r (s (f r) (f r))), (s (e r) (e r)), h⟩))), (s (j [37,41] r ⟨(s (e r) (e r)),
  (e r), h⟩) (j [37,43,41] r ⟨(s (e r) (e r)), (e r), (e r), h⟩)), (s (j [31] r ⟨(o 211 r (s (f r) (f r))),
  h⟩) (o 31 r (e r))), (e r), h⟩) (s (j [19,31,37,43,17,23,29,41] r ⟨(s (j [97,103,101] r ⟨(s (e r) (e r)),
  (e r), (o 1013 r (s (f r) (f r))), h⟩) (j [97,103,101,113] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (e r),
  (s (e r) (e r)), (e r), h⟩)), (s (j [37,43] r ⟨(e r), (e r), h⟩) (j [37,41] r ⟨(e r), (e r), h⟩)), (s (e
  r) (e r)), (e r), (s (j [229,241,227,233,239,251,317,383] r ⟨(s (e r) (e r)), (e r), (s (e r) (e r)), (s
  (e r) (e r)), (e r), (e r), (e r), (e r), h⟩) (s (j [241,313,239,251] r ⟨(s (e r) (e r)), (o 967 r (s (f
  r) (f r))), (s (e r) (e r)), (e r), h⟩) (j [241,239,251,269] r ⟨(s (e r) (e r)), (s (e r) (e r)), (o 4133
  r (s (f r) (f r))), (e r), h⟩))), (s (j [61,53,59,83] r ⟨(e r), (s (e r) (e r)), (e r), (e r), h⟩) (j
  [53,59] r ⟨(s (e r) (e r)), (e r), h⟩)), (s (o 37 r (s (e r) (e r))) (j [37,41] r ⟨(s (e r) (e r)), (o 197
  r (s (f r) (f r))), h⟩)), (e r), h⟩) (s (j [19,31,37,43,17,23,29,41] r ⟨(s (j [97,103,109,101] r ⟨(s (e r)
  (e r)), (s (e r) (e r)), (e r), (s (e r) (e r)), h⟩) (s (j [97,103,109,101,113] r ⟨(s (e r) (e r)), (s (e
  r) (e r)), (e r), (s (e r) (e r)), (e r), h⟩) (j [97,103,101,107] r ⟨(s (e r) (e r)), (s (e r) (e r)), (s
  (e r) (e r)), (e r), h⟩))), (s (j [37,61] r ⟨(o 227 r (s (f r) (f r))), (e r), h⟩) (j [37,47] r ⟨(o 229 r
  (s (f r) (f r))), (e r), h⟩)), (s (e r) (e r)), (e r), (s (j [251,257,263,293] r ⟨(s (e r) (e r)), (e r),
  (e r), (e r), h⟩) (s (j [271,277,257,263,269] r ⟨(e r), (e r), (s (e r) (e r)), (s (e r) (e r)), (e r),
  h⟩) (j [271,257,263,269,317] r ⟨(e r), (s (s (e r) (e r)) (s (e r) (e r))), (s (e r) (e r)), (o 4943 r (s
  (f r) (f r))), (e r), h⟩))), (s (j [61,73,53,59] r ⟨(e r), (o 157 r (s (f r) (f r))), (s (e r) (e r)), (e
  r), h⟩) (j [67,73,53,59] r ⟨(e r), (e r), (s (e r) (e r)), (e r), h⟩)), (s (j [37,41] r ⟨(s (e r) (e r)),
  (e r), h⟩) (j [37,43,41] r ⟨(s (e r) (e r)), (e r), (e r), h⟩)), (e r), h⟩) (j [19,31,37,43,17,23,29,41] r
  ⟨(s (s (f r) (j [97,103,101,107,113] r ⟨(s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (e r), (e r),
  h⟩)) (s (s (f r) (j [97,103,109,101,107,113] r ⟨(s (e r) (e r)), (e r), (o 797 r (s (f r) (f r))), (s (e
  r) (e r)), (e r), (e r), h⟩)) (s (j [97,103,109,101] r ⟨(s (s (e r) (e r)) (o 9181 r (s (f r) (f r)))), (s
  (e r) (e r)), (o 797 r (s (f r) (f r))), (s (e r) (e r)), h⟩) (j [97,103,101,107,191] r ⟨(s (e r) (s (e r)
  (e r))), (e r), (s (e r) (e r)), (e r), (e r), h⟩)))), (s (j [37,53] r ⟨(e r), (o 79 r (s (f r) (f r))),
  h⟩) (j [37,43,41] r ⟨(e r), (e r), (e r), h⟩)), (s (e r) (e r)), (e r), (s (s (j
  [271,277,251,257,263,269,281] r ⟨(e r), (e r), (s (e r) (e r)), (e r), (e r), (e r), (e r), h⟩) (j
  [271,277,251,257] r ⟨(e r), (j [1997] r ⟨(s (s (f r) (f r)) (f r)), h⟩), (s (e r) (e r)), (s (e r) (e r)),
  h⟩)) (s (s (j [271,283,257,263,269,281,317] r ⟨(e r), (e r), (s (e r) (e r)), (s (e r) (e r)), (e r), (o
  2857 r (s (f r) (f r))), (e r), h⟩) (j [271,277,257,263,269,281] r ⟨(s (e r) (e r)), (e r), (s (s (e r) (s
  (e r) (e r))) (s (e r) (s (e r) (e r)))), (s (s (e r) (e r)) (s (e r) (e r))), (e r), (j [2861] r ⟨(s (s
  (f r) (f r)) (f r)), h⟩), h⟩)) (s (j [271,283,257,263,269] r ⟨(o 4597 r (s (f r) (f r))), (e r), (s (s (e
  r) (e r)) (s (e r) (e r))), (s (e r) (e r)), (s (e r) (e r)), h⟩) (j [271,277,307,257,263,269,281,383] r
  ⟨(s (e r) (e r)), (e r), (e r), (s (s (s (e r) (e r)) (s (s (e r) (e r)) (s (e r) (e r)))) (s (s (e r) (e
  r)) (s (s (e r) (e r)) (s (e r) (e r))))), (s (s (e r) (e r)) (s (e r) (e r))), (s (e r) (e r)), (e r), (e
  r), h⟩)))), (s (j [61,53] r ⟨(e r), (s (e r) (e r)), h⟩) (j [53,83] r ⟨(s (e r) (e r)), (e r), h⟩)), (s (j
  [37,43,41] r ⟨(s (e r) (e r)), (e r), (e r), h⟩) (o 37 r (s (e r) (e r)))), (o 47 r (e r)), h⟩)))), (o 13
  r (e r)), h⟩)

end

lemma exclude_3_4 {n : ℕ} (hn : 1 < n) (hmin : 4 < n.minFac)
    (hcard : n.primeFactors.card = 4) :
    4 * n ^ 2 ≠ 3 * sigma 1 (n ^ 2) + 1 :=
  certificate (q := 3) (by decide) hn hmin
    (l₀ := 4) (u₀ := []) (by decide) (by omega : 0 < n)
    (Or.inr hmin) hcard (Or.inl ⟨rfl,rfl⟩) tree_3_4

end LevelSq


namespace LevelSq
open ArithmeticFunction

-- q = 5, exactly 4 distinct primes. This proof block uses
-- 50 endpoint exclusions, 482 prime lists and 176 exponent splits.
section
variable
    (Q : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (f : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)},
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       if u.isEmpty && m == 0 then !(B == A+1)
       else decide ((5%3 ≠ 0 ∧ A%3 = 0) ∨
         ((5 = 7 ∨ 5 = 17 ∨ 5 = 31) ∧ A%8 ≠ 1 ∧ A%8 ≠ 7) ∨ A.gcd B ≠ 1) || decide (b ≤ a) || (decide (R < L) && (m == 0 || decide (hi < lo)))) = true → Q A B l m u)
    (j : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)} (ts : List ℕ),
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       decide (R < L) && decide (0 < m) &&
         (((List.range' ((lo+4)/6*6+1) ((hi+5)/6-(lo+4)/6) 6 ++
          List.range' (lo/6*6+5) ((hi+1)/6-lo/6) 6)).filter (fun t =>
           (t.gcd 31610054640417607788145206291543662493274686990 == 1 ||
            (decide (t ≤ 113) && (t == 5 || t == 7 || t == 11 || t == 13 || t.gcd 30030 == 1))) &&
           (let c := a*(t*t+t+1)
            let d := b*(t*t)
            let V := R*t
            let T := L*(t-1)
            let h := (m-1)*T/(T-V)
            decide (c < d) && (decide (T ≤ V) ||
              (decide (0 < m-1) && decide (t < h) &&
                decide (c*(h*h+h+1) < d*(h*h)))))) == ts)) = true →
      ts.foldr (fun t r => Q A B t (m-1)
        (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
          if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
          (fun x => [x])
          (let w := t*t
           let s := w+t+1
           if ((5%3 ≠ 0 ∧ s%3 = 0) ∨ ((5 = 7 ∨ 5 = 17 ∨ 5 = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
               ∨ s.gcd (5+1) ≠ 1)
           then (t,w*w,w*s+t+1) else (t,w,s))) ∧ r) True → Q A B l m u)
    (s : ∀ {A B l m p w z : ℕ} {u : List (ℕ × ℕ × ℕ)},
      Q (A*z) (B*w) l m u →
      Q A B l m (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) (p,p*p*w,p*p*z+p+1)) →
      Q A B l m ((p,w,z)::u))
include f j s

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_5_4 : Q 5 6 6 4 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (j [7,13,19,11,17] r ⟨(s (j [37,43,61,67,73,79,97,103,41,47,53,59,71,83,89,101] r ⟨(s (j
  [1213,1231,1237,1303,1217,1223,1229] r ⟨(e r), (e r), (e r), (e r), (s (e r) (e r)), (s (e r) (e r)), (s
  (f r) (e r)), h⟩) (j [1213,1231,1237,1249,1327,1753,1217,1223,1229,1307] r ⟨(e r), (e r), (e r), (e r), (e
  r), (e r), (s (e r) (e r)), (s (e r) (e r)), (e r), (e r), h⟩)), (j [223,229,227,233,383] r ⟨(e r), (e r),
  (e r), (e r), (e r), h⟩), (j [109,89,107] r ⟨(e r), (s (e r) (e r)), (o 433 r (s (f r) (f r))), h⟩), (j
  [79,109,83] r ⟨(e r), (e r), (s (e r) (e r)), h⟩), (o 79 r (e r)), (j [89] r ⟨(o 239 r (s (f r) (f r))),
  h⟩), (e r), (e r), (s (j [283,307,313,293,401] r ⟨(e r), (e r), (e r), (s (e r) (e r)), (e r), h⟩) (j
  [307,313,547,293] r ⟨(e r), (e r), (e r), (s (e r) (e r)), h⟩)), (s (j [151,157,149,173] r ⟨(e r), (e r),
  (s (f r) (f r)), (e r), h⟩) (j [151,157,181,173] r ⟨(e r), (e r), (e r), (e r), h⟩)), (s (f r) (o 113 r (s
  (e r) (e r)))), (s (j [97,109,101,131] r ⟨(e r), (e r), (e r), (e r), h⟩) (j [97,103,127,107] r ⟨(e r), (e
  r), (e r), (e r), h⟩)), (s (j [73,79,83] r ⟨(e r), (e r), (e r), h⟩) (j [73,79,97,139,83] r ⟨(e r), (e r),
  (e r), (e r), (e r), h⟩)), (s (e r) (j [113] r ⟨(o 139 r (s (f r) (f r))), h⟩)), (s (e r) (e r)), (e r),
  h⟩) (j [37,43,61,67,73,79,97,103,41,47,53,59,71,83,89,101] r ⟨(s (s (j
  [1297,1303,1321,1327,1429,1301,1307,1319,1361,1367] r ⟨(e r), (e r), (e r), (e r), (e r), (s (e r) (e r)),
  (s (e r) (e r)), (s (e r) (e r)), (e r), (e r), h⟩) (j [1297,1303,1321,1327,1453,1301,1307,1319,1427] r
  ⟨(s (e r) (e r)), (e r), (e r), (e r), (e r), (s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (e r),
  h⟩)) (s (f r) (s (j [1297,1303,1321,1327,1423,1429,1867,1301,1307,1319,1367,1439,1493,1601,2069] r ⟨(s (e
  r) (s (e r) (e r))), (s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (e r), (e r), (e r), (s (s (e r)
  (e r)) (s (e r) (e r))), (s (s (e r) (e r)) (s (e r) (e r))), (s (s (e r) (e r)) (s (e r) (e r))), (e r),
  (e r), (e r), (e r), (o 3467 r (s (f r) (f r))), h⟩) (j
  [1297,1303,1321,1327,1423,1301,1307,1319,1361,1367,1373,1481,1487,2591] r ⟨(s (s (e r) (e r)) (s (s (e r)
  (e r)) (s (e r) (e r)))), (s (e r) (s (e r) (e r))), (s (e r) (e r)), (s (e r) (e r)), (e r), (s (s (s (e
  r) (e r)) (e r)) (s (s (o 336907 r (s (f r) (f r))) (e r)) (s (e r) (s (e r) (e r))))), (s (s (e r) (e r))
  (s (e r) (e r))), (s (s (e r) (e r)) (s (e r) (e r))), (e r), (e r), (e r), (e r), (e r), (e r), h⟩)))),
  (s (j [223,229,271,227,233,239] r ⟨(e r), (e r), (e r), (s (e r) (e r)), (e r), (e r), h⟩) (j
  [223,229,227,233,239,263,431] r ⟨(s (f r) (e r)), (e r), (s (e r) (e r)), (e r), (e r), (e r), (e r),
  h⟩)), (s (o 89 r (s (e r) (e r))) (j [97,89] r ⟨(e r), (s (e r) (e r)), h⟩)), (s (j [79,83] r ⟨(e r), (e
  r), h⟩) (j [79,83] r ⟨(e r), (e r), h⟩)), (s (o 79 r (e r)) (o 127 r (e r))), (s (e r) (o 107 r (e r))),
  (s (e r) (e r)), (e r), (s (s (j [307,313,331,293] r ⟨(e r), (e r), (e r), (s (e r) (e r)), h⟩) (j
  [307,313,293] r ⟨(e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), h⟩)) (s (j [307,337,293,311,317] r ⟨(e
  r), (e r), (s (s (e r) (e r)) (s (e r) (e r))), (j [3863] r ⟨(s (s (f r) (f r)) (f r)), h⟩), (e r), h⟩) (j
  [307,313,331,349,293,311,317,383,431,509] r ⟨(e r), (e r), (e r), (e r), (s (s (f r) (s (e r) (e r))) (s
  (f r) (s (e r) (e r)))), (j [3881] r ⟨(s (s (f r) (f r)) (f r)), h⟩), (e r), (e r), (e r), (e r), h⟩))),
  (s (s (j [151,157,163,211,167] r ⟨(e r), (e r), (e r), (e r), (e r), h⟩) (j [151,157] r ⟨(s (f r) (e r)),
  (e r), h⟩)) (s (j [151,157,163,223] r ⟨(s (e r) (e r)), (e r), (e r), (e r), h⟩) (j
  [151,157,163,173,191,227] r ⟨(s (f r) (s (s (e r) (e r)) (s (e r) (e r)))), (e r), (e r), (o 1153 r (s (f
  r) (f r))), (e r), (e r), h⟩))), (s (s (f r) (j [113,137,179,197] r ⟨(s (e r) (o 4159 r (s (f r) (f r)))),
  (e r), (e r), (e r), h⟩)) (s (j [127,193,113] r ⟨(e r), (e r), (s (e r) (e r)), h⟩) (j [151,113,137] r ⟨(e
  r), (s (e r) (e r)), (o 557 r (s (f r) (f r))), h⟩))), (s (s (j [97,103,101,107] r ⟨(e r), (e r), (o 883 r
  (s (f r) (f r))), (e r), h⟩) (j [97,103,101,131] r ⟨(e r), (e r), (e r), (o 293 r (s (f r) (f r))), h⟩))
  (s (j [97,103,101] r ⟨(e r), (e r), (o 887 r (s (f r) (f r))), h⟩) (j [97,109,101] r ⟨(e r), (e r), (e r),
  h⟩))), (s (s (j [73,79,89,101] r ⟨(e r), (e r), (e r), (e r), h⟩) (j [73,79,109] r ⟨(e r), (e r), (e r),
  h⟩)) (s (j [73,79,83] r ⟨(e r), (e r), (e r), h⟩) (j [73,79] r ⟨(e r), (e r), h⟩))), (s (s (e r) (e r)) (s
  (e r) (j [89] r ⟨(o 211 r (s (f r) (f r))), h⟩))), (s (s (e r) (o 103 r (e r))) (s (o 103 r (e r)) (e
  r))), (e r), h⟩)), (j [19,17,23,29] r ⟨(j [23,41] r ⟨(s (e r) (e r)), (o 43 r (s (f r) (f r))), h⟩), (s (o
  29 r (e r)) (j [31,29] r ⟨(e r), (e r), h⟩)), (e r), (e r), h⟩), (o 23 r (e r)), (s (j [13,19,31,17,23,29]
  r ⟨(s (j [139,131,137] r ⟨(e r), (s (e r) (e r)), (s (e r) (e r)), h⟩) (j [139,151,157,131,137] r ⟨(e r),
  (e r), (e r), (s (s (e r) (e r)) (s (e r) (e r))), (s (e r) (e r)), h⟩)), (j [31,37] r ⟨(e r), (e r), h⟩),
  (e r), (s (j [41,53] r ⟨(s (e r) (e r)), (e r), h⟩) (j [43,41,47,53,59] r ⟨(e r), (s (e r) (e r)), (e r),
  (e r), (e r), h⟩)), (s (o 37 r (e r)) (o 29 r (e r))), (o 37 r (e r)), h⟩) (j [13,19,31,17,23,29] r ⟨(s (s
  (j [151,199,149,197] r ⟨(e r), (e r), (s (e r) (e r)), (e r), h⟩) (j [151,157,149,179,191] r ⟨(e r), (e
  r), (s (e r) (e r)), (e r), (e r), h⟩)) (s (j [151,149,173] r ⟨(e r), (s (e r) (e r)), (e r), h⟩) (j
  [151,157,149,167,173] r ⟨(e r), (e r), (s (e r) (e r)), (o 1039 r (f r)), (e r), h⟩))), (s (j [31,37] r
  ⟨(s (e r) (s (f r) (e r))), (e r), h⟩) (j [31] r ⟨(s (s (e r) (s (e r) (e r))) (s (e r) (s (e r) (e r)))),
  h⟩)), (e r), (s (s (j [43,67,41] r ⟨(e r), (e r), (s (e r) (e r)), h⟩) (j [43,41,47,53] r ⟨(e r), (s (e r)
  (e r)), (o 197 r (s (f r) (f r))), (e r), h⟩)) (s (j [43,41,47,59] r ⟨(e r), (s (e r) (e r)), (e r), (e
  r), h⟩) (j [43,41,47] r ⟨(e r), (s (e r) (e r)), (e r), h⟩))), (s (j [31,37] r ⟨(e r), (e r), h⟩) (s (j
  [43,29] r ⟨(e r), (e r), h⟩) (j [43,29,47] r ⟨(e r), (e r), (e r), h⟩))), (e r), h⟩)), (j [19,23] r ⟨(o 29
  r (j [31] r ⟨(f r), h⟩)), (e r), h⟩), h⟩)

end

lemma exclude_5_4 {n : ℕ} (hn : 1 < n) (hmin : 6 < n.minFac)
    (hcard : n.primeFactors.card = 4) :
    6 * n ^ 2 ≠ 5 * sigma 1 (n ^ 2) + 1 :=
  certificate (q := 5) (by decide) hn hmin
    (l₀ := 6) (u₀ := []) (by decide) (by omega : 0 < n)
    (Or.inr hmin) hcard (Or.inl ⟨rfl,rfl⟩) tree_5_4

end LevelSq


namespace LevelSq
open ArithmeticFunction

-- q = 7, exactly 4 distinct primes. This proof block uses
-- 35 endpoint exclusions, 185 prime lists and 56 exponent splits.
section
variable
    (Q : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (f : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)},
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       if u.isEmpty && m == 0 then !(B == A+1)
       else decide ((7%3 ≠ 0 ∧ A%3 = 0) ∨
         ((7 = 7 ∨ 7 = 17 ∨ 7 = 31) ∧ A%8 ≠ 1 ∧ A%8 ≠ 7) ∨ A.gcd B ≠ 1) || decide (b ≤ a) || (decide (R < L) && (m == 0 || decide (hi < lo)))) = true → Q A B l m u)
    (j : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)} (ts : List ℕ),
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       decide (R < L) && decide (0 < m) &&
         (((List.range' ((lo+4)/6*6+1) ((hi+5)/6-(lo+4)/6) 6 ++
          List.range' (lo/6*6+5) ((hi+1)/6-lo/6) 6)).filter (fun t =>
           (t.gcd 31610054640417607788145206291543662493274686990 == 1 ||
            (decide (t ≤ 113) && (t == 5 || t == 7 || t == 11 || t == 13 || t.gcd 30030 == 1))) &&
           (let c := a*(t*t+t+1)
            let d := b*(t*t)
            let V := R*t
            let T := L*(t-1)
            let h := (m-1)*T/(T-V)
            decide (c < d) && (decide (T ≤ V) ||
              (decide (0 < m-1) && decide (t < h) &&
                decide (c*(h*h+h+1) < d*(h*h)))))) == ts)) = true →
      ts.foldr (fun t r => Q A B t (m-1)
        (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
          if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
          (fun x => [x])
          (let w := t*t
           let s := w+t+1
           if ((7%3 ≠ 0 ∧ s%3 = 0) ∨ ((7 = 7 ∨ 7 = 17 ∨ 7 = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
               ∨ s.gcd (7+1) ≠ 1)
           then (t,w*w,w*s+t+1) else (t,w,s))) ∧ r) True → Q A B l m u)
    (s : ∀ {A B l m p w z : ℕ} {u : List (ℕ × ℕ × ℕ)},
      Q (A*z) (B*w) l m u →
      Q A B l m (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) (p,p*p*w,p*p*z+p+1)) →
      Q A B l m ((p,w,z)::u))
include f j s

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_7_4 : Q 7 8 8 4 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (j [13,19,11,17,23,29] r ⟨(j [31,37,43,23,29,41,47,53] r ⟨(s (f r) (j [53,71] r ⟨(s (e r) (e r)), (e r),
  h⟩)), (s (f r) (j [43,41] r ⟨(e r), (e r), h⟩)), (e r), (s (s (f r) (j [127,113,131] r ⟨(e r), (e r), (e
  r), h⟩)) (s (f r) (j [127,113,131] r ⟨(e r), (s (e r) (e r)), (e r), h⟩))), (s (s (f r) (j [61,59,107] r
  ⟨(e r), (e r), (e r), h⟩)) (s (f r) (j [61,67,59] r ⟨(e r), (e r), (e r), h⟩))), (j [43,61,53] r ⟨(e r),
  (e r), (j [103] r ⟨(s (s (f r) (f r)) (f r)), h⟩), h⟩), (s (e r) (e r)), (e r), h⟩), (j [31,37,23,29] r
  ⟨(e r), (e r), (s (j [31,29] r ⟨(e r), (s (s (e r) (e r)) (s (s (f r) (s (f r) (e r))) (s (f r) (s (f r)
  (s (f r) (e r)))))), h⟩) (o 31 r (e r))), (s (e r) (e r)), h⟩), (s (j
  [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(j [193,199,211,241,191,197,353] r ⟨(e r), (e r), (e r), (e r),
  (s (e r) (e r)), (e r), (e r), h⟩), (j [97,103,101,113,137] r ⟨(e r), (e r), (e r), (e r), (e r), h⟩), (j
  [73,79,71] r ⟨(e r), (e r), (s (e r) (e r)), h⟩), (o 73 r (j [127] r ⟨(f r), h⟩)), (e r), (o 79 r (e r)),
  (s (j [331,337,409,317] r ⟨(e r), (e r), (e r), (s (e r) (e r)), h⟩) (s (f r) (j [331,337] r ⟨(e r), (e
  r), h⟩))), (o 79 r (e r)), (s (j [61,67,79,71] r ⟨(e r), (e r), (e r), (e r), h⟩) (j [61,67,73] r ⟨(e r),
  (e r), (e r), h⟩)), (s (o 59 r (e r)) (o 59 r (e r))), (e r), (e r), h⟩) (j
  [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(j [193,199,211,271,191,197,359] r ⟨(s (f r) (e r)), (e r), (e
  r), (o 577 r (s (f r) (f r))), (s (s (f r) (e r)) (s (f r) (e r))), (s (e r) (e r)), (j [379] r ⟨(s (f r)
  (s (f r) (s (f r) (f r)))), h⟩), h⟩), (j [97,103,101,131] r ⟨(e r), (e r), (e r), (e r), h⟩), (j [73,71] r
  ⟨(e r), (s (e r) (e r)), h⟩), (e r), (e r), (e r), (s (s (f r) (j [331,337,317] r ⟨(e r), (e r), (s (s (e
  r) (e r)) (s (e r) (e r))), h⟩)) (s (f r) (s (f r) (j [331,337,349,373] r ⟨(e r), (e r), (e r), (e r),
  h⟩)))), (j [79,83,89,113] r ⟨(e r), (e r), (e r), (e r), h⟩), (s (j [61,67,103,71] r ⟨(o 5119 r (s (f r)
  (f r))), (e r), (e r), (e r), h⟩) (j [61,67,79,107] r ⟨(s (f r) (e r)), (e r), (e r), (e r), h⟩)), (s (o
  59 r (e r)) (j [97,59] r ⟨(e r), (e r), h⟩)), (o 61 r (e r)), (j [79] r ⟨(o 89 r (s (f r) (f r))), h⟩),
  h⟩)), (j [19,31,37,23,29,41] r ⟨(j [61,59] r ⟨(e r), (e r), h⟩), (o 37 r (e r)), (o 43 r (e r)), (s (j
  [37,43,41] r ⟨(e r), (e r), (e r), h⟩) (j [37,67,41] r ⟨(o 947 r (s (f r) (f r))), (e r), (e r), h⟩)), (s
  (j [31,37] r ⟨(e r), (e r), h⟩) (o 31 r (e r))), (e r), h⟩), (j [31,29] r ⟨(e r), (o 37 r (e r)), h⟩), (e
  r), h⟩)

end

lemma exclude_7_4 {n : ℕ} (hn : 1 < n) (hmin : 8 < n.minFac)
    (hcard : n.primeFactors.card = 4) :
    8 * n ^ 2 ≠ 7 * sigma 1 (n ^ 2) + 1 :=
  certificate (q := 7) (by decide) hn hmin
    (l₀ := 8) (u₀ := []) (by decide) (by omega : 0 < n)
    (Or.inr hmin) hcard (Or.inl ⟨rfl,rfl⟩) tree_7_4

end LevelSq


namespace LevelSq
open ArithmeticFunction

-- q = 3, five distinct primes above 5. The following 6 proof blocks use
-- 716 endpoint exclusions, 1942 prime lists and 1217 exponent splits.
section
variable
    (Q : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Prop)
    (f : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)},
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       if u.isEmpty && m == 0 then !(B == A+1)
       else decide ((3%3 ≠ 0 ∧ A%3 = 0) ∨
         ((3 = 7 ∨ 3 = 17 ∨ 3 = 31) ∧ A%8 ≠ 1 ∧ A%8 ≠ 7) ∨ A.gcd B ≠ 1) || decide (b ≤ a) || (decide (R < L) && (m == 0 || decide (hi < lo)))) = true → Q A B l m u)
    (j : ∀ {A B l m : ℕ} {u : List (ℕ × ℕ × ℕ)} (ts : List ℕ),
      (let a := A * (u.map (fun x => x.2.2)).prod
       let b := B * (u.map (fun x => x.2.1)).prod
       let R := A * (u.map (fun x => x.1)).prod
       let L := B * (u.map (fun x => x.1 - 1)).prod
       let lo := max (l+1) (b/(b-a))
       let hi := m*L/(L-R)
       decide (R < L) && decide (0 < m) &&
         (((List.range' ((lo+4)/6*6+1) ((hi+5)/6-(lo+4)/6) 6 ++
          List.range' (lo/6*6+5) ((hi+1)/6-lo/6) 6)).filter (fun t =>
           (t.gcd 31610054640417607788145206291543662493274686990 == 1 ||
            (decide (t ≤ 113) && (t == 5 || t == 7 || t == 11 || t == 13 || t.gcd 30030 == 1))) &&
           (let c := a*(t*t+t+1)
            let d := b*(t*t)
            let V := R*t
            let T := L*(t-1)
            let h := (m-1)*T/(T-V)
            decide (c < d) && (decide (T ≤ V) ||
              (decide (0 < m-1) && decide (t < h) &&
                decide (c*(h*h+h+1) < d*(h*h)))))) == ts)) = true →
      ts.foldr (fun t r => Q A B t (m-1)
        (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
          if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
          (fun x => [x])
          (let w := t*t
           let s := w+t+1
           if ((3%3 ≠ 0 ∧ s%3 = 0) ∨ ((3 = 7 ∨ 3 = 17 ∨ 3 = 31) ∧ s%8 ≠ 1 ∧ s%8 ≠ 7)
               ∨ s.gcd (3+1) ≠ 1)
           then (t,w*w,w*s+t+1) else (t,w,s))) ∧ r) True → Q A B l m u)
    (s : ∀ {A B l m p w z : ℕ} {u : List (ℕ × ℕ × ℕ)},
      Q (A*z) (B*w) l m u →
      Q A B l m (u.foldr (fun y (f : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ)) x =>
        if x.1*x.2.1 ≤ y.1*y.2.1 then x :: f y else y :: f x)
        (fun x => [x]) (p,p*p*w,p*p*z+p+1)) →
      Q A B l m ((p,w,z)::u))
include f j s

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5_part1 : Q 209169 244036 19 2 [(7,678223072849,791260251657)] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let r : true = true := rfl
  let h : True := trivial
  (j
  [44371,44377,44383,44389,44431,44449,44461,44491,44497,44503,44521,44533,44563,44587,44617,44623,44641,44647,44683,44701,44719,44773,44797,44809,44839,44851,44887,44893,44917,44923,44929,44953,44959,44971,44983,45007,45013,45061,45121,45127,45139,45151,45181,45247,45259,45289,45307,45319,45337,45343,45361,45403,45427,45433,45481,45523,45541,45553,45571,45613,45667,45751,45757,45823,45901,46171,46261,46327,46339,46357,46441,46549,46591,46609,46663,46723,46807,46993,47017,47077,47317,47353,47407,47521,47713,48511,48589,48733,49201,49369,49429,49927,50077,50923,53503,55207,56311,57793,58447,59419,60901,69031,70027,78307,44381,44417,44453,44483,44501,44507,44519,44531,44537,44543,44549,44579,44621,44633,44651,44657,44687,44699,44711,44729,44741,44753,44771,44777,44789,44819,44831,44843,44867,44879,44909,44927,44939,44963,44969,44987,45053,45077,45083,45113,45119,45131,45137,45161,45173,45179,45191,45197,45233,45257,45263,45281,45293,45317,45329,45341,45347,45377,45389,45413,45431,45497,45503,45533,45587,45593,45599,45659,45767,45779,45821,45827,45863,45893,45971,46061,46073,46103,46229,46337,46349,46439,46457,46517,46559,46649,46691,46727,46811,46853,46919,46997,47087,47303,47741,48017,48221,48593,48869,49277,49697,50873,55823,56561,58067,58517,60551,61253,70373,78209]
  r ⟨(s (f r) (s (s (e r) (s (e r) (s (f r) (e r)))) (s (e r) (s (e r) (s (f r) (e r)))))), (s (f r) (s (s
  (f r) (s (f r) (e r))) (s (e r) (s (e r) (e r))))), (s (f r) (s (s (e r) (s (e r) (e r))) (s (e r) (s (e
  r) (e r))))), (s (f r) (s (s (f r) (e r)) (s (e r) (j [104659613] r ⟨(s (f r) (f r)), h⟩)))), (s (f r) (s
  (s (f r) (e r)) (s (e r) (e r)))), (s (f r) (s (s (e r) (e r)) (s (e r) (e r)))), (s (f r) (s (s (f r) (e
  r)) (s (e r) (e r)))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s
  (f r) (s (f r) (e r))), (s (f r) (s (j [12135577] r ⟨(s (f r) (f r)), h⟩) (e r))), (s (f r) (s (e r) (e
  r))), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (j [7313707] r ⟨(s (f r) (f r)), h⟩)),
  (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (j [4931609] r ⟨(s (f r) (s
  (f r) (f r))), h⟩)), (s (f r) (e r)), (s (f r) (j [4530667] r ⟨(s (f r) (f r)), h⟩)), (s (f r) (e r)), (s
  (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f
  r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r)
  (e r)), (s (f r) (e r)), (s (f r) (e r)), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j [1725817] r ⟨(s (f r) (f r)), h⟩), (e r), (j [1683809]
  r ⟨(s (f r) (f r)), h⟩), (e r), (e r), (e r), (e r), (j [1399439] r ⟨(s (f r) (f r)), h⟩), (e r), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j [344801] r ⟨(s (f
  r) (f r)), h⟩), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (s (f r) (s (s (e r)
  (s (e r) (e r))) (s (e r) (s (e r) (e r))))), (s (f r) (s (f r) (s (e r) (e r)))), (s (f r) (s (s (e r) (e
  r)) (s (e r) (e r)))), (s (f r) (s (e r) (e r))), (s (f r) (s (j [15093259] r ⟨(s (f r) (f r)), h⟩) (e
  r))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r)
  (e r))), (s (f r) (s (f r) (e r))), (s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s (f r) (e r)),
  (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s
  (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (j [4744903] r
  ⟨(s (f r) (f r)), h⟩)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e
  r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)),
  (s (f r) (e r)), (e r), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e
  r)), (e r), (e r), (e r), (e r), (e r), (e r), (j [2264293] r ⟨(s (f r) (f r)), h⟩), (e r), (e r), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j [1646453] r
  ⟨(s (f r) (f r)), h⟩), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j
  [1103467] r ⟨(s (f r) (f r)), h⟩), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j [413947] r ⟨(s (f r) (f
  r)), h⟩), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), h⟩)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5_part2 : Q 68932576216233 68934129864964 19 2 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let r : true = true := rfl
  (j
  [44371,44377,44383,44389,44431,44449,44461,44491,44497,44503,44521,44533,44563,44587,44623,44641,44839,44923,44953,44971,45013,45127,45553,46279,46339,44381,44417,44453,44483,44501,44507,44519,44531,44537,44543,44549,44579,44633,44651,44657,44699,44741,44777,44819,45719,45869]
  r ⟨(s (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (e r) (e r)),
  (s (f r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s
  (e r) (e r)), (e r), (j [7800371] r ⟨(s (f r) (f r)), trivial⟩), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), (e r), (j [1043743] r ⟨(s (f r) (f r)), trivial⟩), (s (e r) (e r)), (s (f r) (e r)), (s (e
  r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (e r), (s (f r) (e r)), (s (e r) (e r)), (s
  (f r) (e r)), (e r), (j [9426881] r ⟨(s (f r) (f r)), trivial⟩), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), (j [1356919] r ⟨(s (f r) (f r)), trivial⟩), trivial⟩)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5_part3 : Q 209169 244036 19 2 [(7,5764801,6725601)] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let r : true = true := rfl
  (s (f r) (s (tree_3_no5_part2 Q f j s) (s (j
  [44371,44377,44383,44389,44431,44449,44461,44491,44497,44503,44521,44533,44563,44587,44617,44623,44641,44773,44839,46027,44381,44417,44453,44483,44501,44507,44519,44531,44537,44543,44549,44579,44621,44687,44711,44843,44867,44909,44927,45233,45389,45587,45737,45803,48761]
  r ⟨(s (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (e r) (e r)),
  (s (f r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (e
  r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (s (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s
  (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (e r), (s (f r) (e r)),
  (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (j [1484677] r ⟨(s (f
  r) (f r)), trivial⟩), (e r), (e r), trivial⟩) (tree_3_no5_part1 Q f j s))))

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5_part4 : Q 3 4 13 3 [(13,169,183), (7,117649,137257)] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (s (j [19,31,37,43,23,29,41,47,53] r ⟨(s (s (j
  [42139,42157,42169,42181,42187,42193,42223,42283,42307,42331,42337,42349,42403,42433,42577,42649,42709,42853,43933,55501,42131,42167,42173,42179,42197,42209,42221,42227,42233,42239,42257,42281,42293,42299,42323,42359,42431,42473,42491,42533,42611,42683,42989,43013,43577,43973,47363,72707]
  r ⟨(s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s (f r) (e r)),
  (s (e r) (e r)), (e r), (e r), (o 7779049 r (s (f r) (f r))), (e r), (o 7215449 r (s (f r) (f r))), (e r),
  (e r), (e r), (e r), (e r), (e r), (e r), (o 174389 r (s (f r) (f r))), (s (e r) (e r)), (s (e r) (e r)),
  (s (e r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), (s
  (f r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (o 9939011 r (s (f r) (f r))), (s (e r) (e r)), (e r), (e
  r), (e r), (e r), (o 4818529 r (s (f r) (f r))), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), h⟩) (tree_3_no5_part3 Q f j s)) (f r)), (s (j [61,67,53] r ⟨(e r), (o 163 r (s (f r) (f
  r))), (o 467 r (s (f r) (f r))), h⟩) (o 53 r (s (e r) (e r)))), (s (j [43,41,47] r ⟨(s (e r) (e r)), (s (e
  r) (e r)), (e r), h⟩) (j [43,41] r ⟨(s (e r) (e r)), (s (e r) (e r)), h⟩)), (s (e r) (e r)), (s (s (f r)
  (j [109,107,113] r ⟨(s (e r) (e r)), (s (f r) (e r)), (s (f r) (e r)), h⟩)) (s (j [109,127,107,113] r ⟨(s
  (f r) (s (e r) (e r))), (e r), (s (f r) (s (e r) (e r))), (s (f r) (e r)), h⟩) (j [109,107,113,131,149] r
  ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s (f r) (s (s (e r) (e r)) (s (e r) (e r)))), (s (f r) (e r)), (j
  [547] r ⟨(s (s (f r) (f r)) (f r)), h⟩), (e r), h⟩))), (s (f r) (j [61,79,59,83] r ⟨(e r), (e r), (s (e r)
  (o 569 r (s (f r) (f r)))), (j [149] r ⟨(s (s (f r) (f r)) (f r)), h⟩), h⟩)), (s (j [61] r ⟨(j [79] r ⟨(s
  (f r) (s (s (f r) (f r)) (f r))), h⟩), h⟩) (o 43 r (e r))), (e r), (e r), h⟩) (j [31,37,43,23,29,41,47,53]
  r ⟨(s (j [61,67,53,59] r ⟨(e r), (e r), (s (e r) (s (o 593 r (s (f r) (f r))) (e r))), (e r), h⟩) (j
  [61,67,53,71,83] r ⟨(e r), (e r), (s (e r) (s (e r) (e r))), (e r), (e r), h⟩)), (s (j [43,41,53] r ⟨(s (e
  r) (e r)), (s (s (e r) (e r)) (s (e r) (e r))), (e r), h⟩) (j [43,61,41] r ⟨(s (o 389 r (s (f r) (f r)))
  (e r)), (e r), (s (s (e r) (e r)) (s (e r) (e r))), h⟩)), (s (o 53 r (e r)) (e r)), (s (s (s (f r) (o 113
  r (s (f r) (e r)))) (s (f r) (j [127,113,131] r ⟨(e r), (s (e r) (e r)), (e r), h⟩))) (s (s (j
  [127,113,131,149,167] r ⟨(j [881] r ⟨(s (f r) (s (f r) (f r))), h⟩), (s (f r) (s (e r) (e r))), (e r), (e
  r), (e r), h⟩) (j [139,151,163,113,137] r ⟨(e r), (e r), (j [347] r ⟨(s (s (f r) (s (f r) (s (f r) (f
  r)))) (f r)), h⟩), (s (f r) (s (e r) (o 6637 r (s (f r) (f r))))), (e r), h⟩)) (s (j [127,113] r ⟨(o 883 r
  (s (f r) (f r))), (s (s (e r) (e r)) (s (e r) (o 6703 r (s (f r) (f r))))), h⟩) (j [127,113,131] r ⟨(e r),
  (s (s (o 6719 r (s (f r) (f r))) (e r)) (s (s (e r) (e r)) (s (e r) (e r)))), (e r), h⟩)))), (s (j
  [61,67,59,107] r ⟨(s (j [523] r ⟨(s (f r) (s (f r) (f r))), h⟩) (e r)), (e r), (s (s (f r) (e r)) (s (f r)
  (e r))), (e r), h⟩) (j [61,67,59] r ⟨(s (e r) (e r)), (e r), (s (s (e r) (e r)) (s (e r) (e r))), h⟩)), (s
  (e r) (j [43,61,53] r ⟨(e r), (e r), (j [103] r ⟨(s (s (f r) (s (f r) (f r))) (f r)), h⟩), h⟩)), (e r), (e
  r), h⟩))

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5_part5 : Q 8403 9604 7 4 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (j [13,19,11,17,23,29] r ⟨(s (j [19,31,37,43,23,29,41,47,53] r ⟨(s (j
  [12211,12241,12253,12277,12289,12301,12343,12391,12409,12421,12197,12203,12227,12239,12251,12263,12269,12281,12323,12347,12377,12401,12413,12569]
  r ⟨(s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (o 1717447 r (s (f r) (f r))), (e r), (o 1349177 r
  (s (f r) (f r))), (e r), (e r), (e r), (e r), (s (f r) (e r)), (s (f r) (e r)), (s (e r) (e r)), (s (e r)
  (e r)), (s (e r) (e r)), (s (e r) (e r)), (s (e r) (e r)), (e r), (e r), (e r), (e r), (o 715927 r (s (f
  r) (f r))), (e r), (e r), h⟩) (f r)), (s (j [79,53] r ⟨(e r), (s (f r) (e r)), h⟩) (j [53,59] r ⟨(s (f r)
  (e r)), (e r), h⟩)), (s (f r) (j [43,41,71] r ⟨(e r), (s (e r) (e r)), (e r), h⟩)), (s (e r) (j [47,53] r
  ⟨(e r), (e r), h⟩)), (s (f r) (j [109,107,113] r ⟨(s (f r) (s (e r) (e r))), (s (f r) (s (e r) (e r))), (s
  (f r) (e r)), h⟩)), (s (f r) (j [61,59,71] r ⟨(e r), (e r), (e r), h⟩)), (s (j [43] r ⟨(o 173 r (s (f r)
  (f r))), h⟩) (e r)), (e r), (e r), h⟩) (j [31,37,43,23,29,41,47,53] r ⟨(s (j [61,53] r ⟨(e r), (s (f r) (e
  r)), h⟩) (j [73,53,59] r ⟨(e r), (s (f r) (e r)), (e r), h⟩)), (s (f r) (j [43,41] r ⟨(s (e r) (e r)), (s
  (e r) (s (e r) (e r))), h⟩)), (s (e r) (e r)), (s (f r) (s (j [127,163,113] r ⟨(e r), (e r), (s (f r) (s
  (e r) (e r))), h⟩) (j [113,131] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (e r), h⟩))), (s (j [61,73,79,59]
  r ⟨(s (e r) (e r)), (e r), (e r), (s (e r) (s (f r) (e r))), h⟩) (j [61,97,59,101] r ⟨(s (e r) (e r)), (e
  r), (s (e r) (e r)), (e r), h⟩)), (s (e r) (o 43 r (e r))), (e r), (e r), h⟩)), (s (j [31,37,23,29] r ⟨(e
  r), (e r), (s (f r) (j [31,43,29] r ⟨(s (e r) (e r)), (e r), (s (s (e r) (e r)) (s (s (e r) (e r)) (s (e
  r) (e r)))), h⟩)), (s (o 31 r (e r)) (o 43 r (e r))), h⟩) (j [31,37,23,29] r ⟨(e r), (e r), (s (f r) (j
  [31,29] r ⟨(s (e r) (e r)), (s (s (s (e r) (e r)) (s (s (e r) (e r)) (s (e r) (e r)))) (f r)), h⟩)), (s (j
  [31,37,41] r ⟨(e r), (o 59 r (s (f r) (f r))), (e r), h⟩) (e r)), h⟩)), (s (f r) (j
  [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(s (s (j [193,199,241,191,197,239] r ⟨(s (f r) (e r)), (o 2029 r
  (s (f r) (f r))), (e r), (s (f r) (e r)), (e r), (e r), h⟩) (j [193,199,191,197] r ⟨(s (f r) (e r)), (e
  r), (s (f r) (e r)), (o 2297 r (s (f r) (f r))), h⟩)) (s (j [193,199,211,191,197] r ⟨(s (f r) (e r)), (e
  r), (e r), (s (f r) (e r)), (e r), h⟩) (j [193,199,211,223,313,191,197] r ⟨(s (f r) (e r)), (o 2207 r (s
  (f r) (f r))), (e r), (e r), (e r), (s (f r) (e r)), (s (e r) (e r)), h⟩))), (s (f r) (s (j [97,103,101] r
  ⟨(s (e r) (e r)), (e r), (s (e r) (e r)), h⟩) (j [97,109,163,101] r ⟨(s (e r) (e r)), (o 601 r (s (f r) (f
  r))), (e r), (s (e r) (e r)), h⟩))), (s (s (j [73,79,71,83,101] r ⟨(s (e r) (e r)), (e r), (s (e r) (e
  r)), (e r), (e r), h⟩) (j [73,71,83] r ⟨(s (e r) (e r)), (s (e r) (e r)), (o 379 r (s (f r) (f r))), h⟩))
  (s (j [73,79,109,71] r ⟨(s (e r) (e r)), (e r), (o 181 r (s (f r) (f r))), (s (e r) (e r)), h⟩) (j [73,71]
  r ⟨(s (e r) (e r)), (s (e r) (e r)), h⟩))), (s (o 73 r (e r)) (e r)), (s (e r) (e r)), (e r), (s (s (j
  [313,331,349,397,311,317] r ⟨(s (e r) (e r)), (e r), (e r), (e r), (s (e r) (e r)), (s (f r) (e r)), h⟩)
  (j [313,331,337,379,541,311,317,347,359] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s (e r) (e r)), (s (e r)
  (e r)), (e r), (e r), (s (s (e r) (e r)) (s (s (f r) (e r)) (s (f r) (e r)))), (s (s (f r) (e r)) (s (f r)
  (e r))), (e r), (e r), h⟩)) (s (j [331,337,349,409,317,347,353,359,383,419,461,617] r ⟨(s (e r) (e r)), (s
  (e r) (e r)), (e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), (e r), (e r), (e r), (j [1721] r ⟨(s (f
  r) (s (f r) (f r))), h⟩), (e r), (o 977 r (s (f r) (f r))), (e r), h⟩) (j
  [331,337,349,367,373,379,397,421,547,317,347,353,359,521,599] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s
  (s (e r) (e r)) (e r)), (e r), (e r), (e r), (e r), (j [1499] r ⟨(s (f r) (s (f r) (s (f r) (f r)))), h⟩),
  (e r), (e r), (s (s (s (f r) (e r)) (s (f r) (e r))) (s (s (f r) (e r)) (s (f r) (e r)))), (e r), (j
  [2837] r ⟨(s (f r) (s (f r) (f r))), h⟩), (e r), (e r), (j [659] r ⟨(s (s (f r) (s (f r) (s (f r) (f r))))
  (s (s (f r) (f r)) (f r))), h⟩), h⟩))), (s (s (j [79,103,83] r ⟨(s (f r) (e r)), (e r), (e r), h⟩) (j
  [79,127,83] r ⟨(s (f r) (e r)), (e r), (e r), h⟩)) (s (j [79,103,83,113] r ⟨(s (f r) (e r)), (e r), (e r),
  (e r), h⟩) (j [79,83] r ⟨(s (f r) (e r)), (e r), h⟩))), (s (s (j [61,67,73,71] r ⟨(s (f r) (e r)), (o 571
  r (s (f r) (f r))), (e r), (e r), h⟩) (j [61,67,71] r ⟨(s (f r) (e r)), (e r), (e r), h⟩)) (s (j
  [61,67,73] r ⟨(s (e r) (e r)), (e r), (e r), h⟩) (j [61,67] r ⟨(s (e r) (e r)), (e r), h⟩))), (s (f r) (s
  (j [61,59,83] r ⟨(e r), (e r), (e r), h⟩) (j [61,59] r ⟨(e r), (e r), h⟩))), (s (e r) (j [61,67] r ⟨(e r),
  (j [163] r ⟨(s (s (f r) (f r)) (f r)), h⟩), h⟩)), (o 83 r (e r)), h⟩)), (s (j [19,31,37,23,29,41] r ⟨(s (j
  [61,53,59] r ⟨(e r), (s (f r) (e r)), (e r), h⟩) (j [61,53,59] r ⟨(o 389 r (s (f r) (f r))), (s (f r) (s
  (e r) (e r))), (e r), h⟩)), (s (e r) (e r)), (e r), (s (f r) (j [37,43,47] r ⟨(s (f r) (e r)), (o 193 r (s
  (f r) (f r))), (o 139 r (s (f r) (f r))), h⟩)), (s (j [31,43] r ⟨(s (e r) (e r)), (e r), h⟩) (j [31,37] r
  ⟨(e r), (e r), h⟩)), (e r), h⟩) (j [19,31,37,23,29,41] r ⟨(s (j [61,67,53,59] r ⟨(e r), (e r), (s (f r) (f
  r)), (s (e r) (e r)), h⟩) (j [61,59,83] r ⟨(e r), (s (e r) (e r)), (e r), h⟩)), (s (e r) (e r)), (e r), (s
  (f r) (j [37,43,41,47] r ⟨(s (f r) (e r)), (e r), (e r), (e r), h⟩)), (s (j [31,43] r ⟨(e r), (e r), h⟩)
  (o 31 r (s (e r) (e r)))), (e r), h⟩)), (j [31,29] r ⟨(e r), (o 37 r (e r)), h⟩), (e r), h⟩)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 20000000 in
lemma tree_3_no5 : Q 3 4 5 5 [] :=
  let e := fun {A B l m u} h => @j A B l m u [] h trivial
  let o := fun {A B l m u} t h pf => @j A B l m u [t] h ⟨pf,trivial⟩
  let r : true = true := rfl
  let h : True := trivial
  (j [7,13,11,17] r ⟨(s (j [13,19,11,17,23,29] r ⟨(s (j [19,31,37,43,23,29,41,47] r ⟨(s (f r) (s (f r) (j
  [367,373,379,397,421,359,383,389,557] r ⟨(s (f r) (e r)), (e r), (e r), (e r), (e r), (s (f r) (s (f r) (e
  r))), (e r), (e r), (e r), h⟩))), (s (j [43,47,53,59] r ⟨(s (e r) (e r)), (e r), (e r), (e r), h⟩) (j
  [43,61,47] r ⟨(s (e r) (e r)), (e r), (o 389 r (s (f r) (f r))), h⟩)), (s (f r) (j [43,41,47] r ⟨(e r), (e
  r), (e r), h⟩)), (s (e r) (o 47 r (e r))), (s (f r) (j [103,83,89] r ⟨(e r), (s (s (e r) (e r)) (s (e r)
  (e r))), (e r), h⟩)), (s (f r) (j [47,53] r ⟨(s (e r) (e r)), (o 367 r (s (f r) (f r))), h⟩)), (s (o 43 r
  (e r)) (e r)), (e r), h⟩) (j [19,31,37,43,23,29,41,47,53] r ⟨(s (f r) (s (s (f r) (j
  [433,439,457,431,443,449,563] r ⟨(s (e r) (s (f r) (e r))), (s (e r) (e r)), (e r), (s (f r) (s (f r) (e
  r))), (s (f r) (e r)), (e r), (e r), h⟩)) (s (f r) (j
  [433,439,457,463,499,541,601,619,431,443,449,461,467] r ⟨(s (s (e r) (e r)) (s (s (f r) (e r)) (e r))), (s
  (s (e r) (e r)) (s (e r) (e r))), (e r), (e r), (e r), (e r), (e r), (j [1381] r ⟨(s (s (f r) (s (f r) (f
  r))) (f r)), h⟩), (s (s (f r) (s (f r) (e r))) (s (f r) (s (f r) (e r)))), (s (s (f r) (e r)) (s (f r) (e
  r))), (s (e r) (e r)), (e r), (e r), h⟩)))), (s (j [43,47] r ⟨(s (s (e r) (e r)) (s (e r) (s (e r) (o 8221
  r (s (f r) (f r)))))), (s (e r) (e r)), h⟩) (j [43,67,47,53] r ⟨(s (s (s (e r) (e r)) (s (s (e r) (e r))
  (e r))) (s (s (e r) (e r)) (s (s (e r) (e r)) (s (e r) (e r))))), (e r), (s (e r) (e r)), (e r), h⟩)), (s
  (f r) (j [43,41] r ⟨(e r), (e r), h⟩)), (s (e r) (e r)), (s (f r) (s (j [109,89,101] r ⟨(e r), (s (e r) (e
  r)), (e r), h⟩) (j [89,107] r ⟨(s (e r) (e r)), (e r), h⟩))), (s (j [53,59] r ⟨(s (f r) (o 433 r (s (f r)
  (f r)))), (e r), h⟩) (j [53,59] r ⟨(s (f r) (e r)), (e r), h⟩)), (s (e r) (e r)), (e r), (e r), h⟩)), (s
  (f r) (j [31,23,29] r ⟨(e r), (s (f r) (j [31,29,41] r ⟨(e r), (s (e r) (e r)), (e r), h⟩)), (e r), h⟩)),
  (s (f r) (j [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(s (s (j [127,131,149] r ⟨(s (e r) (e r)), (e r), (e
  r), h⟩) (j [127,139,131,137] r ⟨(s (e r) (e r)), (j [859] r ⟨(s (s (f r) (f r)) (f r)), h⟩), (e r), (e r),
  h⟩)) (s (j [127,131,137] r ⟨(s (e r) (e r)), (e r), (e r), h⟩) (j [127,131,137] r ⟨(s (e r) (j [2243] r
  ⟨(s (f r) (s (f r) (f r))), h⟩)), (o 1453 r (s (f r) (f r))), (e r), h⟩))), (s (f r) (s (j [79,103,83] r
  ⟨(s (f r) (e r)), (j [251] r ⟨(s (f r) (s (f r) (f r))), h⟩), (e r), h⟩) (j [79,83] r ⟨(s (f r) (e r)), (o
  617 r (s (f r) (f r))), h⟩))), (s (s (j [61,67,59,83] r ⟨(s (e r) (e r)), (e r), (s (e r) (e r)), (e r),
  h⟩) (j [61,67,59] r ⟨(s (e r) (e r)), (e r), (s (e r) (e r)), h⟩)) (s (j [61,67,73,59] r ⟨(s (e r) (e r)),
  (e r), (e r), (s (e r) (e r)), h⟩) (j [61,67,59] r ⟨(s (e r) (e r)), (o 389 r (s (f r) (f r))), (s (e r)
  (e r)), h⟩))), (e r), (e r), (e r), (s (s (j [181,193,167,173,179,269] r ⟨(e r), (o 1109 r (s (f r) (f
  r))), (s (e r) (e r)), (s (e r) (e r)), (e r), (e r), h⟩) (j [181,167,173,179,191,251] r ⟨(e r), (s (s (e
  r) (e r)) (s (e r) (e r))), (s (e r) (e r)), (e r), (e r), (e r), h⟩)) (s (j [167,173,179] r ⟨(s (s (e r)
  (e r)) (s (e r) (e r))), (s (o 3863 r (s (f r) (f r))) (e r)), (e r), h⟩) (j [181,167,173,179,191] r ⟨(e
  r), (s (s (s (e r) (e r)) (s (e r) (e r))) (s (s (e r) (e r)) (s (e r) (e r)))), (s (s (e r) (e r)) (s (e
  r) (e r))), (e r), (e r), h⟩))), (s (s (j [67,73,71] r ⟨(s (f r) (e r)), (e r), (e r), h⟩) (j
  [67,73,79,71] r ⟨(s (f r) (e r)), (e r), (o 269 r (s (f r) (f r))), (o 439 r (s (f r) (f r))), h⟩)) (s (j
  [67,73,71] r ⟨(s (f r) (e r)), (e r), (e r), h⟩) (j [67,73,79,71] r ⟨(s (f r) (e r)), (e r), (e r), (e r),
  h⟩))), (s (s (j [53,59] r ⟨(s (f r) (e r)), (e r), h⟩) (j [53,59] r ⟨(s (f r) (e r)), (e r), h⟩)) (s (j
  [53,59] r ⟨(s (f r) (e r)), (e r), h⟩) (j [67,53,59] r ⟨(e r), (s (f r) (e r)), (e r), h⟩))), (s (f r) (s
  (o 61 r (e r)) (e r))), (o 73 r (e r)), (e r), h⟩)), (s (j [19,31,37,23,29] r ⟨(s (f r) (j [47,53] r ⟨(s
  (s (f r) (e r)) (s (f r) (e r))), (e r), h⟩)), (s (e r) (e r)), (e r), (s (f r) (j [37] r ⟨(o 239 r (s (f
  r) (f r))), h⟩)), (s (e r) (j [31,41] r ⟨(e r), (e r), h⟩)), h⟩) (j [19,31,37,23,29] r ⟨(s (f r) (j
  [73,47,53] r ⟨(e r), (s (s (s (f r) (e r)) (s (f r) (e r))) (s (s (f r) (e r)) (s (f r) (e r)))), (e r),
  h⟩)), (s (e r) (o 41 r (e r))), (e r), (s (f r) (j [37,41] r ⟨(s (f r) (e r)), (e r), h⟩)), (s (e r) (o 31
  r (e r))), h⟩)), (j [31,29] r ⟨(e r), (e r), h⟩), (e r), h⟩) (s (tree_3_no5_part5 Q f j s) (j
  [13,19,11,17,23,29] r ⟨(tree_3_no5_part4 Q f j s), (s (j [31,37,23,29] r ⟨(e r), (e r), (s (j [31,37,29] r
  ⟨(s (e r) (e r)), (e r), (s (s (f r) (o 5261 r (s (f r) (f r)))) (s (f r) (s (e r) (s (f r) (e r))))), h⟩)
  (j [31,29,41] r ⟨(s (e r) (e r)), (s (s (f r) (s (s (f r) (e r)) (s (f r) (e r)))) (s (s (s (f r) (e r))
  (s (f r) (e r))) (s (s (s (f r) (e r)) (s (f r) (e r))) (s (s (f r) (e r)) (s (f r) (e r)))))), (e r),
  h⟩)), (s (e r) (e r)), h⟩) (j [31,37,23,29] r ⟨(e r), (e r), (s (j [31,29] r ⟨(s (e r) (e r)), (s (s (f r)
  (s (s (f r) (e r)) (s (f r) (e r)))) (s (f r) (s (s (s (f r) (s (f r) (e r))) (s (f r) (s (f r) (s (e r)
  (e r))))) (s (s (f r) (s (s (f r) (e r)) (s (f r) (e r)))) (s (f r) (s (s (f r) (s (e r) (e r))) (s (f r)
  (s (e r) (s (f r) (e r)))))))))), h⟩) (o 31 r (s (e r) (e r)))), (s (e r) (e r)), h⟩)), (s (j
  [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(s (s (f r) (j [163,313,167,173,179] r ⟨(s (s (f r) (e r)) (s (f
  r) (e r))), (e r), (s (e r) (e r)), (e r), (e r), h⟩)) (s (f r) (j [163,181,229,167,173,179] r ⟨(s (s (f
  r) (s (f r) (e r))) (s (f r) (s (f r) (e r)))), (e r), (e r), (s (s (f r) (e r)) (s (f r) (o 5651 r (s (f
  r) (f r))))), (s (e r) (e r)), (e r), h⟩))), (s (j [97,109,89,101,107,113] r ⟨(e r), (o 421 r (s (f r) (f
  r))), (s (s (f r) (e r)) (s (f r) (e r))), (e r), (e r), (e r), h⟩) (j [97,127,163,89,101,107] r ⟨(s (f r)
  (e r)), (e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), (e r), (e r), h⟩)), (s (j [67,73,71,89] r ⟨(s
  (s (f r) (e r)) (s (f r) (e r))), (s (o 601 r (s (f r) (f r))) (e r)), (s (e r) (o 787 r (s (f r) (f
  r)))), (j [241] r ⟨(s (s (f r) (f r)) (f r)), h⟩), h⟩) (j [67,73,79,71] r ⟨(s (s (f r) (e r)) (s (f r) (o
  2473 r (s (f r) (f r))))), (e r), (e r), (s (e r) (e r)), h⟩)), (o 73 r (e r)), (j [71] r ⟨(j [103] r ⟨(s
  (s (f r) (f r)) (f r)), h⟩), h⟩), (e r), (s (s (f r) (j [271,277,307,421,257,263,269,281] r ⟨(e r), (e r),
  (e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), (s (s (f r) (e r)) (s (f r) (e r))), (s (e r) (e r)),
  (e r), h⟩)) (s (f r) (j [271,277,283,331,263,269,281,347] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s (e r)
  (e r)), (j [2927] r ⟨(s (f r) (s (f r) (f r))), h⟩), (e r), (s (s (s (f r) (e r)) (s (f r) (e r))) (s (s
  (f r) (e r)) (s (f r) (e r)))), (s (s (e r) (e r)) (s (e r) (e r))), (e r), (e r), h⟩))), (s (j
  [73,79,127,71,83,137] r ⟨(s (s (f r) (e r)) (s (f r) (e r))), (s (e r) (o 643 r (s (f r) (f r)))), (j
  [157] r ⟨(s (f r) (s (f r) (s (s (f r) (f r)) (f r)))), h⟩), (s (s (f r) (s (f r) (e r))) (s (f r) (s (f
  r) (e r)))), (e r), (e r), h⟩) (j [73,79,71] r ⟨(s (s (f r) (e r)) (s (f r) (e r))), (s (e r) (e r)), (s
  (s (f r) (s (f r) (e r))) (s (f r) (s (f r) (e r)))), h⟩)), (s (j [61,67,73,103,59,71] r ⟨(s (f r) (e r)),
  (e r), (e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), (e r), h⟩) (j [61,67,79,59,71] r ⟨(s (e r) (e
  r)), (e r), (e r), (s (s (f r) (e r)) (s (f r) (e r))), (e r), h⟩)), (s (j [61,97] r ⟨(e r), (e r), h⟩) (j
  [61,67] r ⟨(e r), (e r), h⟩)), (o 89 r (e r)), (e r), h⟩) (j [31,37,43,61,67,73,29,41,47,53,59,71] r ⟨(s
  (s (s (j [193,199,223,191,197,251] r ⟨(s (f r) (e r)), (e r), (e r), (s (f r) (e r)), (o 2609 r (s (f r)
  (f r))), (e r), h⟩) (j [193,241,191,197] r ⟨(s (o 3617 r (s (f r) (f r))) (e r)), (e r), (s (f r) (e r)),
  (o 2617 r (s (f r) (f r))), h⟩)) (s (j [193,199,229,191,197] r ⟨(s (f r) (e r)), (e r), (e r), (s (f r) (e
  r)), (e r), h⟩) (j [193,199,229,313,191,197,269,353] r ⟨(s (e r) (e r)), (o 2341 r (s (f r) (f r))), (j
  [919] r ⟨(s (s (s (f r) (f r)) (f r)) (f r)), h⟩), (e r), (s (f r) (e r)), (e r), (e r), (e r), h⟩))) (s
  (s (j [193,199,191,197] r ⟨(s (f r) (e r)), (e r), (s (f r) (e r)), (e r), h⟩) (j
  [193,199,211,241,191,197,353] r ⟨(s (e r) (e r)), (e r), (e r), (e r), (s (e r) (e r)), (e r), (e r), h⟩))
  (s (j [193,199,241,191,197] r ⟨(s (f r) (e r)), (s (e r) (e r)), (e r), (s (f r) (s (e r) (e r))), (s (e
  r) (e r)), h⟩) (j [193,199,211,271,191,197,359] r ⟨(s (s (e r) (s (e r) (e r))) (s (e r) (e r))), (s (e r)
  (e r)), (e r), (j [577] r ⟨(s (s (f r) (s (f r) (s (s (f r) (f r)) (f r)))) (s (s (f r) (s (s (f r) (f r))
  (f r))) (f r))), h⟩), (s (s (s (f r) (e r)) (s (f r) (e r))) (s (s (f r) (e r)) (e r))), (s (e r) (e r)),
  (j [379] r ⟨(s (f r) (s (f r) (s (f r) (s (f r) (f r))))), h⟩), h⟩)))), (s (s (j [97,103,109,101,107,167]
  r ⟨(s (f r) (s (e r) (e r))), (s (f r) (e r)), (o 613 r (s (f r) (f r))), (s (f r) (e r)), (e r), (e r),
  h⟩) (j [97,103,109,127,101,107,131] r ⟨(s (f r) (s (e r) (e r))), (s (f r) (e r)), (e r), (e r), (s (f r)
  (s (e r) (e r))), (e r), (e r), h⟩)) (s (j [97,103,101,107,113,137] r ⟨(s (s (e r) (e r)) (s (e r) (e
  r))), (s (e r) (e r)), (s (e r) (s (e r) (e r))), (e r), (e r), (e r), h⟩) (j [97,103,109,139,101,107,131]
  r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s (o 937 r (s (f r) (f r))) (e r)), (e r), (e r), (s (e r) (e
  r)), (e r), (j [317] r ⟨(s (f r) (s (f r) (f r))), h⟩), h⟩))), (s (s (j [73,71] r ⟨(s (e r) (o 1091 r (s
  (f r) (f r)))), (s (s (e r) (e r)) (s (e r) (e r))), h⟩) (j [73,79,71] r ⟨(s (s (e r) (e r)) (s (e r) (e
  r))), (o 509 r (s (f r) (f r))), (s (s (e r) (e r)) (s (e r) (e r))), h⟩)) (s (j [73,79,71] r ⟨(s (s (e r)
  (e r)) (s (e r) (e r))), (e r), (s (s (e r) (e r)) (s (e r) (e r))), h⟩) (j [73,71] r ⟨(s (e r) (e r)), (s
  (s (e r) (e r)) (s (e r) (e r))), h⟩))), (s (j [73] r ⟨(j [127] r ⟨(s (f r) (s (f r) (s (f r) (s (f r) (f
  r))))), h⟩), h⟩) (j [73] r ⟨(j [127] r ⟨(s (s (f r) (f r)) (f r)), h⟩), h⟩)), (s (e r) (e r)), (o 79 r (e
  r)), (s (s (s (f r) (j [331,337,409,317] r ⟨(s (s (f r) (e r)) (e r)), (e r), (e r), (s (s (f r) (s (f r)
  (e r))) (s (e r) (s (e r) (e r)))), h⟩)) (s (f r) (j [331,337,349,379,487,523,317,347,353,401] r ⟨(s (s (e
  r) (e r)) (s (e r) (e r))), (s (s (e r) (o 5021 r (s (f r) (f r)))) (e r)), (e r), (e r), (e r), (e r), (s
  (s (s (f r) (s (f r) (e r))) (s (e r) (s (e r) (e r)))) (s (s (f r) (s (f r) (s (e r) (e r)))) (s (s (f r)
  (e r)) (s (s (f r) (e r)) (s (e r) (e r)))))), (e r), (e r), (e r), h⟩))) (s (s (j
  [331,337,349,373,347,353] r ⟨(s (f r) (s (f r) (e r))), (s (f r) (e r)), (o 3733 r (s (f r) (f r))), (e
  r), (e r), (j [3329] r ⟨(s (f r) (s (f r) (f r))), h⟩), h⟩) (j
  [331,337,349,373,397,547,577,347,353,383,467,503] r ⟨(s (s (s (f r) (e r)) (s (e r) (e r))) (s (s (f r) (e
  r)) (s (e r) (e r)))), (s (e r) (s (e r) (e r))), (e r), (e r), (e r), (e r), (e r), (e r), (e r), (e r),
  (e r), (e r), h⟩)) (s (j [331,337,349,367,379,439,523,571,347,353,359,401,521,557] r ⟨(s (s (f r) (s (f r)
  (e r))) (s (f r) (s (f r) (e r)))), (s (s (f r) (e r)) (s (f r) (e r))), (s (o 3821 r (s (f r) (f r))) (e
  r)), (e r), (e r), (e r), (e r), (e r), (s (o 4079 r (s (f r) (f r))) (e r)), (s (e r) (e r)), (e r), (e
  r), (j [827] r ⟨(s (f r) (s (f r) (f r))), h⟩), (e r), h⟩) (j
  [331,337,349,373,379,457,347,353,359,383,389,401,419,479] r ⟨(s (s (s (s (f r) (e r)) (s (e r) (e r))) (s
  (s (f r) (e r)) (s (e r) (e r)))) (s (s (s (f r) (e r)) (s (e r) (e r))) (s (s (f r) (e r)) (s (e r) (e
  r))))), (s (s (s (e r) (e r)) (s (e r) (e r))) (s (s (e r) (e r)) (s (o 6323 r (s (f r) (f r))) (e r)))),
  (s (s (e r) (e r)) (s (e r) (e r))), (e r), (e r), (e r), (s (j [4099] r ⟨(s (s (f r) (s (f r) (f r))) (f
  r)), h⟩) (e r)), (s (e r) (j [3413] r ⟨(s (f r) (s (s (f r) (f r)) (f r))), h⟩)), (e r), (e r), (e r), (e
  r), (e r), (e r), h⟩)))), (s (s (j [79,103,83,113] r ⟨(s (s (f r) (e r)) (s (e r) (e r))), (e r), (e r),
  (e r), h⟩) (j [79,83,89] r ⟨(s (s (f r) (e r)) (s (e r) (e r))), (e r), (e r), h⟩)) (s (j [79,103,109,83]
  r ⟨(s (e r) (s (e r) (e r))), (e r), (e r), (e r), h⟩) (j [79,139,83,89,107,113] r ⟨(s (s (f r) (e r)) (s
  (e r) (e r))), (e r), (s (e r) (e r)), (j [449] r ⟨(s (f r) (s (f r) (f r))), h⟩), (e r), (e r), h⟩))), (s
  (s (j [61,67,79,71,113] r ⟨(s (f r) (s (e r) (e r))), (s (e r) (e r)), (j [251] r ⟨(s (f r) (s (f r) (f
  r))), h⟩), (e r), (e r), h⟩) (j [61,67,103,71] r ⟨(s (f r) (s (s (e r) (e r)) (s (e r) (e r)))), (s (e r)
  (o 593 r (s (f r) (f r)))), (e r), (e r), h⟩)) (s (j [61,67,73] r ⟨(s (s (e r) (e r)) (s (e r) (e r))), (s
  (o 593 r (s (f r) (f r))) (e r)), (e r), h⟩) (j [61,67,79,107] r ⟨(s (s (s (e r) (e r)) (s (e r) (e r)))
  (s (s (e r) (e r)) (s (e r) (e r)))), (e r), (e r), (j [137] r ⟨(s (f r) (s (f r) (f r))), h⟩), h⟩))), (s
  (s (j [59,83] r ⟨(e r), (e r), h⟩) (j [61,59] r ⟨(e r), (s (e r) (e r)), h⟩)) (s (j [59] r ⟨(s (o 479 r (s
  (f r) (f r))) (e r)), h⟩) (j [61,97,59] r ⟨(e r), (e r), (e r), h⟩))), (s (e r) (o 61 r (e r))), (j
  [73,79] r ⟨(e r), (j [89] r ⟨(s (f r) (s (f r) (s (f r) (s (s (f r) (f r)) (f r))))), h⟩), h⟩), h⟩)), (s
  (j [19,31,37,23,29,41] r ⟨(s (j [61,53,59] r ⟨(e r), (s (s (f r) (e r)) (s (e r) (e r))), (e r), h⟩) (j
  [61,67,53,59] r ⟨(e r), (e r), (s (s (f r) (s (s (f r) (s (f r) (s (f r) (e r)))) (s (f r) (s (s (f r) (s
  (f r) (e r))) (s (f r) (s (f r) (e r))))))) (f r)), (s (e r) (e r)), h⟩)), (s (e r) (o 43 r (e r))), (o 41
  r (e r)), (s (j [37,43,41] r ⟨(s (e r) (e r)), (e r), (e r), h⟩) (j [37,43,41] r ⟨(s (e r) (e r)), (e r),
  (e r), h⟩)), (s (o 31 r (e r)) (j [31] r ⟨(o 191 r (s (f r) (f r))), h⟩)), (e r), h⟩) (j
  [19,31,37,23,29,41] r ⟨(s (j [61,73,59] r ⟨(e r), (j [193] r ⟨(s (s (f r) (s (f r) (f r))) (f r)), h⟩), (s
  (e r) (e r)), h⟩) (j [61,59] r ⟨(j [433] r ⟨(s (f r) (s (s (f r) (f r)) (f r))), h⟩), (s (e r) (e r)),
  h⟩)), (s (e r) (j [37] r ⟨(j [79] r ⟨(s (s (f r) (s (f r) (f r))) (f r)), h⟩), h⟩)), (o 43 r (e r)), (s (j
  [37,43,41] r ⟨(s (s (f r) (e r)) (s (f r) (e r))), (e r), (e r), h⟩) (j [37,43,67,41] r ⟨(s (s (f r) (e
  r)) (s (e r) (o 947 r (s (f r) (f r))))), (e r), (e r), (e r), h⟩)), (s (j [31,37] r ⟨(o 197 r (s (f r) (f
  r))), (e r), h⟩) (j [31] r ⟨(o 199 r (s (f r) (f r))), h⟩)), (e r), h⟩)), (j [31,29] r ⟨(e r), (o 37 r (e
  r)), h⟩), (e r), h⟩))), (j [19,17] r ⟨(e r), (o 19 r (e r)), h⟩), (j [13,19,17] r ⟨(j [19,17,23] r ⟨(s (j
  [31,23,29] r ⟨(e r), (s (j [67] r ⟨(s (f r) (s (f r) (f r))), h⟩) (e r)), (e r), h⟩) (s (s (e r) (o 31 r
  (e r))) (s (o 23 r (e r)) (e r)))), (s (s (s (o 23 r (e r)) (o 23 r (e r))) (s (o 23 r (e r)) (j [23,29] r
  ⟨(e r), (e r), h⟩))) (s (s (o 23 r (e r)) (j [23,29] r ⟨(s (e r) (e r)), (o 59 r (s (f r) (f r))), h⟩)) (s
  (o 23 r (s (e r) (e r))) (o 23 r (s (e r) (e r)))))), (j [29] r ⟨(j [31] r ⟨(s (f r) (s (f r) (s (f r) (s
  (f r) (s (f r) (s (f r) (f r))))))), h⟩), h⟩), h⟩), (e r), (o 19 r (j [23] r ⟨(e r), h⟩)), h⟩), (e r), h⟩)

end

end LevelSq


namespace LevelSq
open ArithmeticFunction OMA.S_mo_235576 OMA.R_mo_235576_R2 OMA.R_mo_235576_R2_H3_R1

lemma min_component {p a z : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hz : 1 < z) (hmin : p < z.minFac) :
    1 < p^a*z ∧ (p^a*z).minFac = p ∧
    (p^a*z).primeFactors.card = z.primeFactors.card + 1 ∧ Nat.Coprime (p^a) z := by
  have h1 := lt_mul_of_one_lt_left (show 0 < z by omega) (one_lt_pow' hp.one_lt ha.ne')
  have h2 : 1 < p^a * z := hz.trans h1
  have hcop := (Nat.coprime_of_lt_minFac hp.ne_zero hmin).symm.pow_left a
  refine ⟨h2,?_,card_split hp ha hcop,hcop⟩
  have hmp := Nat.minFac_prime h2.ne'
  have hle := Nat.minFac_le_of_dvd hp.two_le
    (dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') z)
  rcases hmp.dvd_mul.mp (Nat.minFac_dvd (p^a*z)) with hd | hd
  · exact ((Nat.dvd_prime hp).mp (hmp.dvd_of_dvd_pow hd)).resolve_left hmp.ne_one
  · have := Nat.minFac_le_of_dvd hmp.two_le hd
    omega

lemma low_quotient {q n : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hb : (q+1) * n ^ 2 = q * sigma 1 (n ^ 2) + 1)
    (h4 : n.primeFactors.card = 4) : 11 ≤ q := by
  by_contra! h
  have hc : q = 3 ∨ q = 5 ∨ q = 7 := by
    interval_cases q <;> first | decide | exact absurd hq (by decide)
  rcases hc with rfl | rfl | rfl
  · exact exclude_3_4 hn hmin h4 hb
  · exact exclude_5_4 hn hmin h4 hb
  · exact exclude_7_4 hn hmin h4 hb

lemma from_balance
    (rule : ∀ q n : ℕ, q.Prime → 3 ≤ q → 1 < n → q+1 < n.minFac →
      4 ≤ n.primeFactors.card → (n.primeFactors.card = 4 → 11 ≤ q) →
      n.primeFactors.card * ((q+1)*n^2) ≤
        (n.primeFactors.card*(q+1)) ^ ((2^n.primeFactors.card-n.primeFactors.card)*2^n.primeFactors.card) →
      (∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤
        (n.primeFactors.card*(q+1)) ^ (2^n.primeFactors.card)) →
      (∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      (q*properSigmaSq x+(y^2-1).gcd (properSigmaSq y)+1 ≤ x^2 ∧
        ¬ (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac)) →
      (q+1)*n^2 ≠ q*sigma 1 (n^2)+1) : OMA.R_mo_235576_R2_H3_R1.H3 := by
  intro p a r e m q hp hr hq hq3 _ hpr ha he hm _ hnp hrm
  dsimp only
  intro _ _ heq
  obtain ⟨hc,hcm,hcc,hcr⟩ := min_component hr he hm hrm
  obtain ⟨hn,_,hnc,hnp'⟩ := min_component hp ha hc (by rw [hcm]; exact hpr)
  have hcard : 1 < m.primeFactors.card :=
    Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hm).mp hnp)
  have hb := recover_balance (q := q) hp hnp' (by
    rw [sigma_mul_coprime_sq hcr]
    push_cast
    rw [mul_pow ((r : ℤ)^e)]
    exact heq)
  have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨z,hz,hmin,hk,hzbal,hgap⟩ := least_constrained hodd hq3 hn (by omega) hb
  obtain ⟨hheight,hearly⟩ := effective_bound hodd hz (by omega) hzbal
  exact rule q z hq hq3 hz hmin hk (low_quotient hq hq3 hz hmin hzbal) hheight hearly hgap hzbal

end LevelSq

open LevelSq OMA.S_mo_235576

lemma residue {q n : ℕ} (hq : q.Prime) (hn : 1 < n)
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) : q ∣ n-1 ∨ q ∣ n+1 := by
  apply hq.dvd_mul.mp
  rw [OMA.R_mo_235576_R2.parts n] at hb
  refine ⟨OMA.S_mo_235576.properSigmaSq n,?_⟩
  have he : n-1+1 = n := by omega
  nlinarith only [hb,congrArg (fun z => z*(n+1)) he]

set_option maxHeartbeats 650000 in
lemma odd_size {q n j : ℕ} (h1 : H1)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hj : 2 ≤ j) (hk : n.primeFactors.card = 2*j+1)
    (hearly : ∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤
      (n.primeFactors.card*(q+1)) ^ (2^n.primeFactors.card))
    (hres : q ∣ n-1 ∨ q ∣ n+1)
    (hgap : ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      (q*properSigmaSq x+(y^2-1).gcd (properSigmaSq y)+1 ≤ x^2 ∧
        ¬ (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac))
    (hlin : ∀ d : ℕ, (∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      d ∣ properSigmaSq (p^n.factorization p) * properSigmaSq (r^n.factorization r)) →
      d ∣ ∑ p ∈ n.primeFactors, (p-(q+1))*properSigmaSq (p^n.factorization p))
    (hpar : ∀ m : ℕ, (∀ p ∈ n.primeFactors, m ≤ padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)) →
      Even (n.primeFactors.filter (fun p =>
        padicValNat 2 (p+1) + padicValNat 2 (n.factorization p) = m)).card)
    (hsum : n.primeFactors.card*(2*(n.primeFactors.card*q)+n.primeFactors.card+1) <
      2*(∑ p ∈ n.primeFactors, p))
    (hwidth : 4*q+(n.primeFactors.card-1)^2+3 < (n.primeFactors.sup id - n.minFac)^2)
    (hend : (2*q+1)*(2*n.minFac-3) < 4*n.primeFactors.card*q^2 ∧
      2*n.primeFactors.card*(q+1)^2 < (2*q+1)*(n.primeFactors.sup id+1))
    (hbd : n.primeFactors.card * ((q+1)*n^2) ≤
      (n.primeFactors.card*(q+1)) ^ ((2^n.primeFactors.card-n.primeFactors.card)*2^n.primeFactors.card))
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) : False := by
  have hoq := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have hrad := decode_support hn hoq hq3 hb
  obtain ⟨y,c,hy,hc,he,hcop,hry,hrc,hsmall,hmy,hmc⟩ :=
    small_half hn hmin (show 0 < j by omega) (by omega)
  have hpair : n.primeFactors.card = 5 → q+1 = 4 → n.minFac = 5 := by
    intro hk5 hq4
    obtain rfl : q = 3 := by omega
    by_contra h
    exact certificate (q := 3) (by decide) hn hmin
      (l₀ := 5) (u₀ := []) (by decide) (by omega : 0 < n)
      (Or.inr (by omega)) hk5 (Or.inl ⟨rfl,rfl⟩) tree_3_no5 hb
  rw [he] at hb
  have hs : (q+1)*((q+1)*y^2) < c^2 := by
    rw [← mul_assoc,← pow_two,← mul_pow]
    exact Nat.pow_lt_pow_left hsmall (by decide)
  have hs' : (q+1)*y^2 < c^2 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hs
  obtain ⟨hX,hW,hN,hD⟩ := read_small hy hc hcop hmy hs' hb
  have ht := h1 c hc (by omega)
  dsimp only at ht
  rw [show c.primeFactors.card-1 = y.primeFactors.card by omega, hN, Nat.add_sub_cancel,
    hW, hX, Nat.sqrt_eq', ← he, Nat.primeFactors_pow _ (by decide),
    show c.primeFactors.card+y.primeFactors.card = n.primeFactors.card by omega] at ht
  rw [hW,hX] at hD
  refine ht (by omega) hq hmc (sq_min hy hmy) rfl ⟨y,pow_two y⟩
    (hcop.pow_left _) hearly hres hrad hgap hlin hpar hsum hwidth hend hpair hs ?_ hD
  rw [mul_assoc (q+1), ← mul_pow, ← he]
  exact hbd

set_option maxHeartbeats 650000 in
lemma even_size {q n j : ℕ} (h2 : H2) (h3 : H3)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hn : 1 < n) (hmin : q+1 < n.minFac)
    (hj : 2 ≤ j) (hk : n.primeFactors.card = 2*j)
    (hlo : n.primeFactors.card = 4 → 11 ≤ q)
    (hsmall : ∃ p ∈ n.primeFactors, (p ^ n.factorization p)^2 <
      n.primeFactors.card * ∏ t ∈ n.primeFactors, t)
    (hearly : ∃ p ∈ n.primeFactors, (p-1)*(p^n.factorization p)^2 ≤
      (n.primeFactors.card*(q+1)) ^ (2^n.primeFactors.card))
    (hres : q ∣ n-1 ∨ q ∣ n+1)
    (hgap : ∀ x y : ℕ, 1 < x → 1 < y → n = x*y → Nat.Coprime x y →
      (q*properSigmaSq x+(y^2-1).gcd (properSigmaSq y)+1 ≤ x^2 ∧
        ¬ (properSigmaSq x ∣ x^2-1 ∧ properSigmaSq y ∣ y^2-1)) ∨
      (x.primeFactors.card = 3 ∧ 3 ≤ y.primeFactors.card ∧ (q+1)*x^2 < y.minFac) ∨
      (y.primeFactors.card = 3 ∧ 3 ≤ x.primeFactors.card ∧ (q+1)*y^2 < x.minFac))
    (hlin : ∀ d : ℕ, (∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
      d ∣ properSigmaSq (p^n.factorization p) * properSigmaSq (r^n.factorization r)) →
      d ∣ ∑ p ∈ n.primeFactors, (p-(q+1))*properSigmaSq (p^n.factorization p))
    (hpar : ∀ m : ℕ, (∀ p ∈ n.primeFactors, m ≤ padicValNat 2 (p+1) + padicValNat 2 (n.factorization p)) →
      Even (n.primeFactors.filter (fun p =>
        padicValNat 2 (p+1) + padicValNat 2 (n.factorization p) = m)).card)
    (hsum : n.primeFactors.card*(2*(n.primeFactors.card*q)+n.primeFactors.card+1) <
      2*(∑ p ∈ n.primeFactors, p))
    (hwidth : 4*q+(n.primeFactors.card-1)^2+3 < (n.primeFactors.sup id - n.minFac)^2)
    (hend : (2*q+1)*(2*n.minFac-3) < 4*n.primeFactors.card*q^2 ∧
      2*n.primeFactors.card*(q+1)^2 < (2*q+1)*(n.primeFactors.sup id+1))
    (hbd : n.primeFactors.card * ((q+1)*n^2) ≤
      (n.primeFactors.card*(q+1)) ^ ((2^n.primeFactors.card-n.primeFactors.card)*2^n.primeFactors.card))
    (hb : (q+1)*n^2 = q*sigma 1 (n^2)+1) : False := by
  have hoq := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have hrad := decode_support hn hoq hq3 hb
  obtain ⟨y,c,hy,hc,he,hcop,hry,hrc,hmy,hmc,_hyc,hcase⟩ :=
    group_equal hn (Nat.succ_pos q) hmin (show 0 < j by omega) hk
  have hb' := hb
  rw [he] at hb'
  have hcj : c.primeFactors.card = y.primeFactors.card := by omega
  have hcy : 2*y.primeFactors.card = n.primeFactors.card := by omega
  by_cases hs : (q+1)*y^2 < c^2
  · obtain ⟨hX,hW,hN,hD⟩ := read_small hy hc hcop hmy hs hb'
    have ht := h2 c hc (by omega)
    dsimp only at ht
    rw [hcj,hN,Nat.add_sub_cancel,hW,hX,Nat.sqrt_eq',← he,Nat.primeFactors_pow _ (by decide),hcy] at ht
    rw [hW,hX] at hD
    have hq24 : y.primeFactors.card = 2 → 12 ≤ q+1 := by
      intro hi
      have hh := hlo (by omega)
      omega
    refine ht (by omega) hq24 hq hmc (sq_min hy hmy) rfl ⟨y,pow_two y⟩
      (hcop.pow_left _) hearly hres hrad hgap hlin hpar hsum hwidth hend hs ?_ hD
    rw [mul_assoc (q+1),← mul_pow,← he]
    exact hbd
  have hclose := hcase.resolve_left hs
  obtain ⟨r,hr,hrb⟩ := hsmall
  have hcap : ∀ p ∈ n.primeFactors, (p ^ n.factorization p)^2 <
      n.primeFactors.card * (q+1) * ∏ t ∈ n.primeFactors, t := by
    intro p hp
    have hlt := Nat.mul_lt_mul_of_pos_left hrb (Nat.succ_pos q)
    rw [← Nat.mul_assoc, Nat.mul_comm q.succ n.primeFactors.card] at hlt
    exact (hclose p hp r hr).trans_lt hlt
  have hshort : ∀ p ∈ n.primeFactors, (p^n.factorization p)^2 ≤
      (n.primeFactors.card*(q+1)) ^ (2^n.primeFactors.card) := by
    obtain ⟨t,ht,hlim⟩ := hearly
    obtain ⟨htp,htd,_⟩ := Nat.mem_primeFactors.mp ht
    have htmin := Nat.minFac_le_of_dvd htp.two_le htd
    intro p hp
    exact (hclose p hp t ht).trans ((Nat.mul_le_mul_right _ (by omega : q+1 ≤ t-1)).trans hlim)
  have htop := peak_exponent hmin (by omega) ⟨j,by omega⟩ hcap
  obtain ⟨heQ,hnprod⟩ := comparable_decode hn hoq hq3 (by omega) hb hclose
  have hps : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have ht := h3 n.primeFactors (by omega) ⟨j,by omega⟩ hps
  dsimp only at ht
  rw [← hnprod,← heQ] at ht
  obtain ⟨_,hD,hD',hminp⟩ := hrad
  have hsup := support_form hn hb
  have hl := fun p (hp : p ∈ n.primeFactors) =>
    slot_floor (by omega : 2 ≤ n.primeFactors.card) (a := n.factorization)
      (fun t ht => positive_on_support ht) hsup hp
  refine ht hq hq3 hlo rfl hmin hD hD' hminp hl hres hgap hlin hpar hsum hwidth
    hclose hshort htop hbd ?_
  exact support_identity hn hb

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R2_H3_R1.H3 := by
  intro h1 h2 h3
  apply from_balance
  intro q n hq hq3 hn hmin hk hlo hbd hearly hgap hb
  have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨hsum,hwidth,hend,hsmall⟩ := spacing hq3 hodd hn hmin hk hb
  have hres := residue hq hn hb
  have hlin := fun d => support_linear (d := d) hn hmin hb
  have hpar := fun m => minimum_even (m := m) hodd hn hmin hb
  let j := n.primeFactors.card / 2
  have hj : 2 ≤ j := by dsimp [j]; omega
  rcases (show n.primeFactors.card = 2*j ∨ n.primeFactors.card = 2*j+1
      by dsimp [j]; omega) with he | ho
  · exact even_size h2 h3 hq hq3 hn hmin hj he hlo hsmall hearly hres hgap hlin hpar hsum hwidth hend hbd hb
  · exact odd_size h1 hq hq3 hn hmin hj ho hearly hres hgap hlin hpar hsum hwidth hend hbd hb

end OMA.R_mo_235576_R2_H3_R1_H3_R1
