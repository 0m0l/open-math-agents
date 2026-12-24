import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2 (two_component order_at_level seed_divides shifted_dvd)

/-- In a negative Pell equation for D+1, the normalized coordinate w
in D*w² + 1 = (D+1)*y² cannot be even. -/
lemma pell_descent (D : ℕ) (pos : 0 < D) (y w : ℕ)
    (eq : D*w^2+1 = (D+1)*y^2) (hw : Even w) : False := by
  induction y using Nat.strong_induction_on generalizing w with
  | h y ih =>
    have yp : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at eq)
    have gt : y < w := by
      by_contra! le
      have y1 : y=1 := by nlinarith [Nat.mul_le_mul_left D (Nat.pow_le_pow_left le 2)]
      rw [Nat.even_iff] at hw
      have : w=0 := by omega
      simp [this,y1] at eq
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le gt.le
    have kp : 0 < k := by omega
    subst w
    have key : y*y = (2*D*k)*y + (D*k*k+1) := by nlinarith
    have lt : 2*D*k < y := by
      by_contra! ge
      nlinarith [Nat.mul_le_mul_right y ge]
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lt.le
    have yz : z*y = D*k*k+1 := by nlinarith [congrArg (fun x : ℕ => x*y) hz]
    have zk : z ≤ k := by
      apply Nat.le_of_mul_le_mul_right _ yp
      nlinarith [Nat.mul_le_mul_left k lt]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le zk
    have zy : z < y := by
      have : 0 < 2*D*k := by positivity
      omega
    apply ih z zy v
    · have next : z*z + 2*D*k*z = D*k*k+1 := by
        nlinarith [congrArg (fun x : ℕ => z*x) hz]
      rw [hv] at next
      nlinarith
    · rw [Nat.even_iff] at hw ⊢
      rw [show 2*D*k = 2*(D*k) by ring] at hz
      omega


/-- A new divisor occurs to odd multiplicity for any positive even base,
provided the odd prime index does not divide the base plus one. -/
theorem odd_primitive {b p : ℕ} (bp : 0 < b) (be : Even b)
    (hp : p.Prime) (po : Odd p) (avoid : ¬p ∣ b+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ b^p+1 ∧ ¬r ∣ b+1 ∧ Odd ((b^p+1).factorization r) := by
  obtain ⟨m,eq⟩ : b+1 ∣ b^p+1 := by
    simpa using po.nat_add_dvd_pow_add_pow (x := b) (y := 1)
  have mn : m ≠ 0 := by intro h; simp [h] at eq
  have witness : ∃ r ∈ m.primeFactors, Odd (m.factorization r) := by
    by_contra! none
    let y := ∏ r ∈ m.primeFactors, r^(m.factorization r / 2)
    have sq : y^2 = m := by
      unfold y
      rw [← Finset.prod_pow]
      refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization mn).symm
      apply Finset.prod_congr rfl
      intro r hr
      have ev := Nat.not_odd_iff_even.mp (none r hr)
      rw [Nat.even_iff] at ev
      rw [← pow_mul, show m.factorization r / 2 * 2 = m.factorization r by omega]
    obtain ⟨k,hk⟩ := po
    have kl : k ≠ 0 := by have := hp.two_le; omega
    apply pell_descent b bp y (b^k) _ (be.pow_of_ne_zero kl)
    rw [sq, ← eq, hk, pow_succ b (2*k), mul_comm 2 k, pow_mul, mul_comm b]
  obtain ⟨r,hr,odd⟩ := witness
  have rp := Nat.prime_of_mem_primeFactors hr
  have dr := Nat.dvd_of_mem_primeFactors hr
  have high : r ∣ b^p+1 := by rw [eq]; exact dvd_mul_of_dvd_right dr _
  have sum : (b^p+1).factorization r = (b+1).factorization r + m.factorization r := by
    rw [eq, Nat.factorization_mul (by positivity) mn, Finsupp.add_apply]
  have low : ¬r ∣ b+1 := by
    intro dl
    have ro : Odd r := be.add_one.of_dvd_nat dl
    have rb : ¬r ∣ b := fun d => rp.not_dvd_one ((Nat.dvd_add_right d).mp dl)
    have rn : ¬r ∣ p := fun d => avoid ((Nat.prime_dvd_prime_iff_eq rp hp).mp d ▸ dl)
    let : Fact r.Prime := ⟨rp⟩
    have lift := padicValNat.pow_add_pow (y := 1) ro dl rb po
    rw [one_pow, padicValNat.eq_zero_of_not_dvd rn, add_zero] at lift
    rw [Nat.factorization_def _ rp, Nat.factorization_def (b+1) rp, lift] at sum
    exact Nat.not_odd_zero ((show m.factorization r = 0 by omega) ▸ odd)
  rw [Nat.factorization_eq_zero_of_not_dvd low, zero_add] at sum
  exact ⟨r,rp,high,low,sum.symm ▸ odd⟩


/-- Exact valuation balance for the odd part of the shifted product.
This uses the parent two_component identity of @yuka30240. -/
lemma balance {n t u p r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n)
    (dec : padicValNat 2 n = 2^t*u) (uo : Odd u)
    (pu : p ∣ u) (rp : r.Prime) (ro : r ≠ 2) (pr : p < r)
    (high : r ∣ (2^(2^t))^p + 1) :
    ((2^(2^t))^p + 1).factorization r + u.factorization r +
      (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r) =
    n.factorization r := by
  have r2 : ¬r ∣ 2 := fun d => ro ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  have pp : p ≠ 0 := by intro h; simp [h] at pu; exact Nat.not_odd_zero (pu ▸ uo)
  obtain ⟨k,hk⟩ := pu
  have ko : Odd k := uo.of_dvd_nat (hk ▸ dvd_mul_left _ _)
  have rk : ¬r ∣ p := fun d => (not_le_of_gt pr) (Nat.le_of_dvd (Nat.pos_of_ne_zero pp) d)
  let : Fact r.Prime := ⟨rp⟩
  have lift := padicValNat.pow_add_pow (x := (2^(2^t))^p) (y := 1) (rp.odd_of_ne_two ro)
    high (fun d => r2 (rp.dvd_of_dvd_pow (rp.dvd_of_dvd_pow d))) ko
  rw [one_pow] at lift
  have seed : (2^padicValNat 2 n+1).factorization r =
      ((2^(2^t))^p + 1).factorization r + u.factorization r := by
    rw [dec, hk, Nat.factorization_mul pp (show k ≠ 0 from fun h => Nat.not_odd_zero (h ▸ ko)), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd rk, zero_add, pow_mul, pow_mul]
    simp only [Nat.factorization_def _ rp, lift]
  have prodpos : (∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  have eq := congrArg (fun x : ℕ => x.factorization r) (two_component hn ha)
  rw [Nat.factorization_mul (by positivity) prodpos, Finsupp.add_apply, seed,
    Nat.factorization_prod_apply (fun q (_ : q ∈ n.primeFactors.erase 2) => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd r2, zero_add] at eq
  exact eq


lemma odd_source {n r : ℕ} (rp : r.Prime) (ro : r ≠ 2)
    (odd : Odd (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r)) :
    ∃ q ∈ n.primeFactors.erase 2, q ≠ r ∧ 2*r ≤ 1+q^n.factorization q ∧
      Odd ((1+q^n.factorization q).factorization r) := by
  let v (q : ℕ) := (1+q^n.factorization q).factorization r
  obtain ⟨q,hq,hv⟩ : ∃ q ∈ n.primeFactors.erase 2, Odd (v q) := by
    by_contra! none
    exact (Nat.not_odd_iff_even.mpr (Finset.even_sum v
      (s := n.primeFactors.erase 2) (fun q hq => Nat.not_odd_iff_even.mp (none q hq)))) odd
  obtain ⟨q2,qm⟩ := Finset.mem_erase.mp hq
  obtain ⟨qp,qd,nn⟩ := Nat.mem_primeFactors.mp qm
  have dr : r ∣ 1+q^n.factorization q := by
    by_contra nd
    have zero : v q = 0 := Nat.factorization_eq_zero_of_not_dvd nd
    exact Nat.not_odd_zero (zero ▸ hv)
  refine ⟨q,hq,?_,?_,hv⟩
  · rintro rfl
    have e := (qp.factorization_pos_of_dvd nn qd).ne'
    exact qp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q e)).mp dr)
  · have ev : 2 ∣ 1+q^n.factorization q := by
      have oddq : Odd (q^n.factorization q) := (qp.odd_of_ne_two q2).pow
      rw [Nat.odd_iff] at oddq
      omega
    exact Nat.le_of_dvd (by positivity)
      ((Nat.coprime_two_left.mpr (rp.odd_of_ne_two ro)).mul_dvd_of_dvd_of_dvd ev dr)


/-- Pass to the largest prime index dividing u for which all new
divisors lie in S. Every larger prime index in u has an outside witness. -/
lemma maximal_layer {u b p : ℕ} {S : Finset ℕ} (un : u ≠ 0) (hp : p.Prime) (pu : p ∣ u)
    (bad : ∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) :
    ∃ l : ℕ, p ≤ l ∧ l.Prime ∧ l ∣ u ∧
      (∀ r : ℕ, r.Prime → r ∣ b^l+1 → ¬r ∣ b+1 → r ∈ S) ∧
      ∀ r : ℕ, l < r → r.Prime → r ∣ u →
        ∃ s : ℕ, s.Prime ∧ s ∣ b^r+1 ∧ ¬s ∣ b+1 ∧ s ∉ S := by
  classical
  let T := u.primeFactors.filter (fun l => ∀ r : ℕ, r.Prime → r ∣ b^l+1 → ¬r ∣ b+1 → r ∈ S)
  have mem : p ∈ T := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pu,un⟩,bad⟩
  have ne : T.Nonempty := ⟨p,mem⟩
  obtain ⟨lm,layer⟩ := Finset.mem_filter.mp (T.max'_mem ne)
  refine ⟨T.max' ne, Finset.le_max' T p mem, Nat.prime_of_mem_primeFactors lm,
    Nat.dvd_of_mem_primeFactors lm,layer,?_⟩
  intro r lt rp ru
  by_contra! all
  exact (not_le_of_gt lt) (Finset.le_max' T r
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,ru,un⟩,all⟩))

/-- A primitive prime occurs at least three times in n and is 1 modulo 3. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 → (∃ s ∈ S, s < 50000000000) →
    ∀ u : ℕ, padicValNat 2 n = 2^t*u → Odd u →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u →
    let b := 2^(2^t)
    (∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) →
    b+1 < p →
    ∀ r ∈ S, r ∣ b^p+1 → ¬r ∣ b+1 → orderOf (-(b : ZMod r)) = p →
    p ∣ r-1 → Odd ((b^p+1).factorization r) →
    Odd (n.factorization r) → r%3=1 → r^3 ∣ n →
    p ≤ B

/-- The same prime divides the odd part of the exponent to odd order. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 → (∃ s ∈ S, s < 50000000000) →
    ∀ u : ℕ, padicValNat 2 n = 2^t*u → Odd u →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u →
    let b := 2^(2^t)
    (∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) →
    b+1 < p →
    ∀ r ∈ S, r ∣ b^p+1 → ¬r ∣ b+1 → orderOf (-(b : ZMod r)) = p →
    p ∣ r-1 → Odd ((b^p+1).factorization r) →
    Even (n.factorization r) → r ∣ u → Odd (u.factorization r) →
    (∃ s : ℕ, s.Prime ∧ s ∣ n ∧ ¬s^2 ∣ n ∧ s ∣ b^r+1 ∧ ¬s ∣ b+1 ∧
      orderOf (-(b : ZMod s)) = r ∧ r ∣ s-1) →
    p ≤ B

/-- An odd contribution must come from a different shifted odd prime power. -/
def H3 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 → (∃ s ∈ S, s < 50000000000) →
    ∀ u : ℕ, padicValNat 2 n = 2^t*u → Odd u →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u →
    let b := 2^(2^t)
    (∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) →
    b+1 < p →
    ∀ r ∈ S, r ∣ b^p+1 → ¬r ∣ b+1 → orderOf (-(b : ZMod r)) = p →
    p ∣ r-1 → Odd ((b^p+1).factorization r) →
    Even (n.factorization r) → Even (u.factorization r) →
    (∃ q ∈ n.primeFactors.erase 2, q ≠ r ∧ 2*r ≤ 1+q^n.factorization q ∧
      Odd ((1+q^n.factorization q).factorization r)) →
    p ≤ B


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro first lift source t
  obtain ⟨A,hA⟩ := first t
  obtain ⟨B,hB⟩ := lift t
  obtain ⟨C,hC⟩ := source t
  let b := 2^(2^t)
  refine ⟨max (b+1) (max A (max B C)), ?_⟩
  intro n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
        d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
        card small u dec uo p₀ hp₀ _ pu₀ _ _ firstLayer
  obtain ⟨p,le,hp,pu,allr,next⟩ := maximal_layer (b := b)
    (show u ≠ 0 from fun h => Nat.not_odd_zero (h ▸ uo)) hp₀ pu₀ firstLayer
  refine le_trans le ?_
  have p2 := uo.ne_two_of_dvd_nat pu
  by_cases smallp : p ≤ b+1
  · exact le_trans smallp (le_max_left _ _)
  have big := lt_of_not_ge smallp
  have po := hp.odd_of_ne_two p2
  have be : Even b := even_two.pow_of_ne_zero (by positivity : (2:ℕ)^t ≠ 0)
  obtain ⟨r,rp,high,low,fv⟩ := odd_primitive (by unfold b; positivity : 0 < b) be hp po
    (fun d => smallp (Nat.le_of_dvd (by positivity) d))
  have rs := allr r rp high low
  obtain ⟨_,ro,sq⟩ := (hS r).mp rs
  have ord : orderOf (-(b : ZMod r)) = p := by
    simpa using order_at_level (b := b) (r := r) (j := 0) hp po
      (by simpa using high) (by simpa using low)
  have rb : ¬r ∣ b := fun d => rp.not_dvd_one
    ((Nat.dvd_add_right (dvd_pow d hp.ne_zero)).mp high)
  have nz : -(b : ZMod r) ≠ 0 := neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff b r).mp rb)
  let : Fact r.Prime := ⟨rp⟩
  have div : p ∣ r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have pr : p < r := lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.sub_pos_of_lt rp.one_lt) div) (Nat.sub_lt rp.pos Nat.one_pos)
  apply le_trans _ (le_max_right _ _)
  by_cases ev : Even (n.factorization r)
  · apply le_trans _ (le_max_right _ _)
    by_cases eu : Even (u.factorization r)
    · apply le_trans _ (le_max_right _ _)
      apply hC n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
        d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
        card small u dec uo p hp p2 pu allr big r rs high low ord div fv ev eu
      apply odd_source rp ro
      have eq := balance hn (lt_of_lt_of_le (by decide) large) dec uo pu rp ro pr high
      change (b^p+1).factorization r + u.factorization r +
        (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r) =
        n.factorization r at eq
      clear * - eq eu ev fv
      rw [Nat.even_iff] at eu ev
      rw [Nat.odd_iff] at fv ⊢
      omega
    · apply le_trans _ (le_max_left _ _)
      have ru : r ∣ u := by
        by_contra nd
        exact eu (by rw [Nat.factorization_eq_zero_of_not_dvd nd]; exact Even.zero)
      apply hB n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
        d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
        card small u dec uo p hp p2 pu allr big r rs high low ord div fv ev ru
        (Nat.not_even_iff_odd.mp eu)
      obtain ⟨s,sp,shi,slo,outside⟩ := next r pr rp ru
      have so := (be.pow_of_ne_zero rp.ne_zero).add_one.ne_two_of_dvd_nat shi
      have sr : orderOf (-(b : ZMod s)) = r := by
        simpa using order_at_level (b := b) (r := s) (j := 0) rp (rp.odd_of_ne_two ro)
          (by simpa using shi) (by simpa using slo)
      have sb : ¬s ∣ b := fun d => sp.not_dvd_one
        ((Nat.dvd_add_right (dvd_pow d rp.ne_zero)).mp shi)
      have sn : s ∣ n := by
        have sd := seed_divides hn (lt_of_lt_of_le (by decide) large)
        rw [dec, pow_mul] at sd
        exact (shi.trans (shifted_dvd uo ru)).trans sd
      have single : ¬s^2 ∣ n := fun d => outside ((hS s).mpr ⟨sp,so,d⟩)
      let : Fact s.Prime := ⟨sp⟩
      exact ⟨s,sp,sn,single,shi,slo,sr,sr ▸ ZMod.orderOf_dvd_card_sub_one
        (neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff b s).mp sb))⟩
  · apply le_trans _ (le_max_left _ _)
    have on := Nat.not_even_iff_odd.mp ev
    apply hA n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
        d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
        card small u dec uo p hp p2 pu allr big r rs high low ord div fv on
    · have not2 : r%3 ≠ 2 := fun h =>
        ev ((residue S (Finset.Subset.refl S)
          (fun z hz => ⟨((hS z).mp hz).1, size z hz⟩) adm).2 r rs h)
      have not0 : r%3 ≠ 0 := by
        intro h
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero h)
        have gt := floor r rs
        clear * - gt eq
        omega
      clear * - not2 not0
      omega
    · apply (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr
      have lb := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      clear * - lb on
      rw [Nat.odd_iff] at on
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2
