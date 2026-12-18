import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1

/-! For a large exponent congruent to two modulo four, the Sophie Germain
factorization splits the binary seed into two factors with ratio less than
five quarters. Both contain primes greater than 499. If the seed has only
two such primes, the remaining multipliers have product 5 or 65. The gap
between powers of the repeated prime then forces at least one successor
to supply a further reachable prime outside the seed. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1_H3_R1

open Finset
open scoped Classical

namespace SparseHalves

/-- For exponents congruent to `2` modulo `4`, factor `2^a + 1` into two
factors whose ratio is less than five quarters once `a` reaches `22`. -/
theorem close_halves (a : ℕ) (ha : 22 ≤ a) (ha4 : a % 4 = 2) :
    ∃ L U : ℕ, 2 ^ a + 1 = L * U ∧ 65 < L ∧ L < U ∧ 4 * U < 5 * L := by
  let k := a / 4
  let u := 2 ^ k
  let v := u - 1
  let L := 2 * u * v + 1
  let U := 2 * u ^ 2 + 2 * u + 1
  have ha_eq : a = 4 * k + 2 := by
    dsimp [k]
    omega
  have hk : 5 ≤ k := by
    dsimp [k] at ha_eq ⊢
    omega
  have hu : 32 ≤ u := by
    dsimp [u]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hv : v + 1 = u := by
    dsimp [v]
    exact Nat.sub_add_cancel (by omega)
  have hpow : 2 ^ a = 4 * u ^ 4 := by
    rw [ha_eq]
    dsimp [u]
    rw [show 4 * k + 2 = k * 4 + 2 by omega, pow_add, pow_mul]
    ring
  have hfactor : 4 * u ^ 4 + 1 = L * U := by
    dsimp [L, U]
    rw [← hv]
    ring
  have hLbound : 65 < L := by
    have hvbound : 31 ≤ v := by omega
    have hprod : 32 * 31 ≤ u * v := Nat.mul_le_mul hu hvbound
    dsimp [L]
    nlinarith
  have hLU : L < U := by
    have heq : U = L + 4 * u := by
      dsimp [L, U]
      rw [← hv]
      ring
    calc
      L < L + 4 * u := by omega
      _ = U := heq.symm
  have hquad : 32 * u ≤ u ^ 2 := by
    calc
      32 * u ≤ u * u := Nat.mul_le_mul_right u hu
      _ = u ^ 2 := by rw [pow_two]
  have hratio : 4 * U < 5 * L := by
    dsimp [L, U]
    rw [← hv]
    have hquad' := hquad
    rw [← hv] at hquad'
    nlinarith
  refine ⟨L, U, ?_, hLbound, hLU, hratio⟩
  calc
    2 ^ a + 1 = 4 * u ^ 4 + 1 := by rw [hpow]
    _ = L * U := hfactor

end SparseHalves

namespace SparseHalfSupport

private theorem dvd_65_of_no_large {A d : ℕ}
    (hsf : Squarefree A) (hd : d ∣ A)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ A → p = 5 ∨ p = 13 ∨ 499 < p)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ d → ¬ 499 < p) : d ∣ 65 := by
  have hsubset : d.primeFactors ⊆ ({5, 13} : Finset ℕ) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    rcases hsupp p hprime (hpd.trans hd) with h | h | h
    · simp [h]
    · simp [h]
    · exact (hsmall p hprime hpd h).elim
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsubset
  rw [Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hd)] at hprod
  simpa [Finset.prod_pair (show (5 : ℕ) ≠ 13 by decide)] using hprod

private theorem mem_small_product {d : ℕ} (hd : d ∣ 65) :
    d ∈ ({1, 5, 13, 65} : Finset ℕ) := by
  have henum : (65 : ℕ).divisors = {1, 5, 13, 65} := by decide
  rw [← henum]
  exact Nat.mem_divisors.mpr ⟨hd, by decide⟩

theorem large_roots_in_halves {A L U : ℕ} (hA : A = L * U)
    (hsf : Squarefree A) (hL : 65 < L) (hLU : L < U)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ A → p = 5 ∨ p = 13 ∨ 499 < p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 499 < p ∧ 499 < q ∧ p ∣ L ∧ q ∣ U ∧ p ≠ q := by
  have large_dvd {d : ℕ} (hd : d ∣ A) (hlarge : 65 < d) :
      ∃ p : ℕ, p.Prime ∧ 499 < p ∧ p ∣ d := by
    by_contra hnone
    have h65 := dvd_65_of_no_large hsf hd hsupp
      (fun p hp hpd hLarge => hnone ⟨p, hp, hLarge, hpd⟩)
    exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) h65)
  have hLA : L ∣ A := by rw [hA]; exact dvd_mul_right L U
  have hUA : U ∣ A := by rw [hA]; exact dvd_mul_left U L
  obtain ⟨p, hp, hpLarge, hpL⟩ := large_dvd hLA hL
  obtain ⟨q, hq, hqLarge, hqU⟩ := large_dvd hUA (hL.trans hLU)
  refine ⟨p, q, hp, hq, hpLarge, hqLarge, hpL, hqU, ?_⟩
  intro heq
  subst q
  apply Nat.squarefree_iff_prime_squarefree.mp hsf p hp
  rw [hA]
  exact mul_dvd_mul hpL hqU

theorem two_large_roots {A L U : ℕ} (hA : A = L * U)
    (hsf : Squarefree A) (hL : 65 < L) (hLU : L < U)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ A → p = 5 ∨ p = 13 ∨ 499 < p)
    (h5 : 5 ∣ A)
    (hNoThree : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      499 < p ∧ 499 < q ∧ 499 < r ∧ p ∣ A ∧ q ∣ A ∧ r ∣ A ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ 499 < p ∧ 499 < q ∧ p ≠ q ∧
      i ∈ ({1, 5, 13, 65} : Finset ℕ) ∧ j ∈ ({1, 5, 13, 65} : Finset ℕ) ∧
      L = i * p ∧ U = j * q ∧ (i * j = 5 ∨ i * j = 65) := by
  obtain ⟨p, q, hp, hq, hpLarge, hqLarge, hpL, hqU, hpq⟩ :=
    large_roots_in_halves hA hsf hL hLU hsupp
  have hpA : p ∣ A := by rw [hA]; exact hpL.trans (dvd_mul_right L U)
  have hqA : q ∣ A := by rw [hA]; exact hqU.trans (dvd_mul_left U L)
  obtain ⟨i, hi⟩ := hpL
  obtain ⟨j, hj⟩ := hqU
  have hcofactor : A = (i * j) * (p * q) := by
    rw [hA, hi, hj]
    ac_rfl
  have hcoDvd : i * j ∣ A := by rw [hcofactor]; exact dvd_mul_right (i * j) (p * q)
  have hsmall (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ i * j) (hrLarge : 499 < r) : False := by
    have hOut (hrpq : r ∣ p * q) : False := by
      apply Nat.squarefree_iff_prime_squarefree.mp hsf r hr
      rw [hcofactor]
      exact mul_dvd_mul hrDvd hrpq
    by_cases hrp : r = p
    · exact hOut (hrp ▸ dvd_mul_right p q)
    by_cases hrq : r = q
    · exact hOut (hrq ▸ dvd_mul_left q p)
    exact hNoThree ⟨p, q, r, hp, hq, hr, hpLarge, hqLarge, hrLarge, hpA, hqA,
      hrDvd.trans hcoDvd, hpq, Ne.symm hrp, Ne.symm hrq⟩
  have hco65 := dvd_65_of_no_large hsf hcoDvd hsupp hsmall
  have hi65 := (dvd_mul_right i j).trans hco65
  have hj65 := (dvd_mul_left j i).trans hco65
  have hco5 : 5 ∣ i * j := by
    rw [hcofactor] at h5
    have hFive : Nat.Prime 5 := by decide
    rcases hFive.dvd_mul.mp h5 with h | h
    · exact h
    rcases hFive.dvd_mul.mp h with h | h
    · have heq := (Nat.prime_dvd_prime_iff_eq hFive hp).mp h
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq hFive hq).mp h
      omega
  have hcases := mem_small_product hco65
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
  have hcoCases : i * j = 5 ∨ i * j = 65 := by
    rcases hcases with h | h | h | h
    · rw [h] at hco5
      norm_num at hco5
    · exact Or.inl h
    · rw [h] at hco5
      norm_num at hco5
    · exact Or.inr h
  exact ⟨p, q, i, j, hp, hq, hpLarge, hqLarge, hpq, mem_small_product hi65,
    mem_small_product hj65, hi.trans (mul_comm p i), hj.trans (mul_comm q j), hcoCases⟩

end SparseHalfSupport

namespace SparseRatio

private theorem power_gap {p q z s t : ℕ} (k : ℕ) (hz : 1 ≤ z)
    (hs : p+1 = 2*z^s) (ht : q+1 = 2*z^t)
    (hl : z^k*(p+1) < q+1) (hu : q+1 < z^(k+1)*(p+1)) : False := by
  rw [hs,ht] at hl hu
  by_cases h : t ≤ k+s
  · have := Nat.pow_le_pow_right (by omega : 0 < z) h
    rw [pow_add] at this
    nlinarith
  · have := Nat.pow_le_pow_right (by omega : 0 < z) (show k+1+s ≤ t by omega)
    rw [pow_add z (k+1) s] at this
    nlinarith

theorem no_double_power {L U i j p q z s t : ℕ} (hLU : L < U)
    (hnear : 4*U < 5*L) (hL : L = i*p) (hU : U = j*q)
    (hp : 499 < p) (hq : 499 < q) (hz : 13 ≤ z) (hij : i*j = 5 ∨ i*j = 65)
    (h65 : i*j = 65 → z = 13) (hs : p+1 = 2*z^s) (ht : q+1 = 2*z^t) : False := by
  subst L U
  have hz' : 1 ≤ z := by omega
  have hzp := Nat.mul_le_mul_right (p+1) hz
  have hzq := Nat.mul_le_mul_right (q+1) hz
  rcases hij with h | h
  · have hdiv : i ∣ 5 := ⟨j,h.symm⟩
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdiv with hi|hi <;> subst i
    · have hj : j = 5 := by omega
      subst j
      apply power_gap 0 hz' ht hs
      · simpa using (show q+1 < p+1 by omega)
      · simpa using (show p+1 < z*(q+1) by omega)
    · have hj : j = 1 := by omega
      subst j
      apply power_gap 0 hz' hs ht
      · simpa using (show p+1 < q+1 by omega)
      · simpa using (show q+1 < z*(p+1) by omega)
  · have hz13 := h65 h
    subst z
    have hd : i ∈ (65 : ℕ).divisors := Nat.mem_divisors.mpr ⟨⟨j,h.symm⟩,by decide⟩
    have hset : (65 : ℕ).divisors = {1,5,13,65} := by decide
    rw [hset] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hi|hi|hi|hi <;> subst i
    · have hj : j = 65 := by omega
      subst j
      apply power_gap 1 hz' ht hs <;> norm_num <;> omega
    · have hj : j = 13 := by omega
      subst j
      apply power_gap 0 hz' ht hs <;> norm_num <;> omega
    · have hj : j = 5 := by omega
      subst j
      apply power_gap 0 hz' hs ht <;> norm_num <;> omega
    · have hj : j = 1 := by omega
      subst j
      apply power_gap 1 hz' hs ht <;> norm_num <;> omega

end SparseRatio

namespace SparseRootShift

theorem child_or_power {a z p : ℕ} (even : 2 ∣ a) (prime : p.Prime) (large : 499 < p)
    (root : p ∣ 2^a + 1) :
    (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ p+1) ∨
      ∃ t : ℕ, p+1 = 2*z^t := by
  by_cases child : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ p+1
  · exact Or.inl child
  right
  have hmod : p % 4 = 1 := by
    have : Fact p.Prime := ⟨prime⟩
    obtain ⟨b, rfl⟩ := even
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr root
    have hz : (2 : ZMod p)^(2*b) + 1 = 0 := by simpa using zero
    have sq : IsSquare (-1 : ZMod p) := by
      refine ⟨(2 : ZMod p)^b, ?_⟩
      rw [← pow_add, ← two_mul]
      linear_combination -hz
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
    have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp sq
    omega
  let C := (p+1)/2
  have htwice : 2*C = p+1 := by dsimp [C]; omega
  have hpos : C ≠ 0 := by dsimp [C]; omega
  have noTwo : ¬2 ∣ C := by dsimp [C]; omega
  have h := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hpos (by
    intro r hr hd
    by_contra ne
    exact child ⟨r, hr, fun eq => noTwo (eq ▸ hd), ne, htwice ▸ hd.mul_left 2⟩)
  exact ⟨_, htwice.symm.trans (congrArg (fun c => 2*c) h)⟩

end SparseRootShift

namespace SparseNetwork

open scoped Classical

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1
  (reachable_divisors)

theorem root_child {a e z Q r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hzLo : 13 ≤ z) (hzHi : z ≤ 499)
    (balance : (2 ^ a + 1) * (1 + z ^ e) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * z ^ e * (∏ q ∈ P, q))
    (h5 : 5 ∣ 2 ^ a + 1) (h13 : 13 ∉ P) (hQ : Q.Prime)
    (hQlarge : 499 < Q) (hQseed : Q ∣ 2 ^ a + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z) (hrQ : r ∣ Q + 1) :
    let edge := fun x y : ℕ => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1
    let R := P.filter (fun p => ∃ q ∈ P, q ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen edge q p)
    Q ∈ R ∧ r ∈ R ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 13 ∧ ¬ r ∣ 2 ^ a + 1 := by
  intro edge R
  have outside {v : ℕ} (hv : v ≠ z) : v ∉ ({z} : Finset ℕ) := by simpa using hv
  have unit := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := e) hz
  obtain ⟨shift, seed, shared, occupied, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP unit balance
  have hQP := seed Q hQ (by omega) (outside (by omega)) hQseed
  have h5P := seed 5 (by decide) (by decide) (outside (by omega)) h5
  have hrP := shift r hr hr2 (outside hrz) Q hQP hrQ
  obtain ⟨_, start, descend⟩ :=
    reachable_divisors P (2^a+1) (fun p hp => (hP p hp).1)
  have hQR : Q ∈ R := start Q hQP hQseed
  have hrR : r ∈ R := descend Q hQR r hrP hrQ
  have notSeed : ¬r ∣ 2^a+1 := fun h => occupied r hr hr2 (outside hrz) h Q hQP hrQ
  refine ⟨hQR, hrR, ?_, ?_, fun eq => h13 (eq ▸ hrP), notSeed⟩
  · intro eq
    have hThree : 3 ∣ Q+1 := eq ▸ hrQ
    have same := shared 3 (by decide) (by decide) (outside (by omega)) 5 h5P Q hQP (by decide) hThree
    omega
  · exact fun eq => notSeed (eq ▸ h5)

end SparseNetwork

/-- Three distinct large primes divide the binary component. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∉P ∧ (z=13 ∨ ¬13∣n) ∧ (3∣a → z=13)) →
  (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    499 < p ∧ 499 < q ∧ 499 < r ∧ p ∣ 2^a+1 ∧ q ∣ 2^a+1 ∧ r ∣ 2^a+1 ∧
    p ≠ q ∧ p ≠ r ∧ q ≠ r) → α+t≤K

/-- The two large primes lie in distinct, comparable factors. At least
one of their successors supplies a further prime outside the seed. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n z : ℕ,
  let a := padicValNat 2 n
  let e := n.factorization z
  let P := (n.primeFactors.erase 2).filter (fun q => q∉({z} : Finset ℕ))
  let edge := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  let R := P.filter (fun p => ∃ q∈P, q∣2^a+1 ∧ Relation.ReflTransGen edge q p)
  let B := P\R
  let X := (2^a+1)*(∏ q∈R,(q+1))
  let Y := (1+z^e)*(∏ q∈B,(q+1))
  let α := X.factorization 2
  let β := Y.factorization 2
  let t := X.factorization z
  Erdos1052.IsUnitaryPerfect n → z.Prime → 13≤z → z≤499 → z%3=1 →
  (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → a%20≠10 → a%28≠14 →
  5∣n → ¬3∣1+z^e → ¬5∣1+z^e → a%4=2 →
  (α+β=a+1 ∧ t+Y.factorization z=e ∧
    X=2^α*z^t*(∏ q∈R,q) ∧ Y=2^β*z^(e-t)*(∏ q∈B,q)) →
  (Squarefree (2^a+1) ∧ (13∣2^a+1 ↔ 3∣a) ∧
    ∀ p : ℕ, p.Prime → p∣2^a+1 → p=5 ∨ p=13 ∨ 499<p) →
  ((Odd e → z∈([13,31,61,103,127,223,433,487] : List ℕ)) ∧
    (e%4=2 → z=181)) →
  (0<t ∧ 3*t<β ∧ β≤9*t ∧ B.card+1≤β ∧
    (∀ q∈insert (z^e) B, q≤(fun b : ℕ => (2^β+1)*b^2)^[β] (z^t)) ∧
    4*2^β<5*z^t ∧ z^t<2^β ∧ e≤t*(3*2^β-2)) →
  (13∉P ∧ (z=13 ∨ ¬13∣n) ∧ (3∣a → z=13)) →
  (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧ 499 < p ∧ 499 < q ∧ p ≠ q ∧
    (i*j=5 ∨ i*j=65) ∧ (i*j=65 → z=13) ∧ 2^a+1=(i*p)*(j*q) ∧
    i*p<j*q ∧ 4*(j*q)<5*(i*p) ∧
    ∃ r : ℕ, r.Prime ∧ r∈R ∧ r≠3 ∧ r≠5 ∧ r≠13 ∧
      (¬r ∣ 2^a+1) ∧ (r ∣ p+1 ∨ r ∣ q+1)) → α+t≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1.H3 := by
  classical
  rintro ⟨K₁, many⟩ ⟨K₂, two⟩
  refine ⟨max 22 (max K₁ K₂), ?_⟩
  intro n z a e P edge R B X Y α β t hn hz lo hi mz unique a20 a28 five no3 no5 a4
    balance profile exponent budget absent
  by_cases small : a < 22
  · have ab := balance.1
    have tb := budget.2.1
    have lower := le_max_left 22 (max K₁ K₂)
    omega
  have fiveSeed : 5 ∣ 2^a+1 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 4*k+2 := ⟨a/4, by omega⟩
    have h := (((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k).mul_right ((2:ℕ)^2)).add_right 1
    rw [←pow_mul, ←pow_add, ←hk, one_pow] at h
    exact (h.dvd_iff (dvd_refl 5)).mpr (by decide)
  by_cases triple : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      499 < p ∧ 499 < q ∧ 499 < r ∧ p ∣ 2^a+1 ∧ q ∣ 2^a+1 ∧ r ∣ 2^a+1 ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r
  · exact (many n z hn hz lo hi mz unique a20 a28 five no3 no5 a4 balance profile exponent
      budget absent triple).trans ((le_max_left K₁ K₂).trans (le_max_right ..))
  obtain ⟨L, U, hA, hL, hLU, near⟩ :=
    SparseHalves.close_halves a (by omega : 22 ≤ a) a4
  obtain ⟨p, q, i, j, pp, qp, pl, ql, pq, _, _, lp, uq, ij⟩ :=
    SparseHalfSupport.two_large_roots hA profile.1 hL hLU profile.2.2 fiveSeed triple
  have seedEq : 2^a+1 = (i*p)*(j*q) := by rw [hA, lp, uq]
  have pSeed : p ∣ 2^a+1 := by rw [seedEq]; exact (dvd_mul_left p i).trans (dvd_mul_right ..)
  have qSeed : q ∣ 2^a+1 := by rw [seedEq]; exact (dvd_mul_left q j).trans (dvd_mul_left ..)
  have co65 (h : i*j = 65) : z = 13 := by
    have hd : 13 ∣ 2^a+1 := by
      rw [seedEq, show i*p*(j*q) = (i*j)*(p*q) by ring, h]
      exact dvd_mul_of_dvd_left (by decide : 13 ∣ (65:ℕ)) _
    exact absent.2.2 (profile.2.1.mp hd)
  obtain ⟨zd, simples⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
    hn.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨hz, zd, hn.2.ne'⟩
  obtain ⟨hP, total⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn zpf ((unique z).mpr rfl).2.1 simples
  rw [Nat.factorization_def n Nat.prime_two] at total
  change ∀ f ∈ P, f.Prime ∧ f ≠ 2 at hP
  change (2^a+1)*(1+z^e)*(∏ f∈P, (f+1)) = 2^(a+1)*z^e*(∏ f∈P, f) at total
  have network {Q r : ℕ} (Qp : Q.Prime) (Ql : 499<Q) (Qd : Q∣2^a+1)
      (rp : r.Prime) (r2 : r≠2) (rz : r≠z) (rd : r∣Q+1) :
      Q∈R ∧ r∈R ∧ r≠3 ∧ r≠5 ∧ r≠13 ∧ ¬r∣2^a+1 :=
    SparseNetwork.root_child hP hz lo hi total fiveSeed absent.1 Qp Ql Qd rp r2 rz rd
  have child : ∃ r : ℕ, r.Prime ∧ r∈R ∧ r≠3 ∧ r≠5 ∧ r≠13 ∧
      (¬r ∣ 2^a+1) ∧ (r ∣ p+1 ∨ r ∣ q+1) := by
    rcases SparseRootShift.child_or_power (z := z) (by omega : 2 ∣ a) pp pl pSeed with
      ⟨r, rp, r2, rz, rd⟩ | ⟨s, hs⟩
    · obtain ⟨_, rR, r3, r5, r13, rs⟩ := network pp pl pSeed rp r2 rz rd
      exact ⟨r, rp, rR, r3, r5, r13, rs, Or.inl rd⟩
    rcases SparseRootShift.child_or_power (z := z) (by omega : 2 ∣ a) qp ql qSeed with
      ⟨r, rp, r2, rz, rd⟩ | ⟨v, hv⟩
    · obtain ⟨_, rR, r3, r5, r13, rs⟩ := network qp ql qSeed rp r2 rz rd
      exact ⟨r, rp, rR, r3, r5, r13, rs, Or.inr rd⟩
    exact (SparseRatio.no_double_power hLU near lp uq pl ql lo ij co65 hs hv).elim
  have w := two n z hn hz lo hi mz unique a20 a28 five no3 no5 a4 balance profile exponent
    budget absent ⟨p, q, i, j, pp, qp, pl, ql, pq, ij, co65, seedEq,
      by simpa only [← lp, ← uq] using hLU, by simpa only [← lp, ← uq] using near, child⟩
  exact w.trans ((le_max_right K₁ K₂).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H1_R1_H3_R1
