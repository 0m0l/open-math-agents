import OMAReductions.R_oeis_a370115_R1

/-!
# Many-prime digit obstruction for A370115

Credit: @MBimrose

For the primorial encoding we isolate four residual configurations of the
many-prime failure case.  Each configuration is narrowed by the proved facts
that a prime strictly below the initial prime has repeated exponent and that a
nonzero digit above the initial index produces a prime factor strictly above
it.  The main theorem assembles the four residuals into the many-prime
statement.
-/

namespace OMA.R_oeis_a370115_R1_H2_R2

open OMA.S_oeis_a370115

private noncomputable abbrev P (i : ℕ) : ℕ := Nat.nth Nat.Prime i
private noncomputable def W (i : ℕ) : ℕ := ∏ l ∈ Finset.range i, P l
private noncomputable def digit (n t : ℕ) : ℕ := (arithDeriv n / W t) % P t
private noncomputable def expo (n t : ℕ) : ℕ := n.factorization (P t)

private def Ante (n j : ℕ) : Prop :=
  2 < n.primeFactors.card ∧
  (∃ r : ℕ, r.Prime ∧ r ^ 2 ∣ n) ∧
  P j ∣ n ∧ ¬ P j ^ 2 ∣ n ∧
  (∀ k < j, P k ∣ arithDeriv n) ∧ W j ∣ arithDeriv n ∧
  digit n j = 1 ∧ (n / P j) % P j = W j % P j

/-- Residual 1: digits above `j` all vanish. -/
def H1 : Prop :=
  ∀ n j : ℕ, Ante n j → (∀ t, j < t → digit n t = 0) →
    (∀ k < j, P k ∣ n → 2 ≤ expo n k) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 2: three prime factors, all of them at least `P j`. -/
def H2 : Prop :=
  ∀ n j : ℕ, Ante n j → n.primeFactors.card = 3 →
    (∀ p ∈ n.primeFactors, P j ≤ p) →
    (∀ k < j, P k ∣ n → 2 ≤ expo n k) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 3: three prime factors, with one strictly below and one
strictly above `P j`. -/
def H3 : Prop :=
  ∀ n j : ℕ, Ante n j → n.primeFactors.card = 3 →
    (∃ p ∈ n.primeFactors, p < P j) →
    (∃ p ∈ n.primeFactors, P j < p) →
    (∀ k < j, P k ∣ n → 2 ≤ expo n k) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

/-- Residual 4: at least four prime factors and a nonzero digit above `j`. -/
def H4 : Prop :=
  ∀ n j : ℕ, Ante n j → 4 ≤ n.primeFactors.card →
    (∃ t, j < t ∧ 0 < digit n t) →
    (∀ k < j, P k ∣ n → 2 ≤ expo n k) →
    ∃ t, t < arithDeriv n ∧ expo n t < digit n t

lemma P_prime (t : ℕ) : (P t).Prime := Nat.prime_nth_prime t
private lemma P_pos (t : ℕ) : 0 < P t := (P_prime t).pos

private lemma two_pow_le_W (t : ℕ) : 2 ^ t ≤ W t := by
  unfold W
  simpa using Finset.prod_le_prod'
    (s := Finset.range t) (f := fun _ => 2) (g := P)
    (fun l _ => (P_prime l).two_le)

private lemma index_lt_W (t : ℕ) : t < W t := by
  cases t with
  | zero => simp [W]
  | succ t => exact (Nat.lt_two_pow_self (n := t + 1)).trans_le (two_pow_le_W (t + 1))

private lemma Ante.nz {n j : ℕ} (h : Ante n j) : n ≠ 0 := by
  intro hn
  subst n
  have hcard := h.1
  have hcard0 : (0 : ℕ).primeFactors.card = 0 := by simp
  omega

private lemma below_repeated {n j k : ℕ} (h : Ante n j) (hkj : k < j)
    (hkn : P k ∣ n) : 2 ≤ expo n k := by
  by_contra hlt
  have hn0 := h.nz
  have hDk : P k ∣ arithDeriv n := h.2.2.2.2.1 k hkj
  have hexp1 : n.factorization (P k) = 1 := by
    have h1 : 1 ≤ n.factorization (P k) :=
      ((P_prime k).dvd_iff_one_le_factorization hn0).mp hkn
    have h2 : n.factorization (P k) ≤ 1 := by
      change expo n k ≤ 1
      omega
    omega
  have hnd : ¬ (P k) ^ 2 ∣ n := by
    intro hsq
    have hle := ((P_prime k).pow_dvd_iff_le_factorization hn0).mp hsq
    change 2 ≤ n.factorization (P k) at hle
    omega
  have hmod := OMA.R_oeis_a370115_R1.derivative_mod_simple hn0 (P_prime k) hkn hnd
  have hzero : arithDeriv n % P k = 0 := Nat.mod_eq_zero_of_dvd hDk
  rw [hmod] at hzero
  have hdiv : P k ∣ n / P k := Nat.dvd_of_mod_eq_zero hzero
  obtain ⟨m, hm⟩ := hdiv
  apply hnd
  refine ⟨m, ?_⟩
  calc
    n = P k * (n / P k) := (Nat.mul_div_cancel' hkn).symm
    _ = P k * (P k * m) := by rw [hm]
    _ = P k ^ 2 * m := by ring

private lemma digit_zero_of_ge_deriv {n t : ℕ}
    (hge : arithDeriv n ≤ t) : digit n t = 0 := by
  have hDlt : arithDeriv n < W t := lt_of_le_of_lt hge (index_lt_W t)
  unfold digit
  rw [Nat.div_eq_of_lt hDlt]
  simp

private lemma nonzero_digit_support {n j t : ℕ}
    (hfail : Ante n j ∧ ∀ s < arithDeriv n, digit n s ≤ expo n s)
    (hpos : 0 < digit n t) : t < arithDeriv n ∧ P t ∣ n := by
  have htD : t < arithDeriv n := by
    by_contra hlt
    have hzero := digit_zero_of_ge_deriv (n := n) (t := t) (by omega)
    omega
  have hposExpo : 0 < expo n t := lt_of_lt_of_le hpos (hfail.2 t htD)
  refine ⟨htD, ?_⟩
  unfold expo at hposExpo
  exact ((P_prime t).dvd_iff_one_le_factorization hfail.1.nz).mpr (by omega)

private lemma above_of_nonzero_above {n j : ℕ}
    (hfail : Ante n j ∧ ∀ s < arithDeriv n, digit n s ≤ expo n s)
    (hnt : ¬ ∀ t, j < t → digit n t = 0) :
    ∃ p ∈ n.primeFactors, P j < p := by
  push Not at hnt
  obtain ⟨t, hjt, htne⟩ := hnt
  have hpos : 0 < digit n t := Nat.pos_of_ne_zero htne
  obtain ⟨_, hdvd⟩ := nonzero_digit_support hfail hpos
  refine ⟨P t, ?_, ?_⟩
  · exact Nat.mem_primeFactors.mpr ⟨P_prime t, hdvd, hfail.1.nz⟩
  · exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hjt

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a370115_R1.H2 := by
  intro h1 h2 h3 h4 n j hcard hsq hj hj2 hbelow hWj hdigit hcong
  let hante : Ante n j :=
    ⟨hcard, hsq, hj, hj2, hbelow, hWj, hdigit, hcong⟩
  by_contra hnot
  have hfail : Ante n j ∧ ∀ s < arithDeriv n, digit n s ≤ expo n s := by
    refine ⟨hante, ?_⟩
    intro t ht
    by_contra hle
    push Not at hle
    exact hnot ⟨t, ht, hle⟩
  have hrep : ∀ k < j, P k ∣ n → 2 ≤ expo n k :=
    fun k hk hkn => below_repeated hante hk hkn
  by_cases htop : ∀ t, j < t → digit n t = 0
  · exact hnot (h1 n j hante htop hrep)
  · have habove := above_of_nonzero_above hfail htop
    push Not at htop
    obtain ⟨T, hjT, hTne⟩ := htop
    have hTpos : 0 < digit n T := Nat.pos_of_ne_zero hTne
    by_cases hω3 : n.primeFactors.card = 3
    · by_cases hmin : ∀ p ∈ n.primeFactors, P j ≤ p
      · exact hnot (h2 n j hante hω3 hmin hrep)
      · push Not at hmin
        obtain ⟨p, hp, hplt⟩ := hmin
        exact hnot (h3 n j hante hω3 ⟨p, hp, hplt⟩ habove hrep)
    · have hcard4 : 4 ≤ n.primeFactors.card := by omega
      exact hnot (h4 n j hante hcard4 ⟨T, hjT, hTpos⟩ hrep)

end OMA.R_oeis_a370115_R1_H2_R2
