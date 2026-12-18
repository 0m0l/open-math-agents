import OMAReductions.R_oeis_a074987_R1_H2_R1
import Mathlib

/-!
# A074987: multiplier-only split of `oeis-a074987.R1.H2.R1.H2`

The step `oeis-a074987.R1.H2.R1.H2` asks whether an admissible `n` (one with
`1806 ^ 2 ∣ n`, `¬ 8 ∣ n`, and every prime `p ∈ L` dividing `n` dividing it
squared) has a distinct `m ≤ 2 * n` with equal totient.  We split it into:

* `H1`: every admissible `n` admitting one of the 24 explicit multiplier switches
  `p ∣ n`, `q ∤ n` with `q - 1` supported on `{2, 3, 7, 43, p}` has a partner.
* `H2`: the residual assertion where no multiplier switch applies.

The multiplier switch is proved non-vacuously and for infinitely many `n`:
for example `n_k = 1806 ^ 2 * 5 ^ (2 * k + 2)` (`k ≥ 0`) is admissible
(`5 ^ 2 ∣ n_k`, while `11 ∤ n_k`) and satisfies the switch `(5, 11, [2, 5])`
from `pairTable`, since `1806 = 2 * 3 * 7 * 43` is coprime to `5` and `11`.
For such an `n`, `D = q - 1` satisfies `D ^ 2 ∣ n` and `q ∤ n`, and the
partner is `m = D * q * (n / D ^ 2)`, with `m / n = q / D = 1 + 1 / D ≤ 2`.
-/

namespace OMA.R_oeis_a074987_R1_H2_R1_H2_R3

/-- The sixteen exceptional primes of the parent reduction. -/
private def L : List ℕ :=
  [5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257]

/-- The 24 multiplier pairs `(p, q)`, each with an explicit squarefree
factorisation list of `q - 1` supported on `{2, 3, 7, 43, p}`. -/
private def pairTable : List (ℕ × ℕ × List ℕ) :=
  [(5, 11, [2, 5]), (5, 31, [2, 3, 5]), (5, 71, [2, 7, 5]),
   (5, 211, [2, 3, 7, 5]), (5, 431, [2, 43, 5]), (5, 1291, [2, 3, 43, 5]),
   (5, 3011, [2, 7, 43, 5]), (13, 79, [2, 3, 13]), (13, 547, [2, 3, 7, 13]),
   (17, 103, [2, 3, 17]), (17, 239, [2, 7, 17]), (19, 4903, [2, 3, 43, 19]),
   (29, 59, [2, 29]), (37, 223, [2, 3, 37]), (37, 9547, [2, 3, 43, 37]),
   (73, 439, [2, 3, 73]), (73, 3067, [2, 3, 7, 73]), (113, 227, [2, 113]),
   (113, 1583, [2, 7, 113]), (113, 9719, [2, 43, 113]), (173, 347, [2, 173]),
   (173, 1039, [2, 3, 173]), (173, 2423, [2, 7, 173]), (257, 1543, [2, 3, 257])]

/-- Totient partner: a distinct `m ≤ 2 * n` with the same totient as `n`. -/
private def Twin (n : ℕ) : Prop :=
  ∃ m : ℕ, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

/-- The admissibility conditions of the parent step. -/
private def Admissible (n : ℕ) : Prop :=
  0 < n ∧ 1806 ^ 2 ∣ n ∧ ¬ 8 ∣ n ∧ (∀ p ∈ L, p ∣ n → p ^ 2 ∣ n)

/-- The multiplier switches covered by `pairTable`. -/
private def Switch (n : ℕ) : Prop :=
  ∃ p q : ℕ, ∃ fac : List ℕ, (p, q, fac) ∈ pairTable ∧ p ∣ n ∧ ¬ q ∣ n

/-! ## Totient scaling by a square

The key identity is `φ (D ^ 2 * s) = D * φ (D * s)` for `D, s > 0`.  Since
`(D ^ 2 * s).primeFactors = (D * s).primeFactors`, applying Euler's product
formula `Nat.totient_mul_prod_primeFactors` to both `D ^ 2 * s` and `D * s`
and cancelling the common positive product `∏ p ∈ primeFactors, p` yields it.
-/

private lemma primeFactors_sq_mul (D s : ℕ) (hD : 0 < D) (hs : 0 < s) :
    (D ^ 2 * s).primeFactors = (D * s).primeFactors := by
  have hDs : D * s ≠ 0 := (Nat.mul_pos hD hs).ne'
  have hDne : D ≠ 0 := hD.ne'
  have hsub : D.primeFactors ⊆ (D * s).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.2
      ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) s, hDs⟩
  have hmul : D ^ 2 * s = D * (D * s) := by ring
  rw [hmul, Nat.primeFactors_mul hDne hDs, Finset.union_eq_right.2 hsub]

private lemma totient_sq_mul (D s : ℕ) (hD : 0 < D) (hs : 0 < s) :
    Nat.totient (D ^ 2 * s) = D * Nat.totient (D * s) := by
  have hpf : (D ^ 2 * s).primeFactors = (D * s).primeFactors :=
    primeFactors_sq_mul D s hD hs
  have hP : 0 < ∏ p ∈ (D * s).primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hY := Nat.totient_mul_prod_primeFactors (D ^ 2 * s)
  rw [hpf] at hY
  apply Nat.eq_of_mul_eq_mul_right hP
  calc
    Nat.totient (D ^ 2 * s) * (∏ p ∈ (D * s).primeFactors, p)
        = (D ^ 2 * s) * (∏ p ∈ (D * s).primeFactors, (p - 1)) := hY
    _ = D * ((D * s) * (∏ p ∈ (D * s).primeFactors, (p - 1))) := by ring
    _ = D * (Nat.totient (D * s) * (∏ p ∈ (D * s).primeFactors, p)) := by
          rw [← Nat.totient_mul_prod_primeFactors (D * s)]
    _ = D * Nat.totient (D * s) * (∏ p ∈ (D * s).primeFactors, p) := by ring

/-! ## List arithmetic -/

private lemma coprime_prod_right_of_forall {r : ℕ} {t : List ℕ}
    (h : ∀ x ∈ t, Nat.Coprime r x) : Nat.Coprime r t.prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
      rw [List.prod_cons]
      exact (h a (by simp)).mul_right (ih fun x hx => h x (by simp [hx]))

private lemma prod_sq_dvd {l : List ℕ} {n : ℕ}
    (hcop : l.Pairwise Nat.Coprime)
    (hdiv : ∀ r ∈ l, r ^ 2 ∣ n) : l.prod ^ 2 ∣ n := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.pairwise_cons] at hcop
      rw [List.prod_cons]
      obtain ⟨hta, hpair⟩ := hcop
      have ha2 : a ^ 2 ∣ n := hdiv a (by simp)
      have ht2 : t.prod ^ 2 ∣ n := ih hpair (fun r hr => hdiv r (by simp [hr]))
      have hc : Nat.Coprime (a ^ 2) (t.prod ^ 2) :=
        (coprime_prod_right_of_forall hta).pow 2 2
      have hmul : a ^ 2 * t.prod ^ 2 ∣ n :=
        hc.mul_dvd_of_dvd_of_dvd ha2 ht2
      rw [show (a * t.prod) ^ 2 = a ^ 2 * t.prod ^ 2 by ring]
      exact hmul

/-! ## Table verification -/

private lemma pairTable_spec : ∀ x ∈ pairTable,
    x.1 ∈ L ∧ x.2.1.Prime ∧ x.2.1 - 1 = x.2.2.prod ∧
      x.2.2.Pairwise Nat.Coprime ∧
      (∀ r ∈ x.2.2, r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 43 ∨ r = x.1) := by
  intro x hx
  simp only [pairTable, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by norm_num, by decide, by decide, by decide⟩

/-! ## The multiplier switch -/

private lemma multiplier_step {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hD2 : (q - 1) ^ 2 ∣ n) (hqnot : ¬ q ∣ n) : Twin n := by
  obtain ⟨s, rfl⟩ := hD2
  have hq2 : 2 ≤ q := hq.two_le
  have hD : 0 < q - 1 := by omega
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0, mul_zero] at hn
      exact absurd hn (lt_irrefl 0)
    · exact hpos
  have hnot : ¬ q ∣ (q - 1) * s := by
    intro hdiv
    apply hqnot
    have hmul : q ∣ (q - 1) * ((q - 1) * s) :=
      dvd_mul_of_dvd_right hdiv (q - 1)
    rwa [show (q - 1) * ((q - 1) * s) = (q - 1) ^ 2 * s by ring] at hmul
  have hcop : Nat.Coprime q ((q - 1) * s) :=
    hq.coprime_iff_not_dvd.mpr hnot
  have htot : Nat.totient ((q - 1) ^ 2 * s) =
      (q - 1) * Nat.totient ((q - 1) * s) :=
    totient_sq_mul (q - 1) s hD hs
  have htotq : Nat.totient q = q - 1 := Nat.totient_prime hq
  have hmtot : Nat.totient ((q - 1) * q * s) =
      (q - 1) * Nat.totient ((q - 1) * s) := by
    have he : (q - 1) * q * s = q * ((q - 1) * s) := by ring
    rw [he, Nat.totient_mul hcop, htotq]
  refine ⟨(q - 1) * q * s, ?_, ?_, ?_⟩
  · have hlt : (q - 1) ^ 2 * s < (q - 1) * q * s := by
      have h1 : (q - 1) ^ 2 < (q - 1) * q := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left (by omega : q - 1 < q) hD
      exact Nat.mul_lt_mul_of_pos_right h1 hs
    exact ne_of_gt hlt
  · have hq_le : q ≤ 2 * (q - 1) := by omega
    calc
      (q - 1) * q * s = (q - 1) * s * q := by ring
      _ ≤ (q - 1) * s * (2 * (q - 1)) :=
            Nat.mul_le_mul_left ((q - 1) * s) hq_le
      _ = 2 * ((q - 1) ^ 2 * s) := by ring
  · rw [hmtot, htot]

/-! ## Proving the positive family and assembling the split -/

/-- Positive family: the 24 multiplier switches suffice. -/
def H1 : Prop := ∀ n : ℕ, Admissible n → Switch n → Twin n

/-- Residual family: admissible `n` with no multiplier switch available. -/
def H2 : Prop := ∀ n : ℕ, Admissible n → ¬ Switch n → Twin n

/-- Every admissible `n` satisfying a multiplier switch has a totient partner. -/
theorem H1_proved : H1 := by
  intro n hadm hsw
  obtain ⟨hn, hd, _h8, hL⟩ := hadm
  obtain ⟨p, q, fac, hmem, hpn, hqnot⟩ := hsw
  obtain ⟨hpL, hqpr, hfac, hcop, hsupp⟩ := pairTable_spec (p, q, fac) hmem
  have hbase4 : 2 ^ 2 ∣ n :=
    dvd_trans (by norm_num : (2 ^ 2 : ℕ) ∣ 1806 ^ 2) hd
  have hbase9 : 3 ^ 2 ∣ n :=
    dvd_trans (by norm_num : (3 ^ 2 : ℕ) ∣ 1806 ^ 2) hd
  have hbase49 : 7 ^ 2 ∣ n :=
    dvd_trans (by norm_num : (7 ^ 2 : ℕ) ∣ 1806 ^ 2) hd
  have hbase1849 : 43 ^ 2 ∣ n :=
    dvd_trans (by norm_num : (43 ^ 2 : ℕ) ∣ 1806 ^ 2) hd
  have hsq : (q - 1) ^ 2 ∣ n := by
    rw [hfac]
    refine prod_sq_dvd hcop ?_
    intro r hr
    rcases hsupp r hr with h2 | h3 | h7 | h43 | hp
    · rw [h2]; exact hbase4
    · rw [h3]; exact hbase9
    · rw [h7]; exact hbase49
    · rw [h43]; exact hbase1849
    · rw [hp]; exact hL p hpL hpn
  exact multiplier_step hn hqpr hsq hqnot

/-- The step follows from `H1` and the residual assertion `H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H2_R1.H2 := by
  intro h1 h2 n hn hd h8 hL
  have hadm : Admissible n := ⟨hn, hd, h8, hL⟩
  by_cases hsw : Switch n
  · exact h1 n hadm hsw
  · exact h2 n hadm hsw

/-- Consequently the target follows from the residual assertion alone. -/
theorem main_of_H2 (h2 : H2) : OMA.R_oeis_a074987_R1_H2_R1.H2 :=
  main H1_proved h2

-- Credit: @MBimrose

end OMA.R_oeis_a074987_R1_H2_R1_H2_R3
