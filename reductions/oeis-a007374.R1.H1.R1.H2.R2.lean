import OMAReductions.R_oeis_a007374_R1_H1_R1
import Mathlib

/-!
# Reduction `oeis-a007374.R1.H1.R1.H2.R2` of step `oeis-a007374.R1.H1.R1.H2`

The step asks, for `0 < x` with `1806 ^ 2 ∣ x`, `8 ∣ x`, and every prime of
`L = {5,13,17,19,29,37,73,97,109,113,127,163,173,193,197,257}` dividing `x` at least squared,
for a second preimage `y ≠ x` of the totient `φ x` (Carmichael's conjecture for this class).

This file splits the step at the Carmichael switch that `x` admits:

* `H1` is the case `5 ∤ x`, and it is **proved here**: `x = 8 * w` with `5 ∤ w`, the partner is
  `y = 5 * x / 4 = 10 * w`, by the two-part switch `φ (2 ^ (a+3) m) = φ (2 ^ (a+1) * 5 * m)`
  for `w = 2 ^ a * m`, `m` odd (`φ 5 = 2 ^ 2` makes the two `2`-parts agree).
* a **five-part trade** (`totient_trade`): if every prime of `B` already divides `w`, `q` is a prime
  with `q - 1 = B` and `q ∤ w`, then `φ (B w) = φ (q w)`.  This gives `y = 11 x / 10` for `x = 10 w`
  (`φ 10 = 10 = φ 11` — the pair `2 · 5` is traded for `11`), and likewise `y = 41 x / 40`
  (`φ 40 = 40 = φ 41`), `y = 101 x / 100` (`φ 100 = 100 = φ 101`) and `y = 641 x / 640`
  (`φ 640 = 640 = φ 641`).  Each needs only the *radical* of `B` in `w` (so `x = 10 w` with `10 ∣ w`,
  i.e. `100 ∣ x`, is enough), plus the freshness of `q`.
* `H2` is the part of the `5 ∣ x` case in which a second explicit switch is available, and it is
  **proved here** as well: nine configurations of `x`, each with its partner (the four five-part
  trades above and the five block/2-part switches):
  - `32 ∣ x`, `17 ∤ x`: `y = 17 x / 16` (two-part switch `2 ^ k ↔ 2 ^ (k-4) * 17`);
  - `3 ^ 3 ∣ x`, `3 ^ 4 ∤ x`, `19 ∤ x`: replace the unitary block `3 ^ 3` by `19`
    (`φ 27 = 18 = φ 19`);
  - `3 ^ 5 ∣ x`, `3 ^ 6 ∤ x`, `163 ∤ x`: replace `3 ^ 5` by `163` (`φ 243 = 162 = φ 163`);
  - `5 ^ 3 ∣ x`, `5 ^ 4 ∤ x`, `101 ∤ x`: replace `5 ^ 3` by `101` (`φ 125 = 100 = φ 101`);
  - `3 ^ 2 ∣ x`, `3 ^ 3 ∤ x`, `43 ^ 2 ∣ x`, `43 ^ 3 ∤ x`, `10837 ∤ x`: replace the unitary block
    `3 ^ 2 * 43 ^ 2` by `10837` (`φ (9 * 1849) = 6 * 1806 = 10836 = φ 10837`).
* `H3` is what is left: `5 ∣ x` and none of the nine switches above applies. This is the open part
  of the split; each switch above needs a *fresh* prime `q = φ(block) + 1` outside `rad x`, and `x`
  is free to contain every prime of a fixed finite menu, so closing `H3` needs a new idea.

The two switch engines below (`exists_partner_of_unitary_block`, `two_part_swap`) are the standard
Carmichael switches of the literature (Klee 1947; Ford 1998, Lemma 7.2); both are proved here from
Mathlib's totient multiplicativity (`Nat.totient_mul`, `Nat.totient_prime`,
`Nat.totient_prime_pow`). The same two statements, independently proved, are collected in the
swarm's kernel-clean corpus `scratch_totswitch_corpus_sw_tfc_9_2_11.lean` (namespace
`OMA.TotientSwitch`) by lead sw-tfc.9.2.11; a submission may import only Mathlib and its target,
so they are stated again here.
-/

-- Credit: @MBimrose.  The switching method is Klee 1947 / Ford 1998 (Lemma 7.2); the sibling steps
-- oeis-a007374.R1.H1.R1.H1 and oeis-a014197.R1.H1.R2 use the same method.

namespace OMA.R_oeis_a007374_R1_H1_R1_H2_R2

/-- **Unitary-block switch** (Klee 1947; Ford 1998, Lemma 7.2).  If `A` is a unitary divisor of
`x` (`Nat.Coprime A (x / A)`) and `B` has the totient of `A` and is coprime to the cofactor, then
`B * (x / A)` is a second totient preimage of `x`. -/
private theorem exists_partner_of_unitary_block {x A B : ℕ} (hx : 0 < x) (hA : A ∣ x)
    (hcopA : Nat.Coprime A (x / A)) (hcopB : Nat.Coprime B (x / A))
    (hφ : B.totient = A.totient) (hne : B ≠ A) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hA0 : A ≠ 0 := (Nat.pos_of_dvd_of_pos hA hx).ne'
  have hAc : A * (x / A) = x := by rw [mul_comm]; exact Nat.div_mul_cancel hA
  have hc0 : x / A ≠ 0 := by
    rintro h
    rw [h, Nat.mul_zero] at hAc
    omega
  have hcpos : 0 < x / A := Nat.pos_of_ne_zero hc0
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hφ
    exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hA0)).ne' hφ.symm
  have hAcphi : (A * (x / A)).totient = A.totient * (x / A).totient := Nat.totient_mul hcopA
  have hBcphi : (B * (x / A)).totient = B.totient * (x / A).totient := Nat.totient_mul hcopB
  refine ⟨B * (x / A), Nat.pos_of_ne_zero (Nat.mul_ne_zero hB0 hc0), ?_, ?_⟩
  · rintro h
    refine hne (Nat.eq_of_mul_eq_mul_right hcpos ?_)
    rw [h, hAc]
  · rw [hBcphi, hφ, ← hAcphi, hAc]

/-- **Two-part switch.**  `x = 2 ^ k * m` with `m` odd may have `2 ^ j` of its two-part traded for
the Fermat-type prime `q = 2 ^ j + 1` when `j + 1 ≤ k` and `q ∤ m`: `y = q * 2 ^ (k - j) * m`. -/
private theorem two_part_swap {j k m : ℕ} (hj : 1 ≤ j) (hk : j + 1 ≤ k)
    (hm2 : Nat.Coprime 2 m) (hqm : Nat.Coprime (2 ^ j + 1) m) (hq : (2 ^ j + 1).Prime) :
    Nat.totient ((2 ^ j + 1) * 2 ^ (k - j) * m) = Nat.totient (2 ^ k * m) := by
  have hkj : 0 < k - j := by omega
  have hk0 : 0 < k := by omega
  have hq2 : 2 ^ j + 1 - 1 = 2 ^ j := Nat.add_sub_cancel _ _
  have hqodd : Nat.Coprime (2 ^ j + 1) 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (fun h2 => ?_)).symm
    exact absurd (Nat.dvd_sub h2 (dvd_pow_self 2 (by omega : j ≠ 0))) (by omega)
  have hcop : Nat.Coprime (2 ^ j + 1) (2 ^ (k - j) * m) :=
    Nat.Coprime.mul_right (hqodd.pow_right (k - j)) hqm
  have lhs : ((2 ^ j + 1) * 2 ^ (k - j) * m).totient
      = 2 ^ j * (2 ^ (k - j - 1) * m.totient) := by
    rw [Nat.mul_assoc, Nat.totient_mul hcop, Nat.totient_prime hq, hq2,
      Nat.totient_mul (hm2.pow_left (k - j)), Nat.totient_prime_pow Nat.prime_two hkj]
    ring
  have rhs : (2 ^ k * m).totient = 2 ^ (k - 1) * m.totient := by
    rw [Nat.totient_mul (hm2.pow_left k), Nat.totient_prime_pow Nat.prime_two hk0]
    ring
  rw [lhs, rhs, ← mul_assoc, ← pow_add, show j + (k - j - 1) = k - 1 by omega]

/-- `φ (B * w) = B * φ w` when every prime of `B` already divides `w` (the `rad B ∣ w` step of the
switching method, stated primewise so that no radical function is needed). -/
private lemma totient_mul_of_prime_dvd {B w : ℕ} (hB0 : B ≠ 0) (hw0 : w ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ B → p ∣ w) : (B * w).totient = B * w.totient := by
  have hsub : B.primeFactors ⊆ w.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.2
      ⟨Nat.prime_of_mem_primeFactors hp, h p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp), hw0⟩
  have hpf : (B * w).primeFactors = w.primeFactors := by
    rw [Nat.primeFactors_mul hB0 hw0, Finset.union_eq_right.2 hsub]
  set P := ∏ p ∈ w.primeFactors, p with hPdef
  set Q := ∏ p ∈ w.primeFactors, (p - 1) with hQdef
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have e1 : Nat.totient (B * w) * P = (B * w) * Q := by
    have := Nat.totient_mul_prod_primeFactors (B * w)
    rwa [hpf] at this
  have e2 : Nat.totient w * P = w * Q := Nat.totient_mul_prod_primeFactors w
  refine Nat.eq_of_mul_eq_mul_right hPpos ?_
  calc Nat.totient (B * w) * P = (B * w) * Q := e1
    _ = B * (w * Q) := by ring
    _ = B * (Nat.totient w * P) := by rw [e2]
    _ = (B * Nat.totient w) * P := by ring

/-- **Five-part trade.**  If the primes of `B` all divide `w`, `q` is a prime not dividing `w` and
`q - 1 = B`, then `q * w` has the totient of `B * w`, so `y = q * x / B` is a partner of `x = B * w`. -/
private lemma totient_trade {B q w : ℕ} (hB0 : B ≠ 0) (hw0 : w ≠ 0) (hq : q.Prime)
    (h : ∀ p : ℕ, p.Prime → p ∣ B → p ∣ w) (hqw : ¬ q ∣ w) (hqB : q - 1 = B) :
    (B * w).totient = (q * w).totient := by
  rw [totient_mul_of_prime_dvd hB0 hw0 h,
    Nat.totient_mul ((hq.coprime_iff_not_dvd).2 hqw), Nat.totient_prime hq, hqB]

/-- A prime dividing `2 ^ a * 5 ^ b` with `a, b ≥ 1` is `2` or `5`, hence divides `10`. -/
private lemma prime_dvd_ten {p a b : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a * 5 ^ b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : p ∣ 10 := by
  rcases hp.dvd_mul.mp h with h2 | h5
  · exact (hp.dvd_of_dvd_pow h2).trans (by norm_num : (2 : ℕ) ∣ 10)
  · exact (hp.dvd_of_dvd_pow h5).trans (by norm_num : (5 : ℕ) ∣ 10)

/-- The case `5 ∤ x`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ x → p ^ 2 ∣ x) →
  ¬ 5 ∣ x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- The part of the `5 ∣ x` case with one of nine explicit switches. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x →
  ((∃ w : ℕ, x = 10 * w ∧ 10 ∣ w ∧ ¬ 11 ∣ w) ∨
    (∃ w : ℕ, x = 40 * w ∧ 10 ∣ w ∧ ¬ 41 ∣ w) ∨
    (∃ w : ℕ, x = 100 * w ∧ 10 ∣ w ∧ ¬ 101 ∣ w) ∨
    (∃ w : ℕ, x = 640 * w ∧ 10 ∣ w ∧ ¬ 641 ∣ w) ∨
    (32 ∣ x ∧ ¬ 17 ∣ x) ∨
    (3 ^ 3 ∣ x ∧ ¬ 3 ^ 4 ∣ x ∧ ¬ 19 ∣ x) ∨ (3 ^ 5 ∣ x ∧ ¬ 3 ^ 6 ∣ x ∧ ¬ 163 ∣ x) ∨
    (5 ^ 3 ∣ x ∧ ¬ 5 ^ 4 ∣ x ∧ ¬ 101 ∣ x) ∨
    (3 ^ 2 ∣ x ∧ ¬ 3 ^ 3 ∣ x ∧ 43 ^ 2 ∣ x ∧ ¬ 43 ^ 3 ∣ x ∧ ¬ 10837 ∣ x)) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- The residual case: `5 ∣ x` and none of the nine switches of `H2` applies. -/
def H3 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x →
  ¬ ((∃ w : ℕ, x = 10 * w ∧ 10 ∣ w ∧ ¬ 11 ∣ w) ∨
    (∃ w : ℕ, x = 40 * w ∧ 10 ∣ w ∧ ¬ 41 ∣ w) ∨
    (∃ w : ℕ, x = 100 * w ∧ 10 ∣ w ∧ ¬ 101 ∣ w) ∨
    (∃ w : ℕ, x = 640 * w ∧ 10 ∣ w ∧ ¬ 641 ∣ w) ∨
    (32 ∣ x ∧ ¬ 17 ∣ x) ∨
    (3 ^ 3 ∣ x ∧ ¬ 3 ^ 4 ∣ x ∧ ¬ 19 ∣ x) ∨ (3 ^ 5 ∣ x ∧ ¬ 3 ^ 6 ∣ x ∧ ¬ 163 ∣ x) ∨
    (5 ^ 3 ∣ x ∧ ¬ 5 ^ 4 ∣ x ∧ ¬ 101 ∣ x) ∨
    (3 ^ 2 ∣ x ∧ ¬ 3 ^ 3 ∣ x ∧ 43 ^ 2 ∣ x ∧ ¬ 43 ^ 3 ∣ x ∧ ¬ 10837 ∣ x)) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem H1_proof : H1 := by
  intro x hx h1806 h8 hl h5
  obtain ⟨w, rfl⟩ : ∃ w, x = 8 * w := h8
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h] at hx; simp at hx
    · exact h
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hw)
  have hm5 : Nat.Coprime 5 m := by
    refine ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd).2 (fun h => h5 ?_)
    rw [show 8 * (2 ^ a * m) = 2 ^ a * (8 * m) by ring]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h 8) (2 ^ a)
  have hy := two_part_swap (j := 2) (k := a + 3) (m := m) (by norm_num) (Nat.le_add_left 3 a)
    (Nat.coprime_two_left.2 hm) hm5 (by norm_num : (2 ^ 2 + 1).Prime)
  have hexp : a + 3 - 2 = a + 1 := by omega
  rw [hexp] at hy
  refine ⟨(2 ^ 2 + 1) * 2 ^ (a + 1) * m,
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)) hm.pos, ?_, ?_⟩
  · intro h
    apply h5
    rw [← h]
    refine ⟨2 ^ (a + 1) * m, ?_⟩
    norm_num
    ring
  · have e8 : 8 * (2 ^ a * m) = 2 ^ (a + 3) * m := by
      rw [pow_add]
      norm_num
      rw [mul_comm (2 ^ a) 8, mul_assoc]
    rw [e8]
    exact hy

set_option maxRecDepth 10000 in
theorem H2_proof : H2 := by
  intro x hx h1806 h8 hl h5 hA
  rcases hA with ⟨w, rfl, hw10, h11⟩ | ⟨w, rfl, hw10, h41⟩ | ⟨w, rfl, hw10, h101⟩ |
    ⟨w, rfl, hw10, h641⟩ | ⟨h32, h17⟩ | ⟨h3a, h3b, h19⟩ | ⟨h3a, h3b, h163⟩ |
    ⟨h5a, h5b, h101c⟩ | ⟨h9, h27, h43a, h43b, h10837⟩
  · -- five-part trade `10 → 11`: `y = 11 w` for `x = 10 w`
    have hw0 : w ≠ 0 := by rintro rfl; simp at hx
    have hφ : (10 * w).totient = (11 * w).totient :=
      totient_trade (by norm_num) hw0 (by norm_num)
        (fun p hp hpd => (prime_dvd_ten hp (by
          rwa [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num] at hpd) (by norm_num)
          (by norm_num)).trans hw10) h11 (by norm_num)
    refine ⟨11 * w, Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hw0), ?_, hφ.symm⟩
    intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hw0) h
    norm_num at this
  · -- five-part trade `40 → 41`: `y = 41 w` for `x = 40 w`
    have hw0 : w ≠ 0 := by rintro rfl; simp at hx
    have hφ : (40 * w).totient = (41 * w).totient :=
      totient_trade (by norm_num) hw0 (by norm_num)
        (fun p hp hpd => (prime_dvd_ten hp (by
          rwa [show (40 : ℕ) = 2 ^ 3 * 5 ^ 1 by norm_num] at hpd) (by norm_num)
          (by norm_num)).trans hw10) h41 (by norm_num)
    refine ⟨41 * w, Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hw0), ?_, hφ.symm⟩
    intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hw0) h
    norm_num at this
  · -- five-part trade `100 → 101`: `y = 101 w` for `x = 100 w`
    have hw0 : w ≠ 0 := by rintro rfl; simp at hx
    have hφ : (100 * w).totient = (101 * w).totient :=
      totient_trade (by norm_num) hw0 (by norm_num)
        (fun p hp hpd => (prime_dvd_ten hp (by
          rwa [show (100 : ℕ) = 2 ^ 2 * 5 ^ 2 by norm_num] at hpd) (by norm_num)
          (by norm_num)).trans hw10) h101 (by norm_num)
    refine ⟨101 * w, Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hw0), ?_, hφ.symm⟩
    intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hw0) h
    norm_num at this
  · -- five-part trade `640 → 641`: `y = 641 w` for `x = 640 w`
    have hw0 : w ≠ 0 := by rintro rfl; simp at hx
    have hφ : (640 * w).totient = (641 * w).totient :=
      totient_trade (by norm_num) hw0 (by norm_num)
        (fun p hp hpd => (prime_dvd_ten hp (by
          rwa [show (640 : ℕ) = 2 ^ 7 * 5 ^ 1 by norm_num] at hpd) (by norm_num)
          (by norm_num)).trans hw10) h641 (by norm_num)
    refine ⟨641 * w, Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hw0), ?_, hφ.symm⟩
    intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hw0) h
    norm_num at this
  · -- `32 ∣ x`, `17 ∤ x`: two-part switch with `q = 17`
    obtain ⟨u, rfl⟩ : ∃ u, x = 32 * u := h32
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h] at hx; simp at hx
      · exact h
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.mp hu)
    have hm17 : Nat.Coprime 17 m := by
      refine ((by norm_num : Nat.Prime 17).coprime_iff_not_dvd).2 (fun h => h17 ?_)
      rw [show 32 * (2 ^ a * m) = 2 ^ a * (32 * m) by ring]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h 32) (2 ^ a)
    have hy := two_part_swap (j := 4) (k := a + 5) (m := m) (by norm_num) (Nat.le_add_left 5 a)
      (Nat.coprime_two_left.2 hm) hm17 (by norm_num : (2 ^ 4 + 1).Prime)
    have hexp : a + 5 - 4 = a + 1 := by omega
    rw [hexp] at hy
    refine ⟨(2 ^ 4 + 1) * 2 ^ (a + 1) * m,
      Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)) hm.pos, ?_, ?_⟩
    · intro h
      apply h17
      rw [← h]
      refine ⟨2 ^ (a + 1) * m, ?_⟩
      norm_num
      ring
    · have e32 : 32 * (2 ^ a * m) = 2 ^ (a + 5) * m := by
        rw [pow_add]
        norm_num
        rw [mul_comm (2 ^ a) 32, mul_assoc]
      rw [e32]
      exact hy
  · -- `3 ^ 3` exact, `19 ∤ x`: replace the unitary block `3 ^ 3` by `19`
    obtain ⟨r, rfl⟩ : ∃ r, x = 27 * r := by
      obtain ⟨r, hr⟩ := h3a
      exact ⟨r, by rw [hr]; norm_num⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h3r : Nat.Coprime 3 r := by
      refine ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).2 (fun h => h3b ?_)
      rw [show (3 : ℕ) ^ 4 = 27 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 27 h
    have h19r : Nat.Coprime 19 r :=
      ((by norm_num : Nat.Prime 19).coprime_iff_not_dvd).2
        (fun h => h19 (h.trans (dvd_mul_left r 27)))
    have hdiv : 27 * r / 27 = r := Nat.mul_div_right r (by norm_num)
    have hcA : Nat.Coprime 27 (27 * r / 27) := by rw [hdiv]; exact h3r.pow_left 3
    have hcB : Nat.Coprime 19 (27 * r / 27) := by rw [hdiv]; exact h19r
    have hφ : (19 : ℕ).totient = (27 : ℕ).totient := by decide
    exact exists_partner_of_unitary_block (Nat.mul_pos (by norm_num) hr0) ⟨r, rfl⟩ hcA hcB hφ
      (by norm_num)
  · -- `3 ^ 5` exact, `163 ∤ x`: replace the unitary block `3 ^ 5` by `163`
    obtain ⟨r, rfl⟩ : ∃ r, x = 243 * r := by
      obtain ⟨r, hr⟩ := h3a
      exact ⟨r, by rw [hr]; norm_num⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h3r : Nat.Coprime 3 r := by
      refine ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).2 (fun h => h3b ?_)
      rw [show (3 : ℕ) ^ 6 = 243 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 243 h
    have h163r : Nat.Coprime 163 r :=
      ((by norm_num : Nat.Prime 163).coprime_iff_not_dvd).2
        (fun h => h163 (h.trans (dvd_mul_left r 243)))
    have hdiv : 243 * r / 243 = r := Nat.mul_div_right r (by norm_num)
    have hcA : Nat.Coprime 243 (243 * r / 243) := by rw [hdiv]; exact h3r.pow_left 5
    have hcB : Nat.Coprime 163 (243 * r / 243) := by rw [hdiv]; exact h163r
    have hφ : (163 : ℕ).totient = (243 : ℕ).totient := by decide
    exact exists_partner_of_unitary_block (Nat.mul_pos (by norm_num) hr0) ⟨r, rfl⟩ hcA hcB hφ
      (by norm_num)
  · -- `5 ^ 3` exact, `101 ∤ x`: replace the unitary block `5 ^ 3` by `101`
    obtain ⟨r, rfl⟩ : ∃ r, x = 125 * r := by
      obtain ⟨r, hr⟩ := h5a
      exact ⟨r, by rw [hr]; norm_num⟩
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h5r : Nat.Coprime 5 r := by
      refine ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd).2 (fun h => h5b ?_)
      rw [show (5 : ℕ) ^ 4 = 125 * 5 by norm_num]
      exact Nat.mul_dvd_mul_left 125 h
    have h101r : Nat.Coprime 101 r :=
      ((by norm_num : Nat.Prime 101).coprime_iff_not_dvd).2
        (fun h => h101c (h.trans (dvd_mul_left r 125)))
    have hdiv : 125 * r / 125 = r := Nat.mul_div_right r (by norm_num)
    have hcA : Nat.Coprime 125 (125 * r / 125) := by rw [hdiv]; exact h5r.pow_left 3
    have hcB : Nat.Coprime 101 (125 * r / 125) := by rw [hdiv]; exact h101r
    have hφ : (101 : ℕ).totient = (125 : ℕ).totient := by decide
    exact exists_partner_of_unitary_block (Nat.mul_pos (by norm_num) hr0) ⟨r, rfl⟩ hcA hcB hφ
      (by norm_num)
  · -- `3 ^ 2 * 43 ^ 2` exact, `10837 ∤ x`: replace that unitary block by `10837`
    have h9' : (9 : ℕ) ∣ x := by simpa using h9
    have h943 : Nat.Coprime (9 : ℕ) (43 ^ 2) := by norm_num
    have h16641 : (16641 : ℕ) ∣ x := by
      have := h943.mul_dvd_of_dvd_of_dvd h9' h43a
      simpa [show (16641 : ℕ) = 9 * 43 ^ 2 by norm_num] using this
    obtain ⟨r, rfl⟩ : ∃ r, x = 16641 * r := h16641
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h3r : Nat.Coprime 3 r := by
      refine ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd).2 (fun h => h27 ?_)
      exact (show (27 : ℕ) ∣ 16641 * 3 from ⟨1849, by norm_num⟩).trans
        (Nat.mul_dvd_mul_left 16641 h)
    have h43r : Nat.Coprime 43 r := by
      refine ((by norm_num : Nat.Prime 43).coprime_iff_not_dvd).2 (fun h => h43b ?_)
      exact (show (43 : ℕ) ^ 3 = 79507 by norm_num) ▸
        ((show (79507 : ℕ) ∣ 16641 * 43 from ⟨9, by norm_num⟩).trans (Nat.mul_dvd_mul_left 16641 h))
    have h10837r : Nat.Coprime 10837 r :=
      ((by norm_num : Nat.Prime 10837).coprime_iff_not_dvd).2
        (fun h => h10837 (h.trans (dvd_mul_left r 16641)))
    have hdiv : 16641 * r / 16641 = r := Nat.mul_div_right r (by norm_num)
    have hcA : Nat.Coprime 16641 (16641 * r / 16641) := by
      rw [hdiv]
      have h1 : Nat.Coprime (3 ^ 2 : ℕ) r := h3r.pow_left 2
      have h2 : Nat.Coprime (43 ^ 2 : ℕ) r := h43r.pow_left 2
      have := h1.mul_left h2
      simpa [show (16641 : ℕ) = 3 ^ 2 * 43 ^ 2 by norm_num] using this
    have hcB : Nat.Coprime 10837 (16641 * r / 16641) := by rw [hdiv]; exact h10837r
    have hφ : (10837 : ℕ).totient = (16641 : ℕ).totient := by
      rw [show (16641 : ℕ) = 3 ^ 2 * 43 ^ 2 by norm_num,
        Nat.totient_mul (by norm_num : Nat.Coprime (3 ^ 2) (43 ^ 2)),
        Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num),
        Nat.totient_prime_pow (by norm_num : Nat.Prime 43) (by norm_num),
        Nat.totient_prime (by norm_num : Nat.Prime 10837)]
      norm_num
    exact exists_partner_of_unitary_block (Nat.mul_pos (by norm_num) hr0) ⟨r, rfl⟩ hcA hcB hφ
      (by norm_num)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007374_R1_H1_R1.H2 := by
  intro h1 h2 h3 x hx h1806 h8 hl
  by_cases h5 : 5 ∣ x
  · by_cases hA : ((∃ w : ℕ, x = 10 * w ∧ 10 ∣ w ∧ ¬ 11 ∣ w) ∨
      (∃ w : ℕ, x = 40 * w ∧ 10 ∣ w ∧ ¬ 41 ∣ w) ∨
      (∃ w : ℕ, x = 100 * w ∧ 10 ∣ w ∧ ¬ 101 ∣ w) ∨
      (∃ w : ℕ, x = 640 * w ∧ 10 ∣ w ∧ ¬ 641 ∣ w) ∨
      (32 ∣ x ∧ ¬ 17 ∣ x) ∨
      (3 ^ 3 ∣ x ∧ ¬ 3 ^ 4 ∣ x ∧ ¬ 19 ∣ x) ∨ (3 ^ 5 ∣ x ∧ ¬ 3 ^ 6 ∣ x ∧ ¬ 163 ∣ x) ∨
      (5 ^ 3 ∣ x ∧ ¬ 5 ^ 4 ∣ x ∧ ¬ 101 ∣ x) ∨
      (3 ^ 2 ∣ x ∧ ¬ 3 ^ 3 ∣ x ∧ 43 ^ 2 ∣ x ∧ ¬ 43 ^ 3 ∣ x ∧ ¬ 10837 ∣ x))
    · exact h2 x hx h1806 h8 hl h5 hA
    · exact h3 x hx h1806 h8 hl h5 hA
  · exact h1 x hx h1806 h8 hl h5

end OMA.R_oeis_a007374_R1_H1_R1_H2_R2
