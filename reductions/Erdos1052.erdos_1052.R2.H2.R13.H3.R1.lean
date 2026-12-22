import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R13.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R13.H3

/-!
# Ternary-Free Core Elimination and Uniform Fermat-Exponent Finiteness (`R2.H2.R13.H3.R1`)

Starting from `OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H3` (`¬ 3 ∣ c`, `a % 2 = 0`, `16 ≤ a`,
`S ⊆ Icc 7 u`, and `∀ p ∈ S, p.Prime ∧ p % 6 = 1`), we prove unconditionally:

1. **Mod-3 Parity & Core Elimination**:
   Since `¬ 3 ∣ c` and `p ≡ 1 (mod 6)` for every `p ∈ S`, `¬ 3 ∣ RHS` forces `¬ 3 ∣ uc` (so
   every `q ∈ Q2 := {q ∈ c.primeFactors | q % 3 = 2}` has **even** `c.factorization q`) and
   `Odd (v_2(x) + ∑_{r ∈ Q2} v_r(x))` for every `x ∣ RHS` with `x % 3 = 2` (in particular all
   `1 + q ^ v_q(c)` and `1 + p`, as well as `2 ^ a + 1` since `a` is even).
   Consequently **`Q2 = ∅` cores are unconditionally eliminated**, and in every surviving
   completion `∃ q ∈ Q2, Odd ((2 ^ a + 1).factorization q)`.

2. **Two Residual Families & Uniform Fermat Finiteness (`2 ^ (v_2(a) + 1) ∣ q - 1`)**:
   - **Class `H1` (`a % 4 = 2`, `18 ≤ a`)**: `5 ∣ 2 ^ a + 1` and `∀ p ∈ S, 7 ≤ p` force
     `5 ∈ c.primeFactors` (with `Even (c.factorization 5)`). Every odd powerful core with
     `5 ∤ c` (or odd `v_5(c)`) is eliminated.
   - **Pure Fermat Strata (`a = 2 ^ r`)**: whenever `q ∣ 2 ^ a + 1` for an odd prime `q`,
     multiplicative order in `(ZMod q)ˣ` forces `2 ^ (a.factorization 2 + 1) ∣ q - 1`.
     Hence any pure `2`-power exponent `a = 2 ^ r` satisfies `a < q ≤ c`, proving **unconditional
     finiteness of all pure Fermat exponents `a = 2 ^ r` for every odd powerful core `c`**.
   - **Class `H2` (`4 ∣ a`, `16 ≤ a`, `3 ≤ a / 2 ^ a.factorization 2`)**: the remaining mixed
     exponents have `2 ≤ a.factorization 2`, forcing `8 ∣ q - 1` and thus `q ≡ 17 (mod 24)`
     (with `Even (c.factorization q)` and `2 ^ (a.factorization 2 + 1) ∣ q - 1`). Every core
     without a `q ≡ 17 (mod 24)` even-exponent prime factor is completely eliminated.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R1

/-- Ternary-free completions at `a ≡ 2 (mod 4)` (`18 ≤ a`): `5 ∣ 2^a + 1` forces `5 ∈ c.primeFactors`
with even exponent, along with `Q2` parity invariants on `c` and `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) →
    5 ∈ c.primeFactors →
    (∀ q ∈ c.primeFactors,
      Odd ((1 + q ^ c.factorization q).factorization 2 +
        ∑ r ∈ c.primeFactors.filter (fun r => r % 3 = 2),
          (1 + q ^ c.factorization q).factorization r)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
             a % 4 = 2 ∧ 18 ≤ a ∧
             Odd (∑ r ∈ Q2, (2 ^ a + 1).factorization r) ∧
             ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 7 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p % 6 = 1 ∧
                 Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r)) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Ternary-free completions at `4 ∣ a` (`16 ≤ a`, non-Fermat odd part `3 ≤ a / 2^v_2(a)`):
forces some `q ∈ c.primeFactors` with `q ≡ 17 (mod 24)`, even exponent, `Odd (v_q(2^a + 1))`, and
`2 ^ (v_2(a) + 1) ∣ q - 1`. Pure `2`-power exponents `a = 2^r` are already proved finite. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c →
    (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) →
    (∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q)) →
    (∀ q ∈ c.primeFactors,
      Odd ((1 + q ^ c.factorization q).factorization 2 +
        ∑ r ∈ c.primeFactors.filter (fun r => r % 3 = 2),
          (1 + q ^ c.factorization q).factorization r)) →
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
             4 ∣ a ∧ 16 ≤ a ∧ 3 ≤ a / 2 ^ a.factorization 2 ∧
             Odd (∑ r ∈ Q2, (2 ^ a + 1).factorization r) ∧
             (∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q) ∧
               Odd ((2 ^ a + 1).factorization q) ∧
               2 ^ (a.factorization 2 + 1) ∣ q - 1) ∧
             ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 7 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p % 6 = 1 ∧
                 Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r)) ∧
               ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

open Finset

lemma pow_mod_eq_one {x m : ℕ} (hm : 1 < m) (hx : x % m = 1) (k : ℕ) : x ^ k % m = 1 := by
  rw [Nat.pow_mod, hx, one_pow, Nat.mod_eq_of_lt hm]

lemma two_pow_even_mod_three {a : ℕ} (ha : Even a) : 2 ^ a % 3 = 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [← two_mul, pow_mul]
  exact pow_mod_eq_one (by decide) (by decide) k

lemma two_pow_mod_three_two_implies_odd {k : ℕ} (hk : 2 ^ k % 3 = 2) : Odd k := by
  by_contra h_even
  have := two_pow_even_mod_three (Nat.not_odd_iff_even.mp h_even)
  omega

lemma not_three_dvd_rhs {a c : ℕ} {S : Finset ℕ} (h3c : ¬ 3 ∣ c)
    (hSp : ∀ p ∈ S, p.Prime ∧ p % 6 = 1) :
    ¬ 3 ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
  intro hd
  rcases Nat.prime_three.dvd_mul.mp hd with h2bc | hS
  · rcases Nat.prime_three.dvd_mul.mp h2bc with h2 | hbc
    · omega
    · rcases Nat.prime_three.dvd_mul.mp hbc with h2a | hc
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2a) (by decide)
      · exact h3c hc
  · obtain ⟨p, hpS, h3p⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod Nat.prime_three hS
    have hm := Nat.mod_eq_zero_of_dvd h3p
    have h6 := (hSp p hpS).2
    omega

lemma uc_no_three_props {c : ℕ} (h3c : ¬ 3 ∣ c)
    (h3uc : ¬ 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) :
    (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) ∧
    (∀ q ∈ c.primeFactors, (1 + q ^ c.factorization q) % 3 = 2) := by
  have h_even : ∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q) := by
    intro q hq hq2
    by_contra h_odd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp h_odd
    have hpow : q ^ c.factorization q % 3 = 2 := by
      rw [hk]
      exact OMA.R_Erdos1052_erdos_1052_R2_H2_R13.mod3_pow_odd hq2 k
    have h3q : 3 ∣ 1 + q ^ c.factorization q := Nat.dvd_of_mod_eq_zero (by omega)
    exact h3uc (h3q.trans (Finset.dvd_prod_of_mem _ hq))
  have h_mod : ∀ q ∈ c.primeFactors, (1 + q ^ c.factorization q) % 3 = 2 := by
    intro q hq
    have hqc := (Nat.mem_primeFactors.mp hq).2.1
    have hq_ne3 : q % 3 ≠ 0 := fun h0 => h3c ((Nat.dvd_of_mod_eq_zero h0).trans hqc)
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with hq1 | hq2
    · have hp1 : q ^ c.factorization q % 3 = 1 := pow_mod_eq_one (by decide) hq1 _
      omega
    · obtain ⟨k, hk⟩ := h_even q hq hq2
      have hk2 : c.factorization q = 2 * k := by omega
      have hsq : q ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hq2]
      have hp1 : q ^ c.factorization q % 3 = 1 := by
        rw [hk2, pow_mul]
        exact pow_mod_eq_one (by decide) hsq k
      omega
  exact ⟨h_even, h_mod⟩

lemma prod_mod_three_eq_two_pow {F Q2 : Finset ℕ} {e : ℕ → ℕ}
    (hF : ∀ r ∈ F, (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2)) :
    (∏ r ∈ F, r ^ e r) % 3 = (2 ^ (∑ r ∈ F ∩ insert 2 Q2, e r)) % 3 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hs : ∀ r ∈ s, (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2) :=
      fun r hr => hF r (Finset.mem_insert_of_mem hr)
    have ihs := ih hs
    rw [Finset.prod_insert hx, Nat.mul_mod, ihs]
    rcases hF x (Finset.mem_insert_self x s) with ⟨hx1, hxn⟩ | ⟨hx2, hxin⟩
    · have hxp : x ^ e x % 3 = 1 := pow_mod_eq_one (by decide) hx1 (e x)
      have hcap : insert x s ∩ insert 2 Q2 = s ∩ insert 2 Q2 := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · exact (hxn (Finset.mem_insert.mpr hrq)).elim
          · exact ⟨hr, hrq⟩
        · rintro ⟨hr, hrq⟩
          exact ⟨Or.inr hr, hrq⟩
      rw [hcap, hxp, one_mul, Nat.mod_mod]
    · have hxp : x ^ e x % 3 = 2 ^ e x % 3 := by rw [Nat.pow_mod, hx2]
      have hx_not_mem : x ∉ s ∩ insert 2 Q2 := fun hmem => hx (Finset.mem_inter.mp hmem).1
      have hcap : insert x s ∩ insert 2 Q2 = insert x (s ∩ insert 2 Q2) := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hr, hrq⟩
        · rintro (rfl | ⟨hr, hrq⟩)
          · exact ⟨Or.inl rfl, Finset.mem_insert.mp hxin⟩
          · exact ⟨Or.inr hr, hrq⟩
      rw [hcap, Finset.sum_insert hx_not_mem, pow_add, hxp, ← Nat.mul_mod]

lemma dvd_rhs_mod_three_eq_two_pow {a c x : ℕ} {S : Finset ℕ}
    (hx_nz : x ≠ 0) (hc_odd : Odd c) (h3c : ¬ 3 ∣ c)
    (hSp : ∀ p ∈ S, p.Prime ∧ p % 6 = 1)
    (hd : x ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
    x % 3 = (2 ^ (x.factorization 2 + ∑ r ∈ Q2, x.factorization r)) % 3 := by
  intro Q2
  have h2_not_Q2 : 2 ∉ Q2 := by
    intro h2
    have h2c := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h2).1).2.1
    obtain ⟨k, hk⟩ := hc_odd
    omega
  have h_all : ∀ r ∈ x.primeFactors,
      (r % 3 = 1 ∧ r ∉ insert 2 Q2) ∨ (r % 3 = 2 ∧ r ∈ insert 2 Q2) := by
    intro r hr
    have hrP := (Nat.mem_primeFactors.mp hr).1
    have hrx := (Nat.mem_primeFactors.mp hr).2.1
    have hr_rhs : r ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      have hr1 := hrx.trans hd
      simpa [mul_assoc, mul_left_comm, mul_comm, pow_succ] using hr1
    rcases hrP.dvd_mul.mp hr_rhs with hr2a | hrcS
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
        (hrP.dvd_of_dvd_pow hr2a)
      subst hr2
      exact Or.inr ⟨by decide, Finset.mem_insert_self 2 Q2⟩
    · rcases hrP.dvd_mul.mp hrcS with hrc | hrS
      · have hr_in_c : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrc, (Odd.pos hc_odd).ne'⟩
        have hr_ne3' : r % 3 ≠ 0 := fun h0 => h3c ((Nat.dvd_of_mod_eq_zero h0).trans hrc)
        rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with hr1 | hr2
        · left
          refine ⟨hr1, fun hin => ?_⟩
          rcases Finset.mem_insert.mp hin with rfl | hinQ
          · exact absurd hr1 (by decide)
          · exact absurd (Finset.mem_filter.mp hinQ).2 (by omega)
        · exact Or.inr ⟨hr2, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr_in_c, hr2⟩)⟩
      · obtain ⟨p, hpS, hrp⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hrP hrS
        have hp_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrP (hSp p hpS).1).mp hrp
        subst hp_eq
        have hr1 : r % 3 = 1 := by have := (hSp r hpS).2; omega
        left
        refine ⟨hr1, fun hin => ?_⟩
        rcases Finset.mem_insert.mp hin with rfl | hinQ
        · exact absurd hr1 (by decide)
        · exact absurd (Finset.mem_filter.mp hinQ).2 (by omega)
  have hprod := prod_mod_three_eq_two_pow (e := fun r => x.factorization r) h_all
  have hself : ∏ r ∈ x.primeFactors, r ^ x.factorization r = x :=
    OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hx_nz
  rw [hself] at hprod
  rw [hprod]
  have hsum : ∑ r ∈ x.primeFactors ∩ insert 2 Q2, x.factorization r =
      x.factorization 2 + ∑ r ∈ Q2, x.factorization r := by
    have hsub : ∑ r ∈ x.primeFactors ∩ insert 2 Q2, x.factorization r =
        ∑ r ∈ insert 2 Q2, x.factorization r := by
      refine Finset.sum_subset Finset.inter_subset_right ?_
      intro r hrs hnot
      have hrnot : r ∉ x.factorization.support := by
        rw [Nat.support_factorization]
        exact fun hm => hnot (Finset.mem_inter.mpr ⟨hm, hrs⟩)
      exact Finsupp.notMem_support_iff.mp hrnot
    rw [hsub, Finset.sum_insert h2_not_Q2]
  rw [hsum]

lemma exists_odd_of_odd_sum {s : Finset ℕ} {f : ℕ → ℕ}
    (hodd : Odd (∑ r ∈ s, f r)) : ∃ r ∈ s, Odd (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at hodd
    exact absurd hodd (by decide)
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx] at hodd
    rcases Nat.even_or_odd (f x) with hfx | hfx
    · have hs_odd : Odd (∑ r ∈ s, f r) := by
        rcases Nat.even_or_odd (∑ r ∈ s, f r) with hsv | hsv
        · exact absurd (hfx.add hsv) (Nat.not_even_iff_odd.mpr hodd)
        · exact hsv
      obtain ⟨r, hrs, hr⟩ := ih hs_odd
      exact ⟨r, Finset.mem_insert_of_mem hrs, hr⟩
    · exact ⟨x, Finset.mem_insert_self x s, hfx⟩

lemma five_dvd_two_pow_mod_four_two {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have h16 : ∀ k : ℕ, 2 ^ (4 * k) % 5 = 1 := fun k => by
    rw [pow_mul]
    exact pow_mod_eq_one (by decide) (by decide) k
  have ha_eq : a = 4 * (a / 4) + 2 := by omega
  have h2a : 2 ^ a % 5 = 4 := by
    rw [ha_eq, pow_add, Nat.mul_mod, h16 (a / 4)]
    decide
  exact Nat.dvd_of_mod_eq_zero (by omega)

lemma two_pow_factorization_succ_dvd_pred {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqd : q ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
  let r := a.factorization 2
  let d := a / 2 ^ r
  have hdvd : 2 ^ r ∣ a := Nat.ordProj_dvd a 2
  have ha_eq : d * 2 ^ r = a := Nat.div_mul_cancel hdvd
  have h2q : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hcop : Nat.Coprime (2 ^ d) q := h2q.pow_left d
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (2 ^ d) hcop
  have hu_pow : (u ^ (2 ^ r) : (ZMod q)ˣ).1 = (-1 : ZMod q) := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hqd
    have hpow : (2 : ZMod q) ^ a = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    rw [Units.val_pow_eq_pow_val]
    change ((ZMod.unitOfCoprime (2 ^ d) hcop : ZMod q)) ^ (2 ^ r) = -1
    rw [ZMod.coe_unitOfCoprime]
    push_cast
    rw [← pow_mul, ha_eq]
    exact hpow
  have hnot : ¬ u ^ (2 ^ r) = 1 := by
    intro h1
    have hval : (u ^ (2 ^ r) : (ZMod q)ˣ).1 = (1 : ZMod q) := congrArg Units.val h1
    rw [hu_pow] at hval
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      calc
        ((2 : ℕ) : ZMod q) = (1 : ZMod q) + 1 := by norm_num
        _ = (-1 : ZMod q) + 1 := by nth_rewrite 1 [← hval]; rfl
        _ = 0 := neg_add_cancel 1
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have hfin : u ^ (2 ^ (r + 1)) = 1 := by
    apply Units.ext
    have hp2 : 2 ^ (r + 1) = 2 ^ r * 2 := by ring
    rw [hp2, pow_mul, Units.val_pow_eq_pow_val, hu_pow, neg_sq, one_pow, Units.val_one]
  have hord : orderOf u = 2 ^ (r + 1) := orderOf_eq_prime_pow hnot hfin
  have hd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units] at hd_card
  exact hd_card

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H3 := by
  intro h1 h2 c hc_odd h3c hc_pow
  have hc_pos : 0 < c := Odd.pos hc_odd
  let Q2 := c.primeFactors.filter (fun r => r % 3 = 2)
  let Base : ℕ → Prop := fun a =>
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a % 2 = 0 ∧ 16 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 7 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b ∧ 7 ≤ p ∧ p % 6 = 1) ∧
      ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p
  let P_m4 : ℕ → Prop := fun a => Base a ∧ a % 4 = 2
  let P_fer : ℕ → Prop := fun a => Base a ∧ 4 ∣ a ∧ a / 2 ^ a.factorization 2 = 1
  let P_mix : ℕ → Prop := fun a => Base a ∧ 4 ∣ a ∧ 3 ≤ a / 2 ^ a.factorization 2
  have h_extract : ∀ a : ℕ, Base a →
      ¬ 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧
      (∀ q ∈ c.primeFactors, q % 3 = 2 → Even (c.factorization q)) ∧
      (∀ q ∈ c.primeFactors,
        Odd ((1 + q ^ c.factorization q).factorization 2 +
          ∑ r ∈ Q2, (1 + q ^ c.factorization q).factorization r)) ∧
      Odd (∑ r ∈ Q2, (2 ^ a + 1).factorization r) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 7
          (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c ∧ 7 ≤ p ∧ p % 6 = 1 ∧
          Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r)) ∧
        ∑ p ∈ S, (1 + p).factorization 2 ≤ a + 1 ∧
        (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
          (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    intro a ⟨ha_ev, ha16, S, hS4, hSIcc, hSp, hbud, heq⟩
    have hSp1 : ∀ p ∈ S, p.Prime ∧ p % 6 = 1 := fun p hp => ⟨(hSp p hp).1, (hSp p hp).2.2.2⟩
    have hnrhs := not_three_dvd_rhs h3c hSp1 (a := a)
    have hu_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (a := a) (c := c) (by omega) hc_odd
    have h3uc : ¬ 3 ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
      intro hd
      have h1 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∣
          ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
        rw [hu_eq]
        exact dvd_mul_left _ _
      exact hnrhs ((hd.trans h1).trans ((dvd_mul_right _ _).trans heq.dvd))
    obtain ⟨hQ2_ev, huc_mod⟩ := uc_no_three_props h3c h3uc
    have huc_odd : ∀ q ∈ c.primeFactors,
        Odd ((1 + q ^ c.factorization q).factorization 2 +
          ∑ r ∈ Q2, (1 + q ^ c.factorization q).factorization r) := by
      intro q hq
      have h1 : 1 + q ^ c.factorization q ∣
          ∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t) := Finset.dvd_prod_of_mem _ hq
      have h2 : ∏ t ∈ c.primeFactors, (1 + t ^ c.factorization t) ∣
          ∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t) := by
        rw [hu_eq]
        exact dvd_mul_left _ _
      have hdvd : 1 + q ^ c.factorization q ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p :=
        h1.trans (h2.trans ((dvd_mul_right _ _).trans heq.dvd))
      have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hSp1 hdvd
      change (1 + q ^ c.factorization q) % 3 =
        2 ^ ((1 + q ^ c.factorization q).factorization 2 +
          ∑ r ∈ Q2, (1 + q ^ c.factorization q).factorization r) % 3 at hpow
      rw [huc_mod q hq] at hpow
      exact two_pow_mod_three_two_implies_odd hpow.symm
    have h2a_odd_sum : Odd (∑ r ∈ Q2, (2 ^ a + 1).factorization r) := by
      have h2a_dvd : 2 ^ a + 1 ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
        have h1 : 2 ^ a + 1 ∣ ∏ q ∈ (2 ^ a * c).primeFactors,
            (1 + q ^ (2 ^ a * c).factorization q) := by
          rw [hu_eq, add_comm 1 (2 ^ a)]
          exact dvd_mul_right _ _
        exact h1.trans ((dvd_mul_right _ _).trans heq.dvd)
      have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hSp1 h2a_dvd
      change (2 ^ a + 1) % 3 =
        2 ^ ((2 ^ a + 1).factorization 2 + ∑ r ∈ Q2, (2 ^ a + 1).factorization r) % 3 at hpow
      have h2a_mod3 : (2 ^ a + 1) % 3 = 2 := by
        have := two_pow_even_mod_three (Nat.even_iff.mpr ha_ev)
        omega
      have hf2 : (2 ^ a + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h => by
          have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          omega
      rw [h2a_mod3, hf2, zero_add] at hpow
      exact two_pow_mod_three_two_implies_odd hpow.symm
    have hS_props : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c ∧ 7 ≤ p ∧ p % 6 = 1 ∧
        Odd ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r) := by
      intro p hp
      obtain ⟨hpP, hp_nd, hp7, hp6⟩ := hSp p hp
      have hdvd : 1 + p ∣ (2 * (2 ^ a * c)) * ∏ t ∈ S, t :=
        (Finset.dvd_prod_of_mem (fun t => 1 + t) hp).trans ((dvd_mul_left _ _).trans heq.dvd)
      have hpow := dvd_rhs_mod_three_eq_two_pow (by positivity) hc_odd h3c hSp1 hdvd
      change (1 + p) % 3 =
        2 ^ ((1 + p).factorization 2 + ∑ r ∈ Q2, (1 + p).factorization r) % 3 at hpow
      have hm : (1 + p) % 3 = 2 := by omega
      rw [hm] at hpow
      exact ⟨hpP, hp_nd, hp7, hp6, two_pow_mod_three_two_implies_odd hpow.symm⟩
    exact ⟨h3uc, hQ2_ev, huc_odd, h2a_odd_sum, S, hS4, hSIcc, hS_props, hbud, heq⟩
  have hfin1 : {a : ℕ | P_m4 a}.Finite := by
    by_cases hex : ∃ a, P_m4 a
    · obtain ⟨a0, hbase0, ha0_m4⟩ := hex
      obtain ⟨_, hQ2_ev, huc_odd, _, S0, _, _, hS0p, _, heq0⟩ := h_extract a0 hbase0
      have h5_dvd_2a0 : 5 ∣ 2 ^ a0 + 1 := five_dvd_two_pow_mod_four_two ha0_m4
      have hu0_eq := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.u_split_eq (a := a0) (c := c)
        (by have := hbase0.2.1; omega) hc_odd
      have h5_rhs : 5 ∣ (2 * (2 ^ a0 * c)) * ∏ p ∈ S0, p := by
        have h1 : 2 ^ a0 + 1 ∣ ∏ q ∈ (2 ^ a0 * c).primeFactors,
            (1 + q ^ (2 ^ a0 * c).factorization q) := by
          rw [hu0_eq, add_comm 1 (2 ^ a0)]
          exact dvd_mul_right _ _
        exact h5_dvd_2a0.trans (h1.trans ((dvd_mul_right _ _).trans heq0.dvd))
      have h5_in_c : 5 ∈ c.primeFactors := by
        have hp5 : Nat.Prime 5 := by decide
        rcases hp5.dvd_mul.mp h5_rhs with h2bc | hS
        · rcases hp5.dvd_mul.mp h2bc with h2 | hbc
          · omega
          · rcases hp5.dvd_mul.mp hbc with h2a | hc5
            · exact absurd (hp5.dvd_of_dvd_pow h2a) (by decide)
            · exact Nat.mem_primeFactors.mpr ⟨hp5, hc5, hc_pos.ne'⟩
        · obtain ⟨p, hpS, h5p⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R13.prime_dvd_finset_prod hp5 hS
          have hp_eq : 5 = p := (Nat.prime_dvd_prime_iff_eq hp5 (hS0p p hpS).1).mp h5p
          have hp7 := (hS0p p hpS).2.2.1
          omega
      refine (h1 c hc_odd h3c hc_pow hQ2_ev h5_in_c huc_odd).subset ?_
      rintro a ⟨hbase, ha_m4⟩
      obtain ⟨_, _, _, h2a_odd, S, hS4, hSIcc, hSp, hbud, heq⟩ := h_extract a hbase
      have ha18 : 18 ≤ a := by
        have := hbase.2.1
        omega
      exact ⟨ha_m4, ha18, h2a_odd, S, hS4, hSIcc, hSp, hbud, heq⟩
    · exact Set.finite_empty.subset fun a ha => (hex ⟨a, ha⟩).elim
  have hfin_fer : {a : ℕ | P_fer a}.Finite := by
    refine (Set.finite_lt_nat c).subset ?_
    rintro a ⟨hbase, _, hord1⟩
    obtain ⟨_, _, _, h2a_odd, _, _, _, _, _, _⟩ := h_extract a hbase
    obtain ⟨q, hqQ, hqd_odd⟩ := exists_odd_of_odd_sum h2a_odd
    have hq_mem : q ∈ c.primeFactors := (Finset.mem_filter.mp hqQ).1
    have hqP := (Nat.mem_primeFactors.mp hq_mem).1
    have hqc := (Nat.mem_primeFactors.mp hq_mem).2.1
    have hq2 : q ≠ 2 := fun h => by obtain ⟨k, hk⟩ := hc_odd; rw [h] at hqc; omega
    have hq_pos : 0 < (2 ^ a + 1).factorization q := by
      obtain ⟨t, ht⟩ := hqd_odd
      omega
    have hqd : q ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization (2 ^ a + 1) ▸ Finsupp.mem_support_iff.mpr hq_pos.ne')
    have hdiv := two_pow_factorization_succ_dvd_pred hqP hq2 hqd
    have hq3 : 3 ≤ q := by have := hqP.two_le; omega
    have hq_le_c : q ≤ c := Nat.le_of_dvd hc_pos hqc
    have hp_le : 2 ^ (a.factorization 2 + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hdiv
    have ha_eq : a = 2 ^ a.factorization 2 := by
      have hm := Nat.div_mul_cancel (Nat.ordProj_dvd a 2)
      rw [hord1, one_mul] at hm
      exact hm.symm
    have hpow_lt : 2 ^ a.factorization 2 < 2 ^ (a.factorization 2 + 1) := by
      have : 0 < 2 ^ a.factorization 2 := by positivity
      rw [pow_succ]
      omega
    exact lt_of_lt_of_le (lt_trans (lt_of_lt_of_le (lt_of_eq_of_lt ha_eq hpow_lt) hp_le) (by omega : q - 1 < q)) hq_le_c
  have hfin2 : {a : ℕ | P_mix a}.Finite := by
    by_cases hex : ∃ a, P_mix a
    · obtain ⟨a0, hbase0, ha0_4, _⟩ := hex
      obtain ⟨_, hQ2_ev, huc_odd, h2a0_odd, _, _, _, _, _, _⟩ := h_extract a0 hbase0
      have hq17_c : ∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q) := by
        obtain ⟨q, hqQ, hqd_odd⟩ := exists_odd_of_odd_sum h2a0_odd
        have hq_mem : q ∈ c.primeFactors := (Finset.mem_filter.mp hqQ).1
        have hq3m : q % 3 = 2 := (Finset.mem_filter.mp hqQ).2
        have hqP := (Nat.mem_primeFactors.mp hq_mem).1
        have hqc := (Nat.mem_primeFactors.mp hq_mem).2.1
        have hq2 : q ≠ 2 := fun h => by obtain ⟨k, hk⟩ := hc_odd; rw [h] at hqc; omega
        have hq_pos : 0 < (2 ^ a0 + 1).factorization q := by
          obtain ⟨t, ht⟩ := hqd_odd
          omega
        have hqd : q ∣ 2 ^ a0 + 1 := Nat.dvd_of_mem_primeFactors
          (Nat.support_factorization (2 ^ a0 + 1) ▸ Finsupp.mem_support_iff.mpr hq_pos.ne')
        have hdiv := two_pow_factorization_succ_dvd_pred hqP hq2 hqd
        have ha0_nz : a0 ≠ 0 := by have := hbase0.2.1; omega
        have h4a0 : 2 ^ 2 ∣ a0 := by simpa using ha0_4
        have hf2_ge2 : 2 ≤ a0.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0_nz).mp h4a0
        have h8_dvd : 8 ∣ q - 1 := by
          have : 2 ^ 3 ∣ 2 ^ (a0.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact (by simpa using this : 8 ∣ 2 ^ (a0.factorization 2 + 1)).trans hdiv
        have hq3 : 3 ≤ q := by have := hqP.two_le; omega
        have hqm8 : (q - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8_dvd
        have hq17 : q % 24 = 17 := by omega
        exact ⟨q, hq_mem, hq17, hQ2_ev q hq_mem hq3m⟩
      refine (h2 c hc_odd h3c hc_pow hQ2_ev hq17_c huc_odd).subset ?_
      rintro a ⟨hbase, ha_4, ha_ord⟩
      obtain ⟨_, _, _, h2a_odd, S, hS4, hSIcc, hSp, hbud, heq⟩ := h_extract a hbase
      have ha16 : 16 ≤ a := hbase.2.1
      have ha_nz : a ≠ 0 := by omega
      have hq_wit : ∃ q ∈ c.primeFactors, q % 24 = 17 ∧ Even (c.factorization q) ∧
          Odd ((2 ^ a + 1).factorization q) ∧ 2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
        obtain ⟨q, hqQ, hqd_odd⟩ := exists_odd_of_odd_sum h2a_odd
        have hq_mem : q ∈ c.primeFactors := (Finset.mem_filter.mp hqQ).1
        have hq3m : q % 3 = 2 := (Finset.mem_filter.mp hqQ).2
        have hqP := (Nat.mem_primeFactors.mp hq_mem).1
        have hqc := (Nat.mem_primeFactors.mp hq_mem).2.1
        have hq2 : q ≠ 2 := fun h => by obtain ⟨k, hk⟩ := hc_odd; rw [h] at hqc; omega
        have hq_pos : 0 < (2 ^ a + 1).factorization q := by
          obtain ⟨t, ht⟩ := hqd_odd
          omega
        have hqd : q ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors
          (Nat.support_factorization (2 ^ a + 1) ▸ Finsupp.mem_support_iff.mpr hq_pos.ne')
        have hdiv := two_pow_factorization_succ_dvd_pred hqP hq2 hqd
        have h4a : 2 ^ 2 ∣ a := by simpa using ha_4
        have hf2_ge2 : 2 ≤ a.factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha_nz).mp h4a
        have h8_dvd : 8 ∣ q - 1 := by
          have : 2 ^ 3 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact (by simpa using this : 8 ∣ 2 ^ (a.factorization 2 + 1)).trans hdiv
        have hq3 : 3 ≤ q := by have := hqP.two_le; omega
        have hqm8 : (q - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8_dvd
        have hq17 : q % 24 = 17 := by omega
        exact ⟨q, hq_mem, hq17, hQ2_ev q hq_mem hq3m, hqd_odd, hdiv⟩
      exact ⟨ha_4, ha16, ha_ord, h2a_odd, hq_wit, S, hS4, hSIcc, hSp, hbud, heq⟩
    · exact Set.finite_empty.subset fun a ha => (hex ⟨a, ha⟩).elim
  refine (hfin1.union (hfin_fer.union hfin2)).subset ?_
  intro a ha
  have ha_ev : a % 2 = 0 := ha.1
  have ha16 : 16 ≤ a := ha.2.1
  by_cases hm4 : a % 4 = 2
  · exact Or.inl ⟨ha, hm4⟩
  · right
    have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    by_cases hord1 : a / 2 ^ a.factorization 2 = 1
    · exact Or.inl ⟨ha, h4a, hord1⟩
    · right
      have ha_nz : a ≠ 0 := by omega
      have hpos : 0 < a / 2 ^ a.factorization 2 := Nat.ordCompl_pos 2 ha_nz
      have hnd2 : ¬ 2 ∣ a / 2 ^ a.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two ha_nz
      have hge3 : 3 ≤ a / 2 ^ a.factorization 2 := by omega
      exact ⟨ha, h4a, hge3⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R1
