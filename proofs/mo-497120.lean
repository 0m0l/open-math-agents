import OMAStatements.S_mo_497120
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib

/-!
Congruences for Domb numbers twisted by Lucas sequences — R1 Reduction

Source: https://mathoverflow.net/questions/497120
Credit: @jarrettbranch

This reduction establishes unconditional algebraic, combinatorial, and Legendre-Jacobi foundations
for Domb numbers `D_n` and the Pell-Lucas pair `(u_n, v_n)`, resolves all primes `3 < p ≤ 13`
(`p = 5, 7, 11, 13`, including the ramified prime `p = 13`) unconditionally, and splits the
unramified regime `17 ≤ p` into the `u`-twisted and `v`-twisted supercongruences:
1. Pell-Lucas discriminant and Domb divisibility foundations:
   - `lucas_step` and `lucas_v_from_u`: `2 * u (n + 1) = 11 * u n + v n`,
     `2 * v (n + 1) = 117 * u n + 11 * v n`, and `v (n + 1) = 2 * u (n + 2) - 11 * u (n + 1)`.
   - `pell_lucas_norm`: `v n ^ 2 - 117 * u n ^ 2 = 4` (`117 = 3^2 * 13`) for all `n : ℕ`.
   - `domb_pos`, `even_centralBinom_of_pos`, and `four_dvd_domb`: `0 < D n` for all `n : ℕ`, and
     `4 ∣ D n` for all `1 ≤ n`.
2. Unramified Jacobi symbol factorization (`17 ≤ p`):
   - `jacobiSym_39`: `jacobiSym n 39 = jacobiSym n 3 * jacobiSym n 13`.
   - `jacobiSym_three_mem`, `jacobiSym_thirteen_mem`, and `jacobiSym_39_eq_neg_one_iff`:
     for primes `17 ≤ p`, `jacobiSym p 3 ∈ {-1, 1}`, `jacobiSym p 13 ∈ {-1, 1}`, and
     `jacobiSym p 39 = -1 ↔ jacobiSym p 3 = - jacobiSym p 13`.
3. Complete unconditional verification for all primes `3 < p ≤ 13` (`sun_five`, `sun_seven`,
   `sun_eleven`, `sun_thirteen`), eliminating the ramified prime `p = 13`.
4. Two-way unramified (`17 ≤ p`) decomposition:
   - `H1`: `u`-twisted modulo-`p²` and modulo-`p³` Domb-Lucas supercongruences (`17 ≤ p`).
   - `H2`: `v`-twisted modulo-`p²` Domb-Lucas supercongruence (`17 ≤ p`,
     `jacobiSym p 3 = - jacobiSym p 13`).
-/

namespace OMA.R_mo_497120_R1

open OMA.S_mo_497120

private lemma lucas_step_pair (n : ℕ) :
    (2 * u (n + 1) = 11 * u n + v n ∧ 2 * v (n + 1) = 117 * u n + 11 * v n) ∧
      (2 * u (n + 2) = 11 * u (n + 1) + v (n + 1) ∧
        2 * v (n + 2) = 117 * u (n + 1) + 11 * v (n + 1)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_, ?_⟩
    · have hu : u (m + 3) = 11 * u (m + 2) - u (m + 1) := rfl
      have hv : v (m + 2) = 11 * v (m + 1) - v m := rfl
      have hu2 : u (m + 2) = 11 * u (m + 1) - u m := rfl
      linarith [ih.1.1, ih.2.1, hu, hv, hu2]
    · have hv3 : v (m + 3) = 11 * v (m + 2) - v (m + 1) := rfl
      have hu2 : u (m + 2) = 11 * u (m + 1) - u m := rfl
      have hv2 : v (m + 2) = 11 * v (m + 1) - v m := rfl
      linarith [ih.1.2, ih.2.2, hv3, hu2, hv2]

private lemma lucas_step (n : ℕ) :
    2 * u (n + 1) = 11 * u n + v n ∧ 2 * v (n + 1) = 117 * u n + 11 * v n :=
  (lucas_step_pair n).1

private lemma lucas_v_from_u (n : ℕ) :
    v (n + 1) = 2 * u (n + 2) - 11 * u (n + 1) := by
  linarith [(lucas_step (n + 1)).1]

private lemma pell_lucas_norm (n : ℕ) :
    v n ^ 2 - 117 * u n ^ 2 = 4 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases lucas_step m with ⟨hu, hv⟩
    have hmul4 : 4 * (v (m + 1) ^ 2 - 117 * u (m + 1) ^ 2) =
        4 * (v m ^ 2 - 117 * u m ^ 2) := by
      calc 4 * (v (m + 1) ^ 2 - 117 * u (m + 1) ^ 2)
          = (2 * v (m + 1)) ^ 2 - 117 * (2 * u (m + 1)) ^ 2 := by ring
        _ = (117 * u m + 11 * v m) ^ 2 - 117 * (11 * u m + v m) ^ 2 := by rw [hu, hv]
        _ = 4 * (v m ^ 2 - 117 * u m ^ 2) := by ring
    linarith

private lemma domb_pos (n : ℕ) : 0 < D n := by
  unfold D
  have h0_mem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have h0_pos : (0 : ℤ) <
      (((n.choose 0) ^ 2 * (2 * 0).choose 0 * (2 * (n - 0)).choose (n - 0) : ℕ) : ℤ) := by
    have hc_pos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa using hc_pos
  have hle : (((n.choose 0) ^ 2 * (2 * 0).choose 0 * (2 * (n - 0)).choose (n - 0) : ℕ) : ℤ) ≤
      ∑ k ∈ Finset.range (n + 1),
        (((n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℤ) :=
    Finset.single_le_sum
      (f := fun k => (((n.choose k) ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℤ))
      (fun _ _ => Nat.cast_nonneg _) h0_mem
  linarith

private lemma even_centralBinom_of_pos {m : ℕ} (hm : 1 ≤ m) :
    2 ∣ (2 * m).choose m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
  have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  rw [h2r, Nat.choose_succ_succ (2 * r + 1) r]
  have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [← hsub]
    exact Nat.choose_symm (by omega : r ≤ 2 * r + 1)
  rw [hsymm]
  exact ⟨(2 * r + 1).choose r, by ring⟩

private lemma four_dvd_domb {n : ℕ} (hn : 1 ≤ n) : (4 : ℤ) ∣ D n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  unfold D
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hend0 : (((m + 1).choose 0) ^ 2 * (2 * 0).choose 0 *
      (2 * (m + 1 - 0)).choose (m + 1 - 0)) = (2 * (m + 1)).choose (m + 1) := by simp
  have hend1 : (((m + 1).choose (m + 1)) ^ 2 * (2 * (m + 1)).choose (m + 1) *
      (2 * (m + 1 - (m + 1))).choose (m + 1 - (m + 1))) = (2 * (m + 1)).choose (m + 1) := by simp
  rw [hend0, hend1]
  have hrearrange : (∑ x ∈ Finset.range m,
        ((((m + 1).choose (x + 1)) ^ 2 * (2 * (x + 1)).choose (x + 1) *
          (2 * (m + 1 - (x + 1))).choose (m + 1 - (x + 1)) : ℕ) : ℤ)) +
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) +
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) =
      (∑ x ∈ Finset.range m,
        ((((m + 1).choose (x + 1)) ^ 2 * (2 * (x + 1)).choose (x + 1) *
          (2 * (m + 1 - (x + 1))).choose (m + 1 - (x + 1)) : ℕ) : ℤ)) +
      2 * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℤ) := by ring
  rw [hrearrange]
  apply dvd_add
  · refine Finset.dvd_sum (fun x hx => ?_)
    have hx_lt : x < m := Finset.mem_range.mp hx
    rcases even_centralBinom_of_pos (Nat.succ_pos x) with ⟨a, ha⟩
    rcases even_centralBinom_of_pos (by omega : 1 ≤ m + 1 - (x + 1)) with ⟨b, hb⟩
    refine ⟨(((m + 1).choose (x + 1)) ^ 2 * a * b : ℕ), ?_⟩
    rw [ha, hb]
    push_cast
    ring
  · rcases even_centralBinom_of_pos (Nat.succ_pos m) with ⟨c, hc⟩
    refine ⟨(c : ℤ), ?_⟩
    rw [hc]
    push_cast
    ring

private lemma jacobiSym_39 (n : ℤ) :
    jacobiSym n 39 = jacobiSym n 3 * jacobiSym n 13 := by
  have h39 : (39 : ℕ) = 3 * 13 := by decide
  rw [h39]
  exact jacobiSym.mul_right' n (by decide) (by decide)

private lemma jacobiSym_prime_odd_dichotomy {p q : ℕ} (hp : p.Prime) (hq_pos : 1 ≤ q)
    (hgt : q < p) :
    jacobiSym p q = 1 ∨ jacobiSym p q = -1 := by
  have hne0 : jacobiSym p q ≠ 0 := by
    intro h0
    have hngcd := (jacobiSym.eq_zero_iff.mp h0).2
    have hnot_dvd : ¬ (p ∣ q) := by
      intro hdvd
      have hle : p ≤ q := Nat.le_of_dvd hq_pos hdvd
      omega
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnot_dvd
    exact hngcd hcop
  rcases jacobiSym.trichotomy p q with h0 | h1 | hm1
  · exact absurd h0 hne0
  · exact Or.inl h1
  · exact Or.inr hm1

private lemma jacobiSym_three_mem {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 3 = 1 ∨ jacobiSym p 3 = -1 :=
  jacobiSym_prime_odd_dichotomy hp (by decide) (by omega)

private lemma jacobiSym_thirteen_mem {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 13 = 1 ∨ jacobiSym p 13 = -1 :=
  jacobiSym_prime_odd_dichotomy hp (by decide) (by omega)

private lemma jacobiSym_39_eq_neg_one_iff {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    jacobiSym p 39 = -1 ↔ jacobiSym p 3 = - jacobiSym p 13 := by
  rw [jacobiSym_39]
  rcases jacobiSym_three_mem hp hp17 with h3 | h3 <;>
    rcases jacobiSym_thirteen_mem hp hp17 with h13 | h13 <;>
    rw [h3, h13] <;> omega

private lemma sun_five :
    ((jacobiSym 5 3 = 1 ∨ jacobiSym 5 13 = 1) →
      (5 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 5, D k * u k) ∧
    (jacobiSym 5 3 = 1 → jacobiSym 5 13 = 1 →
      (5 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 5, D k * u k) ∧
    (jacobiSym 5 39 = -1 → (5 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 5, D k * v k) := by
  have hj3 : jacobiSym 5 3 = -1 := by norm_num
  have hj13 : jacobiSym 5 13 = -1 := by norm_num
  have hj39 : jacobiSym 5 39 = 1 := by norm_num
  rw [hj3, hj13, hj39]
  decide

private lemma sun_seven :
    ((jacobiSym 7 3 = 1 ∨ jacobiSym 7 13 = 1) →
      (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * u k) ∧
    (jacobiSym 7 3 = 1 → jacobiSym 7 13 = 1 →
      (7 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 7, D k * u k) ∧
    (jacobiSym 7 39 = -1 → (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * v k) := by
  have hj13 : jacobiSym 7 13 = -1 := by norm_num
  have hdu : (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * u k := by decide
  have hdv : (7 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 7, D k * v k := by decide
  refine ⟨fun _ => hdu, fun _ h13 => ?_, fun _ => hdv⟩
  rw [hj13] at h13
  exact absurd h13 (by decide)

private lemma sun_eleven :
    ((jacobiSym 11 3 = 1 ∨ jacobiSym 11 13 = 1) →
      (11 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 11, D k * u k) ∧
    (jacobiSym 11 3 = 1 → jacobiSym 11 13 = 1 →
      (11 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 11, D k * u k) ∧
    (jacobiSym 11 39 = -1 → (11 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 11, D k * v k) := by
  have hj3 : jacobiSym 11 3 = -1 := by norm_num
  have hj13 : jacobiSym 11 13 = -1 := by norm_num
  have hj39 : jacobiSym 11 39 = 1 := by norm_num
  rw [hj3, hj13, hj39]
  decide

private lemma sun_thirteen :
    ((jacobiSym 13 3 = 1 ∨ jacobiSym 13 13 = 1) →
      (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * u k) ∧
    (jacobiSym 13 3 = 1 → jacobiSym 13 13 = 1 →
      (13 : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range 13, D k * u k) ∧
    (jacobiSym 13 39 = -1 → (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * v k) := by
  have hj13 : jacobiSym 13 13 = 0 := by norm_num
  have hj39 : jacobiSym 13 39 = 0 := by norm_num
  have hdu : (13 : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range 13, D k * u k := by decide
  refine ⟨fun _ => hdu, fun _ h13 => ?_, fun h39 => ?_⟩
  · rw [hj13] at h13
    exact absurd h13 (by decide)
  · rw [hj39] at h39
    exact absurd h39 (by decide)

/-- Z.-W. Sun's `u`-twisted Domb-Lucas modulo-`p²` and modulo-`p³` supercongruences for unramified
primes `17 ≤ p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    (((jacobiSym p 3 = 1 ∨ jacobiSym p 13 = 1) →
        (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.u k) ∧
     (jacobiSym p 3 = 1 → jacobiSym p 13 = 1 →
        (p : ℤ) ^ 3 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.u k))

/-- Z.-W. Sun's `v`-twisted Domb-Lucas modulo-`p²` supercongruence for unramified primes `17 ≤ p`
with opposite Legendre symbols `jacobiSym p 3 = - jacobiSym p 13`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → jacobiSym p 3 = - jacobiSym p 13 →
    (p : ℤ) ^ 2 ∣ ∑ k ∈ Finset.range p, OMA.S_mo_497120.D k * OMA.S_mo_497120.v k

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_497120.main := by
  intro h1 h2 p hp hp3
  by_cases hp17 : 17 ≤ p
  · rcases h1 p hp hp17 with ⟨hu2, hu3⟩
    refine ⟨hu2, hu3, fun hj39 => ?_⟩
    exact h2 p hp hp17 ((jacobiSym_39_eq_neg_one_iff hp hp17).mp hj39)
  · have hp_le16 : p ≤ 16 := by omega
    interval_cases p
    · exact absurd hp (by decide)
    · exact sun_five
    · exact absurd hp (by decide)
    · exact sun_seven
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact sun_eleven
    · exact absurd hp (by decide)
    · exact sun_thirteen
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

end OMA.R_mo_497120_R1


/- MO497120.R1.H1. Formalization by ATLAS33137 with Codex.
   Kevin Calderon, Supercongruences for Domb Numbers, arXiv:2610.04772v1, §§2,4.
   Frits Beukers, Supercongruences using modular forms, arXiv:2403.03301, §5.
   Reuses the local lemmas of our merged H2 proof (#289998) in this file
   because step proofs import only the reduction and Mathlib. -/

/- H2Base -/
section
noncomputable section

/-
Formalization by ATLAS (ATLAS33137).
Mathematical credit: Kevin Calderon, Supercongruences for Domb Numbers,
arXiv:2610.04772v1, Theorem 1.3(ii).
-/

namespace MO497120PrimeChoose

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k+1)

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem choose_weight (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [choose] at h ⊢
      omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      change (k+1)*(choose n k + choose n (k+1)) = _ at a
      change (k+2)*(choose n (k+1) + choose n (k+2)) = _ at b
      change (k+2)*((choose n k + choose n (k+1)) +
        (choose n (k+1) + choose n (k+2))) =
        (n+2)*(choose n k + choose n (k+1))
      grind

theorem interior_dvd (p k : Nat) (hp : Prime p) (hk : k+1 < p) :
    p ∣ choose p (k+1) := by
  have hd := Nat.gcd_dvd_left p (k+1)
  have he := Nat.gcd_dvd_right p (k+1)
  have hc : p.Coprime (k+1) := by
    rcases hp.2 _ hd with h | h
    · exact h
    · rw [h] at he
      have := Nat.le_of_dvd (by omega : 0 < k+1) he
      omega
  apply hc.dvd_of_dvd_mul_left
  have h := choose_weight (p-1) k
  have hs : p-1+1=p := by omega
  rw [hs] at h
  exact ⟨_, h⟩

theorem signed_choose_sub_one (p k : Nat) (hp : Prime p) (hk : k < p) :
    (p : Int) ∣ (-1 : Int)^k * (choose (p-1) k : Int) - 1 := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    have hb := interior_dvd p k hp hk
    obtain ⟨b,hb⟩ := (Int.ofNat_dvd.mpr hb)
    have hs : p-1+1=p := by omega
    have hc : choose p (k+1) = choose (p-1) k + choose (p-1) (k+1) := by
      calc
        _ = choose ((p-1)+1) (k+1) := congrArg (fun m => choose m (k+1)) hs.symm
        _ = _ := rfl
    rw [hc, Int.natCast_add] at hb
    refine ⟨a - (-1 : Int)^k * b, ?_⟩
    rw [Int.pow_succ]
    grind

def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

theorem sum_congr_dvd (p n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → (p : Int) ∣ f k - g k) :
    (p : Int) ∣ sumBelow n f - sumBelow n g := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    exact ⟨a+b, by simp only [sumBelow]; grind⟩

theorem signed_sum (p n : Nat) (hp : Prime p) (hn : n ≤ p) (f : Nat → Int) :
    (p : Int) ∣ sumBelow n (fun k => (-1 : Int)^k * (choose (p-1) k : Int) * f k)
      - sumBelow n f := by
  apply sum_congr_dvd
  intro k hk
  obtain ⟨a, ha⟩ := signed_choose_sub_one p k hp (by omega)
  exact ⟨a*f k, by grind⟩


end MO497120PrimeChoose

namespace MO497120BinomialODE
open MO497120PrimeChoose (choose sumBelow)
def C (n k : Nat) : Int := choose n k

theorem pascal (n k : Nat) : C (n+1) (k+1) = C n k + C n (k+1) := by
  simp [C, choose, Int.natCast_add]

theorem weight (n k : Nat) : (k+1:Int)* C (n+1) (k+1) = (n+1:Int)*C n k := by
  have h := congrArg Int.ofNat (MO497120PrimeChoose.choose_weight n k)
  simpa [C, Int.natCast_mul,Int.natCast_add] using h

theorem nextK (n k : Nat) : (k+1:Int)* C n (k+1) = (n-k:Int)*C n k := by
  have h := weight n k
  rw [pascal] at h
  grind

theorem down (n k : Nat) : ((n:Int)+1-k)*C (n+1) k = ((n:Int)+1)*C n k := by
  cases k with
  | zero => simp [C,choose]
  | succ k =>
    have w := weight n k
    rw [pascal]
    have h := nextK n k
    simp only [Int.natCast_succ] at *
    grind

theorem central (k : Nat) :
    (k+1:Int)*C (2*(k+1)) (k+1) = (4*k+2:Int)*C (2*k) k := by
  have w := weight (2*k+1) k
  have d := down (2*k) k
  rw [show 2*(k+1)=2*k+1+1 by omega]
  simp only [Int.natCast_succ,Int.natCast_mul, Int.cast_ofNat_Int] at *
  grind

def term (n k : Nat) := C n k ^ 2 * C (2*k) k
def flux (n k : Nat) := (k:Int)^3*(3*k-4*n)*term n k

theorem stepK (n k : Nat) :
    (k+1:Int)^3*term n (k+1) = (4*k+2:Int)*(n-k:Int)^2*term n k := by
  have h := nextK n k
  have g := central k
  unfold term
  calc
    _ = ((k+1:Int)*C n (k+1))^2*((k+1:Int)*C (2*(k+1)) (k+1)) := by grind
    _ = _ := by rw [h,g]; grind

theorem stepN (n k : Nat) :
    ((n:Int)+1)^2 * term n k = ((n:Int)+1-k)^2 * term (n+1) k := by
  have h := down n k
  unfold term
  calc
    _ = (((n:Int)+1)*C n k)^2*C (2*k) k := by grind
    _ = _ := by rw [←h]; grind

private theorem cert (N k A B D E : Int)
    (kStep : (k+1)^3*E=(4*k+2)*(N-k)^2*A)
    (nStep : N^2*B=(N-k)^2*A)
    (nPrev : (N-1)^2*D=(N-1-k)^2*B) :
    (k+1)^3*(3*(k+1)-4*N)*E-k^3*(3*k-4*N)*A =
    N^2*(N^2*A-(10*N^2-10*N+3)*B+9*(N-1)^2*D) := by
  let M := 10*N^2-10*N+3
  have lhs : (k+1)^3*(3*(k+1)-4*N)*E=(3*(k+1)-4*N)*((k+1)^3*E) := by grind
  have rhs : N^2*(N^2*A-M*B+9*(N-1)^2*D) =
      N^4*A-M*(N^2*B)+9*N^2*((N-1)^2*D) := by grind
  change _ = N^2*(N^2*A-M*B+9*(N-1)^2*D)
  rw [lhs,kStep,rhs,nPrev]
  rw [show 9*N^2*((N-1-k)^2*B) = 9*(N-1-k)^2*(N^2*B) by grind,nStep]
  dsimp [M]
  grind only

theorem telescope (n k : Nat) :
    flux (n+2) (k+1)-flux (n+2) k = ((n:Int)+2)^2*(
      ((n:Int)+2)^2*term (n+2) k -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*term (n+1) k +
      9*((n:Int)+1)^2*term n k) := by
  have hs : ((n:Int)+2)-1=n+1 := by omega
  have h2 : ((n:Int)+1)+1=n+2 := by omega
  have hc := cert ((n:Int)+2) k (term (n+2) k) (term (n+1) k) (term n k) (term (n+2) (k+1))
  have hk := stepK (n+2) k
  have hd := stepN (n+1) k
  simp only [Int.natCast_succ, h2] at hk hd
  have hc' := hc hk hd (by rw [hs]; exact stepN n k)
  simpa only [flux,Int.natCast_succ,h2,hs] using hc'

private theorem choose_out (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem term_out (n k : Nat) (h : n < k) : term n k = 0 := by
  simp [term,C,choose_out n k h]

def period (n : Nat) := sumBelow (n+1) (term n)

theorem partialRec (n m : Nat) :
    flux (n+2) m = ((n:Int)+2)^2*(
      ((n:Int)+2)^2*sumBelow m (term (n+2)) -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*sumBelow m (term (n+1)) +
      9*((n:Int)+1)^2*sumBelow m (term n)) := by
  induction m with
  | zero => simp [flux,sumBelow]
  | succ m ih =>
    have st := telescope n m
    simp only [sumBelow]
    rw [show flux (n+2) (m+1) = flux (n+2) m +
      ((n:Int)+2)^2*(((n:Int)+2)^2*term (n+2) m -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*term (n+1) m +
      9*((n:Int)+1)^2*term n m) by omega, ih]
    grind only

theorem periodRec (n : Nat) :
    ((n:Int)+2)^2 * period (n+2) =
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*period (n+1) -
      9*((n:Int)+1)^2 * period n := by
  have h := partialRec n (n+3)
  have h1 : sumBelow (n+3) (term (n+1)) = period (n+1) := by
    change sumBelow (n+2) (term (n+1)) + term (n+1) (n+2) = _
    rw [term_out _ _ (by omega),Int.add_zero]; rfl
  have h0 : sumBelow (n+3) (term n) = period n := by
    change sumBelow (n+1) (term n) + term n (n+1) + term n (n+2) = _
    rw [term_out _ _ (by omega),term_out n (n+2) (by omega),Int.add_zero,Int.add_zero]; rfl
  rw [h1,h0] at h
  unfold flux at h
  rw [term_out (n+2) (n+3) (by omega),Int.mul_zero] at h
  change 0 = ((n:Int)+2)^2 * (((n:Int)+2)^2*period (n+2) - _ + _) at h
  have hne : ((n:Int)+2)^2 ≠ 0 := by
    simp [Int.pow_succ,Int.mul_eq_zero]; omega
  rcases Int.mul_eq_zero.mp h.symm with bad | done
  · contradiction
  · omega

theorem seeds : period 0 = 1 ∧ period 1 = 3 := by decide +kernel

-- Coefficient at x^n of (x*(1-10x+9x²)*A')' + (9x-3)*A.
-- At n=0 the backwards term is killed by its scalar n².
theorem zagierResidual (n : Nat) :
    ((n:Int)+1)^2*period (n+1) - (10*(n:Int)^2+10*n+3)*period n
      + 9*(n:Int)^2*period (n-1) = 0 := by
  cases n with
  | zero => rw [show 0+1=1 by decide,seeds.1,seeds.2]; decide
  | succ n =>
    have h := periodRec n
    simp only [Nat.succ_sub_one,Int.natCast_succ]
    rw [show ((n:Int)+1+1)=(n:Int)+2 by omega,h]
    grind only

end MO497120BinomialODE

namespace MO497120DombTelescoper

-- The flux at (n,k) is k^3 * poly n k * T(n,k)/(2*(n-k)-1),
-- with T the defining Domb summand; sum the flux differences over k=0..n.
def poly (n k : Int) :=
  4*k^3 + (6-18*n)*k^2 + (26*n^2-15*n)*k + (10-12*n)*n^2

theorem clearedFlux (n k : Int) :
    let l := n-k
    l^3*(2*k+1)*poly n (k+1) - k^3*(2*l-3)*poly n k =
    n^5*(2*l-1)*(2*l-3) - (2*n-1)*(5*n*(n-1)+2)*l^3*(2*l-3)
      +16*(n-1)*l^3*(l-1)^3 := by dsimp [poly]; grind
open MO497120BinomialODE (C term central stepK stepN)
def T (n k : Nat) := term n k * C (2*(n-k)) (n-k)

theorem actualRow (n k : Nat) (hk : k ≤ n) :
    2*((n:Int)+1)^2*(2*((n-k:Nat):Int)+1)*T n k =
      (((n-k:Nat):Int)+1)^3*T (n+1) k := by
  have h := stepN n k
  have hc := central (n-k)
  have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
  unfold T
  rw [show n+1-k=(n-k)+1 by omega]
  grind

theorem actualNext (n k : Nat) (hk : k < n) :
    ((k:Int)+1)^3*(2*((n-k:Nat):Int)-1)*T n (k+1) =
      (((n-k:Nat):Int))^3*(2*(k:Int)+1)*T n k := by
  have h := stepK n k
  have hc := central (n-(k+1))
  have e : n-k = (n-(k+1))+1 := by omega
  have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
  unfold T
  rw [←e] at hc
  grind

end MO497120DombTelescoper

namespace MO497120DombRecurrence
open MO497120DombTelescoper
open MO497120PrimeChoose (sumBelow)

theorem outside (n k : Nat) (hk : n < k) : T n k = 0 := by
  simp [T, MO497120BinomialODE.term_out _ _ hk]

theorem row (n k : Nat) :
    2*((n:Int)+1)^2*(2*((n:Int)+1-k)-1)*T n k =
      ((n:Int)+1-k)^3*T (n+1) k := by
  by_cases h : k ≤ n
  · have e := actualRow n k h
    have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
    rw [l] at e; grind
  · rw [outside n k (by omega)]
    by_cases t : k=n+1
    · subst k; simp [Int.natCast_add]
    · rw [outside (n+1) k (by omega)]; grind

theorem next (n k : Nat) :
    ((k:Int)+1)^3*(2*((n:Int)-k)-1)*T n (k+1) =
      ((n:Int)-k)^3*(2*(k:Int)+1)*T n k := by
  by_cases h : k < n
  · have e := actualNext n k h
    simpa [show ((n-k:Nat):Int)=(n:Int)-k by omega] using e
  · rw [outside _ _ (by omega)]
    by_cases t : n=k
    · subst k; simp
    · rw [outside _ _ (by omega)]; grind

def M (n : Int) := (2*n-1)*(5*n*(n-1)+2)
def res (n a b c : Int) := n^2*(n^3*a-2*M n*b+64*(n-1)^3*c)
def numer (n k : Int) (a : Int) := k^3*poly n k*a

private theorem localCert (n k a b c d : Int)
    (st : (k+1)^3*(2*(n-k)-1)*d = (n-k)^3*(2*k+1)*a)
    (r1 : 2*n^2*(2*(n-k)-1)*b = (n-k)^3*a)
    (r2 : 2*(n-1)^2*(2*(n-k)-3)*c = (n-k-1)^3*b) :
    (2*(n-k)-1)*numer n (k+1) d - (2*(n-k)-3)*numer n k a =
      (2*(n-k)-1)*(2*(n-k)-3)*res n a b c := by
  let L := n-k
  let A := 2*L-1
  let B := 2*L-3
  have first : A * numer n (k+1) d = poly n (k+1)*((k+1)^3*A*d) := by unfold numer; grind only
  have second : A*B*res n a b c =
      n^5*A*B*a-M n*B*(2*n^2*A*b)+
      32*n^2*A*(n-1)*(2*(n-1)^2*B*c) := by unfold res; grind only
  change A*_ - B*_ = A*B*_
  rw [first,st, second,r2]
  rw [show 32*n^2*A*(n-1)*((n-k-1)^3*b) =
      16*(n-1)*(n-k-1)^3*(2*n^2*A*b) by grind only,r1]
  have h := congrArg (fun z : Int => z*a) (clearedFlux n k)
  unfold A B L M numer
  grind only

theorem weightedStep (n k : Nat) :
    let N : Int := n+2
    let K : Int := k
    (2*(N-K)-1)*numer N (K+1) (T (n+2) (k+1)) -
    (2*(N-K)-3)*numer N K (T (n+2) k) =
    (2*(N-K)-1)*(2*(N-K)-3)*res N (T (n+2) k) (T (n+1) k) (T n k) := by
  dsimp only
  apply localCert
  · simpa [Int.natCast_add] using next (n+2) k
  · have h := row (n+1) k
    simp only [Int.natCast_succ] at h
    grind only
  · have h := row n k
    grind only

theorem resAdd (n a b c d e f : Int) :
    res n (a+d) (b+e) (c+f) = res n a b c + res n d e f := by
  unfold res; grind only

theorem partialTel (n m : Nat) :
    let N : Int := n+2
    let K : Int := m
    (2*(N-K)-1)*res N (sumBelow m (T (n+2))) (sumBelow m (T (n+1))) (sumBelow m (T n)) =
       numer N K (T (n+2) m) := by
  dsimp only
  induction m with
  | zero => simp [sumBelow,numer,res]
  | succ k ih =>
    have e := weightedStep n k
    dsimp only at e
    simp only [sumBelow,Int.natCast_succ,resAdd]
    let N : Int := n+2
    let A := 2*(N-k)-1
    let B := 2*(N-k)-3
    let old := res N (sumBelow k (T (n+2))) (sumBelow k (T (n+1))) (sumBelow k (T n))
    let diff := res N (T (n+2) k) (T (n+1) k) (T n k)
    have h0 : A*old = numer N k (T (n+2) k) := ih
    have h1 : A*numer N (k+1) (T (n+2) (k+1)) - B*numer N k (T (n+2) k) = A*B*diff := e
    rw [←h0] at h1
    have he : 2*(N-((k:Int)+1))-1 = B := by dsimp [B]; omega
    change (2*(N-((k:Int)+1))-1)*(old+diff) = _
    rw [he]
    apply Int.eq_of_mul_eq_mul_left (a:=A) (by dsimp [A]; omega)
    grind only

def domb (n : Nat) := sumBelow (n+1) (T n)

theorem recurrence (n : Nat) :
    ((n:Int)+2)^3*domb (n+2) =
    2*M ((n:Int)+2)*domb (n+1)-64*((n:Int)+1)^3*domb n := by
  have h := partialTel n (n+3)
  dsimp only at h
  have h1 : sumBelow (n+3) (T (n+1)) = domb (n+1) := by
    change sumBelow (n+2) (T (n+1))+T (n+1) (n+2) = _
    rw [outside _ _ (by omega),Int.add_zero]; rfl
  have h0 : sumBelow (n+3) (T n) = domb n := by
    change sumBelow (n+1) (T n)+T n (n+1)+T n (n+2) = _
    rw [outside _ _ (by omega),outside n (n+2) (by omega),Int.add_zero,Int.add_zero]; rfl
  rw [h1,h0,outside (n+2) (n+3) (by omega)] at h
  unfold numer at h
  change (2*(((n:Int)+2)-(↑(n+3:Nat):Int))-1)*res ((n:Int)+2) (domb (n+2)) (domb (n+1)) (domb n) = _ at h
  simp only [Int.natCast_add,Int.cast_ofNat_Int,Int.mul_zero] at h
  have e : 2*(((n:Int)+2)-(n+3))-1 = -3 := by omega
  rw [e] at h
  have z : res ((n:Int)+2) (domb (n+2)) (domb (n+1)) (domb n)=0 := by omega
  unfold res at z
  have nz : ((n:Int)+2)^2 ≠ 0 := by simp [Int.pow_succ,Int.mul_eq_zero]; omega
  rcases Int.mul_eq_zero.mp z with bad | yes
  · contradiction
  · rw [show ((n:Int)+2)-1 = n+1 by omega] at yes
    omega

theorem seeds : domb 0 = 1 ∧ domb 1 = 4 := by decide +kernel
def twisted (n : Nat) := (-1:Int)^n * domb n

theorem twistedRec (n : Nat) :
    ((n:Int)+2)^3*twisted (n+2) +
    2*M ((n:Int)+2)*twisted (n+1)+64*((n:Int)+1)^3*twisted n = 0 := by
  have e := congrArg (fun z : Int => (-1:Int)^n*z) (recurrence n)
  unfold twisted
  simp only [Int.pow_succ]
  grind only

end MO497120DombRecurrence

namespace MO497120LowerOperator

-- Integer polynomials, constant coefficient first; trailing zeroes are allowed.
abbrev P := List Int
def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q
def scale (a : Int) (p : P) : P := p.map (a*·)
def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)
def der (p : P) : P := p.tail.zipIdx.map (fun (a,i) => a*(i+1 : Nat))
def sub (p q : P) : P := add p (scale (-1) q)
def power (p : P) : Nat → P
  | 0 => [1]
  | n+1 => mul p (power p n)

def d : P := [1,-10,9]
def l : P := 0::d
def e : P := [1,0,-9]
def h : P := [-3,9]
abbrev Row := P × P × P
def times (v : P) (a : Row) : Row := (mul v a.1, mul v a.2.1, mul v a.2.2)
def plus (a b : Row) : Row := (add a.1 b.1,add a.2.1 b.2.1,add a.2.2 b.2.2)

-- l*D applied to a row in the basis A², AA', A'²; l*A'' = -l'*A' - h*A.
def basisDerivative (row : Row) : Row :=
  let (a,b,c) := row
  (sub (mul l (der a)) (mul h b),
   sub (sub (add (scale 2 (mul l a)) (mul l (der b))) (mul (der l) b)) (scale 2 (mul h c)),
   sub (add (mul l b) (mul l (der c))) (scale 2 (mul (der l) c)))

-- numerator of theta_w^i (d A²), using denominator e^(2i).
def jet : Nat → Row
  | 0 => (d,[],[])
  | i+1 => plus (times e (basisDerivative (jet i)))
                (times (scale (-2*(i:Int)) (mul l (der e))) (jet i))

def op (c0 c1 c2 : Int) := add (scale c0 (mul d d)) (add (scale c1 l) [0,0,c2])
def residual : Row := plus (times (op 1 20 64) (jet 3))
  (plus (times (mul (op 0 30 192) (power e 2)) (jet 2))
   (plus (times (mul (op 0 18 192) (power e 4)) (jet 1))
         (times (mul (op 0 4 64) (power e 6)) (jet 0))))
def zero (p : P) := p.all (· == 0)

-- Equality of integer polynomials, not a finite set of x evaluations.
theorem annihilation : zero residual.1 = true ∧ zero residual.2.1 = true ∧
    zero residual.2.2 = true := by decide +kernel

-- The signed Domb operator determines its normalized solution in characteristic zero.
def relation (b : Nat → Int) (n : Nat) : Int :=
  let k : Int := n+2
  k^3*b (n+2) + 2*(2*k-1)*(5*k*(k-1)+2)*b (n+1) + 64*(k-1)^3*b n

theorem unique (a b : Nat → Int) (h0 : a 0=b 0) (h1 : a 1=b 1)
    (ha : ∀ n, relation a n=0) (hb : ∀ n, relation b n=0) : ∀ n, a n=b n := by
  have pair (n : Nat) : a n=b n ∧ a (n+1)=b (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have s := ha n
      have t := hb n
      unfold relation at s t
      rw [ih.1,ih.2] at s
      apply Int.eq_of_mul_eq_mul_left (a := ((n:Int)+2)^3)
      · simp [Int.pow_succ, Int.mul_eq_zero]; omega
      · grind
  exact fun n => (pair n).1

end MO497120LowerOperator

namespace MO497120DombIdentification
open MO497120DombRecurrence
open MO497120LowerOperator (relation)

theorem actual_residual (n : Nat) : relation twisted n = 0 := by
  have h := twistedRec n
  unfold relation
  unfold M at h
  grind only

-- A candidate from formal substitution has a single remaining condition
-- once the first two coefficients and its cleared ODE are computed.
theorem identify (candidate : Nat → Int) (a : candidate 0 = 1) (b : candidate 1 = -4)
    (ode : ∀ n, relation candidate n = 0) :
    ∀ n, candidate n = (-1:Int)^n*domb n := by
  apply MO497120LowerOperator.unique candidate twisted
  · simp [twisted,seeds.1,a]
  · simp [twisted,seeds.2,b]
  · exact ode
  · exact actual_residual

end MO497120DombIdentification

namespace MO497120ReciprocalGauge
variable {R : Type} [Lean.Grind.CommRing R]
def mid (p n : R) := 10*n*(n+1)+3-5*p*(2*n+1)
def residual (p n prev here nxt : R) :=
  3*(n+1)^2*nxt - mid p n*here + 3*(n-p)^2*prev

theorem reflect (p n a b c : R) :
    residual p (p-1-n) c b a = residual p n a b c := by
  grind [residual,mid]

theorem homogeneous (p n u a b c : R) :
    residual p n (u*a) (u*b) (u*c) = u*residual p n a b c := by
  grind [residual,mid]

-- Both endpoint equations ignore the exterior coefficient in characteristic p².
theorem endpoints (p a b c d : R) (hp : p^2=0) :
    residual p 0 a b c = residual p 0 d b c ∧
    residual p (p-1) b c a = residual p (p-1) b c d := by
  grind [residual,mid]

theorem step_unique (p n a b c d inv : R) (unit : (3*(n+1)^2)*inv=1)
    (hc : residual p n a b c=0) (hd : residual p n a b d=0) : c=d := by
  have h : (3*(n+1)^2)*(c-d)=0 := by grind [residual]
  calc
    c = d+((3*(n+1)^2)*inv)*(c-d) := by rw [unit]; grind
    _ = d+inv*((3*(n+1)^2)*(c-d)) := by grind
    _ = d := by rw [h]; grind

-- Replace R derivatives after R=Δ^(p/2)A. Clearing 4Δ leaves precisely
-- the p² term from the square of the logarithmic derivative.
theorem gaugeCancel (p x d h j r r1 r2 : R) (hp:p^2=0)
    (input : x*(4*d^2*r2-4*p*d*h*r1 + (p*(p+2)*h^2-2*p*d*j)*r)
       + (d+x*h)*(4*d*r1-2*p*h*r) + 4*(9*x-3)*d*r=0) :
    2*d*(2*x*d*r2+2*(d+x*h-p*x*h)*r1+
      (2*(9*x-3)-p*(h+x*j))*r)=0 := by grind

theorem square_scale (s a b : R) (hs:s^2=1) : (s*a)*(s*b)=a*b := by grind

-- Uniform finite uniqueness with the exterior value fixed at degree zero.
theorem prefixUnique (m : Nat) (r s : Nat → R) (h0 : r 0=s 0)
    (h1 : 0 < m → r 1=s 1)
    (step : ∀ n, n+2 ≤ m → r n=s n → r (n+1)=s (n+1) → r (n+2)=s (n+2)) :
    ∀ i, i ≤ m → r i=s i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => exact h1 (by omega)
      | succ n => exact step n h (ih n (by omega) (by omega)) (ih (n+1) (by omega) (by omega))

theorem endpointsScale (m : Nat) (r : Nat → R) (h0 : r 0=1)
    (mirror : ∀ i, i ≤ m → r (m-i)=r m*r i) : (r m)^2=1 := by
  have h := mirror m (by omega)
  rw [Nat.sub_self,h0] at h
  grind

end MO497120ReciprocalGauge

namespace MO497120ReciprocalClosure
open MO497120ReciprocalGauge
variable {R : Type} [Lean.Grind.CommRing R]

def ix : Nat → R
  | 0 => 0
  | n+1 => ix n + 1

theorem ix_add (a b : Nat) : ix (R:=R) (a+b) = ix a + ix b := by
  induction b with
  | zero => simp [ix]; grind
  | succ b ih => simp only [ix]; grind

-- Indices are integers only to allow the two exterior slots at -1 and m+1.
def Sol (m : Nat) (p : R) (r : Int → R) : Prop :=
  ∀ i : Nat, i ≤ m →
    residual p (ix i) (r ((i:Int)-1)) (r i) (r ((i:Int)+1)) = 0

theorem mirrorSol (m : Nat) (p : R) (r : Int → R) (hm : p=ix m + 1)
    (h : Sol m p r) : Sol m p (fun i => r ((m:Int)-i)) := by
  intro i hi
  have j := h (m-i) (by omega)
  have hix := ix_add (R:=R) (m-i) i
  rw [Nat.sub_add_cancel hi] at hix
  have he : p-1-ix i = ix (m-i) := by grind
  have jj : ((m-i:Nat):Int) = (m:Int)-i := by omega
  rw [jj] at j
  have hs := reflect p (ix i) (r ((m:Int)-i+1)) (r ((m:Int)-i)) (r ((m:Int)-i-1))
  rw [he,j] at hs
  simpa only [show (m:Int)-(i-1)=(m:Int)-i+1 by omega,
    show (m:Int)-(i+1)=(m:Int)-i-1 by omega] using hs.symm

theorem scaledSol (m : Nat) (p u : R) (r : Int → R) (h : Sol m p r) :
    Sol m p (fun i => u*r i) := by
  intro i hi
  rw [homogeneous,h i hi]; grind

theorem uniqueSol (m : Nat) (p : R) (r s : Int → R)
    (hp : p^2=0) (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hr : Sol m p r) (hs : Sol m p s) (h0 : r 0=s 0) :
    ∀ i : Nat, i ≤ m → r i=s i := by
  apply prefixUnique m (fun i => r i) (fun i => s i) h0
  · intro h
    obtain ⟨v,hv⟩ := units 0 h
    have a := hr 0 (by omega)
    have b := hs 0 (by omega)
    simp [ix] at a b hv
    have e := (endpoints p (r (-1)) (r 0) (s 1) (s (-1)) hp).1
    rw [h0] at e a
    rw [←e] at b
    apply step_unique p 0 _ _ _ _ v _ a b
    simpa [ix] using hv
  · intro n hn hh hj
    obtain ⟨v,hv⟩ := units (n+1) (by omega)
    have a := hr (n+1) (by omega)
    have b := hs (n+1) (by omega)
    simp only [Int.natCast_succ,Int.add_sub_cancel] at a b hh hj ⊢
    rw [hh,hj] at a
    exact step_unique p _ _ _ _ _ v hv a b

theorem reciprocal (m : Nat) (p : R) (r : Int → R) (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hr : Sol m p r) (h0 : r 0=1) :
    (∀ i : Nat, i ≤ m → r ((m:Int)-i) = r m*r i) ∧ (r m)^2=1 := by
  have first := uniqueSol m p (fun i => r ((m:Int)-i)) (fun i => r m*r i) hp units
    (mirrorSol m p r hm hr) (scaledSol m p (r m) r hr) (by simp [h0]; grind)
  refine ⟨first, ?_⟩
  have e := first m (by omega)
  simp [h0] at e
  grind

def upto (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => f 0
  | k+1 => upto k f + f (k+1)

theorem upto_congr (n : Nat) (f g : Nat → R) (h : ∀ i, i ≤ n → f i=g i) :
    upto n f = upto n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih => rw [upto,upto,ih (fun i hi => h i (by omega)), h (n+1) (by omega)]

-- Coefficient of the square of the degree-m truncation. For the upper half,
-- index terms by their distances from the top coefficient.
def convolution (m : Nat) (r : Int → R) (k : Nat) : R :=
  if k ≤ m then upto k (fun j => r j * r (↑(k-j:Nat)))
  else if k ≤ 2*m then upto (2*m-k) (fun j =>
     r ((m:Int)-j) * r ((m:Int)-↑(2*m-k-j:Nat)))
  else 0

-- Coverage and uniqueness: exactly the ordinary convolution pairs i+j=k.
theorem upperPair (m k t : Nat) (hk : m < k) (hK : k ≤ 2*m) (ht : t ≤ 2*m-k) :
    m-t ≤ m ∧ m-(2*m-k-t) ≤ m ∧ (m-t) + (m-(2*m-k-t)) = k := by omega

theorem upperPairUnique (m k i j : Nat) (hk : m < k) (hi : i ≤ m) (hj : j ≤ m) (eq : i+j=k) :
    ∃ t, t ≤ 2*m-k ∧ i=m-t ∧ j=m-(2*m-k-t) ∧
       ∀ u, u ≤ 2*m-k → i=m-u → u=t := by
  refine ⟨m-i, by omega, by omega, by omega, ?_⟩
  intro u hu he; omega

theorem convolutionMirror (m : Nat) (r : Int → R)
    (mirror : ∀ i : Nat, i ≤ m → r ((m:Int)-i)=r m*r i) (hs : (r m)^2=1)
    (k : Nat) (hk : m < k) (hK : k ≤ 2*m) :
    convolution m r k = convolution m r (2*m-k) := by
  simp only [convolution, if_neg (show ¬k ≤ m by omega), if_pos hK,
    if_pos (show 2*m-k ≤ m by omega)]
  apply upto_congr
  intro j hj
  rw [mirror j (by omega),mirror (2*m-k-j) (by omega)]
  exact square_scale _ _ _ hs

theorem globalSquare (m : Nat) (p : R) (r : Int → R) (F : Nat → R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (rec : Sol m p r) (h0 : r 0=1)
    (low : ∀ k, k ≤ m → F k=convolution m r k)
    (rev : ∀ k, m < k → k ≤ 2*m → F k=F (2*m-k)) :
    ∀ k, k ≤ 2*m → F k=convolution m r k := by
  have ⟨mirror,scale⟩ := reciprocal m p r hp hm units rec h0
  intro k hk
  by_cases h : k ≤ m
  · exact low k h
  · rw [rev k (by omega) hk,convolutionMirror m r mirror scale k (by omega) hk,
      low (2*m-k) (by omega)]

-- Coefficients of ∑ b_j z^j (1 + c*z + z²)^(m-j), j=0,...,m.
-- Increasing m multiplies the old polynomial by the quadratic and inserts
-- just the new central monomial.
def pull (b : Nat → R) (c : R) : Nat → Int → R
  | 0, k => if k=0 then b 0 else 0
  | m+1, k => pull b c m k + c*pull b c m (k-1) + pull b c m (k-2) +
      (if k=(m+1:Nat) then b (m+1) else 0)

theorem pullMirror (b : Nat → R) (c : R) (m : Nat) (k : Int) :
    pull b c m k = pull b c m (2*(m:Int)-k) := by
  induction m generalizing k with
  | zero =>
    simp only [pull,Int.natCast_zero,Int.mul_zero,Int.zero_sub]
    split <;> split <;> grind
  | succ m ih =>
    simp only [pull,Int.natCast_succ]
    have a := ih k
    have h := ih (k-1)
    have j := ih (k-2)
    have i : (k=(m:Int)+1) ↔ 2*((m:Int)+1)-k=(m:Int)+1 := by omega
    simp only [←i]
    grind

theorem pullbackSquare (m : Nat) (p c : R) (r : Int → R) (b : Nat → R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (rec : Sol m p r) (h0 : r 0=1)
    (low : ∀ k : Nat, k ≤ m → pull b c m k=convolution m r k) :
    ∀ k : Nat, k ≤ 2*m → pull b c m k=convolution m r k := by
  apply globalSquare m p r (fun k => pull b c m k) hp hm units rec h0 low
  intro k hk hK
  have e := pullMirror b c m k
  simpa only [show (↑(2*m-k:Nat):Int)=2*(m:Int)-k by omega] using e

end MO497120ReciprocalClosure

namespace MO497120GaugedPeriod
open PowerSeries
variable {R : Type} [CommRing R]
private abbrev d' {T : Type} [CommRing T] := PowerSeries.derivative T

noncomputable def A : R⟦X⟧ := PowerSeries.mk fun n => (MO497120BinomialODE.period n : R)

noncomputable def delta : R⟦X⟧ := 1 - C 10 * X + C 9 * X^2

noncomputable def gauged (e : ℕ) : R⟦X⟧ := (delta : R⟦X⟧)^e * A

private theorem delta_unit : IsUnit (delta : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [delta]

private theorem delta_derivative : d' (delta : R⟦X⟧) = -C 10 + C 18 * X := by
  simp only [delta, map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
  simp [map_ofNat]
  ring

private theorem delta_derivative_two : d' (d' (delta : R⟦X⟧)) = C 18 := by
  rw [delta_derivative]
  simp [Derivation.leibniz]

private theorem odex (p : R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (C 2 * X * delta * d' (d' f) +
      C 2 * (delta + X*d' delta - C p*X*d' delta) * d' f +
      (C 2 * (C 9*X - C 3) - C p*(d' delta+X*d' (d' delta))) * f) =
    2*((n:R)+1)^2*coeff (n+1) f -
      2*MO497120ReciprocalGauge.mid p (n:R)*coeff n f +
      (18*(n:R)^2-36*p*(n:R))*coeff (n-1) f := by
  rw [delta_derivative_two, delta_derivative]
  rw [show C 2 * X * (delta : R⟦X⟧) =
      C 2*X - C 20*X^2 + C 18*X^3 by
    simp only [delta, map_ofNat]
    ring]
  rw [show C 2 * ((delta : R⟦X⟧) + X * (-C 10 + C 18*X) - C p*X*(-C 10+C 18*X)) =
      C 2 + C (-40+20*p)*X + C (54-36*p)*X^2 by
    simp only [delta, map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring]
  rw [show C 2 * (C 9*X - C 3) - C p*((-C 10 + C 18*X)+X*C 18) =
      C (-6+10*p) + C (18-36*p)*X by
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring]
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul]
  simp_rw [mul_comm (_ ^ _) (d' _), mul_comm (X : R⟦X⟧) (d' _), mul_comm (X : R⟦X⟧) f]
  have shift (f : R⟦X⟧) : coeff n (f*X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  simp only [shift]
  simp only [coeff_mul_X_pow', coeff_derivative, MO497120ReciprocalGauge.mid]
  rcases n with _ | _ | _ | n <;> norm_num [Nat.succ_eq_add_one]
  all_goals try ring_nf
  simp only [show 3+n-2=1+n by omega, show 3+n-3=n by omega,
    show 2+(1+n)=3+n by omega, show 1+(1+n)=2+n by omega]
  ring

private noncomputable def operator (p : R) (f : R⟦X⟧) : R⟦X⟧ :=
  C 2 * X * delta * d' (d' f) +
    C 2 * (delta + X*d' delta - C p*X*d' delta) * d' f +
    (C 2 * (C 9*X - C 3) - C p*(d' delta+X*d' (d' delta))) * f

private theorem coeff_A (n : ℕ) : coeff n (A : R⟦X⟧) = (MO497120BinomialODE.period n : R) := by
  simp [A]

private theorem operator_A : operator 0 (A : R⟦X⟧) = 0 := by
  ext n
  rw [operator, odex]
  have h := congrArg (fun x : ℤ => (x : R)) (MO497120BinomialODE.zagierResidual n)
  push_cast at h
  simp only [coeff_A, MO497120ReciprocalGauge.mid, map_zero, zero_mul,
    mul_zero, sub_zero]
  linear_combination 2*h

theorem zagier_ode (h2 : IsUnit (2:R)) :
    X*(delta : R⟦X⟧)*d' (d' A) + (delta+X*d' delta)*d' A + (C 9*X-C 3)*A = 0 := by
  have eq := operator_A (R:=R)
  have hz : (C 2 : R⟦X⟧) * (X*delta*d' (d' A) +
      (delta+X*d' delta)*d' A + (C 9*X-C 3)*A) = 0 := by
    simp [operator] at eq
    simp only [map_ofNat] at eq ⊢
    linear_combination eq
  exact (h2.map C).mul_left_cancel (by simpa only [mul_zero] using hz)

private theorem derivative_mul (a b : R⟦X⟧) :
    d' (a*b) = a*d' b + b*d' a := by simp [Derivation.leibniz]

private theorem first_identity (p : R) (e : ℕ) (he : 2*(e:R)=p) :
    C 2 * delta * d' ((delta : R⟦X⟧)^e) = C p*d' delta*delta^e := by
  have he' := congrArg (C : R →+* R⟦X⟧) he
  cases e with
  | zero =>
    norm_num at he
    simp [← he]
  | succ e =>
    simp only [PowerSeries.derivative_pow, Nat.succ_sub_one]
    rw [pow_succ (delta : R⟦X⟧) e]
    simp only [Nat.cast_succ, map_ofNat, map_mul, map_add, map_one, map_natCast] at he' ⊢
    linear_combination (delta : R⟦X⟧) ^ e * delta * d' delta * he'

private theorem operator_gauged (p : R) (e : ℕ) (he : 2*(e:R)=p)
    (hp : p^2=0) (h2 : IsUnit (2:R)) : operator p (gauged e : R⟦X⟧) = 0 := by
  let d : R⟦X⟧ := delta
  let S : R⟦X⟧ := d^e
  let f : R⟦X⟧ := A
  have hS : C 2*d*d' S=C p*d' d*S := first_identity p e he
  have hSd := congrArg d' hS
  simp only [derivative_mul, derivative_C, mul_zero, add_zero] at hSd
  have hA := operator_A (R:=R)
  have hA' : C 2*X*d*d' (d' f) + C 2*(d+X*d' d)*d' f +
      C 2*(C 9*X-C 3)*f=0 := by simpa [operator, d, f] using hA
  have hpp := congrArg (C : R →+* R⟦X⟧) hp
  simp only [map_pow, map_zero] at hpp
  have hz : (C 2*d) * operator p (gauged e : R⟦X⟧) = 0 := by
    change (C 2*d) * operator p (S*f) = 0
    simp only [operator, ← show d=delta from rfl, derivative_mul, map_add]
    simp only [map_ofNat] at hA' hS hSd ⊢
    linear_combination (2*d*S)*hA' + (2*d*X*f)*hSd +
      (2*d*(2*X*d' f+f) - (C p*X*f*d' d))*hS -
      (X*f*(d' d)^2*S)*hpp
  exact ((h2.map C).mul delta_unit).mul_left_cancel (by simpa only [mul_zero] using hz)

private theorem ix_eq (n : ℕ) : MO497120ReciprocalClosure.ix (R:=R) n = (n:R) := by
  induction n with
  | zero => simp [MO497120ReciprocalClosure.ix]
  | succ n ih => rw [MO497120ReciprocalClosure.ix, ih, Nat.cast_succ]

/-- The normalized finite gauged-period recurrence for the actual Zagier coefficients. -/
theorem gaugedSol (p : R) (e m : ℕ) (he : 2*(e:R)=p)
    (hp : p^2=0) (h2 : IsUnit (2:R)) (u : R) (hu : 3*u=1) :
    MO497120ReciprocalClosure.Sol m p
      (fun k => u^k.toNat * coeff k.toNat (gauged e : R⟦X⟧)) := by
  intro n _
  have hh := congrArg (coeff n) (operator_gauged p e he hp h2)
  rw [operator, odex, map_zero] at hh
  simp only [ix_eq, MO497120ReciprocalGauge.residual, Int.toNat_natCast,
    show ((n : ℤ)+1).toNat = n+1 by omega, show ((n : ℤ)-1).toNat = n-1 by omega]
  cases n with
  | zero =>
    simp only [zero_add, Nat.cast_zero, zero_sub, neg_sq, hp, mul_zero, zero_mul, add_zero,
      pow_zero, one_mul, pow_one] at hh ⊢
    apply h2.mul_left_cancel
    rw [mul_zero]
    linear_combination hh + (2 * coeff 1 (gauged e : R⟦X⟧)) * hu
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ] at hh ⊢
    apply h2.mul_left_cancel
    rw [mul_zero]
    linear_combination (u^n*u)*hh +
      (2*((n:R)+1+1)^2*(u^n*u)*coeff (n+1+1) (gauged e : R⟦X⟧) -
       6*((n:R)+1-p)^2*u^n*coeff n (gauged e : R⟦X⟧))*hu +
      (18*u^n*u*coeff n (gauged e : R⟦X⟧))*hp


/-- Integer gauge exponent. For odd p, twice this exponent is p + p². -/
def gaugeExponent (p : ℕ) : ℕ := p * (p / 2 + 1)

theorem twice_gaugeExponent (p : ℕ) (hp : Odd p) : 2*gaugeExponent p = p+p^2 := by
  obtain ⟨n, hn⟩ := hp
  have eq : 2*(p/2)+1=p := by omega
  unfold gaugeExponent
  calc 2 * (p * (p / 2 + 1)) = p * ((2*(p/2)+1)+1) := by ring
    _ = p+p^2 := by rw [eq]; ring

theorem gauge_scalar (p : ℕ) (hodd : Odd p) (h : (p:R)^2=0) :
    2*(gaugeExponent p:R)=(p:R) := by
  have eq := congrArg (fun n : ℕ => (n:R)) (twice_gaugeExponent p hodd)
  push_cast at eq
  simpa only [h, add_zero] using eq

private theorem prime_power_dvd_small_choose (p a k : ℕ) (hp : p.Prime)
    (h0 : 0 < k) (hk : k < p) : p^a ∣ (p^a).choose k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero a hp.ne_zero)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
  have hc : p.Coprime (j+1) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt hk) (Nat.le_of_dvd (by omega) hd)
  apply (hc.pow_left a).dvd_of_dvd_mul_right
  rw [hm, ← Nat.add_one_mul_choose_eq]
  exact dvd_mul_right _ _

theorem delta_power_low (p a : ℕ) (hp : p.Prime) (hc : ((p^a:ℕ):R)=0) :
    (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^(p^a)-1 := by
  obtain ⟨v, hv⟩ : (X : R⟦X⟧) ∣ (delta : R⟦X⟧)-1 := by
    rw [X_dvd_iff]
    simp [delta]
  have hd : (delta : R⟦X⟧) = X*v+1 := by linear_combination hv
  rw [hd, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k _
  by_cases hk : k+1 < p
  · obtain ⟨b, hb⟩ := prime_power_dvd_small_choose p a (k+1) hp (by omega) hk
    rw [hb, Nat.cast_mul, ← map_natCast (C : R →+* R⟦X⟧) (p^a), hc,
      map_zero, zero_mul, mul_zero]
    exact dvd_zero _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

private theorem pow_sub_one_dvd (x : R⟦X⟧) (n : ℕ) : x-1 ∣ x^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show x^n*x-1 = (x^n-1)*x+(x-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

theorem gauge_mod_prime_low (p : ℕ) (hp : p.Prime) (hc : (p:R)=0) :
    (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^gaugeExponent p-1 := by
  unfold gaugeExponent
  rw [pow_mul]
  have h : (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^p-1 := by
    simpa using (delta_power_low (R:=R) p 1 hp (by simpa using hc))
  exact dvd_trans h (pow_sub_one_dvd _ _)

theorem gauge_square_low (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hc : (p:R)^2=0) :
    (X : R⟦X⟧)^p ∣ (gauged (gaugeExponent p) : R⟦X⟧)^2-delta^p*A^2 := by
  have h := delta_power_low p 2 hp (by simpa using hc)
  have he := twice_gaugeExponent p hodd
  unfold gauged
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, he, pow_add]
  rw [show (delta : R⟦X⟧)^p * delta^(p^2) * A^2 - delta^p*A^2 =
    (delta^(p^2)-1)*(delta^p*A^2) by ring]
  exact dvd_mul_of_dvd_left h _

theorem gauge_agrees_mod_prime (p : ℕ) (hp : p.Prime) (hc : (p:R)=0) :
    (X : R⟦X⟧)^p ∣ (gauged (gaugeExponent p) : R⟦X⟧)-A := by
  rw [gauged, ← sub_one_mul]
  exact dvd_mul_of_dvd_left (gauge_mod_prime_low p hp hc) _

theorem gauged_constant (e : ℕ) : coeff 0 (gauged e : R⟦X⟧) = 1 := by
  simp [coeff_zero_eq_constantCoeff, gauged, delta, A, MO497120BinomialODE.seeds.1]

end MO497120GaugedPeriod

namespace MO497120DombSeries
open PowerSeries
variable {R : Type} [CommRing R]

noncomputable def B : R⟦X⟧ := PowerSeries.mk fun n => (MO497120DombRecurrence.twisted n : R)

noncomputable def theta (f : R⟦X⟧) : R⟦X⟧ := X * PowerSeries.derivative R f

noncomputable def operator (f : R⟦X⟧) : R⟦X⟧ :=
  theta (theta (theta f)) +
    X * (C 20 * theta (theta (theta f)) + C 30 * theta (theta f) +
      C 18 * theta f + C 4 * f) +
    X ^ 2 * (C 64 * theta (theta (theta f)) + C 192 * theta (theta f) +
      C 192 * theta f + C 64 * f)

private theorem coeff_theta (f : R⟦X⟧) (n : ℕ) :
    coeff n (theta f) = (n:R) * coeff n f := by
  rw [theta, mul_comm]
  simpa only [pow_one, coeff_derivative] using (show coeff n (PowerSeries.derivative R f * X ^ 1) =
      (n:R) * coeff n f from by
    rw [coeff_mul_X_pow']
    cases n with
    | zero => simp
    | succ n => simp [coeff_derivative, Nat.cast_succ, mul_comm])

private theorem coeff_operator (f : R⟦X⟧) (n : ℕ) :
    coeff (n+2) (operator f) =
      ((n:R)+2)^3 * coeff (n+2) f +
      2*(2*((n:R)+2)-1)*(5*((n:R)+2)*((n:R)+1)+2)*coeff (n+1) f +
      64*((n:R)+1)^3*coeff n f := by
  have x₁ (q : R⟦X⟧) : coeff (n+2) (X*q) = coeff (n+1) q := by
    rw [mul_comm, ← pow_one (X : R⟦X⟧), coeff_mul_X_pow']
    simp
  have x₂ (q : R⟦X⟧) : coeff (n+2) (X^2*q) = coeff n q := by
    rw [mul_comm, coeff_mul_X_pow']
    simp
  simp only [operator, map_add, x₁, x₂, coeff_C_mul, coeff_theta, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  ring

theorem operator_B : operator (B : R⟦X⟧) = 0 := by
  ext n
  cases n with
  | zero =>
    simp [operator, theta]
  | succ n =>
    cases n with
    | zero =>
      have h₀ : coeff 0 (B : R⟦X⟧) = 1 := by simp [B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.1]
      have h₁ : coeff 1 (B : R⟦X⟧) = -4 := by simp [B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.2]
      have x₁ (q : R⟦X⟧) : coeff 1 (X*q) = coeff 0 q := by
        rw [mul_comm, ← pow_one (X : R⟦X⟧), coeff_mul_X_pow']
        rfl
      have x₂ (q : R⟦X⟧) : coeff 1 (X^2*q) = 0 := by
        rw [mul_comm, coeff_mul_X_pow']
        rfl
      simp only [operator, map_add, x₁, x₂, coeff_theta, coeff_C_mul, h₀, h₁]
      norm_num
    | succ n =>
      change coeff (n+2) (operator (B : R⟦X⟧))=coeff (n+2) 0
      rw [coeff_operator, map_zero]
      have h := congrArg (fun x : ℤ => (x:R)) (MO497120DombIdentification.actual_residual n)
      unfold MO497120LowerOperator.relation at h
      push_cast at h
      simp only [B, coeff_mk]
      linear_combination h

theorem series_unique {K : Type} [Field K] [CharZero K] {f g : K⟦X⟧}
    (h₀ : coeff 0 f = coeff 0 g) (h₁ : coeff 1 f = coeff 1 g)
    (hf : operator f = 0) (hg : operator g = 0) : f = g := by
  ext n
  have hpair (n : ℕ) : coeff n f = coeff n g ∧ coeff (n+1) f = coeff (n+1) g := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := congrArg (coeff (n+2)) hf
      have k := congrArg (coeff (n+2)) hg
      rw [coeff_operator, map_zero, ih.1, ih.2] at h
      rw [coeff_operator, map_zero] at k
      have hne : (n:K)+2 ≠ 0 := by
        exact_mod_cast (show n+2 ≠ 0 by omega)
      apply mul_left_cancel₀ (a := ((n:K)+2)^3) (pow_ne_zero 3 hne)
      linear_combination h-k
  exact (hpair n).1

end MO497120DombSeries

namespace MO497120SeriesPullback
open PowerSeries
open MO497120GaugedPeriod (A delta)
open MO497120DombSeries (B theta operator)

private abbrev S := PowerSeries ℚ
private abbrev D := PowerSeries.derivative ℚ
private abbrev x : S := PowerSeries.X
private abbrev d : S := delta
private abbrev a : S := A

noncomputable def ell : S := x*d
noncomputable def eps : S := 1-9*x^2
noncomputable def w : S := x*d⁻¹
noncomputable def T (f : S) : S := ell*eps⁻¹*D f

private theorem dc : constantCoeff d = 1 := by simp [delta]
private theorem ec : constantCoeff eps = 1 := by simp [eps]
private theorem dd : d*d⁻¹ = 1 := PowerSeries.mul_inv_cancel d (by simp [dc])
private theorem ee : eps*eps⁻¹ = 1 := PowerSeries.mul_inv_cancel eps (by simp [ec])
private theorem dD : D d = -10+18*x := by
  simp only [delta, map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
  simp [map_ofNat]
  ring

private theorem w0 : constantCoeff w = 0 := by simp [w]

private theorem w1 : coeff 1 w = 1 := by
  rw [w, show (1:ℕ)=0+1 by decide, ← pow_one x, coeff_X_pow_mul]
  simp [dc]

private theorem hw : HasSubst w := HasSubst.of_constantCoeff_zero w0

private theorem wD : D w = eps*d⁻¹^2 := by
  simp only [w, Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_inv', smul_eq_mul]
  rw [dD]
  unfold eps
  have hd : d=1-10*x+9*x^2 := by simp [delta, map_ofNat]
  linear_combination (-d⁻¹) * dd + (d⁻¹^2) * hd

private theorem wtheta (f : S) :
    T (f.subst w) = (theta f).subst w := by
  rw [T, derivative_subst hw, wD, theta, subst_mul hw, subst_X hw]
  change ell*eps⁻¹*((D f).subst w*(eps*d⁻¹^2)) = (x*d⁻¹)*(D f).subst w
  unfold ell
  linear_combination
    (x*d*d⁻¹^2*(D f).subst w)*ee + (x*d⁻¹*(D f).subst w)*dd

private noncomputable def inverse : S := w.substInvOfIsUnit (by rw [w1]; exact isUnit_one)
private theorem hi : HasSubst inverse := PowerSeries.HasSubst.substInvOfIsUnit _ _
private theorem inverse_w : inverse.subst w = x := PowerSeries.subst_substInvOfIsUnit_left _ w0 _
private theorem w_inverse : w.subst inverse = x := PowerSeries.subst_substInvOfIsUnit_right _ w0 _

private theorem subst_w_inj : Function.Injective (fun f : S => f.subst w) := by
  intro f g h
  have hh := congrArg (fun z : S => z.subst inverse) h
  simpa [PowerSeries.subst_comp_subst_apply hw hi, w_inverse] using hh

private theorem candidate_subst : PowerSeries.subst w (PowerSeries.subst inverse (d*a^2)) = d*a^2 := by
  rw [PowerSeries.subst_comp_subst_apply hi hw, inverse_w, X_subst]

noncomputable def pulledOperator (f : S) : S :=
  T (T (T f)) +
    w * (C 20 * T (T (T f)) + C 30 * T (T f) + C 18 * T f + C 4 * f) +
    w^2 * (C 64 * T (T (T f)) + C 192 * T (T f) + C 192 * T f + C 64 * f)

theorem operator_subst (f : S) :
    pulledOperator (f.subst w) = (operator f).subst w := by
  simp only [pulledOperator, operator, wtheta, subst_add hw, subst_mul hw, subst_pow hw, subst_C, subst_X hw]
  rfl

/-- The pulled-back candidate has the two defining initial coefficients. -/
theorem candidate_initial :
    coeff 0 ((d*a^2).subst inverse) = coeff 0 (B : S) ∧
    coeff 1 ((d*a^2).subst inverse) = coeff 1 (B : S) := by
  have a0 : constantCoeff a = 1 := by simp [A, MO497120BinomialODE.seeds.1]
  have a1 : coeff 1 a = 3 := by simp [A, MO497120BinomialODE.seeds.2]
  have i0 : constantCoeff inverse = 0 := by simp [inverse]
  have i1 : coeff 1 inverse = 1 := by simp [inverse, w1]
  have c_sub (f : S) : constantCoeff (f.subst inverse) = constantCoeff f := by
    change MvPowerSeries.constantCoeff (f.subst inverse) = constantCoeff f
    rw [PowerSeries.constantCoeff_subst hi, finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff]
    · intro n hn
      have hz : MvPowerSeries.constantCoeff inverse = 0 := i0
      simp [hz, zero_pow hn]
  have d0 : constantCoeff (D d) = -10 := by simp [dD, map_ofNat]
  have ad0 : constantCoeff (D a) = 3 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simpa using a1
  constructor
  · rw [coeff_zero_eq_constantCoeff, c_sub]
    simp [dc, a0, B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.1]
  · have coeff1 (f : S) : coeff 1 f = constantCoeff (D f) := by
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
      simp
    rw [coeff1 ((d*a^2).subst inverse), derivative_subst hi, map_mul,
      c_sub, ← coeff1 inverse, i1, mul_one]
    simp [Derivation.leibniz, dc, a0, d0, ad0, B, MO497120DombRecurrence.twisted,
      MO497120DombRecurrence.seeds.2, map_ofNat]
    norm_num

/-- Equation (2.6) is reduced to the explicit transformed ODE on the candidate. -/
theorem pullback_of_candidate (h : pulledOperator (d*a^2) = 0) :
    (B : S).subst w = d*a^2 := by
  have ho : operator ((d*a^2).subst inverse) = 0 := by
    apply subst_w_inj
    change (operator ((d*a^2).subst inverse)).subst w = (0:S).subst w
    rw [← operator_subst, candidate_subst]
    simpa only [← coe_substAlgHom hw, map_zero] using h
  have he := MO497120DombSeries.series_unique candidate_initial.1 candidate_initial.2 ho
    MO497120DombSeries.operator_B
  rw [← he, candidate_subst]


private abbrev Row := S × S × S
private noncomputable def rEval (r : Row) : S :=
  r.1*a^2 + r.2.1*a*D a + r.2.2*(D a)^2
private noncomputable def rScale (f : S) (r : Row) : Row := (f*r.1,f*r.2.1,f*r.2.2)
private noncomputable def rAdd (r s : Row) : Row :=
  (r.1+s.1,r.2.1+s.2.1,r.2.2+s.2.2)
private noncomputable def rDeriv (r : Row) : Row :=
  (ell*D r.1-(9*x-3)*r.2.1,
   2*ell*r.1+ell*D r.2.1-D ell*r.2.1-2*(9*x-3)*r.2.2,
   ell*r.2.1+ell*D r.2.2-2*D ell*r.2.2)

private theorem rEval_scale (f : S) (r : Row) : rEval (rScale f r) = f*rEval r := by
  unfold rEval rScale
  ring

private theorem rEval_add (r s : Row) : rEval (rAdd r s) = rEval r+rEval s := by
  unfold rEval rAdd
  ring

private theorem rEval_deriv (r : Row) : ell*D (rEval r) = rEval (rDeriv r) := by
  have h := MO497120GaugedPeriod.zagier_ode (R := ℚ) (by norm_num)
  have hL : D ell = d+x*D d := by simp [ell, Derivation.leibniz, mul_comm]
  have hA : ell*D (D a)+D ell*D a+(9*x-3)*a = 0 := by
    rw [hL]
    simpa [ell, map_ofNat] using h
  simp only [rEval, rDeriv, map_add, Derivation.leibniz, smul_eq_mul,
    PowerSeries.derivative_pow, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  linear_combination (r.2.1*a+2*r.2.2*D a)*hA

private noncomputable def jStep (i : ℕ) (r : Row) : Row :=
  rAdd (rScale eps (rDeriv r)) (rScale (-(2*(i:S))*ell*D eps) r)

private theorem T_rEval (i : ℕ) (r : Row) :
    T (eps⁻¹^(2*i)*rEval r) = eps⁻¹^(2*(i+1))*rEval (jStep i r) := by
  rw [T, jStep, rEval_add, rEval_scale, rEval_scale]
  by_cases hi : i=0
  · subst i
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.mul_one,
      Nat.cast_zero, mul_zero, neg_zero, zero_mul, add_zero]
    linear_combination (ell*D (rEval r)*eps⁻¹)*(-ee) + eps⁻¹^2*eps*rEval_deriv r
  · have hidx : 2*(i+1) = (2*i-1)+3 := by omega
    have hidx' : 2*i = (2*i-1)+1 := by omega
    rw [hidx]
    simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_inv', Nat.cast_mul, Nat.cast_ofNat]
    rw [hidx', pow_add, pow_one, pow_add, Nat.add_sub_cancel]
    linear_combination (eps⁻¹^(2*i-1)*eps⁻¹^2*ell*D (rEval r))*(-ee) +
      (eps⁻¹^(2*i-1)*eps⁻¹^3*eps)*rEval_deriv r

private noncomputable def jet : ℕ → Row
  | 0 => (d,0,0)
  | n+1 => jStep n (jet n)

private theorem jet_eval (n : ℕ) :
    (T^[n]) (d*a^2) = eps⁻¹^(2*n)*rEval (jet n) := by
  induction n with
  | zero => simp [jet, rEval]
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_rEval, jet]


private noncomputable def W (b₀ b₁ b₂ : S) : S :=
  b₀*d^2+b₁*ell+b₂*x^2

private theorem W_eq (b₀ b₁ b₂ : S) :
    d^2*(b₀+b₁*w+b₂*w^2) = W b₀ b₁ b₂ := by
  have hw : d*w=x := by
    unfold w
    linear_combination x*dd
  have hww := congrArg (fun f : S => f^2) hw
  simp only [mul_pow] at hww
  unfold W ell
  linear_combination (b₁*d)*hw + b₂*hww

private noncomputable def residualRow : Row :=
  rAdd (rScale (W 1 20 64) (jet 3))
    (rAdd (rScale (W 0 30 192*eps^2) (jet 2))
      (rAdd (rScale (W 0 18 192*eps^4) (jet 1))
        (rScale (W 0 4 64*eps^6) (jet 0))))

private theorem derivative_num (n : ℕ) : D (n : S) = 0 := by
  have hn := PowerSeries.derivative_C (R:=ℚ) (r := (n:ℚ))
  simpa only [map_natCast] using hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem residualRow_zero : residualRow = (0,0,0) := by
  have h₂ : D (2:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 2
  have h₃ : D (3:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 3
  have h₉ : D (9:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 9
  have h₁₀ : D (10:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 10
  simp only [residualRow, W, jet, jStep, rAdd, rScale, rDeriv, ell, eps, delta,
    map_add, map_sub, map_neg, map_zero, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_X, PowerSeries.derivative_pow,
    smul_eq_mul, h₂, h₃, h₉, h₁₀, Prod.mk.injEq, map_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero, neg_zero]
  constructor
  · ring
  constructor <;> ring

private theorem eps_cancel (n : ℕ) : eps^n*eps⁻¹^n = 1 := by rw [← mul_pow, ee, one_pow]

private theorem residualEval :
    d^2*eps^6*pulledOperator (d*a^2) = rEval residualRow := by
  have t₁ : T (d*a^2) = eps⁻¹^2*rEval (jet 1) := by exact jet_eval 1
  have t₂ : T (T (d*a^2)) = eps⁻¹^4*rEval (jet 2) := by exact jet_eval 2
  have t₃ : T (T (T (d*a^2))) = eps⁻¹^6*rEval (jet 3) := by exact jet_eval 3
  have t₀ : rEval (jet 0) = d*a^2 := by simp [jet, rEval]
  unfold pulledOperator
  rw [t₃,t₂,t₁]
  simp only [residualRow, rEval_add, rEval_scale, t₀, map_ofNat]
  simp only [← W_eq]
  linear_combination
    (d^2*(1+20*w+64*w^2)*rEval (jet 3))*eps_cancel 6 +
    (d^2*(0+30*w+192*w^2)*eps^2*rEval (jet 2))*eps_cancel 4 +
    (d^2*(0+18*w+192*w^2)*eps^4*rEval (jet 1))*eps_cancel 2

theorem exact_pullback : (B : S).subst w = d*a^2 := by
  apply pullback_of_candidate
  have h := residualEval
  rw [residualRow_zero] at h
  simp only [rEval, zero_mul, add_zero] at h
  have dunit : IsUnit d := isUnit_iff_constantCoeff.mpr (by rw [dc]; exact isUnit_one)
  have eunit : IsUnit eps := isUnit_iff_constantCoeff.mpr (by rw [ec]; exact isUnit_one)
  exact ((dunit.pow 2).mul (eunit.pow 6)).mul_left_cancel (by simpa only [mul_zero] using h)

end MO497120SeriesPullback

namespace MO497120FiniteDescent
open PowerSeries
open MO497120DombSeries (B)
open MO497120GaugedPeriod (A delta)
open MO497120SeriesPullback (w exact_pullback)

variable {R S : Type} [CommRing R] [CommRing S]

/-- The denominator-cleared Domb truncation through degree m. -/
noncomputable def finite (m : ℕ) : PowerSeries R :=
  ∑ j ∈ Finset.range (m+1),
    C (MO497120DombRecurrence.twisted j : R) * X^j * delta^(m-j)

theorem map_A (f : R →+* S) : (A : PowerSeries R).map f = (A : PowerSeries S) := by
  ext n
  simp [A, coeff_map]

theorem map_delta (f : R →+* S) : (delta : PowerSeries R).map f = (delta : PowerSeries S) := by
  simp [delta, map_X, map_ofNat]

theorem map_finite (f : R →+* S) (m : ℕ) :
    (finite (R:=R) m).map f = finite (R:=S) m := by
  simp only [finite, map_sum, map_mul, map_pow, map_X, map_intCast, map_delta]

theorem map_gauged (f : R →+* S) (e : ℕ) :
    (MO497120GaugedPeriod.gauged (R:=R) e).map f = MO497120GaugedPeriod.gauged (R:=S) e := by
  simp only [MO497120GaugedPeriod.gauged, map_mul, map_pow, map_delta, map_A]

/-- Truncation of the gauge reduces to truncation of the original period modulo p. -/
theorem map_trunc_gauge (f : R →+* S) (p : ℕ) (hp : p.Prime) (hc : (p:S)=0) :
    (trunc p (MO497120GaugedPeriod.gauged (R:=R)
      (MO497120GaugedPeriod.gaugeExponent p))).map f = trunc p (A : PowerSeries S) := by
  rw [← trunc_map, map_gauged]
  ext n
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · have h := (X_pow_dvd_iff.mp
      (MO497120GaugedPeriod.gauge_agrees_mod_prime p hp hc)) n hn
    rwa [map_sub, sub_eq_zero] at h
  · rfl

/-- Reduction of the unscaled gauged truncation at any point changes its value by a
multiple of p. This gives the correction at arbitrary characteristic p² lifts. -/
theorem trunc_gauge_eval_dvd (p : ℕ) (hp : p.Prime) (t : R) :
    (p : R) ∣
      (trunc p (MO497120GaugedPeriod.gauged (R:=R)
        (MO497120GaugedPeriod.gaugeExponent p))).eval t -
      (trunc p (A : PowerSeries R)).eval t := by
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  have hc : (p : R ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hg := map_trunc_gauge q p hp hc
  have ha : (trunc p (A : PowerSeries R)).map q = trunc p (A : PowerSeries (R ⧸ I)) := by
    rw [← trunc_map, map_A]
  have he := congrArg (Polynomial.eval (q t)) (hg.trans ha.symm)
  simp only [Polynomial.eval_map_apply] at he
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (_ - _) = 0
  rw [map_sub, he, sub_self]

private theorem coeff_B (j : ℕ) :
    coeff j (B : PowerSeries R) = (MO497120DombRecurrence.twisted j : R) := by
  simp [B]

private theorem D_unit :
    (delta : PowerSeries ℚ) * (delta : PowerSeries ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [delta])

private theorem w_subst : HasSubst w := HasSubst.of_constantCoeff_zero (by
  change PowerSeries.constantCoeff w = 0
  simp [w])

private theorem trunc_series (m : ℕ) :
    ((trunc (m+1) B : Polynomial ℚ) : PowerSeries ℚ) =
      ∑ j ∈ Finset.range (m+1),
        C (MO497120DombRecurrence.twisted j : ℚ) * X^j := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow, coeff_B]

private theorem finite_subst (m : ℕ) :
    finite (R:=ℚ) m =
      (delta : PowerSeries ℚ)^m * (PowerSeries.subst w ((trunc (m+1) B : Polynomial ℚ) : PowerSeries ℚ)) := by
  rw [trunc_series, ← coe_substAlgHom w_subst, map_sum, Finset.mul_sum]
  unfold finite
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by
    have := Finset.mem_range.mp hj
    omega
  have hc : (delta : PowerSeries ℚ)^j * ((delta : PowerSeries ℚ)⁻¹)^j = 1 := by
    rw [← mul_pow, D_unit, one_pow]
  simp only [map_mul, map_pow, coe_substAlgHom w_subst, subst_C, subst_X w_subst]
  change C (MO497120DombRecurrence.twisted j : ℚ) * X^j * delta^(m-j) =
    delta^m * (C (MO497120DombRecurrence.twisted j : ℚ)*w^j)
  unfold w
  conv_rhs =>
    rw [show m = j+(m-j) by omega, pow_add, mul_pow]
  linear_combination
    (-C (MO497120DombRecurrence.twisted j : ℚ) * (X : PowerSeries ℚ)^j * delta^(m-j)) * hc

private theorem finite_low_rat (m : ℕ) :
    (X : PowerSeries ℚ)^(m+1) ∣ finite (R:=ℚ) m -
      (delta : PowerSeries ℚ)^(m+1)*(A : PowerSeries ℚ)^2 := by
  let T : PowerSeries ℚ := (trunc (m+1) B : Polynomial ℚ)
  let h : PowerSeries ℚ := PowerSeries.mk fun j => coeff (j+(m+1)) (B : PowerSeries ℚ)
  let sub := (substAlgHom (R:=ℚ) w_subst)
  have hB : (B : PowerSeries ℚ) = X^(m+1)*h+T :=
    eq_X_pow_mul_shift_add_trunc (m+1) B
  have hs := congrArg sub hB
  have he : (delta : PowerSeries ℚ) * (A : PowerSeries ℚ)^2 =
      w^(m+1)*sub h+sub T := by
    change sub B = sub (X^(m+1)*h+T) at hs
    rw [map_add, map_mul, map_pow] at hs
    have ho : sub X = w := substAlgHom_X w_subst
    have ht : sub B = (delta : PowerSeries ℚ)*(A : PowerSeries ℚ)^2 := by
      simpa only [sub, coe_substAlgHom] using exact_pullback
    rwa [ho, ht] at hs
  rw [finite_subst, ← coe_substAlgHom w_subst]
  change (X : PowerSeries ℚ)^(m+1) ∣ delta^m*(sub T)-delta^(m+1)*A^2
  rw [show (delta : PowerSeries ℚ)^(m+1)*A^2 = delta^m*(delta*A^2) by
    rw [pow_succ, mul_assoc], he]
  rw [show (delta : PowerSeries ℚ)^m*sub T-delta^m*(w^(m+1)*sub h+sub T) =
    w^(m+1)*(-delta^m*sub h) by ring]
  rw [w, mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem coeff_finite_int (m n : ℕ) (hn : n ≤ m) :
    coeff n (finite (R:=ℤ) m) =
        coeff n ((delta : PowerSeries ℤ)^(m+1)*(A : PowerSeries ℤ)^2) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  apply (Int.cast_injective (α:=ℚ))
  change f _ = f _
  rw [← coeff_map f, ← coeff_map f, map_finite, map_mul, map_pow, map_pow, map_delta, map_A]
  have h := (X_pow_dvd_iff.mp (finite_low_rat m)) n (by omega)
  rwa [map_sub, sub_eq_zero] at h

/-- Exact identity in every coefficient through m, over any commutative coefficient ring. -/
theorem coeff_finite (m n : ℕ) (hn : n ≤ m) :
    coeff n (finite (R:=R) m) =
        coeff n ((delta : PowerSeries R)^(m+1)*(A : PowerSeries R)^2) := by
  let f : ℤ →+* R := Int.castRingHom R
  have h := congrArg f (coeff_finite_int m n hn)
  rwa [← coeff_map f, ← coeff_map f, map_finite, map_mul, map_pow, map_pow, map_delta, map_A] at h

end MO497120FiniteDescent

namespace MO497120DombLiftCertificate
open MO497120DombRecurrence
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

-- Generate the exact binomial Domb coefficients using the proved recurrence.
def generate : Nat → Nat → Int → Int → List Int
  | 0,_,_,_ => []
  | k+1,n,a,b => a::generate k (n+1) b
      ((2*M ((n:Int)+2)*b-64*((n:Int)+1)^3*a)/((n:Int)+2)^3)

theorem generate_spec (k n : Nat) :
    generate k n (domb n) (domb (n+1)) = (List.range' n k).map domb := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h : ((n:Int)+2)^3 ≠ 0 := by simp [Int.pow_succ,Int.mul_eq_zero]; omega
    rw [generate,← recurrence,Int.mul_ediv_cancel_left _ h, ih]
    rfl

def coeffs (p : Nat) := generate p 0 1 4
def eval (x : R) [Lean.Grind.CommRing R] : List Int → R
  | [] => 0
  | a::l => (a:R)+x*eval x l

theorem actual (p : Nat) : coeffs p = (List.range p).map domb := by
  simpa only [coeffs,seeds.1,seeds.2,List.range_eq_range'] using generate_spec p 0

-- Four coordinates in the basis 1,X,Q,XQ, with Q=X²-11X+1.
abbrev Jet := Int × Int × Int × Int
def jet : List Int → Jet
  | [] => (0,0,0,0)
  | a::l => let (u,v,w,z) := jet l; (a-v,u+11*v,v-z,w+11*z)

end MO497120DombLiftCertificate

namespace MO497120CubicExpansion

open MO497120PrimeChoose (choose)

/-- Laurent coefficients indexed by total degree and exponent of u. -/
abbrev Coeff := Int → Int → Int

def pos (f : Coeff) (d x : Int) := f d x + f (d-1) (x-1) + f (d-1) x
def neg (f : Coeff) (d x : Int) := f d x + f (d+1) (x+1) + f (d+1) x
def iter (a : Coeff → Coeff) : Nat → Coeff → Coeff
  | 0, f => f
  | k+1, f => a (iter a k f)

def delta (d x : Int) : Int := if d = 0 ∧ x = 0 then 1 else 0

/-- Multiplication by F/(uv) on Laurent coefficients. -/
def cubic (t : Int) (f : Coeff) (d x : Int) := f d x - t * pos (neg f) d x

def layer (k : Nat) := iter pos k (iter neg k delta)
def balanced (k : Nat) : Int := iter pos k (iter neg k delta) 0 0

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => isum n f + f n

theorem isum_head (n : Nat) (f : Nat → Int) :
    isum (n+1) f = f 0 + isum n (fun k => f (k+1)) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => change isum (n+1) f + _ = _ + (isum n _ + _); rw [ih]; dsimp; omega

theorem isum_add (n : Nat) (f g : Nat → Int) :
    isum n (fun k => f k + g k) = isum n f + isum n g := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, ih]; omega

private theorem choose_diag (n : Nat) : choose n (n+1) = 0 := by
  have h : ∀ n k, n < k → choose n k = 0 := by
    intro a
    induction a with
    | zero => intro b hb; cases b <;> first | omega | rfl
    | succ a ih =>
      intro b hb
      cases b with
      | zero => omega
      | succ b => change choose a b + choose a (b+1) = 0
                  rw [ih b (by omega), ih (b+1) (by omega)]
  exact h n (n+1) (by omega)

def row (n : Nat) (f : Nat → Int) := isum (n+1) (fun k => (choose n k : Int) * f k)

theorem row_succ (n : Nat) (f : Nat → Int) :
    row (n+1) f = row n f + row n (fun k => f (k+1)) := by
  unfold row
  rw [isum_head (n+1)]
  change (1 : Int) * f 0 + isum (n+1)
    (fun k => ((choose n k + choose n (k+1) : Nat) : Int) * f (k+1)) = _
  simp only [Int.natCast_add, Int.add_mul, isum_add]
  have h := isum_head n (fun k => (choose n k : Int) * f k)
  have h0 : choose n 0 = 1 := by cases n <;> rfl
  simp only [h0, Int.natCast_one, Int.one_mul] at h
  change _ + (_ + (isum n _ + (choose n (n+1) : Int) * f (n+1))) = _
  simp only [choose_diag, Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.one_mul]
  omega

theorem neg_pos (f : Coeff) : neg (pos f) = pos (neg f) := by
  funext d x
  simp [pos, neg, Int.sub_add_cancel, Int.add_sub_cancel]
  omega

theorem neg_iter_pos (k : Nat) (f : Coeff) :
    neg (iter pos k f) = iter pos k (neg f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, neg_pos, ih]

theorem layer_next (k : Nat) : pos (neg (layer k)) = layer (k+1) := by
  unfold layer
  rw [neg_iter_pos]
  rfl

private theorem apply_sum (n : Nat) (a : Nat → Int) (f : Nat → Coeff) (d x : Int) :
    pos (neg (fun j i => isum n (fun k => a k * f k j i))) d x =
      isum n (fun k => a k * pos (neg (f k)) d x) := by
  induction n with
  | zero => simp [pos, neg, isum]
  | succ n ih =>
    simp only [pos, neg, isum] at ih ⊢
    grind

private theorem sum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    c * isum n f = isum n (fun k => c * f k) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp [isum, Int.mul_add, ih]

/-- Coefficientwise expansion of every power of the normalized cubic. -/
theorem expand (n : Nat) (t : Int) : ∀ d x,
    iter (cubic t) n delta d x =
      row n (fun k => (-t)^k * layer k d x) := by
  induction n with
  | zero => intro d x; simp [iter, row, isum, layer, choose]
  | succ n ih =>
    intro d x
    change cubic t (iter (cubic t) n delta) d x = _
    have hh : iter (cubic t) n delta = fun d x => row n (fun k => (-t)^k * layer k d x) :=
      funext fun d => funext (ih d)
    rw [hh, row_succ]
    unfold cubic row
    simp only [← Int.mul_assoc]
    rw [apply_sum]
    simp only [layer_next, Int.pow_succ]
    rw [Int.sub_eq_add_neg, ← Int.neg_mul, sum_scale]
    congr 1
    apply congrArg (isum (n+1))
    funext k
    grind

theorem hasse_expansion (p : Nat) (t : Int) :
    iter (cubic t) (p-1) delta 0 0 =
      isum (p-1+1) (fun k => (choose (p-1) k : Int) * ((-t)^k * balanced k)) :=
  expand (p-1) t 0 0

theorem isum_eq_sumBelow (n : Nat) (f : Nat → Int) :
    isum n f = MO497120PrimeChoose.sumBelow n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, MO497120PrimeChoose.sumBelow, ih]

theorem hasse_mod_prime (p : Nat) (hp : MO497120PrimeChoose.Prime p) (t : Int) :
    (p : Int) ∣ iter (cubic t) (p-1) delta 0 0 -
      MO497120PrimeChoose.sumBelow p (fun k => t^k * balanced k) := by
  have bound := hp.1
  have hs : p-1+1 = p := by omega
  rw [hasse_expansion, hs, isum_eq_sumBelow]
  have e : (fun k => (choose (p-1) k : Int) * ((-t)^k * balanced k)) =
      (fun k => (-1 : Int)^k * (choose (p-1) k : Int) * (t^k * balanced k)) := by
    funext k
    have h : -t = (-1 : Int) * t := by grind
    rw [h, Int.mul_pow]
    grind
  rw [e]
  exact MO497120PrimeChoose.signed_sum p p hp (Nat.le_refl p) _

end MO497120CubicExpansion

namespace CubicBinomial
open MO497120CubicExpansion

/-- Coefficients of (1+X)^n, extended by zero outside the support. -/
def row : Nat → Int → Int
  | 0, r => if r = 0 then 1 else 0
  | n+1, r => row n r + row n (r-1)

def choose (n i : Nat) : Int := row n i

theorem outside (n : Nat) (r : Int) (h : r < 0 ∨ (n : Int) < r) : row n r = 0 := by
  induction n generalizing r with
  | zero => simp [row, show r ≠ 0 by omega]
  | succ n ih =>
    rw [row, ih r (by omega), ih (r-1) (by omega)]
    decide

def sumTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n+1, f => sumTo n f + f (n+1)

private theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i ≤ n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih => rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h _ (by omega)]

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

private theorem sum_head (n : Nat) (f : Nat → Int) :
    sumTo (n+1) f = f 0 + sumTo n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumTo (n+1) f + f (n+2) = f 0 + (sumTo n _ + f (n+2))
    rw [ih]; omega

def bin (n : Nat) (f : Nat → Int) := sumTo n (fun i => choose n i * f i)

private theorem bin_succ (n : Nat) (f : Nat → Int) :
    bin (n+1) f = bin n f + bin n (fun i => f (i+1)) := by
  unfold bin choose
  simp only [row, Int.add_mul, sum_add]
  rw [sum_head n (fun i => row n ((i:Int)-1) * f i), sumTo]
  simp only [Int.natCast_succ, Int.reduceNeg, Int.natCast_zero,
    show (0:Int)-1 = -1 by decide, outside n (-1) (by omega),
    outside n ((n:Int)+1) (by omega), Int.zero_mul, Int.zero_add, Int.add_zero,
    Int.add_sub_cancel]

/-- Pure active steps. The integer offset distinguishes the two horizontal directions. -/
def run : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | n+1, f, x => run n f x + run n f (x+1)

private theorem run_comp (i j : Nat) (f : Int → Int) (x : Int) :
    run i (run j f) x = run (i+j) f x := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih => simp only [Nat.succ_add, run, ih]

private theorem run_bin (i k : Nat) (f : Nat → Int → Int) (x : Int) :
    run i (fun z => bin k (fun j => f j z)) x = bin k (fun j => run i (f j) x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [run]; rw [ih, ih]; simp only [bin, Int.mul_add, sum_add]

private theorem bin_add (n : Nat) (f g : Nat → Int) :
    bin n (fun i => f i + g i) = bin n f + bin n g := by
  simp only [bin, Int.mul_add, sum_add]

private theorem bin_zero (f : Nat → Int) : bin 0 f = f 0 := by
  simp [bin, sumTo, choose, row]

/-- In total degree and u-exponent coordinates, each positive active step
lowers the queried total degree by one, with two adjacent horizontal choices. -/
private theorem positive (n : Nat) (f : Coeff) (d x : Int) :
    iter pos n f d x = bin n (fun i => run i (f (d-i)) (x-i)) := by
  induction n generalizing d x with
  | zero => simp [iter, bin_zero, run]
  | succ n ih =>
    simp only [iter, pos, ih, bin_succ, run, bin_add, Int.natCast_succ]
    simp only [show ∀ a b : Int, a - (b+1) = a-1-b by omega,
      show ∀ a b : Int, a-1-b+1 = a-b by omega]
    omega

private theorem negative (n : Nat) (f : Coeff) (d x : Int) :
    iter neg n f d x = bin n (fun i => run i (f (d+i)) x) := by
  induction n generalizing d x with
  | zero => simp [iter, bin_zero, run]
  | succ n ih =>
    simp only [iter, neg, ih, bin_succ, run, bin_add, Int.natCast_succ]
    simp only [show ∀ a b : Int, a+(b+1) = a+1+b by omega]
    omega

private theorem run_delta (n : Nat) (d x : Int) :
    run n (delta d) x = if d = 0 then row n (-x) else 0 := by
  induction n generalizing x with
  | zero =>
    simp only [run, delta, row]
    split <;> split <;> simp_all
  | succ n ih =>
    simp only [run, ih, row, show -(x+1) = -x-1 by omega]
    split <;> simp_all

private theorem pick (n i : Nat) (f : Nat → Int) (hi : i ≤ n) :
    sumTo n (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [sumTo]
    by_cases h : i = n+1
    · subst i
      have hz : sumTo n (fun j => if j = n+1 then f j else 0) =
          sumTo n (fun _ => 0) :=
        sum_congr (fun j hj => by simp [show j ≠ n+1 by omega])
      have zeros (m : Nat) : sumTo m (fun _ => 0) = 0 := by
        induction m with
        | zero => rfl
        | succ m hm => simp [sumTo, hm]
      rw [hz, zeros]; simp
    · rw [ih (by omega)]; simp [Ne.symm h]

/-- Matching total degrees forces the same number of active steps on each side.
Their horizontal choices then form one row of length 2*i. -/
private theorem pure_term (k i : Nat) (hi : i ≤ k) :
    run i (iter neg k delta (0-i)) (0-i) = choose k i * choose (2*i) i := by
  have hn : iter neg k delta (0-i) = fun z => bin k (fun j => run j (delta (0-i+j)) z) :=
    funext (negative k delta (0-i))
  rw [hn]
  rw [run_bin]
  simp only [run_comp, run_delta]
  unfold bin
  have h : sumTo k (fun j => choose k j *
        (if (0:Int)-↑i+↑j = 0 then row (i+j) (-(0-↑i)) else 0)) =
      sumTo k (fun j => if j=i then choose k j * choose (2*j) j else 0) := by
    apply sum_congr
    intro j _
    by_cases hj : j=i
    · subst j
      simp [choose, show i+i=2*i by omega, show -(i:Int)+(i:Int) = 0 by omega]
    · simp [hj, show -(i:Int)+(j:Int) ≠ 0 by omega]
  exact h.trans (pick k i _ hi)

theorem balanced_eq (k : Nat) :
    balanced k = sumTo k (fun i => choose k i ^ 2 * choose (2*i) i) := by
  unfold balanced
  rw [positive]
  unfold bin
  apply sum_congr
  intro i hi
  dsimp only
  rw [pure_term k i hi]
  grind

end CubicBinomial

namespace MO497120CubicChooseBridge

theorem choose_eq (n k : Nat) :
    CubicBinomial.choose n k = (MO497120PrimeChoose.choose n k : Int) := by
  unfold CubicBinomial.choose
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [CubicBinomial.row, MO497120PrimeChoose.choose]; omega
  | succ n ih =>
    cases k with
    | zero =>
      change CubicBinomial.row n 0 + CubicBinomial.row n (-1) = 1
      rw [CubicBinomial.outside n (-1) (Or.inl (by decide)), Int.add_zero]
      exact (ih 0).trans (by cases n <;> rfl)
    | succ k =>
      change CubicBinomial.row n (↑(k+1)) + CubicBinomial.row n ((↑(k+1):Int)-1)
        = ((MO497120PrimeChoose.choose n k + MO497120PrimeChoose.choose n (k+1) : Nat) : Int)
      rw [show ((↑(k+1):Int)-1) = (↑k:Int) by omega, ih, ih, Int.natCast_add, Int.add_comm]

theorem sumTo_eq (n : Nat) (f : Nat → Int) :
    CubicBinomial.sumTo n f = MO497120PrimeChoose.sumBelow (n+1) f := by
  induction n with
  | zero => simp [CubicBinomial.sumTo, MO497120PrimeChoose.sumBelow]
  | succ n ih => simp only [CubicBinomial.sumTo, MO497120PrimeChoose.sumBelow, ih]

theorem balanced_prime_choose (k : Nat) :
    MO497120CubicExpansion.balanced k = MO497120PrimeChoose.sumBelow (k+1)
     (fun i => (MO497120PrimeChoose.choose k i : Int)^2 * (MO497120PrimeChoose.choose (2*i) i : Int)) := by
  simp only [CubicBinomial.balanced_eq, choose_eq, sumTo_eq]

end MO497120CubicChooseBridge

namespace MO497120H2Adapter

open OMA.S_mo_497120
open MO497120DombLiftCertificate

private theorem choose_eq (n k : ℕ) : MO497120PrimeChoose.choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [MO497120PrimeChoose.choose]
  | succ n ih => cases k <;> simp [MO497120PrimeChoose.choose, Nat.choose_succ_succ, ih]

private theorem sumBelow_eq (n : ℕ) (f : ℕ → ℤ) :
    MO497120PrimeChoose.sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [MO497120PrimeChoose.sumBelow]
  | succ n ih => rw [MO497120PrimeChoose.sumBelow, ih, Finset.sum_range_succ]

theorem domb_eq_D (n : ℕ) : MO497120DombRecurrence.domb n = D n := by
  unfold MO497120DombRecurrence.domb D
  rw [sumBelow_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [MO497120DombTelescoper.T, MO497120BinomialODE.term, MO497120BinomialODE.C,
    choose_eq]

private def weighted (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: rest => a*v k + weighted (k+1) rest

private theorem weighted_jet (l : List ℤ) (k : ℕ) :
    weighted k l = (jet l).1*v k + (jet l).2.1*v (k+1) := by
  induction l generalizing k with
  | nil => simp [weighted,jet]
  | cons a rest ih =>
    rcases h : jet rest with ⟨b,c,d,e⟩
    simp only [weighted,ih,h,jet]
    rw [show v (k+1+1) = 11*v (k+1)-v k from rfl]
    ring

private theorem weighted_range (n k : ℕ) (f : ℕ → ℤ) :
    weighted k ((List.range n).map f) = ∑ i ∈ Finset.range n, f i*v (k+i) := by
  induction n generalizing k f with
  | zero => simp [weighted]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, weighted, ih,
      Finset.sum_range_succ']
    simp only [Function.comp_apply,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    omega

/-- Trace on the quadratic quotient, in the exact upstream integer sum.
Only the linear combination of the two remainder coordinates is required. -/
theorem upstream_trace (p : ℕ) :
    (∑ k ∈ Finset.range p, D k * v k) =
      2*(jet (coeffs p)).1 + 11*(jet (coeffs p)).2.1 := by
  rw [actual]
  rw [show MO497120DombRecurrence.domb = D from funext domb_eq_D]
  have lhs := weighted_range p 0 D
  have rhs := weighted_jet ((List.range p).map D) 0
  simp only [Nat.zero_add, v] at lhs rhs
  rw [← lhs,rhs]
  ring

set_option maxHeartbeats 4000000 in
/-- Exact upstream divisibility throughout the finite exceptional range. -/
theorem small_primes (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (h37 : p ≤ 37)
    (hj : jacobiSym p 3 = -jacobiSym p 13) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  rw [upstream_trace]
  interval_cases p <;> (try norm_num at pp) <;> decide +kernel

end MO497120H2Adapter

namespace MO497120QuotientHasse
open MO497120BinomialODE (C down nextK)

-- After factoring out choose(m,k) * a^(m-2k) * b^k, these are the
-- two coefficients of the central term before and after the 2-isogeny.
def before (m k : Nat) : Int := C (m-k) k
def after (m k : Nat) : Int := (-1)^m * (-4)^k * C (2*m-2*k) m

private theorem stepBefore (m k : Nat) (bound : 2*(k+1) ≤ m) :
    ((k:Int)+1)*(m-k:Int)*before m (k+1) =
      (m-2*k:Int)*(m-2*k-1:Int)*before m k := by
  let j := m-(k+1)
  have hj : (j:Int)=(m:Int)-k-1 := by dsimp [j]; omega
  have h := nextK j k
  have d := down j k
  have ne : m-k=j+1 := by dsimp [j]; omega
  unfold before
  rw [ne]
  change _ * _ * C j (k+1) = _
  calc
    _ = (m-k:Int)*(((k:Int)+1)*C j (k+1)) := by grind
    _ = (j-k:Int)*(((j:Int)+1)*C j k) := by rw [h]; grind
    _ = _ := by rw [← d]; grind

private theorem stepAfter (m k : Nat) (bound : 2*(k+1) ≤ m) :
    (2*m-2*k:Int)*(2*m-2*k-1:Int)*after m (k+1) =
      -4*(m-2*k:Int)*(m-2*k-1:Int)*after m k := by
  let j := 2*m-2*(k+1)
  have hj : (j:Int)=2*(m:Int)-2*k-2 := by dsimp [j]; omega
  have ne : 2*m-2*k=(j+1)+1 := by dsimp [j]; omega
  unfold after
  rw [ne,Int.pow_succ]
  change _ * _ * (_ * _ * C j m) = _
  have one := down j m
  have two := down (j+1) m
  simp only [Int.natCast_succ] at two
  rw [show (j:Int)+1+1=j+2 by omega] at two
  calc
    _ = ((-1:Int)^m*((-4:Int)^k*(-4)))*((j:Int)+2)*(((j:Int)+1)*C j m) := by grind
    _ = ((-1:Int)^m*((-4:Int)^k*(-4)))*((j:Int)+1-m)*(((j:Int)+2)*C (j+1) m) := by rw [←one]; grind
    _ = _ := by rw [←two]; grind

private theorem bezout (a b : Nat) : ∃ x y : Int, x*a+y*b = Nat.gcd a b := by
  induction a,b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 m n h ih =>
    obtain ⟨u,v,e⟩ := ih
    have t := congrArg Int.ofNat (Nat.div_add_mod n m)
    change ((m*(n/m)+n%m:Nat):Int)=(n:Int) at t
    simp only [Int.natCast_add,Int.natCast_mul] at t
    refine ⟨v-u*(n/m:Nat),u,?_⟩
    rw [Nat.gcd_rec]; grind

private theorem cancel {p n : Nat} (pr : MO497120PrimeChoose.Prime p)
    (hn : 0 < n) (small : n < p) (d : Int) (h : (p:Int) ∣ n*d) : (p:Int) ∣ d := by
  have cop : Nat.gcd p n = 1 := by
    rcases pr.2 _ (Nat.gcd_dvd_left p n) with h | h
    · exact h
    · have e := Nat.gcd_dvd_right p n
      rw [h] at e
      have := Nat.le_of_dvd hn e
      omega
  obtain ⟨x,y,e⟩ := bezout p n
  rw [cop] at e
  obtain ⟨z,hz⟩ := h
  exact ⟨x*d+y*z, by grind⟩

theorem centralFactors (m k : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (bound : 2*k ≤ m) : ((2*m+1:Nat):Int) ∣ after m k-before m k := by
  induction k with
  | zero =>
    have h := MO497120PrimeChoose.signed_choose_sub_one (2*m+1) m pr (by omega)
    simp [after,before,C, MO497120PrimeChoose.choose] at * 
    exact h
  | succ k ih =>
    let p := 2*m+1
    have hp : (p:Int)=2*(m:Int)+1 := by simp [p]
    have a := stepAfter m k bound
    have b := stepBefore m k bound
    obtain ⟨z,hz⟩ := ih (by omega)
    change after m k-before m k = (p:Int)*z at hz
    let diff := after m (k+1)-before m (k+1)
    have eq : 4*((k:Int)+1)*(m-k:Int)*diff =
        (p:Int)*(2*(m-k:Int)*after m (k+1)+4*(m-2*k:Int)*(m-2*k-1:Int)*z) := by
      dsimp [diff]
      calc
        _ = (p:Int)*(2*(m-k:Int)*after m (k+1)) -
          ((2*m-2*k:Int)*(2*m-2*k-1:Int)*after m (k+1)) -
          4*(((k:Int)+1)*(m-k:Int)*before m (k+1)) := by rw [hp]; grind only
        _ = (p:Int)*(2*(m-k:Int)*after m (k+1)) +
          4*(m-2*k:Int)*(m-2*k-1:Int)*(after m k-before m k) := by rw [a,b]; grind only
        _ = _ := by rw [hz]; grind only
    have pbig : 4 < p := by dsimp [p]; omega
    apply cancel pr (n:=k+1) (by omega) (by dsimp [p] at *; omega)
    apply cancel pr (n:=m-k) (by omega) (by dsimp [p] at *; omega)
    apply cancel pr (n:=4) (by decide) pbig
    refine ⟨2*(m-k:Int)*after m (k+1)+4*(m-2*k:Int)*(m-2*k-1:Int)*z, ?_⟩
    have mk : ((m-k:Nat):Int)=(m-k:Int) := by omega
    simp only [Int.natCast_succ, mk]
    change (4:Int)*(_*(_*diff))=_
    grind

variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def partialSum (g : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partialSum g n + g n

-- Binomial expansion of the ordinary coefficient [X^m] of the source
-- and target quadratics to the mth power.
def expanded (f : Nat → Nat → Int) (m : Nat) (a b : R) :=
  partialSum (fun k => (C m k : R) * (f m k : R) * a^(m-2*k) * b^k) (m/2+1)

theorem quotientHasse (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (a b : R) :
    expanded after m a b = expanded before m a b := by
  unfold expanded
  have pref (n : Nat) (bound : n ≤ m/2+1) :
       partialSum (fun k => (C m k : R) * (after m k : R) * a^(m-2*k) * b^k) n =
       partialSum (fun k => (C m k : R) * (before m k : R) * a^(m-2*k) * b^k) n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨w, hw⟩ := centralFactors m k pr (by omega)
      have he := congrArg (fun z : Int => (z : R)) hw
      change ((after m k - before m k : Int):R) = ((((2*m+1:Nat):Int)*w:Int):R) at he
      rw [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, hp] at he
      have e : (after m k:R) = (before m k:R) := by grind
      simp only [partialSum, ih (by omega),e]
  exact pref _ (by omega)

end MO497120QuotientHasse

namespace MO497120OrdinaryQuotient
open MO497120QuotientHasse (partialSum expanded before after)
open MO497120BinomialODE (C)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
def row (n : Nat) (f : Nat → R) := partialSum (fun k => (C n k:R)*f k) (n+1)

theorem addSum (n : Nat) (f g : Nat → R) :
    partialSum (fun k => f k + g k) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => simp only [partialSum,ih]; grind

theorem congrSum (n : Nat) (f g : Nat → R) (h : ∀ k, k < n → f k=g k) :
    partialSum f n=partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSum,partialSum,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem splitHead (n : Nat) (f : Nat → R) :
    partialSum f (n+1) = f 0 + partialSum (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => change partialSum f (n+1)+f (n+1)=_; rw [ih,partialSum]; grind

theorem outside (n k : Nat) (h : n < k) : C n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [MO497120BinomialODE.pascal,ih k (by omega),ih (k+1) (by omega)]; decide

theorem c0 (n : Nat) : C n 0=1 := by cases n <;> rfl
theorem diag (n : Nat) : C n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MO497120BinomialODE.pascal,ih,outside n (n+1) (by omega)]; decide

theorem row_succ (n : Nat) (f : Nat → R) :
    row (n+1) f = row n f + row n (fun k => f (k+1)) := by
  unfold row
  rw [splitHead (n+1)]
  simp only [MO497120BinomialODE.pascal, Lean.Grind.Ring.intCast_add, c0,
    Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.one_mul,
    Lean.Grind.Semiring.right_distrib, addSum]
  have h := splitHead n (fun k => (C n k:R)*f k)
  simp only [c0,Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.one_mul] at h
  rw [h]
  simp only [partialSum,outside n (n+1) (by omega),Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul, Lean.Grind.AddCommMonoid.add_zero]
  grind

theorem scale (n : Nat) (c : R) (f : Nat → R) :
    partialSum (fun k => c*f k) n = c*partialSum f n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => simp [partialSum,ih]; grind

theorem row_eq (n : Nat) (f g : Nat → R) (h : ∀ k, k ≤ n → f k=g k) :
    row n f = row n g :=
  congrSum (n+1) _ _ (fun k hk => by rw [h k (by omega)])

theorem row_linear (n : Nat) (s t:R) (f g : Nat → R) :
    row n (fun k => s*f k+t*g k) = s*row n f+t*row n g := by
  unfold row
  have e := congrSum (n+1) (fun k => (C n k:R)*(s*f k+t*g k))
    (fun k => s*((C n k:R)*f k)+t*((C n k:R)*g k)) (fun k _ => by grind)
  rw [e,addSum,scale,scale]

-- Coefficients are tested by f; i records the current power of X.
def lin (a : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => a*lin a f n i + lin a f n (i+1)

def poly (a b : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => b*poly a b f n i + a*poly a b f n (i+1) + poly a b f n (i+2)

def weight (m : Nat) (i : Nat) : R := if i=m then 1 else 0
def central (m : Nat) (a b : R) := poly a b (weight m) m 0

theorem lin_sum (n : Nat) (a : R) (f : Nat → R) (i : Nat) :
    lin a f n i = row n (fun j => a^(n-j)*f (i+j)) := by
  induction n generalizing i with
  | zero =>
    simp [lin,row,partialSum,c0,Lean.Grind.Ring.intCast_one]; grind
  | succ n ih =>
    rw [lin, ih, ih, row_succ]
    have h := row_eq n (fun j => a^(n+1-j)*f (i+j)) (fun j => a*(a^(n-j)*f (i+j)) + 0*(a^(n-j)*f (i+j))) (by
      intro j hj; rw [show n+1-j=n-j+1 by omega,Lean.Grind.Semiring.pow_succ];grind)
    rw [h,row_linear]
    have g := row_eq n (fun j => a^(n+1-(j+1))*f (i+(j+1))) (fun j => a^(n-j)*f ((i+1)+j)) (by intro j _; rw [Nat.succ_sub_succ_eq_sub, show i+(j+1)=i+1+j by omega]); rw [g]
    grind

theorem atom (n j : Nat) (w : Nat → R) :
    partialSum (fun k => if k=j then w k else 0) n = if j < n then w j else 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,ih]; split <;> split <;> split <;> (try omega) <;> grind

theorem lin_pick (n m i : Nat) (a : R) (hi : i ≤ m) :
    lin a (weight m) n i = (C n (m-i) : R)*a^(n-(m-i)) := by
  rw [lin_sum]; unfold row
  have h := congrSum (n+1) (fun k => (C n k:R)*(a^(n-k)*weight (R:=R) m (i+k)))
    (fun k => if k=m-i then (C n k:R)*a^(n-k) else 0) (by
      intro k _; unfold weight; split <;> split <;> (try omega) <;> grind)
  rw [h,atom]; split
  · rfl
  · next hh => rw [outside n (m-i) (by omega),Lean.Grind.Ring.intCast_zero]; grind

theorem row_zero (n : Nat) (f : Nat → R) : row 0 f = f 0 := by
  simp [row,partialSum,c0,Lean.Grind.Ring.intCast_one];grind

theorem spread (a b s : R) (f : Nat → R) (base : Nat → Nat → R)
    (zero : ∀ i, base 0 i=f i)
    (step : ∀ n i, base (n+1) i=s*base n i+a*base n (i+1)+base n (i+2))
    (n i : Nat) :
    poly a (s+b) f n i = row n (fun k => b^k * base (n-k) i) := by
  induction n generalizing i with
  | zero => rw [row_zero 0];simp [poly,zero];grind
  | succ n ih =>
    rw [poly,ih,ih,ih,row_succ]
    have h := row_eq n (fun k => b^k * base (n+1-k) i)
      (fun k => s*(b^k*base (n-k) i)+1*(a*(b^k*base (n-k) (i+1))+1*(b^k*base (n-k) (i+2)))) (by
        intro k hk; rw [show n+1-k=n-k+1 by omega,step];grind)
    rw [h,row_linear,row_linear]
    have g := row_eq n (fun k => b^(k+1)*base (n+1-(k+1)) i)
      (fun k => b*(b^k*base (n-k) i)+0*(b^k*base (n-k) i)) (by
        intro k _;rw [Lean.Grind.Semiring.pow_succ]; simp;grind)
    rw [g,row_linear];grind

theorem trim (n j : Nat) (f : Nat → R) (hjn : j ≤ n) (hz : ∀ i, j ≤ i → i < n → f i=0) :
    partialSum f n = partialSum f j := by
  induction n with
  | zero => rw [show j=0 by omega]
  | succ n ih =>
    by_cases e:j=n+1
    · rw [e]
    · rw [partialSum, hz n (by omega) (by omega),ih (by omega) (by intro i h₁ h₂;exact hz i h₁ (by omega))];grind

theorem source (m : Nat) (a b : R) : central m a b = expanded before m a b := by
  let f := weight (R:=R) m
  have e := spread a b 0 f (fun n i => lin a f n (i+n))
    (by intro i; simp [lin])
    (by intro n i; rw [lin]; rw [show i+(n+1)=(i+1)+n by omega,
                                    show (i+1+n)+1=(i+2)+n by omega];grind) m 0
  rw [show (0:R)+b=b by grind] at e
  rw [central,e]; unfold row expanded
  rw [trim (m+1) (m/2+1) _ (by omega) (by
    intro k hk hm
    simp only [Nat.zero_add]; dsimp [f]; rw [lin_pick _ _ _ _ (by omega),
      show m-(m-k)=k by omega, outside (m-k) k (by omega),Lean.Grind.Ring.intCast_zero]; grind)]
  apply congrSum
  intro k hk
  simp only [Nat.zero_add]; dsimp [f]
  rw [lin_pick _ _ _ _ (by omega),show m-(m-k)=k by omega,show m-k-k=m-2*k by omega]
  unfold before;grind

private theorem neg_even (a : R) (n : Nat) : (-1:R)^(2*n)=1 := by
  induction n with
  | zero => simp [Lean.Grind.Semiring.pow_zero]
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega, Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ,ih];grind

private theorem minus_power (a : R) (n : Nat) : (-a)^n=(-1:R)^n*a^n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,ih];grind

theorem target (m : Nat) (a b : R) :
    central m (-2*a) (a^2-4*b) = expanded after m a b := by
  let f := weight (R:=R) m
  have e := spread (-2*a) (-4*b) (a^2) f (fun n i => lin (-a) f (2*n) i)
    (by intro i; simp [lin])
    (by intro n i; rw [show 2*(n+1)=2*n+1+1 by omega];simp only [lin];grind) m 0
  rw [show a^2+-4*b=a^2-4*b by grind] at e
  rw [central,e]; unfold row expanded
  rw [trim (m+1) (m/2+1) _ (by omega) (by
    intro k hk hm
    dsimp [f];rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero,outside (2*(m-k)) m (by omega),Lean.Grind.Ring.intCast_zero]; grind)]
  apply congrSum
  intro k hk
  dsimp [f];rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero,show 2*(m-k)-m=m-2*k by omega,
    show 2*(m-k)=2*m-2*k by omega,minus_power]
  have e1 : (-1:R)^m=(-1:R)^(m-2*k) := by
    calc
      _ = (-1:R)^((m-2*k)+2*k) := by congr 1; omega
      _ = _ := by rw [Lean.Grind.Semiring.pow_add,neg_even a];grind
  unfold after
  simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_one]
  rw [e1,Lean.Grind.CommSemiring.mul_pow];grind

theorem ordinary_quotient (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (a b : R) :
    central m (-2*a) (a^2-4*b) = central m a b := by
  rw [target,source,MO497120QuotientHasse.quotientHasse m pr hp]

end MO497120OrdinaryQuotient

namespace MO497120HasseTranslation
open MO497120PrimeChoose (choose Prime choose_weight)

theorem translated_tail (p k : Nat) (hp : MO497120PrimeChoose.Prime p) (lo : p ≤ k) (hi : k+1 < 2*p) :
    p ∣ choose k (p-1) := by
  have hd := Nat.gcd_dvd_left p (k+1)
  have he := Nat.gcd_dvd_right p (k+1)
  have hc : p.Coprime (k+1) := by
    rcases hp.2 _ hd with h | h
    · exact h
    · rw [h] at he
      obtain ⟨u, hu⟩ := he
      have hp2 := hp.1
      cases u with
      | zero => simp_all
      | succ u => cases u with
        | zero => simp_all; omega
        | succ u => simp [Nat.mul_succ] at hu; omega
  apply hc.dvd_of_dvd_mul_left
  have h := choose_weight k (p-1)
  have e : p-1+1=p := by omega
  rw [e] at h
  exact ⟨_,h.symm⟩

variable {R : Type} [Lean.Grind.CommRing R]
def scalar : Nat → R
  | 0 => 0
  | n+1 => scalar n + 1

theorem scalar_add (a b : Nat) : scalar (R:=R) (a+b) = scalar a + scalar b := by
  induction b with
  | zero => simp [scalar]; grind
  | succ b ih => change scalar (a+b)+1 = scalar a+(scalar b+1); rw [ih]; grind

theorem scalar_mul (a b : Nat) : scalar (R:=R) (a*b) = scalar a * scalar b := by
  induction b with
  | zero => simp [scalar]; grind
  | succ b ih => rw [Nat.mul_succ,scalar_add,ih]; change _ = scalar a*(scalar b+1); grind

-- Contribution of the higher monomials after X ↦ X+r. The unshifted
-- coefficient at degree p−1 is unchanged by its own monomial.
def tail (p : Nat) (r : R) (a : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => tail p r a n + a (p+n) * (scalar (R:=R) (choose (p+n) (p-1))) * r^(n+1)

theorem tail_zero (p : Nat) (hp : MO497120PrimeChoose.Prime p) (char : scalar (R:=R) p=0) (r : R) (a : Nat → R)
    (n : Nat) (bound : p+n < 2*p) : tail p r a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u, hu⟩ := translated_tail p (p+n) hp (by omega) (by omega)
    have hz : (scalar (R:=R) (choose (p+n) (p-1))) = 0 := by rw [hu,scalar_mul,char]; grind
    rw [tail,ih (by omega),hz]; grind

end MO497120HasseTranslation

namespace MO497120IntegralLoop
-- Integral basis coordinates 1,J,J²,J³, with H_{-39}(J)=0.
structure K where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq
def k (x : Int) : K := ⟨x,0,0,0⟩
def add (x y : K) : K := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sm (s : Int) (x : K) : K := ⟨s*x.a,s*x.b,s*x.c,s*x.d⟩
def timesJ (x : K) : K :=
  ⟨-20919104368024767633*x.d,x.a-109873509788637459*x.d,
    x.b+429878960946*x.d,x.c-331531596*x.d⟩
def mul (x y : K) : K :=
  add (sm x.a y) (timesJ (add (sm x.b y) (timesJ (add (sm x.c y) (timesJ (sm x.d y))))))
structure L where
  u : K
  v : K
deriving DecidableEq
def liftK (x : K) : L := ⟨x,k 0⟩
def plus (x y : L) : L := ⟨add x.u y.u,add x.v y.v⟩
def sc (s : Int) (x : L) : L := ⟨sm s x.u,sm s x.v⟩
def D : Int := 8798138791654725594473421393
def a : K := ⟨-1780402206175318760577125989164272394934072643872476875508506737532297902117306799199422295493473096013485197571,21032314807465222249224861033859894406940997826468292463835714437245262210427144507845316322489135767819136,48758008998684369150583435463649588935307464974112871246102862369226396553752877669038717114987634180864,147068199390672320923562529912225622710878575132655054748290890870524968867844119552334102966336⟩
def b : K := ⟨-91877354602323975244817065872649944070594087349038760837476633431013139975692065220708939329660799859368537507741424201023928424802294338412616445900378581630371979586,1085369046932592923689396980060009332950906881886700017882468078165563303414425692324401173001344306991940917150670818660939860850155178534625708753728526999301376,2516148804431608884450235433238928241602846365091239965692519504228489848801744945469114788482176103191968089746564798768189522120992626487274058508491332698624,7589429545343709956740986415105976621532158152196006594174284284702824771852331035866291342954640973563092227032250908111395529340491354308847874696576⟩
def h0 : K := ⟨20244769939575794039849362734659879234710768101818018478,-1138889763925944305379973552900569671649373666412880,471224542144692627785409049327117422832339509504,1421361155675356952153643299816403095664⟩
def h1 : K := ⟨6596075069726556532914545463,9617412716577664005672,49760379247808654208,150091743816⟩
def r0 : L := ⟨⟨0,0,0,0⟩,⟨8798138791654725594473421393,0,0,0⟩⟩
def r1 : L := ⟨⟨38271652857744178283984249356534126869857185880248214466,4299674552011788882566672481332157646277145594448464,410772479524151601142842006145522788473221813104,1238970810440469398602071493130935077360⟩,⟨45374898921374293900905579219,-525441688314490615007592,172444912668572216904,520149007336⟩⟩
def r2 : L := ⟨⟨-69120589814862968752662267710089219704691982383756882470,23401973625669238270051074847131740906403480755469936,274693495298925843579812841565472688106027485888,828340029471745663816558902591423555072⟩,⟨-90919113931390301120137979853,-830822533902507883649976,-257976698955964275168,-778125807872⟩⟩
def r3 : L := ⟨⟨-140214784009447153319218808198573550629846929575637140822,-54772639638782901708340392025107007754036663308897968,-886384425491072565797558229528145729505473573632,-2673108466310271300143704490088415121904⟩,⟨-88144375576621219127743310469,1808403577482566920023000,-228599450887899208320,-689540569480⟩⟩
def s : L := ⟨⟨-62499392179638847826327131581092362182582473991945991890,6364234266406621701049154601723115773262003300815600,-804499878643118131438903779271130428850580635904,-2426669453104671423178533811221293954256⟩,⟨-78127339154611549623504643071,-696324235499732884746744,-237807401058374491008,-717290789656⟩⟩
def prod (x y : L) : L :=
  let vv := mul x.v y.v
  ⟨add (mul x.u y.u) (sm (-1) (mul h0 vv)),
   add (add (mul x.u y.v) (mul x.v y.u)) (sm (-1) (mul h1 vv))⟩
def sq (x : L) := prod x x
def cube (x : L) := prod (sq x) x
abbrev Model := L × L
def start : Model := (liftK a,liftK b)
def step (m : Model) (r : L) : Model :=
  (plus (sc (-4) m.1) (sc (-15) (sq r)),
   plus (sc (-22) (cube r)) (sc (-8) (prod m.1 r)))
def onKernel (m : Model) (r : L) :=
  plus (cube r) (plus (prod m.1 r) m.2) = liftK (k 0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def J : K := ⟨0,1,0,0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem canon : mul a (add (k 1728) (sm (-1) J)) = sm (3*D^4) J ∧
    mul b (add (k 1728) (sm (-1) J)) = sm (2*D^6) J := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem chain : onKernel start r0 ∧ onKernel (step start r0) r1 ∧
    onKernel (step (step start r0) r1) r2 ∧
    onKernel (step (step (step start r0) r1) r2) r3 := by unfold onKernel; decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def endpoint := step (step (step (step start r0) r1) r2) r3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem closure : sc (D^8) endpoint.1 = prod (sq (sq s)) start.1 ∧
    sc (D^12) endpoint.2 = prod (sq (cube s)) start.2 ∧
    plus (sq s) (liftK (k (16*D^4))) = sc (5*D^2) s := by decide +kernel

variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def ek (j : R) (v : K) : R := v.a + j*(v.b+j*(v.c+j*v.d))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def el (j z : R) (v : L) := ek j v.u + z*ek j v.v
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def H (j : R) := j^4+331531596*j^3-429878960946*j^2+109873509788637459*j+20919104368024767633
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_k (j : R) (n : Int) : ek j (k n) = n := by simp only [ek,k,Lean.Grind.Ring.intCast_zero]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_add (j : R) (v w : K) : ek j (add v w)=ek j v+ek j w := by simp only [ek,add,Lean.Grind.Ring.intCast_add]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_sm (j : R) (n : Int) (v : K) : ek j (sm n v)=n*ek j v := by simp only [ek,sm,Lean.Grind.Ring.intCast_mul]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_times (j : R) (h : H j = 0) (v : K) : ek j (timesJ v)=j*ek j v := by
  unfold H at h
  simp only [ek,timesJ,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_neg]
  grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_mul (j : R) (h : H j = 0) (v w : K) : ek j (mul v w)=ek j v*ek j w := by
  simp only [mul,ek_add,ek_sm,ek_times j h]
  unfold ek; grind only
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_plus (j z : R) (v w : L) : el j z (plus v w)=el j z v+el j z w := by
  simp only [el,plus,ek_add]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_sc (j z : R) (n : Int) (v : L) : el j z (sc n v)=n*el j z v := by
  simp only [el,sc,ek_sm]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_k (j z : R) (n : Int) : el j z (liftK (k n))=n := by
  simp only [el,liftK,ek_k]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_prod (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0) (v w : L) :
    el j z (prod v w)=el j z v*el j z w := by
  simp only [el,prod,ek_add,ek_sm,ek_mul j hj]
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def advance (m : R × R) (r : R) : R × R :=
  (-4*m.1-15*r^2, -22*r^3-8*m.1*r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def evModel (j z : R) (m : Model) := (el j z m.1, el j z m.2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem step_eval (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (m : Model) (r : L) : evModel j z (step m r)=advance (evModel j z m) (el j z r) := by
  simp only [evModel,advance,step,el_plus,el_sc,cube,sq,el_prod j z hj hz]
  congr 1 <;> grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem kernel_eval (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (m : Model) (r : L) (ok : onKernel m r) :
    (el j z r)^3 + (el j z m.1)*(el j z r) + el j z m.2=0 := by
  have e := congrArg (el j z) ok
  unfold onKernel at ok
  change el j z (plus (cube r) (plus (prod m.1 r) m.2)) = el j z (liftK (k 0)) at e
  simp only [el_plus,el_k,cube,sq,el_prod j z hj hz] at e
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem specializes (j z u : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (unit : (D:R)*u=1) :
    let a := evModel j z start
    let s := el j z MO497120IntegralLoop.s*u^2
    let q := fun (r : L) => el j z r
    let b := advance a (q r0)
    let c := advance b (q r1)
    let d := advance c (q r2)
    (q r0)^3+a.1*q r0+a.2=0 ∧ (q r1)^3+b.1*q r1+b.2=0 ∧
    (q r2)^3+c.1*q r2+c.2=0 ∧ (q r3)^3+d.1*q r3+d.2=0 ∧
    advance d (q r3) = (s^4*a.1,s^6*a.2) ∧ s^2-5*s+16=0 := by
  dsimp only
  simp only [← step_eval j z hj hz]
  refine ⟨kernel_eval _ _ hj hz _ _ chain.1,kernel_eval _ _ hj hz _ _ chain.2.1,
    kernel_eval _ _ hj hz _ _ chain.2.2.1,kernel_eval _ _ hj hz _ _ chain.2.2.2,?_,?_⟩
  · have A := congrArg (el j z) closure.1
    have B := congrArg (el j z) closure.2.1
    simp only [el_sc,el_prod j z hj hz,sq,cube,Lean.Grind.Ring.intCast_pow] at A B
    change evModel j z endpoint = _
    unfold evModel
    congr 1 <;> grind
  · have e := congrArg (el j z) closure.2.2
    simp only [el_sc,el_prod j z hj hz,sq,el_plus,el_k,Lean.Grind.Ring.intCast_pow,
      Lean.Grind.Ring.intCast_mul] at e
    grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem canonical_start (j z : R) (hj : H j=0) :
    (evModel j z start).1*(1728-j)=3*(D:R)^4*j ∧
    (evModel j z start).2*(1728-j)=2*(D:R)^6*j := by
  have A := congrArg (ek j) canon.1
  have B := congrArg (ek j) canon.2
  have v : ek j J=j := by simp only [ek,J,Lean.Grind.Ring.intCast_zero,Lean.Grind.Ring.intCast_one]; grind
  simp only [ek_mul j hj,ek_add,ek_sm,ek_k,v,Lean.Grind.Ring.intCast_pow,
    Lean.Grind.Ring.intCast_mul] at A B
  simp only [evModel,start,el,liftK,ek_k]
  constructor <;> grind

end MO497120IntegralLoop

namespace MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]

-- Coefficient k of (1+a*z²+b*z³)^n. For the short cubic raised to n
-- this indexes the deficit from its leading degree 3n.
def atDegree (a b : R) : Nat → Nat → R
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => atDegree a b n 0
  | n+1,1 => atDegree a b n 1
  | n+1,2 => atDegree a b n 2 + a*atDegree a b n 0
  | n+1,k+3 => atDegree a b n (k+3) + a*atDegree a b n (k+1) + b*atDegree a b n k

theorem scaled (a b s : R) (n k : Nat) :
    atDegree (s^4*a) (s^6*b) n k = (s^2)^k * atDegree a b n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [atDegree,Lean.Grind.Semiring.pow_zero] <;> grind
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      cases k with
      | zero => exact ih 1
      | succ k =>
        cases k with
        | zero => simp only [atDegree,ih,Lean.Grind.Semiring.pow_zero]; grind
        | succ k =>
          simp only [atDegree]
          rw [ih (k+3), ih (k+1), ih k]
          simp only [Lean.Grind.Semiring.pow_succ]
          grind only

theorem closedLoop (a b s : R) (m : Nat)
    (preserved : atDegree (s^4*a) (s^6*b) m m = atDegree a b m m)
    (inverse : ∃ v : R, ((s^2)^m-1)*v=1) : atDegree a b m m=0 := by
  obtain ⟨v,hv⟩ := inverse
  rw [scaled] at preserved
  have hz : ((s^2)^m-1)*atDegree a b m m=0 := by grind
  calc
    _ = (((s^2)^m-1)*v)*atDegree a b m m := by rw [hv]; grind
    _ = v*(((s^2)^m-1)*atDegree a b m m) := by grind
    _ = 0 := by rw [hz]; grind

-- In the inert case the other root of X²−5X+16 is 5−s.
-- Cancellation works over an algebra as soon as −39 is a unit.
theorem closedInertLoop (a b s u : R) (m : Nat)
    (root : s^2-5*s+16=0) (unit : (-39)*u=1)
    (conjugate : s*(s^2)^m=5-s)
    (preserved : atDegree (s^4*a) (s^6*b) m m = atDegree a b m m) :
    atDegree a b m m=0 := by
  apply closedLoop a b s m preserved
  refine ⟨s*((5-2*s)*u), ?_⟩
  calc
    _ = (s*(s^2)^m - s)*((5-2*s)*u) := by grind only
    _ = (5-2*s)^2*u := by rw [conjugate]; grind only
    _ = 1 := by grind

end MO497120ShortScaling

namespace MO497120IntegralVanishing
open MO497120IntegralLoop
open MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem denominator_factors : D = 3^11*7^8*13*17^2*19^4*23^2*29*31*37 := by decide +kernel

-- The only coefficient-transport premise concerns a single normalized quotient.
theorem vanishing (j u v : R) (m : Nat) (hj : H j=0) (unit : (D:R)*u=1)
    (disc : (-39:R)*v=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0)
    (inert : ∀ t : R, t^2-5*t+16=0 → t*(t^2)^m=5-t)
    (transport : ∀ (a : R × R) (r : R), r^3+a.1*r+a.2=0 →
      atDegree (advance a r).1 (advance a r).2 m m=atDegree a.1 a.2 m m) :
    atDegree (ek j a) (ek j b) m m=0 := by
  obtain ⟨z,hz⟩ := quad (ek j h1) (ek j h0)
  obtain ⟨k0,k1,k2,k3,hend,hs⟩ := specializes j z u hj hz unit
  let M := evModel j z start
  let root := fun (r : L) => el j z r
  let M1 := advance M (root r0)
  let M2 := advance M1 (root r1)
  let M3 := advance M2 (root r2)
  let M4 := advance M3 (root r3)
  let t := el j z s*u^2
  have preserved : atDegree M4.1 M4.2 m m = atDegree M.1 M.2 m m :=
    (transport M3 _ k3).trans ((transport M2 _ k2).trans
      ((transport M1 _ k1).trans (transport M _ k0)))
  change M4=(t^4*M.1,t^6*M.2) at hend
  rw [hend] at preserved
  have out := closedInertLoop M.1 M.2 t v m hs disc (inert _ hs) preserved
  have M_eq : M=(ek j a,ek j b) := by
    simp only [M,evModel,start,el,liftK,ek_k]
    congr 1 <;> grind
  simpa only [M_eq] using out

end MO497120IntegralVanishing

namespace MO497120ShortTransport
open MO497120OrdinaryQuotient MO497120ShortScaling MO497120IntegralLoop
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

-- Test the coefficients of X^i (X^3+aX+b)^n against f.
def cubic (a b : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => b*cubic a b f n i+a*cubic a b f n (i+1)+cubic a b f n (i+3)

theorem supported (a b : R) (f g : Nat → R) (n i : Nat)
    (h : ∀ j, i ≤ j → j ≤ i+3*n → f j=g j) : cubic a b f n i=cubic a b g n i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    simp only [cubic]
    rw [ih i (by intro j lo hi; exact h j lo (by omega)),
        ih (i+1) (by intro j lo hi; exact h j (by omega) (by omega)),
        ih (i+3) (by intro j lo hi; exact h j (by omega) (by omega))]

private theorem lin_quad (q d r : R) (g : Nat → R) (n i : Nat) :
    lin r (fun j => d*g (j+1)+q*g (j+2)+g (j+3)) n i =
      d*lin r g n (i+1)+q*lin r g n (i+2)+lin r g n (i+3) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [lin, ih]; grind only

-- Shift X by the chosen two-torsion root. The resulting cubic is
-- X (X²+3rX+3r²+a), so n powers supply the additional index n.
theorem shifted (a b r : R) (root : r^3+a*r+b=0) (f : Nat → R) (n i : Nat) :
    cubic a b (fun j => lin r f j 0) n i =
      lin r (fun j => poly (3*r) (3*r^2+a) f n (j+n)) i 0 := by
  induction n generalizing i with
  | zero => simp [cubic,poly]
  | succ n ih =>
    let g := fun j => poly (3*r) (3*r^2+a) f n (j+n)
    have hfun : (fun j => poly (3*r) (3*r^2+a) f (n+1) (j+(n+1))) =
        (fun j => (3*r^2+a)*g (j+1)+(3*r)*g (j+2)+g (j+3)) := by
      funext j
      simp only [poly,g]
      rw [show j+(n+1)=j+1+n by omega, show j+1+n+1=j+2+n by omega,
          show j+1+n+2=j+3+n by omega]
    simp only [cubic,ih,hfun,lin_quad]
    change b*lin r g i 0+a*lin r g (i+1) 0+lin r g (i+3) 0=_
    simp only [lin]
    grind only

private theorem test_shift (r : R) (m i : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (hi : i ≤ 3*m) :
    lin r (weight (2*m)) i 0 = weight (2*m) i := by
  rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero]
  unfold weight
  split
  · next e => subst i; simp [diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]; grind
  · next ne =>
      by_cases small : i < 2*m
      · rw [outside _ _ small,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨k,hk⟩ := MO497120HasseTranslation.translated_tail (2*m+1) i pr (by omega) (by omega)
        have eq : 2*m+1-1=2*m := by omega
        rw [eq] at hk
        simp only [MO497120BinomialODE.C,hk,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]
        grind

-- A test above the largest reachable exponent is zero.
private theorem above (a b : R) (n i t : Nat) (h : i+3*n < t) :
    cubic a b (weight t) n i=0 := by
  induction n generalizing i with
  | zero => simp [cubic,weight,show i≠t by omega]
  | succ n ih => simp only [cubic,ih i (by omega),ih (i+1) (by omega),ih (i+3) (by omega)];grind

-- Deficit k counts down from the top degree i+3n.
private theorem deficit (a b : R) (n k t i : Nat) (h : t+k=i+3*n) :
    cubic a b (weight t) n i=atDegree a b n k := by
  induction n generalizing k i with
  | zero =>
    simp only [cubic,weight,atDegree]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 0 (i+3) (by omega)];grind
    | succ k =>
      cases k with
      | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 1 (i+3) (by omega)];grind
      | succ k =>
        cases k with
        | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),ih 0 (i+1) (by omega),ih 2 (i+3) (by omega)];grind
        | succ k => rw [cubic,atDegree,ih k i (by omega),ih (k+1) (i+1) (by omega),ih (k+3) (i+3) (by omega)];grind

private theorem poly_offset (a b : R) (m n i : Nat) :
    poly a b (weight (2*m)) n (i+m) = poly a b (weight m) n i := by
  induction n generalizing i with
  | zero => simp only [poly,weight]; split <;> split <;> first | rfl | omega
  | succ n ih =>
    simp only [poly,ih,show i+m+1=i+1+m by omega,show i+m+2=i+2+m by omega]

theorem to_central (a b r : R) (m : Nat) (root : r^3+a*r+b=0)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree a b m m=central m (3*r) (3*r^2+a) := by
  rw [← deficit a b m m (2*m) 0 (by omega)]
  rw [supported a b (weight (2*m)) (fun i => lin r (weight (2*m)) i 0) m 0
    (by intro i _ hi; exact (test_shift r m i pr hp (by omega)).symm),shifted a b r root]
  exact poly_offset _ _ m m 0

theorem advance_preserves (a : R × R) (r : R) (m : Nat)
    (root : r^3+a.1*r+a.2=0) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree (advance a r).1 (advance a r).2 m m=atDegree a.1 a.2 m m := by
  have root' : (-2*r)^3+(advance a r).1*(-2*r)+(advance a r).2=0 := by
    simp only [advance]; grind only
  rw [to_central _ _ _ m root' pr hp,to_central _ _ _ m root pr hp]
  rw [show 3*(-2*r) = -2*(3*r) by grind only,
    show 3*(-2*r)^2+(advance a r).1=(3*r)^2-4*(3*r^2+a.1) by
      simp only [advance]; grind only]
  exact ordinary_quotient m pr hp _ _

theorem integral_vanishing (j u v : R) (m : Nat)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (hj : H j=0) (unit : (D:R)*u=1) (disc : (-39:R)*v=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0)
    (inert : ∀ t : R, t^2-5*t+16=0 → t*(t^2)^m=5-t) :
    atDegree (ek j MO497120IntegralLoop.a) (ek j MO497120IntegralLoop.b) m m=0 := by
  exact MO497120IntegralVanishing.vanishing j u v m hj unit disc quad inert
    (fun model r root => advance_preserves model r m root pr hp)

end MO497120ShortTransport

namespace MO497120PlaneShear
open MO497120OrdinaryQuotient
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev Test (R : Type) := Nat → Nat → Nat → R
inductive Expr (R : Type)
  | con (s : R) | x | y | z
  | add (P Q : Expr R) | mul (P Q : Expr R)
open Expr

def run : Expr R → Test R → Test R
  | con s,f => fun i j k => s*f i j k
  | x,f => fun i j k => f (i+1) j k
  | y,f => fun i j k => f i (j+1) k
  | z,f => fun i j k => f i j (k+1)
  | add p q,f => fun i j k => run p f i j k+run q f i j k
  | mul p q,f => run p (run q f)

def subX (r : R) : Expr R → Expr R
  | x => add x (mul (con r) y)
  | y => y | z => z | con s => con s
  | add p q => add (subX r p) (subX r q)
  | mul p q => mul (subX r p) (subX r q)

def mix (r : R) (f : Test R) : Nat → Test R
  | 0 => f
  | n+1 => fun i j k => mix r f n (i+1) j k + r*mix r f n i (j+1) k

def T (r : R) (f : Test R) : Test R := fun i j k => mix r f i 0 j k

private theorem mixed_add (r : R) (f g : Test R) (n i j k : Nat) :
    mix r (fun a b c => f a b c+g a b c) n i j k =
    mix r f n i j k+mix r g n i j k := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind only

private theorem mixed_scale (r s : R) (f : Test R) (n i j k : Nat) :
    mix r (fun a b c => s*f a b c) n i j k=s*mix r f n i j k := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind only

private theorem mixed_move (r : R) (f : Test R) (n i j k u v w : Nat) :
    mix r (fun a b c => f (u+a) (v+b) (w+c)) n i j k =
      mix r f n (u+i) (v+j) (w+k) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih,Nat.add_assoc]

theorem substitution (r : R) (e : Expr R) (f : Test R) :
    run e (T r f) = T r (run (subX r e) f) := by
  induction e generalizing f with
  | con s => funext i j k; exact (mixed_scale r s f i 0 j k).symm
  | x =>
    funext i j k
    simp only [T,subX,run,mixed_add,mixed_scale,mix]
    have ex := mixed_move r f i 0 j k 1 0 0
    have ey := mixed_move r f i 0 j k 0 1 0
    simp only [Nat.zero_add,Nat.one_add] at ex ey
    rw [ex,ey]
  | y =>
    funext i j k
    simpa [T,run,subX,Nat.one_add] using (mixed_move r f i 0 j k 0 1 0).symm
  | z =>
    funext i j k
    simpa [T,run,subX,Nat.one_add] using (mixed_move r f i 0 j k 0 0 1).symm
  | add e q he hq =>
    funext i j k
    simp only [subX,run,he,hq,T,mixed_add]
  | mul e q he hq => simp only [subX,run,he,hq]

def diag (d : Nat) : Test R := fun i j k => if i=d ∧ j=d ∧ k=d then 1 else 0

private theorem mix_off (r : R) (d n i j k : Nat) (h : n+i+j≠2*d ∨ k≠d) :
    mix r (diag d) n i j k=0 := by
  induction n generalizing i j with
  | zero => simp only [mix,diag]; split <;> first | rfl | omega
  | succ n ih =>
    simp only [mix,ih (i+1) j (by omega),ih i (j+1) (by omega)];grind

private theorem mix_on (r : R) (d n i j : Nat) (h : n+i+j=2*d) :
    mix r (diag d) n i j d=lin r (weight d) n i := by
  induction n generalizing i j with
  | zero =>
    by_cases eq : i=d
    · have ej : j=d := by omega
      simp [mix,diag,lin,weight,eq,ej]
    · simp [mix,diag,lin,weight,eq]
  | succ n ih =>
    simp only [mix,lin,ih (i+1) j (by omega),ih i (j+1) (by omega)];grind

theorem invariant_test (r : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) : T r (diag (p-1))=diag (p-1) := by
  funext i j k
  let d := p-1
  have pd := pr.1
  change mix r (diag d) i 0 j k=diag d i j k
  by_cases h : i+j=2*d ∧ k=d
  · obtain ⟨h,hk⟩:=h
    subst k
    rw [mix_on r d i 0 j (by omega),lin_pick _ _ _ _ (by omega),Nat.sub_zero]
    unfold diag
    by_cases e : i=d
    · have ej : j=d := by omega
      subst i; subst j
      simp [MO497120OrdinaryQuotient.diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]; grind
    · simp only [e,false_and,if_false]
      by_cases lt : i < d
      · rw [outside _ _ lt,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨u,hu⟩ := MO497120HasseTranslation.translated_tail p i pr
          (by dsimp [d] at *; omega) (by dsimp [d] at *; omega)
        change MO497120PrimeChoose.choose i d = p*u at hu
        simp only [MO497120BinomialODE.C,hu,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]; grind
  · rw [mix_off _ _ _ _ _ _ (by omega)]
    simp only [diag]; split <;> first | rfl | omega

def middle (d : Nat) (e : Expr R) := run e (diag d) 0 0 0

theorem shear_middle (r : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) (e : Expr R) :
    middle (p-1) (subX r e)=middle (p-1) e := by
  have h:=congrFun (congrFun (congrFun (substitution r e (diag (p-1))) 0) 0) 0
  rw [invariant_test r p pr hp] at h
  exact h.symm

end MO497120PlaneShear

namespace MO497120PlaneCoordinates
open MO497120PlaneShear MO497120PlaneShear.Expr
variable {R : Type} [Lean.Grind.CommRing R]

local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def swapXY : Expr R → Expr R
  | x => y | y => x | z => z | con s => con s
  | add p q => add (swapXY p) (swapXY q)
  | mul p q => mul (swapXY p) (swapXY q)
def swapXZ : Expr R → Expr R
  | x => z | y => y | z => x | con s => con s
  | add p q => add (swapXZ p) (swapXZ q)
  | mul p q => mul (swapXZ p) (swapXZ q)
def sx (s : R) : Expr R → Expr R
  | x => mul (con s) x | y => y | z => z | con a => con a
  | add p q => add (sx s p) (sx s q)
  | mul p q => mul (sx s p) (sx s q)
def xy (f : Test R) : Test R := fun i j k => f j i k
def xz (f : Test R) : Test R := fun i j k => f k j i
def sc (s : R) (f : Test R) : Test R := fun i j k => s^i*f i j k

theorem run_xy (e : Expr R) (f : Test R) : run e (xy f)=xy (run (swapXY e) f) := by
  induction e generalizing f with
  | con | x | y | z => rfl
  | add p q hp hq => funext i j k; simp only [run,swapXY,hp,hq,xy]
  | mul p q hp hq => simp only [run,swapXY,hp,hq]
theorem run_xz (e : Expr R) (f : Test R) : run e (xz f)=xz (run (swapXZ e) f) := by
  induction e generalizing f with
  | con | x | y | z => rfl
  | add p q hp hq => funext i j k; simp only [run,swapXZ,hp,hq,xz]
  | mul p q hp hq => simp only [run,swapXZ,hp,hq]
theorem run_sc (s : R) (e : Expr R) (f : Test R) : run e (sc s f)=sc s (run (sx s e) f) := by
  induction e generalizing f with
  | con | x | y | z => funext i j k; simp only [run,sc,sx,Lean.Grind.Semiring.pow_succ] <;> grind only
  | add p q hp hq => funext i j k; simp only [run,sx,hp,hq,sc]; grind only
  | mul p q hp hq => simp only [run,sx,hp,hq]
theorem run_scale (s : R) (e : Expr R) (f : Test R) :
    run e (fun i j k => s*f i j k) = fun i j k => s*run e f i j k := by
  induction e generalizing f with
  | con | x | y | z => funext i j k; simp only [run] <;> grind only
  | add p q hp hq => funext i j k; simp only [run,hp,hq];grind only
  | mul p q hp hq => simp only [run,hp,hq]

theorem middle_xy (d : Nat) (e : Expr R) : middle d (swapXY e)=middle d e := by
  have h : xy (diag (R:=R) d)=diag d := by funext i j k; simp [xy,diag]; split <;> split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_xy e (diag d)) 0) 0) 0
  rw [h] at eq; exact eq.symm
theorem middle_xz (d : Nat) (e : Expr R) : middle d (swapXZ e)=middle d e := by
  have h : xz (diag (R:=R) d)=diag d := by funext i j k; simp [xz,diag]; split <;> split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_xz e (diag d)) 0) 0) 0
  rw [h] at eq; exact eq.symm
theorem middle_sx (s : R) (d : Nat) (e : Expr R) : middle d (sx s e)=s^d*middle d e := by
  have h : sc s (diag d)=fun i j k => s^d*diag d i j k := by
    funext i j k; simp only [sc,diag]; split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_sc s e (diag d)) 0) 0) 0
  rw [h,run_scale] at eq
  change _=s^0*middle d (sx s e) at eq
  rw [Lean.Grind.Semiring.pow_zero] at eq
  grind [middle]

def sy (s : R) (e : Expr R) := swapXY (sx s (swapXY e))
def sz (s : R) (e : Expr R) := swapXZ (sx s (swapXZ e))
def shearYZ (s : R) (e : Expr R) := swapXZ (swapXY (subX s (swapXY (swapXZ e))))
def shearZY (s : R) (e : Expr R) := swapXZ (subX s (swapXZ e))
def shearZX (s : R) (e : Expr R) := swapXY (shearZY s (swapXY e))
-- Map (X,Y,W) to (Z, t(U−V), (1−t)Z−t(U+V)).
def chartMap (t : R) (e : Expr R) :=
  swapXY (swapXZ (shearYZ (-1) (sy t (sz (-2*t) (shearZY (-1) (shearZX (1-t) e))))))

theorem chart_covariance (t : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) (e : Expr R) :
    middle (p-1) (chartMap t e)=t^(p-1)*((-2*t)^(p-1)*middle (p-1) e) := by
  have hs (s : R) (a : Expr R) := shear_middle s p pr hp a
  simp only [chartMap,sy,sz,shearYZ,shearZX,shearZY,middle_xy,middle_xz,middle_sx,
    hs]

end MO497120PlaneCoordinates

namespace MO497120InertFiber
open MO497120PrimeChoose (Prime)
open MO497120OrdinaryQuotient
open MO497120QuotientHasse (partialSum)
open MO497120BinomialODE (C)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem lin_geometric (a b : R) (n i : Nat) :
    lin a (fun k => b^k) n i = (a+b)^n*b^i := by
  induction n generalizing i with
  | zero => simp [lin,Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => rw [lin,ih,ih]; simp only [Lean.Grind.Semiring.pow_succ]; grind

theorem cast_vanish (p : Nat) (hp : ((p:Int):R)=0) (n : Int) (h : (p:Int) ∣ n) :
    (n:R)=0 := by
  obtain ⟨d,hd⟩ := h
  rw [hd,Lean.Grind.Ring.intCast_mul,hp]; grind

theorem prime_row (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (f : Nat → R) :
    row p f = f 0+f p := by
  unfold row
  rw [partialSum,trim p 1 _ (by have := pr.1; omega) (by
    intro k hk hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have d := MO497120PrimeChoose.interior_dvd p j pr hl
    rw [cast_vanish p hp (C p (j+1)) (Int.ofNat_dvd.mpr d)]; grind)]
  simp only [partialSum, c0,diag,Lean.Grind.Ring.intCast_one]; grind

theorem freshman (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (a b : R) :
    (a+b)^p=a^p+b^p := by
  have e := lin_sum p a (fun k => b^k) 0
  rw [lin_geometric,prime_row p pr hp] at e
  simp only [Nat.zero_add,Nat.sub_zero,Nat.sub_self,Lean.Grind.Semiring.pow_zero] at e
  grind

theorem one_power (p : Nat) : (1:R)^p=1 := by
  induction p with
  | zero => exact Lean.Grind.Semiring.pow_zero _
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind

theorem inert_root_of_euler (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (eu' : (-39:R)^m = -1) (t : R) (root : t^2-5*t+16=0) :
    t*(t^2)^m=5-t := by
  let p := 2*m+1
  let s := 2*t-5
  have sq : s^2=(-39:R) := by dsimp [s]; grind
  have even (x : R) (n : Nat) : x^(2*n)=(x^2)^n := by
    induction n with
    | zero => simp [Lean.Grind.Semiring.pow_zero]
    | succ n ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,ih,Lean.Grind.Semiring.pow_succ (x^2) n]
  have sp : s^p = -s := by
    dsimp [p]; rw [Lean.Grind.Semiring.pow_succ,even,sq,eu']; grind
  have two : (2:R)^p=2 := by
    rw [show (2:R)=1+1 by grind,freshman p pr hp,one_power]
  have four : (4:R)^p=4 := by
    rw [show (4:R)=2+2 by grind,freshman p pr hp,two]
  have five : (5:R)^p=5 := by
    rw [show (5:R)=4+1 by grind,freshman p pr hp,four,one_power]
  have trace := freshman p pr hp s (5:R)
  rw [show s+5=2*t by dsimp [s]; grind,Lean.Grind.CommSemiring.mul_pow,two,sp,five] at trace
  have charOdd : (2:R)*((m:Int):R)+1=0 := by
    have hh := hp
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,
      Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,
      Lean.Grind.Ring.intCast_one] at hh
    grind
  have half : (2:R)*(-((m:Int):R))=1 := by grind
  have eq : 2*t^p=2*(5-t) := by dsimp [s] at trace; grind
  have cancel := congrArg (fun v : R => v*(-((m:Int):R))) eq
  have canon : t^p=5-t := by
    calc
      _ = (2*t^p)*(-((m:Int):R)) := by grind
      _ = (2*(5-t))*(-((m:Int):R)) := cancel
      _ = _ := by grind
  dsimp [p] at canon
  rw [Lean.Grind.Semiring.pow_succ,even] at canon
  grind

theorem inert_root (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (inert : ((2*m+1:Nat):Int) ∣ (-39:Int)^m+1) (t : R) (root : t^2-5*t+16=0) :
    t*(t^2)^m=5-t := by
  apply inert_root_of_euler m pr hp _ t root
  have eu := cast_vanish (R:=R) (2*m+1) hp _ inert
  simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_pow,
    Lean.Grind.Ring.intCast_one] at eu
  grind

end MO497120InertFiber

namespace MO497120PlaneCover
open MO497120PlaneShear MO497120OrdinaryQuotient
open MO497120BinomialODE (C)
open MO497120PlaneShear.Expr
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def cover (l M N : R) : Expr R :=
  add (add (add (mul (con l) (mul x (mul x x))) (mul (con M) (mul x (mul x z))))
    (add (mul (con N) (mul x (mul z z))) (mul z (mul z z)))) (mul (con (-1)) (mul z (mul y y)))

def power (P : Expr R) : Nat → Expr R
  | 0 => con 1
  | n+1 => mul P (power P n)

def binary (l M N : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => binary l M N f n i+N*binary l M N f n (i+1)+
      M*binary l M N f n (i+2)+l*binary l M N f n (i+3)

def coeff (l M N : R) (n d i j k : Nat) :=
  run (power (cover l M N) n) (diag d) i j k

theorem step (l M N : R) (n d i j k : Nat) :
    coeff l M N (n+1) d i j k =
    coeff l M N n d i j (k+3) + N*coeff l M N n d (i+1) j (k+2) +
    M*coeff l M N n d (i+2) j (k+1) + l*coeff l M N n d (i+3) j k -
    coeff l M N n d i (j+2) (k+1) := by
  simp only [coeff,power,cover,run]; grind only

private theorem off (l M N : R) (n d i j k : Nat) (h : d < j ∨ j+2*n < d) :
    coeff l M N n d i j k=0 := by
  induction n generalizing i j k with
  | zero => simp only [coeff,power,run,MO497120PlaneShear.diag]; split <;> grind
  | succ n ih =>
    rw [step, ih _ _ _ (by omega),ih _ _ _ (by omega),ih _ _ _ (by omega),
      ih _ _ _ (by omega),ih _ _ _ (by omega)]
    grind only

-- Choose v copies of -WY² and u copies of the binary cubic.
theorem extract (l M N : R) (n u v d i j k : Nat) (hn : n=u+v)
    (hy : j+2*v=d) (hh : i+j+k+3*n=3*d) :
    coeff l M N n d i j k =
      (C n v:R)*(-1:R)^v * binary l M N (weight d) u i := by
  induction n generalizing u v i j k with
  | zero =>
    have hu : u=0 := by omega
    have hv : v=0 := by omega
    subst u; subst v
    simp only [coeff,power,run,MO497120PlaneShear.diag,binary,weight,Lean.Grind.Semiring.pow_zero,
      c0,Lean.Grind.Ring.intCast_one]
    split <;> split <;> grind
  | succ n ih =>
    rw [step]
    cases v with
    | zero =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
      rw [ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        off _ _ _ _ _ _ _ _ (by omega)]
      simp only [binary,c0,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero];grind
    | succ v =>
      rw [ih u v i (j+2) (k+1) (by omega) (by omega) (by omega)]
      cases u with
      | zero =>
        have e : n=v := by omega
        subst n
        rw [off _ _ _ _ _ _ _ _ (by omega),off _ _ _ _ _ _ _ _ (by omega),
          off _ _ _ _ _ _ _ _ (by omega),off _ _ _ _ _ _ _ _ (by omega)]
        simp only [MO497120OrdinaryQuotient.diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_succ];grind
      | succ u =>
        rw [ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega)]
        simp only [binary,MO497120BinomialODE.pascal,Lean.Grind.Ring.intCast_add,
          Lean.Grind.Semiring.pow_succ]
        grind only

theorem middle_cover (l M N : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    middle (2*m) (power (cover l M N) (2*m)) = binary l M N (weight (2*m)) m 0 := by
  have e := extract l M N (2*m) m m (2*m) 0 0 0 (by omega) (by omega) (by omega)
  have h := MO497120PrimeChoose.signed_choose_sub_one (2*m+1) m pr (by omega)
  have hz := MO497120InertFiber.cast_vanish _ hp _ h
  simp only [Nat.add_sub_cancel,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] at hz
  change coeff l M N (2*m) (2*m) 0 0 0 = _
  rw [e]; unfold C; grind

end MO497120PlaneCover

namespace MO497120CubicTransport
variable {R : Type} [Lean.Grind.CommRing R]
def F (t u v : R) := u*v-t*(u+v+1)*(u*v+u+v)
def l (t : R) := -4*t*(1-t)
def m (t : R) := 1+6*t-3*t^2
def n (t : R) := -2-2*t
def a (t : R) := 81*l t*n t-27*(m t)^2
def b (t : R) := 27*(2*(m t)^3-9*m t*l t*n t+27*(l t)^2)

theorem symmetric (t u v : R) :
    F t u v = u*v*(1-t*(u+v+1))-t*(u+v)*(u+v+1) := by grind [F]

theorem sum_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1) :
    t*x*(u+v)=(1-t)*x-1 := by grind

theorem product_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1)
    (on_curve : F t u v = 0) : u*v=(x-1)*(u+v) := by
  rw [symmetric] at on_curve
  calc u*v = (u*v*(1-t*(u+v+1)))*x := by grind
       _ = _ := by rw [show u*v*(1-t*(u+v+1))=t*(u+v)*(u+v+1) by grind]; grind

theorem quadratic_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1)
    (on_curve : F t u v=0) :
    (t*x*(u-v))^2 = ((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1) := by
  have hs := sum_chart t u v x unit
  have hp := product_chart t u v x unit on_curve
  calc
    _ = (t*x*(u+v))^2-4*(t*x)^2*(u*v) := by grind
    _ = (t*x*(u+v))^2-4*(t*x)*(x-1)*(t*x*(u+v)) := by rw [hp];grind
    _ = _ := by rw [hs];grind

theorem expand_cubic (t x : R) :
    ((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1)=l t*x^3+m t*x^2+n t*x+1 := by
  grind [l,m,n]

theorem to_short (t x y : R) (hy : y^2=l t*x^3+m t*x^2+n t*x+1) :
    (27*l t*y)^2=(9*l t*x+3*m t)^3+a t*(9*l t*x+3*m t)+b t := by
  calc
    _ = 729*(l t)^2*y^2 := by grind
    _ = _ := by rw [hy]; unfold a b; grind only

theorem short_invariant (t : R) :
   a t = -27*(9*t^4-12*t^3+30*t^2-12*t+1) := by unfold a l m n; grind only
theorem short_discriminant (t : R) :
   4*(a t)^3+27*(b t)^2 = -136048896*t^6*(1-t)^3*(1-9*t) := by
   unfold a b l m n; grind only

def fv (t u v : R) := u-t*((u*v+u+v)+(u+v+1)*(u+1))
def fu (t u v : R) := v-t*((u*v+u+v)+(u+v+1)*(v+1))
theorem tangent (t u v du dv : R) (tan : fu t u v *du+fv t u v *dv=0) :
    fv t u v*(du+dv)=(u-v)*(1-t*(u+v+1))*du := by
  have e : fv t u v-fu t u v=(u-v)*(1-t*(u+v+1)) := by unfold fv fu; grind only
  grind

theorem differential (t u v x du dv : R) (unit : x*(1-t*(u+v+1))=1)
    (tan : fu t u v *du+fv t u v *dv=0) :
    6*(9*l t*t*x^2*(du+dv))*fv t u v=2*(27*l t*(t*x*(u-v)))*du := by
  have h := tangent t u v du dv tan
  calc
    _ = 54*l t*t*x^2*(fv t u v*(du+dv)) := by grind
    _ = _ := by rw [h]; grind

theorem twist (A B k h : R) (unit : ∃ u, (A*B)*u=1)
    (_k_eq : 27*B^2*k=4*A^3) (_h_eq : 2*A*h=3*B)
    (six : ∃ v, 6*v=1) : 3*k*h^2=A ∧ 2*k*h^3=B := by
  obtain ⟨u,hu⟩ := unit
  obtain ⟨v,hv⟩ := six
  constructor <;> grind

-- These linear reconstruction equations determine u and v on the dense chart.
theorem inverse_chart (t x y u v w : R)
    (inv : (2*t*x)*w=1)
    (hu : (2*t*x)*u=(1-t)*x-1+y) (hv : (2*t*x)*v=(1-t)*x-1-y)
    (hy : y^2=((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1)) :
    F t u v=0 ∧ x*(1-t*(u+v+1))=1 ∧ t*x*(u-v)=y := by
  have hs : t*x*(u+v)=(1-t)*x-1 := by grind
  have hd : t*x*(u-v)=y := by grind
  have hx : x*(1-t*(u+v+1))=1 := by grind
  have hraw : ((2*t*x)*u)*((2*t*x)*v)=(2*t*x)^2*((x-1)*(u+v)) := by
    rw [hu,hv]
    calc
      _ = ((1-t)*x-1)^2 - y^2 := by grind
      _ = 4*t*x*(x-1)*((1-t)*x-1) := by rw [hy]; grind
      _ = _ := by rw [← hs]; grind
  have hp : u*v=(x-1)*(u+v) := by
    calc
      u*v = w^2*(((2*t*x)*u)*((2*t*x)*v)) := by grind
      _ = _ := by rw [hraw]; grind
  refine ⟨?_,hx,hd⟩
  rw [symmetric,hp]
  grind

-- The factor connecting the prescribed loop model to the short cubic is h.
-- Choosing its square root over the algebraic closure gives the map on points.
theorem square_root_scaling (A B k h lambda x y : R)
    (hA : 3*k*h^2=A) (hB : 2*k*h^3=B) (hl : lambda^2=h)
    (pt : y^2=x^3+3*k*x+2*k) :
    (lambda^3*y)^2=(lambda^2*x)^3+A*(lambda^2*x)+B := by
  calc _ = lambda^6*y^2 := by grind
       _ = _ := by rw [pt,← hA,← hB,← hl];grind

-- A constant change of differential normalization preserves the multiplier
-- of an endomorphism: unlike an isogeny between unrelated charts the
-- same unit occurs on both sides of the conjugation.
theorem conjugate_differential (c ci s before after : R)
    (unit : c*ci=1) (scaled : c*after=s*(c*before)) : after=s*before := by grind

def classValue (j : Int) := j^4+331531596*j^3-429878960946*j^2+
    109873509788637459*j+20919104368024767633

theorem special_j :
    classValue 0 = 3^15*17^3*23^3*29^3 ∧
    classValue 1728 = 3^12*7^8*19^4*23^2 := by decide +kernel

end MO497120CubicTransport

namespace MO497120ChartCoefficient
open MO497120OrdinaryQuotient MO497120ShortTransport MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev binary (l M N : R) := MO497120PlaneCover.binary l M N

def general (a b c d : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => a*general a b c d f n i+b*general a b c d f n (i+1)+
      c*general a b c d f n (i+2)+d*general a b c d f n (i+3)

private theorem lin_four (a b c d r : R) (f : Nat → R) (i n : Nat) :
    lin r (fun j => a*f j+b*f (j+1)+c*f (j+2)+d*f (j+3)) n i =
      a*lin r f n i+b*lin r f n (i+1)+c*lin r f n (i+2)+d*lin r f n (i+3) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [lin,ih]; grind only

theorem shift_power (a b r : R) (f : Nat→R) (n i : Nat) :
    cubic a b (fun j => lin r f j 0) n i =
    lin r (general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f n) i 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let g := general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f n
    have hn : general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f (n+1) =
      fun j => (r^3+a*r+b)*g j+(3*r^2+a)*g (j+1)+(3*r)*g (j+2)+1*g (j+3) := rfl
    simp only [cubic,ih,hn,lin_four]
    change b*lin r g i 0+a*lin r g (i+1) 0+lin r g (i+3) 0=_
    simp only [lin];grind only

private theorem shift_middle (r : R) (m i : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (hi : i ≤ 3*m) :
    lin r (weight (2*m)) i 0 = weight (2*m) i := by
  rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero]
  unfold weight
  split
  · next e => subst i; simp [diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero];grind
  · next ne =>
      by_cases small : i < 2*m
      · rw [outside _ _ small,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨k,hk⟩ := MO497120HasseTranslation.translated_tail (2*m+1) i pr (by omega) (by omega)
        have eq : 2*m+1-1=2*m := by omega
        rw [eq] at hk
        simp only [MO497120BinomialODE.C,hk,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]
        grind

private theorem above (a b : R) (n i t : Nat) (h : i+3*n < t) :
    cubic a b (weight t) n i=0 := by
  induction n generalizing i with
  | zero => simp [cubic,weight,show i≠t by omega]
  | succ n ih => simp only [cubic,ih i (by omega),ih (i+1) (by omega),ih (i+3) (by omega)];grind

-- Deficit k counts down from the top degree i+3n.
private theorem deficit (a b : R) (n k t i : Nat) (h : t+k=i+3*n) :
    cubic a b (weight t) n i=atDegree a b n k := by
  induction n generalizing k i with
  | zero =>
    simp only [cubic,weight,atDegree]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 0 (i+3) (by omega)];grind
    | succ k =>
      cases k with
      | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 1 (i+3) (by omega)];grind
      | succ k =>
        cases k with
        | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),ih 0 (i+1) (by omega),ih 2 (i+3) (by omega)];grind
        | succ k => rw [cubic,atDegree,ih k i (by omega),ih (k+1) (i+1) (by omega),ih (k+3) (i+3) (by omega)];grind

private theorem short_deficit (a b : R) (m : Nat) :
    cubic a b (weight (2*m)) m 0 = atDegree a b m m := by
  exact deficit a b m m (2*m) 0 (by omega)

theorem short_shift (a b r : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree a b m m=general (r^3+a*r+b) (3*r^2+a) (3*r) 1 (weight (2*m)) m 0 := by
  rw [←short_deficit, supported _ _ _ (fun j => lin r (weight (2*m)) j 0) m 0
    (by intro j _ hi;exact (shift_middle r m j pr hp (by omega)).symm),shift_power];rfl

theorem scaled (l M N s c a b d e : R) (f : Nat→R) (n i : Nat)
    (ha : a=c) (hb : b*s=c*N) (hd : d*s^2=c*M) (he : e*s^3=c*l) :
    general a b d e (fun j => s^j*f j) n i =
      c^n*s^i*binary l M N f n i := by
  induction n generalizing i with
  | zero => simp only [general,binary,MO497120PlaneCover.binary,Lean.Grind.Semiring.pow_zero];grind only
  | succ n ih =>
    simp only [general,binary,MO497120PlaneCover.binary,ih,Lean.Grind.Semiring.pow_succ]
    grind only

private theorem scalar_general (a b c d s : R) (f : Nat→R) (n i : Nat) :
    general a b c d (fun j=>s*f j) n i=s*general a b c d f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [general,ih];grind only

open MO497120CubicTransport in
theorem chart_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) :
    (9*l t)^(2*m₀)*atDegree (a t) (b t) m₀ m₀ =
      (729*(l t)^2)^m₀*binary (l t) (m t) (n t) (weight (2*m₀)) m₀ 0 := by
  let r := 3*m t
  rw [short_shift _ _ r _ pr hp]
  have e := scaled (l t) (m t) (n t) (9*l t) (729*(l t)^2)
    (r^3+a t*r+b t) (3*r^2+a t) (3*r) 1 (weight (2*m₀)) m₀ 0
    (by dsimp [r,a,b];grind only) (by dsimp [r,a];grind only)
    (by dsimp [r];grind only) (by grind only)
  have w : (fun j => (9*l t)^j*weight (R:=R) (2*m₀) j) =
      (fun j => (9*l t)^(2*m₀)*weight (R:=R) (2*m₀) j) := by
    funext j; unfold weight; split <;> grind
  rw [w,scalar_general,Lean.Grind.Semiring.pow_zero] at e
  grind only

end MO497120ChartCoefficient

namespace MO497120Gauss39
open MO497120PrimeChoose (Prime)
open MO497120OrdinaryQuotient
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev Weights := List (Int × Nat)
def act : Weights → (Nat → R) → Nat → R
  | [], _, _ => 0
  | (w,k)::ws, f, i => (w:R)*f (i+k) + act ws f i

def iter (ws : Weights) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => act ws (iter ws f n) i

theorem linear (ws : Weights) (a b : R) (f g : Nat → R) (i : Nat) :
    act ws (fun j => a*f j+b*g j) i = a*act ws f i+b*act ws g i := by
  induction ws generalizing i with
  | nil => simp [act];grind
  | cons hd ws ih => rcases hd with ⟨w,k⟩;simp only [act,ih];grind

theorem shifted (ws : Weights) (f : Nat → R) (i d : Nat) :
    act ws (fun j => f (j+d)) i = act ws f (i+d) := by
  induction ws generalizing i with
  | nil => rfl
  | cons hd ws ih => rcases hd with ⟨w,k⟩;simp only [act,ih];rw [show i+k+d=i+d+k by omega]

theorem act_sum (ws : Weights) (n : Nat) (F : Nat → Nat → R) (i : Nat) :
    act ws (fun j => row n (fun k => F k j)) i = row n (fun k => act ws (F k) i) := by
  induction ws generalizing i with
  | nil =>
    simp only [act];have e := row_linear n (0:R) 0 (fun _ => (0:R)) (fun _ => 0)
    simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.zero_add] using e.symm
  | cons hd ws ih =>
    rcases hd with ⟨w,d⟩
    simp only [act,ih]
    have e := row_linear n (w:R) 1 (fun k => F k (i+d)) (fun k => act ws (F k) i)
    simpa only [Lean.Grind.Semiring.one_mul] using e.symm

theorem scaled (ws : Weights) (w : R) (f : Nat → R) (d i : Nat) :
    act ws (fun j => w*f (j+d)) i = w*act ws f (i+d) := by
  have e := linear ws w 0 (fun j => f (j+d)) f i
  simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero,shifted] using e

theorem expand (ws : Weights) (w : Int) (d : Nat) (f : Nat → R) (n i : Nat) :
    iter ((w,d)::ws) f n i = row n (fun k => (w:R)^k*iter ws f (n-k) (i+k*d)) := by
  induction n generalizing i with
  | zero => rw [row_zero 0];simp [iter,Lean.Grind.Semiring.pow_zero];grind
  | succ n ih =>
    simp only [iter,act,ih]
    rw [funext ih,act_sum ws n (fun k j => (w:R)^k * iter ws f (n-k) (j+k*d)),row_succ]
    have h := row_eq n (fun k => (w:R)^k*iter ws f (n+1-k) (i+k*d))
      (fun k => act ws (fun j => (w:R)^k * iter ws f (n-k) (j+k*d)) i) (by
        intro k hk;rw [scaled,show n+1-k=n-k+1 by omega,iter])
    rw [h]
    have g := row_linear n (w:R) 0 (fun k => (w:R)^k*iter ws f (n-k) (i+d+k*d)) (fun _ => (0:R))
    simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] at g
    have e := row_eq n (fun k => (w:R)^(k+1)*iter ws f (n+1-(k+1)) (i+(k+1)*d))
      (fun k => (w:R)*((w:R)^k*iter ws f (n-k) (i+d+k*d))) (by
      intro k _;rw [Nat.succ_sub_succ_eq_sub,Nat.succ_mul,show i+(k*d+d)=i+d+k*d by omega,
        Lean.Grind.Semiring.pow_succ];grind)
    rw [e,g];grind

def actP (p : Nat) : Weights → (Nat → R) → Nat → R
  | [], _, _ => 0
  | (w,k)::ws,f,i => (w:R)^p * f (i+p*k) + actP p ws f i

theorem freshman (ws : Weights) (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0)
    (f : Nat → R) (i : Nat) : iter ws f p i = actP p ws f i := by
  induction ws generalizing i with
  | nil =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := pr.1;omega : p≠0)
    rfl
  | cons hd ws ih =>
    rcases hd with ⟨w,d⟩
    rw [expand,MO497120InertFiber.prime_row p pr hp]
    simp only [Nat.sub_zero,Nat.sub_self,Nat.zero_mul,Nat.add_zero,iter,actP,
      Lean.Grind.Semiring.pow_zero,ih];grind


-- Product of the quadratic characters modulo 3 and 13.
def gauss : Weights := [(1,1), (1,2), (1,4), (1,5), (-1,7), (1,8), (1,10), (1,11), (-1,14), (1,16), (-1,17), (-1,19), (1,20), (1,22), (-1,23), (1,25), (-1,28), (-1,29), (-1,31), (1,32), (-1,34), (-1,35), (-1,37), (-1,38)]

def seed (i : Nat) : Int :=
  if i=0 ∨ i=16 then 1 else if i=3 ∨ i=13 then -1 else 0

def coeff (r : Nat) : Weights → (Nat → Int) → Nat → Int
  | [],_,_ => 0
  | (w,k)::ws,f,i => w*f ((i+r*k)%39) + coeff r ws f i

def next (i : Nat) : Int := coeff 1 gauss seed i

def eligible (r : Nat) : Prop :=
  r=7 ∨ r=14 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=28 ∨
  r=29 ∨ r=31 ∨ r=34 ∨ r=35 ∨ r=37 ∨ r=38

instance (r : Nat) : Decidable (eligible r) := by unfold eligible; infer_instance

set_option maxRecDepth 6000 in
theorem gauss_table :
    (∀ i : Fin 39, coeff 1 gauss next i = -39*seed i) ∧
    (∀ r : Fin 39, eligible r → coeff r gauss seed 0 = -1) ∧
    next 0 = 1 ∧ ∀ v ∈ gauss, v.1=1 ∨ v.1= -1 := by decide +kernel

def liftSeq (f : Nat → Int) (i : Nat) : R := (f (i%39) : R)

theorem act_lift (ws : Weights) (f : Nat → Int) (i : Nat) :
    act ws (liftSeq (R:=R) f) i = (coeff 1 ws f (i%39):R) := by
  induction ws with
  | nil => simp [act,coeff,Lean.Grind.Ring.intCast_zero]
  | cons hd ws ih =>
    rcases hd with ⟨w,k⟩
    simp only [act,liftSeq,ih,coeff,Nat.one_mul,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    rw [Nat.mod_add_mod]

theorem gauss_first : act gauss (liftSeq (R:=R) seed) = liftSeq next := by
  funext i; exact act_lift _ _ _

theorem gauss_second : act gauss (liftSeq (R:=R) next) = fun i => -39*liftSeq seed i := by
  funext i;rw [act_lift,gauss_table.1 ⟨i%39,Nat.mod_lt _ (by decide)⟩]
  simp only [Lean.Grind.Ring.intCast_mul,liftSeq];grind

theorem scalar (ws : Weights) (s : R) (f : Nat → R) (i : Nat) :
    act ws (fun j => s*f j) i = s*act ws f i := by
  simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] using linear ws s 0 f f i

theorem gauss_even (m : Nat) :
    iter gauss (liftSeq (R:=R) seed) (2*m) = fun i => (-39:R)^m * liftSeq seed i := by
  induction m with
  | zero => funext i;simp [iter,Lean.Grind.Semiring.pow_zero];grind
  | succ m ih =>
    funext i;rw [Nat.mul_succ];change act gauss (fun j => act gauss (iter gauss (liftSeq seed) (2*m)) j) i=_
    rw [ih];simp only [scalar,gauss_first,gauss_second,Lean.Grind.Semiring.pow_succ];grind

theorem signed_fixed (m : Nat) (w : Int) (h : w=1 ∨ w= -1) : (w:R)^(2*m+1)=(w:R) := by
  rcases h with rfl | rfl
  · simp only [Lean.Grind.Ring.intCast_one,MO497120InertFiber.one_power]
  · induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_succ];grind
    | succ m ih =>
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,Lean.Grind.Semiring.pow_add,ih];grind

theorem actP_lift (m : Nat) (ws : Weights) (signs : ∀ v ∈ ws, v.1=1 ∨ v.1= -1)
    (f : Nat → Int) :
    actP (2*m+1) ws (liftSeq (R:=R) f) 0 = (coeff ((2*m+1)%39) ws f 0:R) := by
  induction ws with
  | nil => simp [actP,coeff,Lean.Grind.Ring.intCast_zero]
  | cons hd ws ih =>
    rcases hd with ⟨w,k⟩
    simp only [actP,coeff,Nat.zero_add,liftSeq,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    rw [signed_fixed m w (signs (w,k) (by simp)),ih (by intro v hv;exact signs v (by simp [hv]))]
    rw [Nat.mod_mul_mod]

theorem eligible_euler (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (residue : eligible ((2*m+1)%39)) : (-39:R)^m = -1 := by
  have e := freshman gauss (2*m+1) pr hp (liftSeq seed) 0
  rw [actP_lift _ _ gauss_table.2.2.2,gauss_table.2.1 ⟨_,Nat.mod_lt _ (by decide)⟩ residue] at e
  change act gauss (iter gauss (liftSeq seed) (2*m)) 0 = _ at e
  rw [gauss_even,scalar,gauss_first] at e
  simp only [liftSeq,Nat.zero_mod,gauss_table.2.2.1,Lean.Grind.Ring.intCast_one] at e
  grind

end MO497120Gauss39

namespace MO497120EligibleVanishing
open MO497120Gauss39
open MO497120IntegralLoop
open MO497120ShortScaling
open MO497120PrimeChoose (Prime)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem residue_classes (p : Nat) :
    eligible (p%39) ↔
      (p%3=1 ∧ ∀ x : Fin 13, x.val^2%13≠p%13) ∨
      (p%3=2 ∧ p%13≠0 ∧ ∃ x : Fin 13, x.val^2%13=p%13) := by
  have table : ∀ r : Fin 39, eligible r.val ↔
      (r.val%3=1 ∧ ∀ x : Fin 13, x.val^2%13≠r.val%13) ∨
      (r.val%3=2 ∧ r.val%13≠0 ∧ ∃ x : Fin 13, x.val^2%13=r.val%13) := by decide +kernel
  have h := table ⟨p%39,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 39),
    Nat.mod_mod_of_dvd p (by decide : 13 ∣ 39)] using h

theorem eligible_root (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (res : eligible ((2*m+1)%39)) (t : R) (h : t^2-5*t+16=0) :
    t*(t^2)^m=5-t :=
  MO497120InertFiber.inert_root_of_euler m pr hp (eligible_euler m pr hp res) t h

theorem vanishing (j u : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (res : eligible ((2*m+1)%39)) (hj : H j=0) (unit : (D:R)*u=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    atDegree (ek j a) (ek j b) m m=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := pr.1;omega : m≠0)
  have eu := eligible_euler (k+1) pr hp res
  rw [Lean.Grind.Semiring.pow_succ] at eu
  exact MO497120ShortTransport.integral_vanishing j u (-((-39:R)^k)) (k+1)
    pr hp hj unit (by grind) quad (eligible_root _ pr hp res)

end MO497120EligibleVanishing

namespace MO497120CMClass
variable {R : Type} [Lean.Grind.CommRing R]
def fiber (t : R) := 81*t^4-81*t^3+9*t^2-9*t+1
def invI (t : R) := 9*t^4-12*t^3+30*t^2-12*t+1
def denom (t : R) := t^6*(1-t)^3*(1-9*t)
def homogeneousClass (a b : R) :=
  a^4+331531596*a^3*b-429878960946*a^2*b^2+
    109873509788637459*a*b^3+20919104368024767633*b^4
set_option maxHeartbeats 4000000 in
theorem factorization (t : R) :
    homogeneousClass (invI t ^ 3) (denom t) =
      fiber t * ((1)*t^0 + (-135)*t^1 + (8640)*t^2 + (-348768)*t^3 + (9966348)*t^4 + (-214501581)*t^5 + (3943368387)*t^6 + (-85587328404)*t^7 + (2451369963834)*t^8 + (-66847014708930)*t^9 + (1436862428356509)*t^10 + (-23684773832956971)*t^11 + (303263665810850430)*t^12 + (-3064983222108535056)*t^13 + (24746184198628337502)*t^14 + (-160743438976621472505)*t^15 + (841843984177366009506)*t^16 + (-3544195935011726512287)*t^17 + (11895304587627010466259)*t^18 + (-31429178894880941990571)*t^19 + (64930926151265946998877)*t^20 + (-110554926045835102057854)*t^21 + (201793278528400717787373)*t^22 + (-534274557147579117432573)*t^23 + (1590237308487593773061460)*t^24 + (-3962884434200736620508324)*t^25 + (7739582061054869670336867)*t^26 + (-11962341713593266708839616)*t^27 + (14938318410198618162834045)*t^28 + (-15327945659914454098533348)*t^29 + (13037825009897486987592744)*t^30 + (-9190632682885385583560583)*t^31 + (5324161651619109218786853)*t^32 + (-2498615172139531000383576)*t^33 + (932642675503023348220329)*t^34 + (-270692757822138985305891)*t^35 + (59063048189755351651179)*t^36 + (-8981354365500779549865)*t^37 + (750172624168209608898)*t^38 + (-7579665659403563607)*t^39 + (1490468283802870218)*t^40 + (-201387996531216180)*t^41 + (14271844013922636)*t^42 + (-52301766015)*t^43 + (3486784401)*t^44) := by
  unfold homogeneousClass fiber invI denom
  grind

theorem classVanishing (t : R) (h : fiber t = 0) :
    homogeneousClass (invI t ^ 3) (denom t) = 0 := by
  rw [factorization, h]
  grind
theorem denominatorFactors (t : R) (h : fiber t = 0) :
    t*(9-9*t+81*t^2-81*t^3) = 1 ∧
    (1-t)*(9*t+81*t^3) = 1 ∧
    (1-9*t)*(-80+9*t-648*t^2+729*t^3) = 1 := by
  unfold fiber at h
  grind

theorem unitProduct (a b c u v w : R)
    (ha : a*u = 1) (hb : b*v = 1) (hc : c*w = 1) :
    (a^6*b^3*c)*(u^6*v^3*w) = 1 := by
  calc
    _ = (a*u)^6*(b*v)^3*(c*w) := by grind
    _ = 1 := by rw [ha,hb,hc]; grind

theorem denominatorUnit (t : R) (h : fiber t = 0) :
    ∃ v, denom t * v = 1 := by
  obtain ⟨ha,hb,hc⟩ := denominatorFactors t h
  exact ⟨_, unitProduct _ _ _ _ _ _ ha hb hc⟩

theorem homogeneousScaling (a b u : R) (h : b*u = 1) :
    homogeneousClass (a*u) 1 = homogeneousClass a b * u^4 := by
  calc
    _ = homogeneousClass (a*u) (b*u) := by rw [h]
    _ = _ := by unfold homogeneousClass; grind

theorem actualClassRoot (t : R) (h : fiber t = 0) :
    ∃ j, j*denom t = invI t ^ 3 ∧ homogeneousClass j 1 = 0 := by
  obtain ⟨u,hu⟩ := denominatorUnit t h
  refine ⟨invI t ^ 3*u, ?_, ?_⟩
  · calc
      _ = invI t ^ 3*(denom t*u) := by grind
      _ = _ := by rw [hu]; grind
  · rw [homogeneousScaling _ _ _ hu, classVanishing t h]; grind

-- At an eligible prime two double roots appear in the class polynomial.
-- A squarefree supersingular polynomial cannot in general contain H itself.
theorem collision19 (x : Int) :
    19 ∣ homogeneousClass x 1 - ((x+1)*(x+12))^2 := by
  refine ⟨(331531596-26)/19*x^3+((-429878960946-193)/19)*x^2+
     ((109873509788637459-312)/19)*x+(20919104368024767633-144)/19,?_⟩
  unfold homogeneousClass
  grind

end MO497120CMClass

namespace MO497120ChartMiddle
open MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]

-- Quadratic twists already scale this coefficient over the base ring.
theorem twist_weight (a b s : R) (n k : Nat) :
    atDegree (s^2*a) (s^3*b) n k = s^k * atDegree a b n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [atDegree,Lean.Grind.Semiring.pow_zero] <;> grind
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      cases k with
      | zero => exact ih 1
      | succ k =>
        cases k with
        | zero => simp only [atDegree,ih,Lean.Grind.Semiring.pow_zero]; grind
        | succ k =>
          simp only [atDegree]
          rw [ih (k+3), ih (k+1), ih k]
          simp only [Lean.Grind.Semiring.pow_succ]
          grind only

theorem cross_scale (a b c d s r : R) (n k : Nat)
    (h1 : s^2*c=r^2*a) (h2 : s^3*d=r^3*b) :
    s^k * atDegree c d n k = r^k * atDegree a b n k := by
  rw [← twist_weight, ← twist_weight, h1, h2]

theorem remove_unit (x r v : R) (m : Nat) (hr : r*v=1) (h : r^m*x=0) : x=0 := by
  have hv : r^m*v^m=1 := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
    | succ m ih => simp only [Lean.Grind.Semiring.pow_succ]; grind
  calc
    x = v^m*(r^m*x) := by grind
    _ = 0 := by rw [h]; grind

open MO497120CubicTransport in
theorem chart_ratio (t j : R) (hj : j*MO497120CMClass.denom t=MO497120CMClass.invI t ^3)
    :
    27*b t^2*j = 4*a t^3*(1728-j) := by
  have hd := short_discriminant t
  have hdisc : 4*a t^3+27*b t^2= -136048896 * MO497120CMClass.denom t := by unfold MO497120CMClass.denom; grind only
  have ha : a t= -27 * MO497120CMClass.invI t := short_invariant t
  grind only

theorem transfer (a b c d j D w v : R) (m : Nat)
    (ratio : 27*b^2*j=4*a^3*(1728-j))
    (hc : c*(1728-j)=3*D^4*j) (hd : d*(1728-j)=2*D^6*j)
    (hw : (1728-j)*w=1) (hv : (2*D^2*a)*v=1)
    (van : atDegree c d m m=0) : atDegree a b m m=0 := by
  have e1 : (3*b)^2*c=(2*D^2*a)^2*a := by
    calc
      _ = D^4*(27*b^2*j)*w := by grind
      _ = _ := by rw [ratio]; grind
  have e2 : (3*b)^3*d=(2*D^2*a)^3*b := by
    calc
      _ = 2*b*D^6*(27*b^2*j)*w := by grind
      _ = _ := by rw [ratio]; grind
  have rel := cross_scale a b c d (3*b) (2*D^2*a) m m e1 e2
  rw [van] at rel
  apply remove_unit _ _ _ m hv
  grind

local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
open MO497120IntegralLoop
private def divided (x y : R) :=
  x^3+x^2*y+x*y^2+y^3+331531596*(x^2+x*y+y^2)-429878960946*(x+y)+109873509788637459

-- H(j)=0 and a unit D give inverses of both j and 1728-j, via integral certificates.
theorem chart_units (j u : R) (hj : H j=0) (hu : (D:R)*u=1) :
    (∃ v:R, j*v=1) ∧ (∃ v:R, (1728-j)*v=1) := by
  have bridge (y : R) : (j-y)*divided j y = -H y := by unfold H divided at *; grind only
  have d3 : (D:R)^3*u^3=1 := by grind
  have z : H (0:R)*32555872543181521364159274133816584527923091261212253142062757729=(D:R)^3 := by unfold H D; grind only
  have w : H (1728:R)*3224504398026583169931285342965493879049923619630337781702193953=(D:R)^3 := by unfold H D; grind only
  constructor
  · refine ⟨-(divided j 0)*32555872543181521364159274133816584527923091261212253142062757729*u^3,?_⟩
    have e := bridge 0
    grind only
  · refine ⟨divided j 1728*3224504398026583169931285342965493879049923619630337781702193953*u^3,?_⟩
    have e := bridge 1728
    grind only

-- Vanishing on the actual short cubic attached to a root of the CM parameter quartic.
theorem actual_chart (t u : R) (m : Nat) (fiber : MO497120CMClass.fiber t=0)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (eligible : MO497120Gauss39.eligible ((2*m+1)%39))
    (hu : (D:R)*u=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    atDegree (MO497120CubicTransport.a t) (MO497120CubicTransport.b t) m m=0 := by
  obtain ⟨j,hj,hclass⟩ := MO497120CMClass.actualClassRoot t fiber
  have hc : H j=0 := by unfold H; unfold MO497120CMClass.homogeneousClass at hclass; grind only
  obtain ⟨⟨ji,hji⟩,⟨w,hw⟩⟩ := chart_units j u hc hu
  obtain ⟨di,hdi⟩ := MO497120CMClass.denominatorUnit t fiber
  let I := MO497120CMClass.invI t
  have hi : I*(I^2*ji*di)=1 := by
    calc
      _ = MO497120CMClass.invI t ^3*(ji*di) := by dsimp [I]; grind only
      _ = _ := by rw [← hj]; grind
  have h27 : (27:R)*(325856992283508355350867459:R)=(D:R) := by unfold D; grind only
  have h2 : (2:R)*(-((m:Int):R))=1 := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at hp
    simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_one] at hp
    grind
  have ha : MO497120CubicTransport.a t= -27*I := MO497120CubicTransport.short_invariant t
  have hunit : ∃ y:R, (2*(D:R)^2*MO497120CubicTransport.a t)*y=1 := by
    refine ⟨(-((m:Int):R))*u^2*(-325856992283508355350867459*u)*(I^2*ji*di),?_⟩
    rw [ha]
    grind
  obtain ⟨y,hy⟩ := hunit
  have can := canonical_start j (0:R) hc
  have eq : evModel j (0:R) start = (ek j a,ek j b) := by
    simp only [evModel,start,el,liftK]; congr 1 <;> grind
  rw [eq] at can
  apply transfer _ _ _ _ j (D:R) w y m (chart_ratio t j hj) can.1 can.2 hw hy
  exact MO497120EligibleVanishing.vanishing j u m pr hp eligible hc hu quad

end MO497120ChartMiddle

namespace MO497120PlanePeriod
open MO497120PlaneShear MO497120PlaneShear.Expr
open MO497120CubicExpansion (layer)
open MO497120OrdinaryQuotient
open MO497120PlaneCover (power)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def xyz : Expr R := mul x (mul y z)
def kernelExpr : Expr R := mul (add x (add y z)) (add (mul x y) (add (mul x z) (mul y z)))
def plane (t : R) := add xyz (mul (con (-t)) kernelExpr)

-- The displaced lattice index of the normalized Laurent coefficient.
def sample (d n h : Nat) : Test R := fun i j _ =>
  ((layer h (2*(d:Int)-i-j-2*n) ((d:Int)-i-n)):R)

private theorem one_step (d n h i j k : Nat) :
    run (kernelExpr : Expr R) (sample d n h) i j k = sample (R:=R) d (n+1) (h+1) i j k := by
  simp only [kernelExpr,run,sample,← MO497120CubicExpansion.layer_next,
    MO497120CubicExpansion.pos,MO497120CubicExpansion.neg,Int.natCast_add,Int.cast_ofNat_Int,
    Lean.Grind.Ring.intCast_add]
  grind only

private theorem xyz_step (d n h i j k : Nat) :
    run (xyz : Expr R) (sample d n h) i j k = sample (R:=R) d (n+1) h i j k := by
  simp only [xyz,run,sample,Int.natCast_add,Int.cast_ofNat_Int];grind only

private theorem run_rows (e : Expr R) (n : Nat) (f : Nat → Test R) :
    run e (fun i j k => row n (fun h => f h i j k)) =
      fun i j k => row n (fun h => run e (f h) i j k) := by
  induction e generalizing f with
  | con a =>
    funext i j k
    have h := row_linear n a (0:R) (fun h=>f h i j k) (fun _=>(0:R))
    simpa only [run,Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] using h.symm
  | x | y | z => rfl
  | add a b ha hb =>
    funext i j k
    simp only [run,ha,hb]
    have e := row_linear n (1:R) 1 (fun h=>run a (f h) i j k) (fun h=>run b (f h) i j k)
    simpa only [Lean.Grind.Semiring.one_mul] using e.symm
  | mul a b ha hb => simp only [run,hb,ha]

private theorem run_scale (e : Expr R) (s:R) (f : Test R) :
    run e (fun i j k=>s*f i j k)= fun i j k=>s*run e f i j k := by
  induction e generalizing f with
  | con a => funext i j k; simp only [run];grind only
  | x | y | z => rfl
  | add a b ha hb => funext i j k; simp only [run,ha,hb];grind only
  | mul a b ha hb => simp only [run,hb,ha]

private theorem plane_congr (t:R) (f g : Test R) (i j k : Nat)
    (eq : ∀ a b c, a+b+c=i+j+k+3 → f a b c=g a b c) :
    run (plane t) f i j k=run (plane t) g i j k := by
  simp only [plane,xyz,kernelExpr,run]
  grind

theorem plane_expand (t:R) (n d i j k : Nat) (h : i+j+k+3*n=3*d) :
    run (power (plane t) n) (MO497120PlaneShear.diag d) i j k =
      row n (fun a => (-t)^a*sample d n a i j k) := by
  induction n generalizing i j k with
  | zero =>
    rw [row_zero 0];simp only [power,run,MO497120PlaneShear.diag,sample,layer,
      MO497120CubicExpansion.iter, MO497120CubicExpansion.delta,Lean.Grind.Semiring.pow_zero]
    split <;> split <;> simp only [Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero] <;> grind
  | succ n ih =>
    change run (plane t) (run (power (plane t) n) _) i j k=_
    rw [plane_congr t _ (fun a b c => row n (fun l => (-t)^l*sample d n l a b c)) i j k
      (fun a b c eq => ih a b c (by omega))]
    rw [run_rows (plane t) n (fun l a b c => (-t)^l*sample d n l a b c)]
    simp only [run_scale]
    rw [row_succ]
    have e := row_linear n (1:R) 1
      (fun a => (-t)^a*sample d (n+1) a i j k)
      (fun a => (-t)^(a+1)*sample d (n+1) (a+1) i j k)
    simp only [Lean.Grind.Semiring.one_mul] at e
    rw [← e]
    apply row_eq
    intro a _
    change (-t)^a*(run xyz _ i j k + (-t)*run kernelExpr _ i j k)=_
    rw [one_step,xyz_step,Lean.Grind.Semiring.pow_succ]; grind only

def zagier (n : Nat) := MO497120PrimeChoose.sumBelow (n+1) (fun k =>
  (MO497120PrimeChoose.choose n k:Int)^2*(MO497120PrimeChoose.choose (2*k) k:Int))
def period (p : Nat) (t : R) := MO497120QuotientHasse.partialSum (fun a=>t^a*(zagier a:R)) p

theorem plane_period (p : Nat) (t : R) (pr : MO497120PrimeChoose.Prime p)
    (char : ((p:Int):R)=0) :
    middle (p-1) (power (plane t) (p-1))=period p t := by
  unfold middle
  rw [plane_expand _ _ _ _ _ _ (by omega)]
  have h : p-1+1=p := by have := pr.1;omega
  unfold row period
  rw [h]
  apply congrSum
  intro a ha
  have sign := MO497120PrimeChoose.signed_choose_sub_one p a pr ha
  have hz := MO497120InertFiber.cast_vanish _ char _ sign
  simp only [Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] at hz
  have hw : sample (R:=R) (p-1) (p-1) a 0 0 0 = (zagier a:R) := by
    unfold sample
    rw [show (2*(↑(p-1):Int)-↑(0:Nat)-↑(0:Nat)-2*↑(p-1))=0 by grind,
      show ((↑(p-1):Int)-↑(0:Nat)-↑(p-1))=0 by grind]
    exact congrArg (fun z:Int => (z:R)) (MO497120CubicChooseBridge.balanced_prime_choose a)
  dsimp only
  rw [hw,show -t=(-1:R)*t by grind,Lean.Grind.CommSemiring.mul_pow]
  unfold MO497120BinomialODE.C
  grind

end MO497120PlanePeriod

namespace MO497120ChartScalar
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem nat_frobenius (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (n : Nat) :
    (((n:Int):R))^p=((n:Int):R) := by
  induction n with
  | zero =>
    have e := MO497120InertFiber.freshman p pr hp (0:R) 1
    simp only [Lean.Grind.AddCommMonoid.zero_add] at e
    simp only [Int.natCast_zero,Lean.Grind.Ring.intCast_zero]; grind only
  | succ n ih =>
    rw [Int.natCast_succ,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_one,
      MO497120InertFiber.freshman p pr hp,ih,MO497120InertFiber.one_power]
theorem six (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (u:R) (hu : 6*u=1) : (6:R)^(2*m)=1 := by
  have h : (6:R)^(2*m+1)=6 := by
    have v := nat_frobenius (2*m+1) pr hp 6
    have c : (((6:Nat):Int):R)=(6:R) := by grind only
    rwa [c] at v
  rw [Lean.Grind.Semiring.pow_succ] at h
  calc
    _ = ((6:R)^(2*m)*6)*u := by rw [Lean.Grind.Semiring.mul_assoc,hu]; grind only
    _ = 1 := by rw [h,hu]
end MO497120ChartScalar

namespace MO497120GeometricPeriod
open MO497120PlaneShear MO497120PlaneShear.Expr MO497120PlaneCoordinates MO497120PlaneCover
open MO497120CubicTransport
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev plane (t : R) := MO497120PlanePeriod.plane t

theorem chart_form (t : R) (f : Test R) (i j k : Nat) :
    run (chartMap t (cover (l t) (m t) (n t))) f i j k =
      (4*t^2)*run (plane t) f i j k := by
  simp only [chartMap,cover,sy,sz,shearYZ,shearZX,shearZY,swapXY,swapXZ,sx,subX,run,plane,MO497120PlanePeriod.plane,MO497120PlanePeriod.xyz,MO497120PlanePeriod.kernelExpr,l,m,n]
  grind only

private theorem map_mul (t : R) (e f : Expr R) :
    chartMap t (mul e f)=mul (chartMap t e) (chartMap t f) := by
  simp only [chartMap,sy,sz,shearYZ,shearZX,shearZY,swapXY,swapXZ,sx,subX]

theorem chart_power (t : R) (n₀ : Nat) (f : Test R) :
    run (chartMap t (power (cover (l t) (m t) (n t)) n₀)) f =
      fun i j k => (4*t^2)^n₀*run (power (plane t) n₀) f i j k := by
  induction n₀ with
  | zero => funext i j k; simp only [power,chartMap,sy,sz,shearYZ,shearZX,shearZY,
      swapXY,swapXZ,sx,subX,run,Lean.Grind.Semiring.pow_zero];grind only
  | succ n₀ ih =>
    funext i j k; simp only [power,map_mul,run,chart_form,ih,run_scale,Lean.Grind.Semiring.pow_succ]
    grind only

theorem middle_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) :
    (4*t^2)^(2*m₀)*middle (2*m₀) (power (plane t) (2*m₀)) =
      t^(2*m₀)*((-2*t)^(2*m₀)*binary (l t) (m t) (n t)
        (MO497120OrdinaryQuotient.weight (2*m₀)) m₀ 0) := by
  have e:=chart_covariance t _ pr hp (power (cover (l t) (m t) (n t)) (2*m₀))
  simp only [Nat.add_sub_cancel,middle_cover _ _ _ _ pr hp] at e
  change run _ (diag _) 0 0 0=_ at e
  rw [chart_power] at e;exact e

private theorem pow_double (a : R) (m : Nat) : a^(2*m)=(a^2)^m := by
  induction m with
  | zero => simp only [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [Lean.Grind.Semiring.pow_succ,ih]; grind only

private theorem cancel_common (a u x y : R) (m : Nat) (unit : a*u=1)
    (h : a^m*x=a^m*y) : x=y := by
  have z := MO497120ChartMiddle.remove_unit (x-y) a u m unit (by grind only)
  grind only

private theorem unit_four (a b c : R) (h : a*b=1) (k : 2*c=1) :
    (4*a^4)*(c^2*b^4)=1 := by
  calc _ = (2*c)^2*(a*b)^4 := by grind only
       _ = 1 := by rw [h,k];grind only

private theorem unit_short (a b c : R) (k : 3*c=1) (h : a*b=1) :
    (81*a^2)*(c^4*b^2)=1 := by
  calc _ = (3*c)^4*(a*b)^2 := by grind only
       _ = 1 := by rw [h,k];grind only

-- The chart has H_short = 6^(p−1) A_p; the displayed units suffice for cancellation.
theorem actual_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) (ti li v w : R)
    (ht : t*ti=1) (hl : l t*li=1) (h₂ : 2*v=1) (h₃ : 3*w=1) :
    MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀ =
      (6:R)^(2*m₀)*MO497120PlanePeriod.period (2*m₀+1) t := by
  let P := middle (2*m₀) (power (plane t) (2*m₀))
  let B := binary (l t) (m t) (n t) (MO497120OrdinaryQuotient.weight (2*m₀)) m₀ 0
  let H := MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀
  have e := MO497120ChartCoefficient.chart_comparison t m₀ pr hp
  change (9*l t)^(2*m₀)*H=(729*l t^2)^m₀*B at e
  have h : H=(9:R)^m₀*B := by
    apply cancel_common (81*l t^2) (w^4*li^2) _ _ m₀ (unit_short _ _ _ h₃ hl)
    rw [pow_double,show (9*l t)^2=81*l t^2 by grind only,
        show 729*l t^2=(81*l t^2)*9 by grind only,Lean.Grind.CommSemiring.mul_pow (81*l t^2) 9] at e
    grind only
  have g:=middle_comparison t m₀ pr hp
  change (4*t^2)^(2*m₀)*P=t^(2*m₀)*((-2*t)^(2*m₀)*B) at g
  have b : B=(4:R)^m₀*P := by
    apply cancel_common (4*t^4) (v^2*ti^4) _ _ m₀ (unit_four _ _ _ ht h₂)
    simp only [pow_double] at g
    have left : (4*t^2)^2=(4*t^4)*4 := by grind only
    have right : t^2*(-2*t)^2=4*t^4 := by grind only
    rw [left,Lean.Grind.CommSemiring.mul_pow] at g
    have eq := congrArg (fun x : R => x^m₀) right
    rw [Lean.Grind.CommSemiring.mul_pow] at eq
    grind only
  have period := MO497120PlanePeriod.plane_period (2*m₀+1) t pr hp
  change P=MO497120PlanePeriod.period (2*m₀+1) t at period
  change H=_
  rw [h,b,←period,pow_double,show (6:R)^2=9*4 by grind only,
    Lean.Grind.CommSemiring.mul_pow];grind only

theorem short_equals_period (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) (ti li v w : R)
    (ht : t*ti=1) (hl : l t*li=1) (h₂ : 2*v=1) (h₃ : 3*w=1) :
    MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀=MO497120PlanePeriod.period (2*m₀+1) t := by
  rw [actual_comparison t m₀ pr hp ti li v w ht hl h₂ h₃,
    MO497120ChartScalar.six m₀ pr hp (v*w) (by grind only)];grind only

open MO497120IntegralLoop in
theorem cm_period_zero (t u : R) (m₀ : Nat) (fiber : MO497120CMClass.fiber t=0)
    (pr : MO497120PrimeChoose.Prime (2*m₀+1)) (hp : (((2*m₀+1:Nat):Int):R)=0)
    (eligible : MO497120Gauss39.eligible ((2*m₀+1)%39))
    (hu : (D:R)*u=1) (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    MO497120PlanePeriod.period (2*m₀+1) t=0 := by
  obtain ⟨v,hv⟩:=MO497120CMClass.denominatorUnit t fiber
  let ti := t^5*(1-t)^3*(1-9*t)*v
  let wi := t^6*(1-t)^2*(1-9*t)*v
  have ht : t*ti=1 := by dsimp [ti]; unfold MO497120CMClass.denom at hv;grind only
  have hw : (1-t)*wi=1 := by dsimp [wi]; unfold MO497120CMClass.denom at hv;grind only
  let v₂ := -((m₀:Int):R)
  have h₂ : (2:R)*v₂=1 := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at hp
    simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_one] at hp
    dsimp [v₂];grind
  have h₃ : (3:R)*(2932712930551575198157807131*u)=1 := by unfold D at hu;grind only
  have hl : l t*(-(v₂^2*ti*wi))=1 := by
    calc _ = (2*v₂)^2*(t*ti)*((1-t)*wi) := by unfold l;grind only
         _ = 1 := by rw [h₂,ht,hw];grind only
  rw [←short_equals_period _ _ pr hp _ _ _ _ ht hl h₂ h₃]
  exact MO497120ChartMiddle.actual_chart t u m₀ fiber pr hp eligible hu quad

end MO497120GeometricPeriod

namespace MO497120Nonsplit19

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def choose (n k : Nat) := fac n / (fac k * fac (n-k))

def domb (n : Nat) : Int :=
  ((List.range (n+1)).map (fun k =>
    choose n k ^ 2 * choose (2*k) k * choose (2*(n-k)) (n-k))).sum

-- Horner remainder modulo (X² - 11X + 1)², coefficients in ascending order.
def quartic (p : Int) (n : Nat) :=
  (List.range n).foldr (fun k (v : Int × Int × Int × Int) =>
    let (a,b,c,d) := v
    ((domb k-d)%p,(a+22*d)%p,(b-123*d)%p,(c+22*d)%p)) (0,0,0,0)

def traceSum (p : Nat) : Int :=
  let (a,b) := (List.range p).foldr (fun k (v : Int × Int) =>
    ((domb k-v.2)%(p*p:Int),(v.1+11*v.2)%(p*p:Int))) (0,0)
  (2*a+11*b)%(p*p:Int)

theorem nonsplit19 :
    (∀ x : Fin 19, (x.val*x.val + 19*11 + 1 - 11*x.val) % 19 ≠ 0) ∧
    quartic 19 19 = (0,0,0,0) ∧ traceSum 19 = 0 := by decide +kernel

def exactNorm (m : Nat) : Int :=
  let (a,b) := (List.range m).foldr (fun k (v : Int × Int) =>
    (domb k - v.2, v.1 + 11*v.2)) (0,0)
  a^2 + 11*a*b + b^2

theorem norm19Sharp : exactNorm 19 % (19^5) = 8 * 19^4 := by decide +kernel

end MO497120Nonsplit19

namespace MO497120InertChecks
open MO497120Nonsplit19 (domb choose)

def period (n : Nat) : Int :=
  ((List.range (n+1)).map (fun i => choose n i ^ 2 * choose (2*i) i)).sum

-- x=y/3 in the quartic y^4=3y^3-y²+3y-1. Coefficients are ascending.
def quarticPeriod (p : Nat) (third : Int) :=
  (List.range p).foldr (fun n (z : Int × Int × Int × Int) =>
    let (a,b,c,d) := z
    ((period n-third*d)%p,third*(a+3*d)%p,
     third*(b-d)%p,third*(c+3*d)%p)) (0,0,0,0)

-- Evaluate at both weighted roots by reducing modulo X²−11X+1.
def quadraticDomb (p : Nat) :=
  (List.range p).foldr (fun n (z : Int × Int) =>
    ((domb n-z.2)%(p^2:Int),(z.1+11*z.2)%(p^2:Int))) (0,0)

set_option maxRecDepth 4000 in
theorem inert_fibers :
    (3*13:Int)%19=1 ∧ quarticPeriod 19 13=(0,0,0,0) ∧ quadraticDomb 19=(0,0) ∧
    (3*21:Int)%31=1 ∧ quarticPeriod 31 21=(0,0,0,0) ∧ quadraticDomb 31=(0,0) := by
  decide +kernel

end MO497120InertChecks

namespace MO497120FourLoopExceptions
open MO497120InertChecks

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime7 : (3*5:Int)%7=1 ∧ quarticPeriod 7 5=(0,0,0,0) ∧ quadraticDomb 7=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime17 : (3*6:Int)%17=1 ∧ quarticPeriod 17 6=(0,0,0,0) ∧ quadraticDomb 17=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime19 : (3*13:Int)%19=1 ∧ quarticPeriod 19 13=(0,0,0,0) ∧ quadraticDomb 19=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime23 : (3*8:Int)%23=1 ∧ quarticPeriod 23 8=(0,0,0,0) ∧ quadraticDomb 23=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime29 : (3*10:Int)%29=1 ∧ quarticPeriod 29 10=(0,0,0,0) ∧ quadraticDomb 29=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime31 : (3*21:Int)%31=1 ∧ quarticPeriod 31 21=(0,0,0,0) ∧ quadraticDomb 31=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime37 : (3*25:Int)%37=1 ∧ quarticPeriod 37 25=(0,0,0,0) ∧ quadraticDomb 37=(0,0) := by decide +kernel
end MO497120FourLoopExceptions

namespace MO497120UniformHasse

private theorem eligible_of_mixed_residue (r : ℕ) (hr : r < 39) (h₀ : r ≠ 0)
    (hmix : jacobiSym (r : ℤ) 3 = -jacobiSym (r : ℤ) 13) :
    MO497120Gauss39.eligible r := by
  interval_cases r <;> norm_num [MO497120Gauss39.eligible] at *

theorem eligible_of_mixed (p : ℕ) (hp : p.Prime)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    MO497120Gauss39.eligible (p % 39) := by
  have residue (b : ℕ) (hb : b ∣ 39) :
      jacobiSym ((p % 39 : ℕ) : ℤ) b = jacobiSym (p : ℤ) b := by
    apply jacobiSym.mod_left'
    simpa only [← Int.natCast_emod] using
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_mod_of_dvd p hb)
  have hnot : p % 39 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hz) with hc | rfl
    · omega
    · exact (by decide : ¬ Nat.Prime 39) hp
  apply eligible_of_mixed_residue _ (Nat.mod_lt _ (by decide)) hnot
  rwa [residue 3 (by decide), residue 13 (by decide)]

private theorem roots_of_quadratic {K : Type*} [Field K] [IsAlgClosed K]
    (c d : K) : ∃ z : K, z ^ 2 + c * z + d = 0 := by
  open Polynomial in
  let f : K[X] := X ^ 2 + C c * X + C d
  have hf : f.natDegree = 2 := by
    simpa [f] using Polynomial.natDegree_quadratic
      (b := c) (c := d) (a := 1) (one_ne_zero : (1 : K) ≠ 0)
  have hf₀ : f ≠ 0 := by
    intro hz
    simp [hz] at hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree hf₀, hf]
    decide)
  exact ⟨z, by simpa [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow] using hz⟩

private theorem denominator_nonzero {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : 37 < p) : (MO497120IntegralLoop.D : K) ≠ 0 := by
  have cast_ne (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff K p]
    exact fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)
  have h (n : ℕ) (hn : 0 < n) (hlt : n ≤ 37) : (n : K) ≠ 0 :=
    cast_ne n hn (lt_of_le_of_lt hlt hp)
  rw [MO497120IntegralVanishing.denominator_factors]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (h 3 (by decide) (by decide)))
      (pow_ne_zero _ (h 7 (by decide) (by decide)))) (h 13 (by decide) (by decide)))
      (pow_ne_zero _ (h 17 (by decide) (by decide))))
      (pow_ne_zero _ (h 19 (by decide) (by decide))))
      (pow_ne_zero _ (h 23 (by decide) (by decide)))) (h 29 (by decide) (by decide)))
      (h 31 (by decide) (by decide))) (h 37 (by decide) (by decide))

/-- Vanishing of the actual Hasse period, for either orientation of the mixed Jacobi
condition, at all good primes in an algebraically closed field of characteristic p. -/
theorem period_zero_large {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp37 : 37 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (t : K) (hfiber : MO497120CMClass.fiber (R := K) t = 0) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  have he := eligible_of_mixed p hp hmix
  have hpcast : (((p : ℤ) : K)) = 0 := by
    simpa only [Int.cast_natCast] using CharP.cast_eq_zero K p
  have hD := denominator_nonzero (K := K) p hp37
  have hPrime : MO497120PrimeChoose.Prime p := ⟨hp.two_le, fun _ => (Nat.dvd_prime hp).1⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  subst p
  exact MO497120GeometricPeriod.cm_period_zero (R := K) t _ m hfiber hPrime hpcast he
    (mul_inv_cancel₀ hD) roots_of_quadratic

section SmallPrime
open MO497120InertChecks (quarticPeriod)
variable {K : Type} [Field K] (p : ℕ) [CharP K p]

private def evaluateQuartic (y : K) (z : ℤ × ℤ × ℤ × ℤ) : K :=
  (z.1 : K) + y*z.2.1 + y^2*z.2.2.1 + y^3*z.2.2.2

private def quarticStep (p : ℕ) (third : ℤ) (n : ℕ)
    (z : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ((MO497120InertChecks.period n-third*z.2.2.2)%p,third*(z.1+3*z.2.2.2)%p,
   third*(z.2.1-z.2.2.2)%p,third*(z.2.2.1+3*z.2.2.2)%p)

private theorem emod_cast (a : ℤ) : ((a % p : ℤ) : K) = (a : K) := by
  have h := congrArg (fun x : ℤ => (x : K)) (Int.emod_add_mul_ediv a (p : ℤ))
  simpa [CharP.cast_eq_zero K p] using h

private theorem step_value (t : K) (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1) (n : ℕ)
    (z : ℤ × ℤ × ℤ × ℤ) :
    evaluateQuartic (3*t) (quarticStep p third n z) =
      (MO497120InertChecks.period n : K) + t * evaluateQuartic (3*t) z := by
  have h := congrArg (fun x : ℤ => (x : K)) hthird
  simp only [emod_cast p, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h
  change (3 : K)*third=1 at h
  have ht' : 81*t^4-81*t^3+9*t^2-9*t+1=0 := ht
  simp only [evaluateQuartic, quarticStep, emod_cast p, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_ofNat]
  linear_combination
    (t * z.1 + 3*t^2*z.2.1 + 9*t^3*z.2.2.1 + 27*t^4*z.2.2.2) * h -
    (third : K) * (z.2.2.2 : K) * ht'

private theorem fold_value (t : K) (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1) (l : List ℕ) (n : ℕ)
    (hl : l = List.range' n l.length) :
    t^n * evaluateQuartic (3*t) (l.foldr (quarticStep p third) (0,0,0,0)) =
      (l.map (fun i => t^i * (MO497120InertChecks.period i : K))).sum := by
  induction l generalizing n with
  | nil => simp [evaluateQuartic]
  | cons i l ih =>
    simp [List.range'_succ] at hl
    obtain ⟨rfl, hl⟩ := hl
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_value p t ht third hthird,
      mul_add, ← mul_assoc, ← pow_succ, ih _ hl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem period_matches_small : ∀ n : Fin 37,
    MO497120PlanePeriod.zagier n.val = MO497120InertChecks.period n.val := by
  decide +kernel

private theorem partialSum_eq_sum (g : ℕ → K) (n : ℕ) :
    MO497120QuotientHasse.partialSum g n = ((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MO497120QuotientHasse.partialSum, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private theorem period_zero_small (hp : p ≤ 37) (t : K)
    (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1)
    (hq : quarticPeriod p third = (0,0,0,0)) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  have h := fold_value p t ht third hthird (List.range p) 0 (by
    simp [List.range_eq_range'])
  change (t^0 * evaluateQuartic (3*t) (quarticPeriod p third)) = _ at h
  simp only [hq, evaluateQuartic, Int.cast_zero, mul_zero, add_zero] at h
  rw [MO497120PlanePeriod.period, partialSum_eq_sum, h]
  congr 1
  apply List.map_congr_left
  intro n hn
  have hn' := List.mem_range.mp hn
  have heq := period_matches_small ⟨n, lt_of_lt_of_le hn' hp⟩
  exact congrArg (fun z : ℤ => t ^ n * (z : K)) heq

private theorem small_certificate (r : ℕ) (h₃ : 3 < r) (h₃₇ : r ≤ 37)
    (hr : r.Prime) (he : MO497120Gauss39.eligible (r % 39)) :
    ∃ third : ℤ, (3 * third : ℤ) % r = 1 ∧ quarticPeriod r third = (0,0,0,0) := by
  have possible : r = 7 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 := by
    interval_cases r <;> norm_num [MO497120Gauss39.eligible] at * <;> exact absurd hr (by decide)
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, MO497120FourLoopExceptions.prime7.1, MO497120FourLoopExceptions.prime7.2.1⟩
  · exact ⟨6, MO497120FourLoopExceptions.prime17.1, MO497120FourLoopExceptions.prime17.2.1⟩
  · exact ⟨13, MO497120FourLoopExceptions.prime19.1, MO497120FourLoopExceptions.prime19.2.1⟩
  · exact ⟨8, MO497120FourLoopExceptions.prime23.1, MO497120FourLoopExceptions.prime23.2.1⟩
  · exact ⟨10, MO497120FourLoopExceptions.prime29.1, MO497120FourLoopExceptions.prime29.2.1⟩
  · exact ⟨21, MO497120FourLoopExceptions.prime31.1, MO497120FourLoopExceptions.prime31.2.1⟩
  · exact ⟨25, MO497120FourLoopExceptions.prime37.1, MO497120FourLoopExceptions.prime37.2.1⟩

end SmallPrime

/-- Exact mixed-Jacobi condition, including all eligible primes dividing the certificate
denominator. -/
theorem period_zero {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (t : K) (hfiber : MO497120CMClass.fiber (R := K) t = 0) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  by_cases h : 37 < p
  · exact period_zero_large p hp h hmix t hfiber
  · have hle := le_of_not_gt h
    obtain ⟨third, hthird, hq⟩ := small_certificate p hp3 hle hp (eligible_of_mixed p hp hmix)
    exact period_zero_small p hle t hfiber third hthird hq

end MO497120UniformHasse

namespace MO497120HasseDescent
open Polynomial

noncomputable def fiberPolynomial (K : Type) [Field K] : K[X] :=
  C 81 * X^4 - C 81 * X^3 + C 9 * X^2 - C 9 * X + 1

noncomputable def periodPolynomial (K : Type) [Field K] (n : ℕ) : K[X] :=
  MO497120QuotientHasse.partialSum (fun i => C (MO497120PlanePeriod.zagier i : K) * X^i) n

private theorem eval_fiber {K : Type} [Field K] (x : K) :
    (fiberPolynomial K).eval x = MO497120CMClass.fiber (R := K) x := by
  simp only [fiberPolynomial, MO497120CMClass.fiber, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]

private theorem eval_period {K : Type} [Field K] (n : ℕ) (x : K) :
    (periodPolynomial K n).eval x = MO497120PlanePeriod.period (R := K) n x := by
  induction n with
  | zero => simp [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
  | succ n ih =>
    simp only [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
      eval_add, eval_mul, eval_C, eval_pow, eval_X] at *
    rw [ih, mul_comm]

private theorem root_simple {K : Type} [Field K] (h351 : (351 : K) ≠ 0) {x : K}
    (h : (fiberPolynomial K).IsRoot x) : ¬ (derivative (fiberPolynomial K)).IsRoot x := by
  intro hd
  have hf : 81*x^4-81*x^3+9*x^2-9*x+1 = 0 := (eval_fiber x).symm.trans h
  have hdf : 324*x^3-243*x^2+18*x-9 = 0 := by
    simp only [IsRoot, fiberPolynomial, derivative_add, derivative_sub, derivative_C_mul,
      derivative_X_pow, derivative_X, derivative_one, eval_add, eval_sub, eval_mul,
      eval_C, eval_pow, eval_X, eval_one, eval_zero] at hd
    linear_combination hd
  apply h351
  linear_combination (63+1116*x-1728*x^2)*hf + (-32-3*x-387*x^2+432*x^3)*hdf

private theorem fiber_dvd_over_closure {K : Type} [Field K] [IsAlgClosed K] (p : ℕ)
    [CharP K p] (hp : p.Prime) (hp3 : 3 < p) (h351 : (351 : K) ≠ 0)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    fiberPolynomial K ∣ periodPolynomial K p := by
  classical
  by_cases hg : periodPolynomial K p = 0
  · simp [hg]
  have hf : fiberPolynomial K ≠ 0 := by
    intro h
    have he := congrArg (fun f : K[X] => f.eval 0) h
    simp [fiberPolynomial] at he
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hf
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : (fiberPolynomial K).IsRoot x
  · have hr : x ∈ (periodPolynomial K p).roots := by
      apply (mem_roots hg).mpr
      rw [IsRoot, eval_period]
      exact MO497120UniformHasse.period_zero p hp hp3 hmix x ((eval_fiber x).symm.trans hx)
    have hm : ¬ 1 < (fiberPolynomial K).rootMultiplicity x :=
      fun hm => root_simple h351 hx ((one_lt_rootMultiplicity_iff_isRoot hf).1 hm).2
    rw [count_roots]
    exact le_trans (Nat.le_of_not_gt hm) (Multiset.count_pos.mpr hr)
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

/-- Divisibility over the base field, hence Hasse vanishing in its quartic quotient. -/
theorem fiber_dvd_period {K : Type} [Field K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    fiberPolynomial K ∣ periodPolynomial K p := by
  let L := AlgebraicClosure K
  let e : K →+* L := algebraMap K L
  have : CharP L p := ⟨fun n => by
    rw [← map_natCast e n, ← map_zero e, e.injective.eq_iff]
    exact CharP.cast_eq_zero_iff K p n⟩
  have h13 : p ≠ 13 := by
    intro he
    subst p
    norm_num at hmix
  have h351 : (351 : L) ≠ 0 := by
    change (↑(351 : ℕ) : L) ≠ 0
    rw [ne_eq, CharP.cast_eq_zero_iff L p, show 351 = 3^3*13 by decide, hp.dvd_mul]
    rintro (h | h)
    · have h' := hp.dvd_of_dvd_pow h
      have h'' := Nat.le_of_dvd (by decide : 0 < 3) h'
      omega
    · exact h13 ((Nat.dvd_prime (by decide : Nat.Prime 13)).1 h |>.resolve_left hp.ne_one)
  have h := fiber_dvd_over_closure (K := L) p hp hp3 h351 hmix
  have hmap_fiber : (fiberPolynomial K).map e = fiberPolynomial L := by
    simp [fiberPolynomial, e, map_ofNat]
  have hmap_period (n : ℕ) : (periodPolynomial K n).map e = periodPolynomial L n := by
    induction n with
    | zero => simp [periodPolynomial, MO497120QuotientHasse.partialSum]
    | succ n ih =>
      simp only [periodPolynomial, MO497120QuotientHasse.partialSum, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, map_X, map_intCast] at *
      rw [ih, Polynomial.map_intCast, C_eq_intCast]
  exact (Polynomial.map_dvd_map' e).1 (by rwa [hmap_fiber, hmap_period])


private theorem period_map {R S : Type} [CommRing R] [CommRing S]
    (e : R →+* S) (n : ℕ) (x : R) :
    e (MO497120PlanePeriod.period (R := R) n x) =
      MO497120PlanePeriod.period (R := S) n (e x) := by
  induction n with
  | zero => simp [MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
  | succ n ih =>
    simp only [MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
      map_add, map_mul, map_pow, map_intCast] at *
    rw [ih]

private theorem fiber_map {R S : Type} [CommRing R] [CommRing S]
    (e : R →+* S) (x : R) :
    e (MO497120CMClass.fiber (R := R) x) = MO497120CMClass.fiber (R := S) (e x) := by
  simp [MO497120CMClass.fiber, map_ofNat]

theorem period_zero_char_p_ring {R : Type} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (x : R) (hx : MO497120CMClass.fiber (R := R) x = 0) :
    MO497120PlanePeriod.period (R := R) p x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let e : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have evf : (fiberPolynomial (ZMod p)).eval₂ e x = 0 := by
    simpa only [fiberPolynomial, MO497120CMClass.fiber, eval₂_add, eval₂_sub, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eval₂_ofNat, map_ofNat] using hx
  have evp (n : ℕ) :
      (periodPolynomial (ZMod p) n).eval₂ e x = MO497120PlanePeriod.period (R := R) n x := by
    induction n with
    | zero => simp [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
    | succ n ih =>
      simp only [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
        eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, map_intCast] at *
      rw [ih, ← C_eq_intCast, eval₂_C, map_intCast, mul_comm]
  obtain ⟨f, hf⟩ := fiber_dvd_period (K := ZMod p) p hp hp3 hmix
  rw [← evp, hf, eval₂_mul, evf, zero_mul]

/-- Arithmetic input A=p*k for the mixed-characteristic pullback. -/
theorem period_dvd_of_fiber_dvd {R : Type} [CommRing R] (p : ℕ)
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (x : R) (hx : (p : R) ∣ MO497120CMClass.fiber (R := R) x) :
    (p : R) ∣ MO497120PlanePeriod.period (R := R) p x := by
  by_cases hunit : IsUnit (p : R)
  · exact hunit.dvd
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let : Fact p.Prime := ⟨hp⟩
  have : CharP (R ⧸ I) p := CharP.quotient R p hunit
  have he : q (MO497120CMClass.fiber (R := R) x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  rw [fiber_map] at he
  have h := period_zero_char_p_ring p hp hp3 hmix (q x) he
  rw [← period_map q] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end MO497120HasseDescent

namespace MO497120CMLocalPullback
variable {R : Type} [Lean.Grind.CommRing R]

def delta (x : R) := 1 - 10*x + 9*x^2
def fiber (x : R) := (delta x)^2 + 11*x*delta x + x^2
def invDelta (x : R) :=
  let u := 10 - 9*x
  delta x + 2*u*x - u^2*(delta x+11*x)

theorem fiber_quartic (x : R) :
    fiber x = 81*x^4-81*x^3+9*x^2-9*x+1 := by
  unfold fiber delta
  grind

-- Integral Bezout certificate. It applies in mixed characteristic and
-- on the nonreduced CM fiber as well as on its geometric points.
theorem fiber_bezout (x : R) :
    delta x * invDelta x = 1-(10-9*x)^2*fiber x := by
  unfold invDelta fiber delta
  grind

theorem inverse_on_residual_fiber (x p h : R) (hp : p^2 = 0)
    (hf : fiber x = p*h) :
    delta x * (invDelta x * (1+(10-9*x)^2*p*h)) = 1 := by
  have he := fiber_bezout x
  rw [hf] at he
  calc
    _ = (delta x*invDelta x)*(1+(10-9*x)^2*p*h) := by grind
    _ = 1 := by rw [he]; grind

private theorem inverse_power (d i : R) (hi : d*i=1) (n : Nat) :
    d^n*i^n=1 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]
    calc
      _ = (d^n*i^n)*(d*i) := by grind
      _ = 1 := by rw [ih,hi]; grind

-- The defect and cleared Frobenius relation are obtained from the two
-- arithmetic comparisons in Calderon's Lemma 2.4. No cusp inputs.
theorem local_pullback (m n : Nat) (d i p A B C D N k e t : R)
    (hi : d*i=1) (ha : A=p*k) (hD : D=d^n+p*t)
    (defect : d^m*B=A^2+p*C) (cleared : D*C=A*N+p*e) :
    B=p^2*(i^m*(k^2+i^n*(k*N+e-t*C))) := by
  have hC : d^n*C=p*(k*N+e-t*C) := by rw [hD,ha] at cleared; grind
  have cn : C=i^n*(p*(k*N+e-t*C)) := by
    calc
      C = (d^n*i^n)*C := by rw [inverse_power d i hi n]; grind
      _ = i^n*(d^n*C) := by grind
      _ = _ := by rw [hC]
  calc
    B = (d^m*i^m)*B := by rw [inverse_power d i hi m]; grind
    _ = i^m*(d^m*B) := by grind
    _ = _ := by rw [defect,ha,cn]; grind

theorem cm_pullback_mod_square (m n : Nat) (x p A B C D N k e t h : R)
    (hp : p^2=0) (hf : fiber x=p*h) (ha : A=p*k)
    (hD : D=(delta x)^n+p*t) (defect : (delta x)^m*B=A^2+p*C)
    (cleared : D*C=A*N+p*e) : B=0 := by
  have hB := local_pullback m n _ _ _ _ _ _ _ _ _ _ _
    (inverse_on_residual_fiber x p h hp hf) ha hD defect cleared
  rw [hp] at hB
  grind

private def coeffs (domb : Bool) : List Nat :=
  (List.range 7).map fun n =>
    ((List.range (n+1)).map fun j =>
      MO497120PrimeChoose.choose n j ^ 2 * MO497120PrimeChoose.choose (2*j) j *
        (if domb then MO497120PrimeChoose.choose (2*(n-j)) (n-j) else 1)).sum

private theorem coefficients7 :
    coeffs false = [1,3,15,93,639,4653,35169] ∧
    coeffs true = [1,4,28,256,2716,31504,387136] := by decide +kernel

private def eval (x : R) : List Nat → R
  | [] => 0
  | c :: rest => OfNat.ofNat c + x*eval x rest

def zagier7 (x : R) : R := eval x (coeffs false)
def domb7 (r : R) : R := eval r (coeffs true)

theorem zagier7_cm (x h : R) (hx : fiber x=7*h) :
    ∃ k : R, zagier7 x=7*k := by
  refine ⟨(1+5*x+2*x^2)*h+x+7*x^2+21*x^3+135*x^4+630*x^5+5001*x^6, ?_⟩
  have hp := fiber_quartic x
  unfold zagier7
  rw [coefficients7.1]
  simp only [eval]
  grind

-- Valid for any lift of the residual Domb parameter, across all residue
-- extensions. This fixed-prime result takes no arithmetic congruence as input.
theorem domb7_cm (r h : R) (hr : r^2-11*r+1=7*h) :
    ∃ k : R, domb7 r=49*k := by
  refine ⟨-113662907+1239872148*r +
    h*(775575792+292427720*r) + h^2*(140451900+8548496*r+387136*r^2), ?_⟩
  unfold domb7
  rw [coefficients7.2]
  simp only [eval]
  have cert : 1+4*r+28*r^2+256*r^3+2716*r^4+31504*r^5+387136*r^6 =
      49*(-113662907+1239872148*r) +
      7*(r^2-11*r+1)*(775575792+292427720*r) +
      (r^2-11*r+1)^2*(140451900+8548496*r+387136*r^2) := by grind
  rw [hr] at cert
  grind

end MO497120CMLocalPullback

namespace MO497120Trace
open OMA.S_mo_497120
variable {R : Type*} [CommRing R]

private theorem root_step (r : R) (h : r^2 = 11*r-1) (k : ℕ) :
    r^(k+2) = 11*r^(k+1)-r^k := by rw [pow_add, h, pow_succ]; ring

theorem trace (r s : R) (hs : r+s=11) (hr : r^2=11*r-1) (ht : s^2=11*s-1) (k : ℕ) :
    (v k : R) = r^k+s^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [v]; ring
  | one => simpa [v] using hs.symm
  | more k h0 h1 =>
    simp only [v, Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [h0,h1,root_step r hr k,root_step s ht k]; ring

def transform (m : ℕ) (r : R) := ∑ k ∈ Finset.range m, (D k : R)*r^k

theorem weighted_trace (m : ℕ) (r s : R) (hs : r+s=11)
    (hr : r^2=11*r-1) (ht : s^2=11*s-1) :
    (∑ k ∈ Finset.range m, (D k : R)*(v k : R)) = transform m r + transform m s := by
  unfold transform
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [trace r s hs hr ht k, mul_add])

theorem split17 :
    (94 : ZMod 289)^2 = 11*94-1 ∧ (206 : ZMod 289)^2 = 11*206-1 ∧
    (94 : ZMod 289)+206 = 11 ∧
    transform 17 (94 : ZMod 289) = 0 ∧ transform 17 (206 : ZMod 289) = 0 := by decide +kernel
end MO497120Trace

namespace MO497120CorrectionTransfer

open OMA.S_mo_497120
open MO497120CMLocalPullback (delta invDelta)

variable {R : Type} [CommRing R]

/-- The actual Domb polynomial with Calderon's denominators cleared. -/
def clearedDomb (p : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range p, (D k : R) * (-x)^k * delta x^(p-1-k)

def dombValue (p : ℕ) (r : R) : R :=
  ∑ k ∈ Finset.range p, (D k : R) * r^k

theorem cleared_eq (p : ℕ) (x i : R) (hi : delta x * i = 1) :
    delta x^(p-1) * dombValue p (-x*i) = clearedDomb p x := by
  unfold clearedDomb dombValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ p-1 := by have := Finset.mem_range.mp hk; omega
  conv_lhs => rw [show p-1 = p-1-k+k by omega, pow_add, mul_pow]
  calc
    _ = (D k : R) * (-x)^k * delta x^(p-1-k) * (delta x*i)^k := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hi, one_pow, mul_one]

/-- The arithmetic correction and cleared Frobenius relation imply the actual
modulo-square evaluation. The Hasse divisibility and the denominator inverse
are derived from the exact upstream prime condition and CM fiber. -/
theorem transfer (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x C Df N e t : R) (hpsq : (p : R)^2 = 0)
    (hx : MO497120CMClass.fiber x = 0)
    (hDf : Df = delta x^p + (p : R)*t)
    (defect : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 + (p : R)*C)
    (correction : Df*C = MO497120PlanePeriod.period p x*N + (p : R)*e) :
    dombValue p (-x*invDelta x) = 0 := by
  have hf : MO497120CMLocalPullback.fiber x = 0 := by
    rwa [MO497120CMLocalPullback.fiber_quartic]
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, hf, mul_zero, sub_zero]
  obtain ⟨k, hk⟩ := MO497120HasseDescent.period_dvd_of_fiber_dvd p pp (by omega) hj x
    (hx.symm ▸ dvd_zero (p : R))
  rw [← cleared_eq p x (invDelta x) hi] at defect
  have h := MO497120CMLocalPullback.local_pullback (p-1) p (delta x) (invDelta x)
    (p : R) (MO497120PlanePeriod.period p x) (dombValue p (-x*invDelta x)) C Df N k e t
    hi hk hDf defect correction
  simpa only [hpsq, zero_mul] using h

/-- The rational CM pullback parameter satisfies the upstream Lucas quadratic. -/
theorem lucas_root (x : R) (hx : MO497120CMClass.fiber x = 0) :
    (-x*invDelta x)^2 = 11*(-x*invDelta x)-1 := by
  have hf : MO497120CMLocalPullback.fiber x = 0 := by
    rwa [MO497120CMLocalPullback.fiber_quartic]
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, hf, mul_zero, sub_zero]
  unfold MO497120CMLocalPullback.fiber at hf
  linear_combination (invDelta x)^2 * hf -
    (delta x * invDelta x + 1 + 11*x*invDelta x) * hi

/-- Vanishing at both roots gives the exact integer trace divisibility. -/
theorem exact_trace_of_root_values (p : ℕ) [CharP R (p^2)]
    (r s : R) (hs : r+s=11) (hr : r^2=11*r-1) (ht : s^2=11*s-1)
    (h₁ : dombValue p r=0) (h₂ : dombValue p s=0) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  have h := MO497120Trace.weighted_trace p r s hs hr ht
  change _ = dombValue p r + dombValue p s at h
  rw [h₁, h₂, add_zero] at h
  simp only [← Int.cast_mul, ← Int.cast_sum] at h
  exact_mod_cast (CharP.intCast_eq_zero_iff R (p^2) _).1 h

/-- A square of a gauged period congruent to the original period produces
the correction term in (2.9). -/
theorem correction_of_gauged_square (p : ℕ) (x g : R)
    (hp : (p : R)^2 = 0)
    (h : (p : R) ∣ g - MO497120PlanePeriod.period p x)
    (hsq : clearedDomb p x = g^2) :
    ∃ q : R, clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q := by
  obtain ⟨r, hr⟩ := h
  refine ⟨2*r, ?_⟩
  have hg : g = MO497120PlanePeriod.period p x + (p : R)*r := by
    linear_combination hr
  rw [hsq, hg]
  linear_combination r^2*hp

/-- Equation (2.9) evaluated at one CM root suffices for that Domb value. -/
theorem of_lemma24_at_root (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x q : R) (hpsq : (p : R)^2 = 0) (hx : MO497120CMClass.fiber x = 0)
    (heq : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q) :
    dombValue p (-x*invDelta x) = 0 := by
  let a := MO497120PlanePeriod.period p x
  apply transfer p pp hp hj x (a*q) (delta x^p) (delta x^p*q) 0 0 hpsq hx
  · simp
  · calc
      _ = a^2 + (p : R)*a*q := heq
      _ = _ := by ring
  · ring

/-- Exact upstream conclusion from the two CM evaluations of Calderon's
polynomial identity in a common ring of characteristic p². -/
theorem of_lemma24_at_both_roots (p : ℕ) [CharP R (p^2)]
    (pp : p.Prime) (hp : 17 ≤ p) (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x y qx qy : R) (hx : MO497120CMClass.fiber x = 0) (hy : MO497120CMClass.fiber y = 0)
    (hs : -x*invDelta x + -y*invDelta y = 11)
    (ex : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*qx)
    (ey : clearedDomb p y = (MO497120PlanePeriod.period p y)^2 +
      (p : R)*MO497120PlanePeriod.period p y*qy) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  have hpsq : (p : R)^2 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero R (p^2)
  exact exact_trace_of_root_values p _ _ hs (lucas_root x hx) (lucas_root y hy)
    (of_lemma24_at_root p pp hp hj x qx hpsq hx ex)
    (of_lemma24_at_root p pp hp hj y qy hpsq hy ey)

open Polynomial in
private theorem with_quadratic {T : Type} [CommRing T] [Nontrivial T] (a b : T)
    {P : Prop} (h : ∀ {S : Type} [CommRing S] [Nontrivial S] (f : T →+* S),
      Function.Injective f → ∀ z : S, z^2 = f a*z + f b → P) : P := by
  let g : T[X] := X^2 + (C (-a)*X + C (-b))
  have hg : g.Monic := monic_X_pow_add degree_linear_lt
  have dg : g.natDegree = 2 := by
    simpa only [g, C_1, one_mul, add_assoc] using
      (natDegree_quadratic (a := (1:T)) (b := -a) (c := -b) one_ne_zero)
  have inj : Function.Injective (AdjoinRoot.of g) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hg (C_ne_zero.mpr hne)
      (by rw [natDegree_C, dg]; decide) (by simpa using hc)
  let : Nontrivial (AdjoinRoot g) := Function.Injective.nontrivial inj
  apply h (AdjoinRoot.of g) inj (AdjoinRoot.root g)
  have e := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_neg, eval₂_C, map_neg] at e
  linear_combination e

private theorem normalized_cm (s z b : R) (hs : s^2=3*s+1) (hz : z^2=s*z-1)
    (hb : 3*b=1) :
    MO497120CMClass.fiber (z*b) = 0 ∧ -(z*b)*invDelta (z*b) = 1+3*s := by
  let x := z*b
  have hx : 3*x=z := by
    dsimp [x]
    linear_combination z*hb
  have hd : delta x = (3*s-10)*x := by
    unfold delta
    linear_combination hz + (3*x+z-s)*hx
  have hf : MO497120CMClass.fiber x = 0 := by
    change 81*x^4-81*x^3+9*x^2-9*x+1=0
    rw [← MO497120CMLocalPullback.fiber_quartic]
    unfold MO497120CMLocalPullback.fiber
    rw [hd]
    linear_combination 9*x^2*hs
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, MO497120CMLocalPullback.fiber_quartic]
    change 1 - _ * MO497120CMClass.fiber x = 1
    rw [hf, mul_zero, sub_zero]
  refine ⟨hf, ?_⟩
  have h : delta x*(1+3*s) = -x := by
    rw [hd]
    linear_combination 9*x*hs
  calc
    -x * invDelta x = (delta x * (1+3*s)) * invDelta x := by rw [h]
    _ = (1+3*s) * (delta x * invDelta x) := by ring
    _ = _ := by rw [hi, mul_one]

/-- A uniform proof of equation (2.9) for the actual coefficients gives the
exact upstream H2. Both CM roots are constructed in a ring of characteristic p²
by adjoining three monic quadratics. -/
theorem exact_h2_of_lemma24
    (lemma24 : ∀ (p : ℕ), p.Prime → 37 < p →
      ∀ {S : Type} [CommRing S] [CharP S (p^2)] (x : S), ∃ q : S,
        clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
          (p : S)*MO497120PlanePeriod.period p x*q) :
    OMA.R_mo_497120_R1.H2 := by
  intro p pp h17 hj
  by_cases hp : 37 < p
  · let : NeZero (p^2) := ⟨pow_ne_zero _ pp.ne_zero⟩
    let : Fact (1 < p^2) := ⟨by nlinarith [pp.two_le]⟩
    have cop : Nat.Coprime 3 p := ((pp.coprime_iff_not_dvd).2 (fun h =>
      (not_le_of_gt (show 3 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
    let u := ZMod.unitOfCoprime 3 (cop.pow_right 2)
    have hu : (3 : ZMod (p^2)) * ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) = 1 := by
      have he := ZMod.coe_unitOfCoprime 3 (cop.pow_right 2)
      change (u : ZMod (p^2)) = 3 at he
      rw [← he, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine with_quadratic (3 : ZMod (p^2)) 1 ?_
    intro A _ _ f fi s hs
    let : CharP A (p^2) := charP_of_injective_ringHom fi _
    have hs : s^2=3*s+1 := by simpa [map_ofNat] using hs
    refine with_quadratic s (-1 : A) ?_
    intro B _ _ g gi z hz
    let : CharP B (p^2) := charP_of_injective_ringHom gi _
    have hsB : (g s)^2=3*g s+1 := by simpa [map_ofNat] using congrArg g hs
    have hz : z^2=g s*z-1 := by simpa [sub_eq_add_neg] using hz
    refine with_quadratic (3-g s) (-1 : B) ?_
    intro S _ _ j ji w hw
    let : CharP S (p^2) := charP_of_injective_ringHom ji _
    let b := j (g (f ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2))))
    have hb : 3*b=1 := by
      simpa [b, map_ofNat] using congrArg (fun v => j (g (f v))) hu
    let a := j (g s)
    have ha : a^2=3*a+1 := by simpa [a, map_ofNat] using congrArg j hsB
    have ha' : (3-a)^2=3*(3-a)+1 := by linear_combination ha
    have hzS : (j z)^2=a*(j z)-1 := by simpa [a, map_ofNat] using congrArg j hz
    have hw : w^2=(3-a)*w-1 := by simpa [a, sub_eq_add_neg, map_ofNat] using hw
    obtain ⟨hzf, hzr⟩ := normalized_cm a (j z) b ha hzS hb
    obtain ⟨hwf, hwr⟩ := normalized_cm (3-a) w b ha' hw hb
    have hsum : -(j z*b)*invDelta (j z*b) + -(w*b)*invDelta (w*b) = 11 := by
      rw [hzr, hwr]
      ring
    obtain ⟨qx, hx⟩ := lemma24 p pp hp (j z*b)
    obtain ⟨qy, hy⟩ := lemma24 p pp hp (w*b)
    exact of_lemma24_at_both_roots p pp h17 hj _ _ qx qy hzf hwf hsum hx hy
  · exact MO497120H2Adapter.small_primes p pp h17 (by omega) hj

end MO497120CorrectionTransfer

namespace MO497120FiniteSquare
open Polynomial
open MO497120GaugedPeriod (gauged gaugeExponent)
variable {R : Type} [CommRing R]

noncomputable def del (c : R) : R[X] := 1 + C c * X + X^2

noncomputable def finitePoly (b : ℕ → R) (c : R) (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (m+1), (C (b j) * X^j) * del c^(m-j)

private theorem degree_del (c : R) : (del c).natDegree ≤ 2 := by
  have h : (C c * (X : R[X])).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le c 1
  have h1 : (1 + C c * (X : R[X])).natDegree ≤ 1 :=
    natDegree_add_le_of_le (by rw [natDegree_one]) h
  exact natDegree_add_le_of_le (h1.trans (by decide : 1 ≤ 2)) (natDegree_X_pow_le _)

private theorem reflect_del (c : R) : (del c).reflect 2 = del c := by
  unfold del
  rw [reflect_add, reflect_add, reflect_one, reflect_monomial]
  rw [show C c * X = C c * (X : R[X])^1 by rw [pow_one], reflect_C_mul_X_pow]
  rw [revAt_le (by decide : 1 ≤ 2), revAt_le (by decide : 2 ≤ 2)]
  norm_num
  ring

private theorem degree_term (b : R) (c : R) (j n : ℕ) :
    ((C b * X^j) * del c^n).natDegree ≤ j+2*n := by
  apply natDegree_mul_le_of_le
  · exact natDegree_C_mul_X_pow_le _ _
  · simpa [Nat.mul_comm] using natDegree_pow_le_of_le n (degree_del c)

private theorem reflect_del_pow (c : R) (n : ℕ) :
    (del c ^ n).reflect (2*n) = del c ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (show (del c ^ n).natDegree ≤ 2*n by
      simpa [Nat.mul_comm] using natDegree_pow_le_of_le n (degree_del c))
      (degree_del c), ih, reflect_del]

theorem finite_degree (b : ℕ → R) (c : R) (m : ℕ) :
    (finitePoly b c m).natDegree ≤ 2*m := by
  unfold finitePoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (degree_term (b j) c j (m-j)).trans (by omega)

theorem finite_reflect (b : ℕ → R) (c : R) (m : ℕ) :
    (finitePoly b c m).reflect (2*m) = finitePoly b c m := by
  unfold finitePoly
  have term (j : ℕ) (hj : j ≤ m) :
      ((C (b j) * X^j) * del c^(m-j)).reflect (2*m) =
        (C (b j) * X^j) * del c^(m-j) := by
    rw [show 2*m = 2*j + 2*(m-j) by omega,
      reflect_mul _ _ ((natDegree_C_mul_X_pow_le _ _).trans (show j ≤ 2*j by omega))
        (show (del c ^ (m-j)).natDegree ≤ 2*(m-j) by
          simpa [Nat.mul_comm] using natDegree_pow_le_of_le (m-j) (degree_del c)), reflect_C_mul_X_pow, reflect_del_pow]
    rw [revAt_le (show j ≤ 2*j by omega), show 2*j-j = j by omega]
  ext n
  rw [coeff_reflect, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg (fun f : R[X] => f.coeff n) (term j (by have := Finset.mem_range.mp hj; omega))
  simpa only [coeff_reflect] using h

open MO497120ReciprocalClosure (ix Sol)

theorem square_of_low (b : ℕ → R) (c p : R) (m : ℕ) (g : PowerSeries R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ (i : ℕ), i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hrec : Sol m p (fun k => PowerSeries.coeff k.toNat g))
    (h0 : PowerSeries.coeff 0 g = 1)
    (low : ∀ (k : ℕ), k ≤ m → (finitePoly b c m).coeff k = PowerSeries.coeff k (g^2)) :
    finitePoly b c m = (PowerSeries.trunc (m+1) g)^2 := by
  let G := PowerSeries.trunc (m+1) g
  have dG : G.natDegree ≤ m := Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt g m)
  obtain ⟨mirror, scale⟩ := MO497120ReciprocalClosure.reciprocal m p
    (fun k => PowerSeries.coeff k.toNat g) hp hm units hrec h0
  have gr : G.reflect m = C (PowerSeries.coeff m g) * G := by
    ext k
    rw [coeff_reflect, coeff_C_mul]
    by_cases hk : k ≤ m
    · rw [revAt_le hk]
      simp only [G, PowerSeries.coeff_trunc, if_pos (by omega : m-k < m+1),
        if_pos (by omega : k < m+1)]
      simpa only [Int.toNat_natCast, show ((m:ℤ)-k).toNat=m-k by omega] using mirror k hk
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [G, PowerSeries.coeff_trunc, show ¬ k < m+1 by omega]
  have sqr : (G^2).reflect (2*m) = G^2 := by
    rw [pow_two, two_mul, reflect_mul _ _ dG dG, gr, ← pow_two]
    rw [mul_pow, ← map_pow, show (PowerSeries.coeff m g)^2 = 1 from scale, map_one, one_mul, pow_two]
  have dSq : (G^2).natDegree ≤ 2*m := by
    simpa [Nat.mul_comm] using natDegree_pow_le_of_le 2 dG
  have low' (k : ℕ) (hk : k ≤ m) : (finitePoly b c m).coeff k = (G^2).coeff k := by
    rw [low k hk, pow_two, pow_two]
    simpa only [G, ← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (n := m+1) g g (by omega : k < m+1)
  ext k
  by_cases hk : k ≤ m
  · exact low' k hk
  by_cases htop : k ≤ 2*m
  · have f := congrArg (fun f : R[X] => f.coeff k) (finite_reflect b c m)
    have s := congrArg (fun f : R[X] => f.coeff k) sqr
    simp only [coeff_reflect, revAt_le htop] at f s
    rw [← f, ← s]
    exact low' _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((finite_degree b c m).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (dSq.trans_lt (by omega))]

open MO497120FiniteDescent (finite coeff_finite)
open MO497120GaugedPeriod (A delta)
open MO497120DombRecurrence (twisted)

private theorem rescale_C (c a : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  by_cases hn : n=0 <;> simp [PowerSeries.coeff_C, hn]

private theorem rescale_delta (u : R) (hu : 3*u=1) :
    PowerSeries.rescale u (delta : PowerSeries R) = (del (-10*u) : R[X]) := by
  have h : 9*u^2=1 := by linear_combination (3*u+1)*hu
  simp only [delta, del, map_add, map_sub, map_mul, map_pow, map_one, rescale_C,
    PowerSeries.rescale_X, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
  rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
  have h9 : PowerSeries.C (9:R) * (PowerSeries.C u ^ 2) = 1 := by
    rw [← map_pow, ← map_mul, h, map_one]
  rw [show PowerSeries.C (9:R) * (PowerSeries.C (u^2) * PowerSeries.X^2) =
    PowerSeries.X^2 by rw [← mul_assoc, map_pow, h9, one_mul]]
  simp only [← map_mul, neg_mul, map_neg]
  ring

theorem finite_rescale (u : R) (hu : 3*u=1) (m : ℕ) :
    (finitePoly (fun j => (twisted j : R)*u^j) (-10*u) m : PowerSeries R) =
      PowerSeries.rescale u (finite m) := by
  unfold finitePoly
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [finite, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C, map_sum, map_mul, map_pow, rescale_C, PowerSeries.rescale_X,
    rescale_delta u hu]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]

private theorem rescale_trunc (u : R) (f : PowerSeries R) (p : ℕ) :
    (PowerSeries.trunc p (PowerSeries.rescale u f) : PowerSeries R) =
      PowerSeries.rescale u (PowerSeries.trunc p f : PowerSeries R) := by
  ext n
  by_cases hn : n < p <;> simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hn]

private theorem rescale_inj (u : R) (hu : 3*u=1) :
    Function.Injective (PowerSeries.rescale u) := by
  intro f g h
  have hh := congrArg (PowerSeries.rescale (3:R)) h
  simpa only [PowerSeries.rescale_rescale, mul_comm u 3, hu,
    PowerSeries.rescale_one, RingHom.id_apply] using hh

theorem unscaled_square (p : ℕ) (pp : p.Prime) (hodd : Odd p) (hp : (p:R)^2=0)
    (h2 : IsUnit (2:R)) (u : R) (hu : 3*u=1)
    (units : ∀ (i : ℕ), i < p-1 → ∃ v : R, (3*(ix i+1)^2)*v=1) :
    finite (R:=R) (p-1) = (PowerSeries.trunc p (gauged (gaugeExponent p)) : R[X])^2 := by
  have eqp : p-1+1=p := by have := pp.two_le; omega
  let g := PowerSeries.rescale u (gauged (R:=R) (gaugeExponent p))
  have ix_eq (n : ℕ) : ix (R:=R) n = (n:R) := by
    induction n with
    | zero => simp [ix]
    | succ n ih => rw [ix, ih, Nat.cast_succ]
  have hm : (p:R)=ix (p-1)+1 := by rw [ix_eq, ← Nat.cast_succ, Nat.succ_eq_add_one, eqp]
  have hrec : Sol (p-1) (p:R) (fun k => PowerSeries.coeff k.toNat g) := by
    simpa only [g, PowerSeries.coeff_rescale] using
      MO497120GaugedPeriod.gaugedSol (p:R) (gaugeExponent p) (p-1)
        (MO497120GaugedPeriod.gauge_scalar p hodd hp) hp h2 u hu
  have low (k : ℕ) (hk : k ≤ p-1) :
      (finitePoly (fun j => (twisted j : R)*u^j) (-10*u) (p-1)).coeff k =
        PowerSeries.coeff k (g^2) := by
    have h := (PowerSeries.X_pow_dvd_iff.mp
      (MO497120GaugedPeriod.gauge_square_low p pp hodd hp)) k (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [← Polynomial.coeff_coe, finite_rescale u hu, PowerSeries.coeff_rescale,
      coeff_finite _ _ hk, eqp, ← h]
    simp only [g, ← map_pow, PowerSeries.coeff_rescale]
  have sq := square_of_low (fun j => (twisted j : R)*u^j) (-10*u) (p:R) (p-1) g
    hp hm units hrec (by simp [g, MO497120GaugedPeriod.gauged_constant]) low
  have sq' := congrArg (fun f : R[X] => (f : PowerSeries R)) sq
  simp only [finite_rescale u hu, Polynomial.coe_pow, eqp, g, rescale_trunc, ← map_pow] at sq'
  exact rescale_inj u hu sq'

private theorem unit_at_prime (p a : ℕ) [CharP R (p^2)]
    (pp : p.Prime) (ha : 0 < a) (hlt : a < p) : IsUnit (a:R) := by
  have hn : ¬p ∣ a := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd ha hd)
  have hc : a.Coprime (p^2) := ((pp.coprime_iff_not_dvd.2 hn).symm).pow_right 2
  let e : ZMod (p^2) →+* R := ZMod.castHom (dvd_refl _) R
  have h := (ZMod.unitOfCoprime a hc).isUnit.map e
  rw [ZMod.coe_unitOfCoprime, map_natCast] at h
  exact h

theorem unscaled_square_char (p : ℕ) [CharP R (p^2)] (pp : p.Prime) (hp : 3 < p) :
    finite (R:=R) (p-1) = (PowerSeries.trunc p (gauged (gaugeExponent p)) : R[X])^2 := by
  have h2 : IsUnit (2:R) := unit_at_prime p 2 pp (by decide) (by omega)
  have h3 : IsUnit (3:R) := unit_at_prime p 3 pp (by decide) hp
  have hp2 : (p:R)^2=0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero R (p^2)]
  obtain ⟨u, hu⟩ := h3.exists_right_inv
  refine unscaled_square p pp (pp.odd_of_ne_two (by omega)) hp2 h2 u hu ?_
  intro i hi
  have ix_eq (n : ℕ) : ix (R:=R) n = (n:R) := by
    induction n with
    | zero => simp [ix]
    | succ n ih => rw [ix, ih, Nat.cast_succ]
  rw [ix_eq, ← Nat.cast_succ]
  exact (h3.mul ((unit_at_prime p (i+1) pp (by omega) (by omega)).pow 2)).exists_right_inv

end MO497120FiniteSquare

namespace MO497120CorrectionEvaluation
open Polynomial
open MO497120GaugedPeriod (A gauged gaugeExponent)
open MO497120FiniteDescent (finite trunc_gauge_eval_dvd)
open MO497120CorrectionTransfer (clearedDomb)

variable {R : Type} [CommRing R]

/-- Polynomial version of the unnormalized denominator-cleared truncation. -/
noncomputable def unscaledFinite (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (m+1),
    C (MO497120DombRecurrence.twisted j : R) * X^j *
      (1 - C 10*X + C 9*X^2)^(m-j)

theorem coe_unscaledFinite (m : ℕ) :
    ((unscaledFinite (R:=R) m : R[X]) : PowerSeries R) = finite m := by
  rw [unscaledFinite, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X,
    finite, MO497120GaugedPeriod.delta]

theorem eval_unscaledFinite (p : ℕ) (hp : 0 < p) (x : R) :
    (unscaledFinite (R:=R) (p-1)).eval x = clearedDomb p x := by
  unfold unscaledFinite clearedDomb
  rw [show p-1+1=p by omega, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_sub, eval_one,
    MO497120CMLocalPullback.delta, MO497120DombRecurrence.twisted, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, MO497120H2Adapter.domb_eq_D]
  rw [neg_eq_neg_one_mul x, mul_pow]
  ring

private theorem period_eq_zagier (n : ℕ) :
    MO497120BinomialODE.period n = MO497120PlanePeriod.zagier n := rfl

private theorem partialSum_eq_sum (f : ℕ → R) (n : ℕ) :
    MO497120QuotientHasse.partialSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [MO497120QuotientHasse.partialSum]
  | succ n ih => rw [MO497120QuotientHasse.partialSum, ih, Finset.sum_range_succ]

theorem eval_trunc_A (p : ℕ) (x : R) :
    (PowerSeries.trunc p (A : PowerSeries R)).eval x = MO497120PlanePeriod.period p x := by
  rw [← eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, MO497120PlanePeriod.period,
    partialSum_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [A, period_eq_zagier, mul_comm]

/-- Finite square implies the explicit coefficient correction of Lemma 2.4 at every point. -/
theorem correction_of_square (p : ℕ) (hp : p.Prime) (hpsq : (p : R)^2 = 0)
    (h : finite (R:=R) (p-1) =
      ((PowerSeries.trunc p (gauged (R:=R) (gaugeExponent p)))^2 : R[X]))
    (x : R) :
    ∃ q : R, clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q := by
  let G := PowerSeries.trunc p (gauged (R:=R) (gaugeExponent p))
  have hg : unscaledFinite (R:=R) (p-1) = G^2 := by
    apply Polynomial.coe_injective R
    rw [coe_unscaledFinite]
    exact h
  have he := congrArg (eval x) hg
  rw [eval_unscaledFinite p hp.pos x, eval_pow] at he
  obtain ⟨k, hk⟩ := trunc_gauge_eval_dvd p hp x
  change G.eval x - _ = _ at hk
  rw [eval_trunc_A] at hk
  refine ⟨2*k, ?_⟩
  rw [he, sub_eq_iff_eq_add.mp hk]
  linear_combination k^2*hpsq

end MO497120CorrectionEvaluation

/-!
# MO497120.R1.H2

Formalization of the mixed-character Domb supercongruence proved by Kevin
Calderon in *Supercongruences for Domb Numbers*, arXiv:2610.04772v1,
Theorem 1.3(ii). The proof establishes the transfer in Lemma 2.4 by
formal power series and a reciprocal polynomial square.
-/

namespace MO497120H2

theorem lemma24 (p : ℕ) (pp : p.Prime) (hp : 3 < p)
    {R : Type} [CommRing R] [CharP R (p^2)] (x : R) :
    ∃ q : R, MO497120CorrectionTransfer.clearedDomb p x =
      (MO497120PlanePeriod.period p x)^2 + (p:R)*MO497120PlanePeriod.period p x*q := by
  have hp2 : (p:R)^2 = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero R (p^2)]
  exact MO497120CorrectionEvaluation.correction_of_square p pp hp2
    (by simpa only [Polynomial.coe_pow] using
      (MO497120FiniteSquare.unscaled_square_char (R:=R) p pp hp)) x

theorem main : OMA.R_mo_497120_R1.H2 := by
  apply MO497120CorrectionTransfer.exact_h2_of_lemma24
  intro p pp hp R _ _ x
  exact lemma24 p pp (by omega) x

end MO497120H2

end
end

/- Lucas -/
section
/- Calderon §4: the Lucas divided difference. We cancel via the integer
discriminant 117, so no field or unramified extension is needed here. -/
namespace Vision
open OMA.S_mo_497120
variable {R : Type} [CommRing R]

private theorem step (r : R) (h : r^2 = 11*r-1) (k : ℕ) :
    r^(k+2) = 11*r^(k+1)-r^k := by rw [pow_add, h, pow_succ]; ring

theorem uDiff (r s : R) (hr : r^2=11*r-1) (ht : s^2=11*s-1) (k : ℕ) :
    (r-s)*(u k : R) = r^k-s^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [u]
  | one => simp [u]
  | more k h0 h1 =>
    simp only [u, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [step r hr k, step s ht k]
    linear_combination 11 * h1 - h0

theorem exact_u (p e : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    {R : Type} [CommRing R] [CharP R (p^e)]
    (r s : R) (hs : r+s=11) (hr : r^2=11*r-1) (ht : s^2=11*s-1)
    (he : (∑ k ∈ Finset.range p, (D k : R)*r^k) = ∑ k ∈ Finset.range p, (D k : R)*s^k) :
    (p : ℤ)^e ∣ ∑ k ∈ Finset.range p, D k * u k := by
  have hd : (r-s)^2 = 117 := by
    linear_combination 2*hr + 2*ht + (11-r-s)*hs
  let n : ℤ := ∑ k ∈ Finset.range p, D k * u k
  have hz : (r-s)*(n : R) = 0 := by
    unfold n
    rw [Int.cast_sum, Finset.mul_sum]
    refine Eq.trans ?_ (sub_eq_zero.mpr he)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, mul_left_comm, uDiff r s hr ht, mul_sub]
  have hzero : ((117*n : ℤ) : R) = 0 := by
    rw [Int.cast_mul, Int.cast_ofNat, ← hd, sq, mul_assoc, hz, mul_zero]
  have c : Nat.Coprime p 117 := by
    rw [show 117 = 3*3*13 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> apply pp.coprime_iff_not_dvd.mpr <;> intro h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  have cop : IsCoprime ((p:ℤ)^e) (117:ℤ) := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (c.pow_left e))
  apply cop.dvd_of_dvd_mul_left
  exact_mod_cast (CharP.intCast_eq_zero_iff R (p^e) _).mp hzero
end Vision
end

/- Mixed -/
section
/-!
Mixed-character part of MO497120.R1.H1. The ring construction below
adapts the private auxiliary lemmas in ATLAS's MO497120.R1.H2 proof.
Calderon's square identity gives zero for both Domb evaluations here.
Unlike the H2 trace, H1 uses their divided difference.
-/

noncomputable section

namespace Vision
open OMA.S_mo_497120
open MO497120CMLocalPullback (delta invDelta)
open MO497120CorrectionTransfer

variable {R : Type} [CommRing R]

open Polynomial in
private theorem with_quadratic {T : Type} [CommRing T] [Nontrivial T] (a b : T)
    {P : Prop} (h : ∀ {S : Type} [CommRing S] [Nontrivial S] (f : T →+* S),
      Function.Injective f → ∀ z : S, z^2 = f a*z + f b → P) : P := by
  let g : T[X] := X^2 + (C (-a)*X + C (-b))
  have hg : g.Monic := monic_X_pow_add degree_linear_lt
  have dg : g.natDegree = 2 := by
    simpa only [g, C_1, one_mul, add_assoc] using
      (natDegree_quadratic (a := (1:T)) (b := -a) (c := -b) one_ne_zero)
  have inj : Function.Injective (AdjoinRoot.of g) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hg (C_ne_zero.mpr hne)
      (by rw [natDegree_C, dg]; decide) (by simpa using hc)
  let : Nontrivial (AdjoinRoot g) := Function.Injective.nontrivial inj
  apply h (AdjoinRoot.of g) inj (AdjoinRoot.root g)
  have e := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_neg, eval₂_C, map_neg] at e
  linear_combination e

private theorem normalized_cm (s z b : R) (hs : s^2=3*s+1) (hz : z^2=s*z-1)
    (hb : 3*b=1) :
    MO497120CMClass.fiber (z*b) = 0 ∧ -(z*b)*invDelta (z*b) = 1+3*s := by
  let x := z*b
  have hx : 3*x=z := by
    dsimp [x]
    linear_combination z*hb
  have hd : delta x = (3*s-10)*x := by
    unfold delta
    linear_combination hz + (3*x+z-s)*hx
  have hf : MO497120CMClass.fiber x = 0 := by
    change 81*x^4-81*x^3+9*x^2-9*x+1=0
    rw [← MO497120CMLocalPullback.fiber_quartic]
    unfold MO497120CMLocalPullback.fiber
    rw [hd]
    linear_combination 9*x^2*hs
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, MO497120CMLocalPullback.fiber_quartic]
    change 1 - _ * MO497120CMClass.fiber x = 1
    rw [hf, mul_zero, sub_zero]
  refine ⟨hf, ?_⟩
  have h : delta x*(1+3*s) = -x := by
    rw [hd]
    linear_combination 9*x*hs
  calc
    -x * invDelta x = (delta x * (1+3*s)) * invDelta x := by rw [h]
    _ = (1+3*s) * (delta x * invDelta x) := by ring
    _ = _ := by rw [hi, mul_one]


/-- The same quadratic tower works uniformly at every positive precision.
The only required input is equality of the Domb evaluations at the two
conjugate CM parameters. -/
theorem of_cm_equality (p e : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (he : e ≠ 0)
    (eval_eq : ∀ {S : Type} [CommRing S] [Nontrivial S] [CharP S (p^e)] (x y : S),
      MO497120CMClass.fiber x = 0 → MO497120CMClass.fiber y = 0 →
      -x*invDelta x + -y*invDelta y = 11 →
      dombValue p (-x*invDelta x) = dombValue p (-y*invDelta y)) :
    (p : ℤ)^e ∣ ∑ k ∈ Finset.range p, D k * u k := by
  let : NeZero (p^e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let : Fact (1 < p^e) := ⟨one_lt_pow₀ pp.one_lt he⟩
  have cop : Nat.Coprime 3 p := ((pp.coprime_iff_not_dvd).2 (fun h =>
    (not_le_of_gt (show 3 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
  let u := ZMod.unitOfCoprime 3 (cop.pow_right e)
  have hu : (3 : ZMod (p^e)) * ((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e)) = 1 := by
    have he := ZMod.coe_unitOfCoprime 3 (cop.pow_right e)
    change (u : ZMod (p^e)) = 3 at he
    rw [← he, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine with_quadratic (3 : ZMod (p^e)) 1 ?_
  intro A _ _ f fi s hs
  let : CharP A (p^e) := charP_of_injective_ringHom fi _
  have hs : s^2=3*s+1 := by simpa [map_ofNat] using hs
  refine with_quadratic s (-1 : A) ?_
  intro B _ _ g gi z hz
  let : CharP B (p^e) := charP_of_injective_ringHom gi _
  have hsB : (g s)^2=3*g s+1 := by simpa [map_ofNat] using congrArg g hs
  have hz : z^2=g s*z-1 := by simpa [sub_eq_add_neg] using hz
  refine with_quadratic (3-g s) (-1 : B) ?_
  intro S _ _ j ji w hw
  let : CharP S (p^e) := charP_of_injective_ringHom ji _
  let b := j (g (f ((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))))
  have hb : 3*b=1 := by
    simpa [b, map_ofNat] using congrArg (fun v => j (g (f v))) hu
  let a := j (g s)
  have ha : a^2=3*a+1 := by simpa [a, map_ofNat] using congrArg j hsB
  have ha' : (3-a)^2=3*(3-a)+1 := by linear_combination ha
  have hzS : (j z)^2=a*(j z)-1 := by simpa [a, map_ofNat] using congrArg j hz
  have hw : w^2=(3-a)*w-1 := by simpa [a, sub_eq_add_neg, map_ofNat] using hw
  obtain ⟨hzf, hzr⟩ := normalized_cm a (j z) b ha hzS hb
  obtain ⟨hwf, hwr⟩ := normalized_cm (3-a) w b ha' hw hb
  have hsum : -(j z*b)*invDelta (j z*b) + -(w*b)*invDelta (w*b) = 11 := by
    rw [hzr, hwr]
    ring
  exact exact_u p e pp hp _ _ hsum (lucas_root _ hzf) (lucas_root _ hwf)
    (eval_eq _ _ hzf hwf hsum)

/-- Opposite quadratic characters, with no finite-prime shortcut. -/
theorem mixed (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (hm : jacobiSym p 3 = - jacobiSym p 13) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * u k := by
  apply of_cm_equality p 2 pp hp (by decide)
  intro S _ _ _ x y hzf hwf _
  obtain ⟨qx, hx⟩ := MO497120H2.lemma24 p pp (by omega) x
  obtain ⟨qy, hy⟩ := MO497120H2.lemma24 p pp (by omega) y
  have hpsq : (p : S)^2 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero S (p^2)
  exact (of_lemma24_at_root p pp hp hm _ qx hpsq hzf hx).trans
    (of_lemma24_at_root p pp hp hm _ qy hpsq hwf hy).symm

end Vision
end
end

/- Roots -/
section
namespace Vision

/-- A quadratic correction with fixed denominator 2a squares the error ideal. -/
private theorem correct {R : Type} [CommRing R] (a t x : R) (ht : 2*a*t=1) :
    (x*(1-t*(x^2-a)))^2-a = (x^2-a)^2 * (x^2*t^2-2*t) := by
  linear_combination -(x^2-a)*ht

private theorem lift_square (p : ℕ) (pp : p.Prime) (a : ℤ)
    (ha : jacobiSym a p = 1) (hu : IsUnit (2*(a : ZMod (p^3)))) :
    ∃ x : ZMod (p^3), x^2 = a := by
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨z, hz⟩ := ZMod.isSquare_of_jacobiSym_eq_one ha
  have h : (p : ℤ) ∣ (z.val : ℤ)^2 - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hz, sq]
  obtain ⟨k,hk⟩ := h
  obtain ⟨t, ht⟩ := hu.exists_right_inv
  let x : ZMod (p^3) := z.val
  have hx : x^2 - (a : ZMod (p^3)) = p*(k : ZMod (p^3)) := by
    simpa [x] using congrArg (fun n : ℤ => (n : ZMod (p^3))) hk
  let y := x*(1-t*(x^2-a))
  refine ⟨y*(1-t*(y^2-a)), sub_eq_zero.mp ?_⟩
  rw [correct _ _ y ht, show y^2-(a : ZMod (p^3)) = _ from correct _ _ x ht, hx]
  have hz3 : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero]
  linear_combination ((p : ZMod (p^3))*k^4*(x^2*t^2-2*t)^2*(y^2*t^2-2*t))*hz3

private theorem small_unit (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (a : ℕ)
    (h : 0 < a) (h' : a < 17) : IsUnit (a : ZMod (p^3)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact (pp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd h hd; omega)).symm.pow_right 3

private theorem sqrt13 (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (h13 : jacobiSym p 13 = 1) :
    ∃ y : ZMod (p^3), y^2 = 13 := by
  have hj : jacobiSym (13 : ℤ) p = 1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a:=13) (by decide) (pp.odd_of_ne_two (by omega))
    simpa using h.trans h13
  have hu := (small_unit p pp hp 2 (by decide) (by decide)).mul (small_unit p pp hp 13 (by decide) (by decide))
  simpa using lift_square p pp 13 hj (by simpa using hu)

/-- Square roots for the split CM field and its real quadratic companion. -/
theorem cubic_roots (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1) :
    ∃ x y : ZMod (p^3), x^2 = -39 ∧ y^2 = 13 := by
  have odd := pp.odd_of_ne_two (by omega)
  have hj : jacobiSym (-3 : ℤ) p = 1 := by
    rw [jacobiSym.neg _ odd]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]
      simpa using (jacobiSym.quadratic_reciprocity_one_mod_four' (a:=3) (by decide) h).trans h3
    · rw [ZMod.χ₄_nat_three_mod_four h]
      have e := jacobiSym.quadratic_reciprocity_three_mod_four (a:=3) (by decide) h
      rw [h3] at e
      simpa [e] using congrArg (fun v : ℤ => -v) e
  have hu := (small_unit p pp hp 2 (by decide) (by decide)).mul (small_unit p pp hp 3 (by decide) (by decide)).neg
  obtain ⟨w,hw⟩ := lift_square p pp (-3) hj (by simpa using hu)
  obtain ⟨y,hy⟩ := sqrt13 p pp hp h13
  exact ⟨w*y, y, by rw [mul_pow, hw, hy]; norm_num, hy⟩

theorem lucas_roots (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (h13 : jacobiSym p 13 = 1) :
    ∃ r s : ZMod (p^3), r+s=11 ∧ r^2=11*r-1 ∧ s^2=11*s-1 := by
  obtain ⟨y,hy⟩ := sqrt13 p pp hp h13
  have hu : IsUnit (2 : ZMod (p^3)) := by simpa using small_unit p pp hp 2 (by decide) (by decide)
  obtain ⟨i,hi⟩ := hu.exists_right_inv
  refine ⟨(11+3*y)*i, (11-3*y)*i, ?_, ?_, ?_⟩
  · linear_combination 11*hi
  · linear_combination 9*i^2*hy + (119*i+33*y*i-1)*hi
  · linear_combination 9*i^2*hy + (119*i-33*y*i-1)*hi

end Vision
end

/- Cubic -/
section
/-!
Arithmetic for K. Calderon, Supercongruences for Domb Numbers, §4.
Construct the required representation by elementary reduction of binary forms
of determinant 39. No class-group classification is assumed.
-/
namespace Vision

theorem split39 (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1) :
    ∃ b c : ℤ, (p:ℤ)*c - b^2 = 39 := by
  have : Fact p.Prime := ⟨pp⟩
  have ho := pp.odd_of_ne_two (by omega)
  have h39 : jacobiSym p 39 = 1 := by
    have h := jacobiSym.mul_right (p:ℤ) 3 13
    rw [h3, h13] at h
    exact h
  have hneg : jacobiSym (-(↑(39 : ℕ) : ℤ)) p = 1 := by
    rw [jacobiSym.neg _ ho]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, ← jacobiSym.quadratic_reciprocity_one_mod_four h (by decide : Odd 39), h39, one_mul]
    · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 39 % 4 = 3) h, h39]
      norm_num
  obtain ⟨z, hz⟩ := ZMod.isSquare_of_jacobiSym_eq_one hneg
  let b := (z.val : ℤ)
  have hb : (b : ZMod p) = z := by simp [b]
  have hd : (p:ℤ) ∣ b^2 + 39 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hz ⊢
    rw [hb, sq, ← hz]; ring
  obtain ⟨c,hc⟩ := hd
  exact ⟨b,c,by linarith⟩

private theorem reduced_cases (a b c : ℤ) (ha : 0 < a) (hl : -a ≤ 2*b)
    (hr : 2*b ≤ a) (hc : a ≤ c) (hd : a*c-b^2=39) :
    (a=1 ∧ b=0 ∧ c=39) ∨ (a=3 ∧ b=0 ∧ c=13) ∨ (a=5 ∧ (b=1 ∨ b= -1) ∧ c=8) ∨ (2 ∣ a ∧ 2 ∣ c) := by
  have he : 3*a^2 ≤ 156 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) ha.le,
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
  have h7 : a ≤ 7 := by nlinarith
  have hb1 : -3 ≤ b := by omega
  have hb2 : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at * <;> omega

private def represented (p : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ b c x y : ℤ, (n:ℤ)*c-b^2=39 ∧ p = n*x^2+2*b*x*y+c*y^2

private theorem reduce39 (p : ℤ) (hex : ∃ n, represented p n) :
    ∃ a b c x y : ℤ, 0 < a ∧ -a ≤ 2*b ∧ 2*b ≤ a ∧ a ≤ c ∧
      a*c-b^2=39 ∧ p = a*x^2+2*b*x*y+c*y^2 := by
  classical
  let a := (Nat.find hex : ℤ)
  obtain ⟨ha,b,c,x,y,hd,hp⟩ := Nat.find_spec hex
  have apos : 0 < a := by dsimp [a]; omega
  change a*c-b^2=39 at hd
  change p = a*x^2+2*b*x*y+c*y^2 at hp
  let t := (b + a/2) / a
  let B := b - a*t
  let C := c - 2*b*t + a*t^2
  let X := x + t*y
  have hB : -a ≤ 2*B ∧ 2*B ≤ a := by
    have hm := Int.emod_add_mul_ediv (b + a/2) a
    have h0 := Int.emod_nonneg (b+a/2) apos.ne'
    have h1 := Int.emod_lt_of_pos (b+a/2) apos
    dsimp [B,t]; omega
  have hdet : a*C-B^2=39 := by unfold B C; linarith only [hd]
  have hval : p = a*X^2+2*B*X*y+C*y^2 := by unfold X B C; linarith only [hp]
  have Cpos : 0 < C := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos apos.le hh]
  have hnew : represented p C.toNat := by
    refine ⟨by omega, B, a, y, X, ?_, ?_⟩
    · rw [Int.toNat_of_nonneg Cpos.le, mul_comm]; exact hdet
    · rw [Int.toNat_of_nonneg Cpos.le]; linarith only [hval]
  have hmin := Nat.find_min' hex hnew
  exact ⟨a,B,C,X,y,apos,hB.1,hB.2,by dsimp [a]; omega,hdet,hval⟩

private theorem nonresidue (x y : ℤ) :
    (5*x^2 + 2*x*y + 8*y^2) % 3 ≠ 1 := by
  have hf : ∀ u v : ZMod 3, 5*u^2 + 2*u*v + 8*v^2 ≠ 1 := by decide
  intro h
  have he := congrArg (fun n : ℤ => (n : ZMod 3)) h
  change ((↑((5*x^2 + 2*x*y + 8*y^2) % (↑(3:ℕ) : ℤ) : ℤ)) : ZMod 3) = ((1 : ℤ) : ZMod 3) at he
  rw [ZMod.intCast_mod] at he
  push_cast at he
  exact hf _ _ he

/-- Calderon, Lemma 4.9 for the range of reduction H1. -/
theorem represent (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1) :
    ∃ r s : ℤ, (p : ℤ) = r^2 + 39*s^2 ∨ (p : ℤ) = 3*r^2 + 13*s^2 := by
  obtain ⟨b,c,hd⟩ := split39 p pp hp h3 h13
  have hex : ∃ n, represented p n := ⟨p, pp.pos, b,c,1,0,hd,by ring⟩
  obtain ⟨a,B,C,x,y,ha,hl,hr,hc,hd',he⟩ := reduce39 _ hex
  have hpm : (p:ℤ)%3 = 1 := by
    rw [jacobiSym.mod_left] at h3
    norm_num at h3
    have : (p:ℤ)%3 = 0 ∨ (p:ℤ)%3 = 1 ∨ (p:ℤ)%3 = 2 := by omega
    rcases this with h|h|h
    · rw [h] at h3; norm_num at h3
    · exact h
    · rw [h] at h3; norm_num at h3
  rcases reduced_cases a B C ha hl hr hc hd' with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,hb,rfl⟩|⟨⟨u,hu⟩,⟨v,hv⟩⟩
  · exact ⟨x,y,Or.inl (by linarith)⟩
  · exact ⟨x,y,Or.inr (by linarith)⟩
  · rcases hb with rfl|rfl
    · apply False.elim; apply nonresidue x y
      rw [← hpm]; congr 1; linarith
    · apply False.elim; apply nonresidue x (-y)
      rw [← hpm]; congr 1; linarith
  · have heven : (2:ℤ) ∣ p := by
      rw [he, hu, hv]
      exact ⟨u*x^2+B*x*y+v*y^2,by ring⟩
    have oddp := pp.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at oddp
    omega

/-- A single norm argument covers both representations and both CM points. -/
private theorem not_dvd_shift (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (u s e k : ℤ)
    (he : e = 1 ∨ e = 3) (hn : u^2+39*s^2=e*p)
    (hk : k = 0 ∨ k = 3 ∨ k = 21) : ¬ (p:ℤ) ∣ u + k*s := by
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp pp
  have small (a : ℤ) (ha : 0 < a) (has : a < (p:ℤ)) : ¬ (p:ℤ) ∣ a :=
    fun hw => has.not_ge (Int.le_of_dvd ha hw)
  have hex : ¬ (p:ℤ) ∣ (39+k^2) := by
    have h2 := small 2 (by decide) (by omega)
    have h3 := small 3 (by decide) (by omega)
    have h5 := small 5 (by decide) (by omega)
    have h13 := small 13 (by decide) (by omega)
    rcases hk with rfl|rfl|rfl
    · rw [show (39:ℤ)+0^2 = 3*13 by decide,prime.dvd_mul]; tauto
    · rw [show (39:ℤ)+3^2 = 2^4*3 by decide,prime.dvd_mul]
      exact fun h => h.elim (fun hd => h2 (prime.dvd_of_dvd_pow hd)) h3
    · rw [show (39:ℤ)+21^2 = 2^5*3*5 by decide,prime.dvd_mul,prime.dvd_mul]
      exact fun h => h.elim (fun hh => hh.elim (fun hd => h2 (prime.dvd_of_dvd_pow hd)) h3) h5
  rintro ⟨j,hj⟩
  have hdiv : (p:ℤ) ∣ (39+k^2)*s^2 := by
    refine ⟨e-j*(u-k*s), ?_⟩
    linear_combination hn - (u-k*s)*hj
  obtain ⟨b,hb⟩ := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hdiv).resolve_left hex)
  have hu : u = p*(j-k*b) := by rw [hb] at hj; linarith
  have hediv : (p:ℤ) ∣ e := by
    refine ⟨(j-k*b)^2+39*b^2, mul_right_cancel₀ prime.ne_zero ?_⟩
    rw [hu,hb] at hn
    linarith only [hn]
  exact small e (by omega) (by omega) hediv

theorem star (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (e r s : ℤ)
    (he : e = 1 ∨ e = 3) (hn : (e*r)^2+39*s^2=e*p) :
    (¬ (p:ℤ) ∣ e*r) ∧ (¬ (p:ℤ) ∣ e*r+3*s) ∧ (¬ (p:ℤ) ∣ e*r+21*s) := by
  have aux (k : ℤ) := not_dvd_shift p pp hp (e*r) s e k he hn
  exact ⟨by simpa using aux 0 (by decide), aux 3 (by decide), aux 21 (by decide)⟩
end Vision
end

/- MatrixCM -/
section
/- Calderon Lemma 2.6, integral part. The two Bezout coefficients
give the translation and both entries without a division. -/
namespace Vision

def Frame (p e A B C d s : ℤ) : Prop :=
  ∃ a b k : ℤ, p*a = d - A*s*k ∧ p*b = C*s + (d-B*s)*k ∧
    a*(d-B*s)-b*(-A*s) = e ∧ 6 ∣ -A*s ∧ e ∣ a ∧ e ∣ d-B*s ∧
    ∀ (R : Type) [CommRing R] (t : R), (A:R)*t^2 + B*t + C = 0 →
      (t+k)*(-(A:R)*s*t + (d-B*s)) = p*(a*t+b)

theorem frame {p e A B C d s : ℤ} (h : IsCoprime p (d-B*s))
    (hn : d*(d-B*s)+A*C*s^2 = e*p)
    (hA : 6 ∣ A) (hd : e ∣ d) (hs : e ∣ d-B*s) :
    Frame p e A B C d s := by
  obtain ⟨u,v,hu⟩ := h
  let k := -C*s*v
  let a := d*u + e*v
  let b := C*s*u
  have ha : p*a = d - A*s*k := by
    unfold a k
    linear_combination d*hu - v*hn
  have hb : p*b = C*s + (d-B*s)*k := by
    unfold b k
    linear_combination C*s*hu
  refine ⟨a,b,k,ha,hb,?_,dvd_mul_of_dvd_left (dvd_neg.mpr hA) _,
    dvd_add (dvd_mul_of_dvd_left hd u) (dvd_mul_right e v),hs,?_⟩
  · unfold a b
    linear_combination e*hu + u*hn
  · intro R _ t ht
    have ha' := congrArg (Int.cast : ℤ → R) ha
    have hb' := congrArg (Int.cast : ℤ → R) hb
    push_cast at ha' hb'
    linear_combination -(s:R)*ht - t*ha' - hb'

theorem paired {p e r s : ℤ} (he : e = 1 ∨ e = 3)
    (hn : (e*r)^2 + 39*s^2 = e*p)
    (h₁ : IsCoprime p (e*r + 3*s)) (h₂ : IsCoprime p (e*r + 21*s)) :
    Frame p e 48 (-6) 1 (e*r-3*s) s ∧
    Frame p e 96 (-42) 5 (e*r-21*s) s := by
  constructor
  · apply frame
    · convert h₁ using 2; ring
    · linear_combination hn
    · decide
    · rcases he with rfl|rfl <;> omega
    · rcases he with rfl|rfl <;> omega
  · apply frame
    · convert h₂ using 2; ring
    · linear_combination hn
    · decide
    · rcases he with rfl|rfl <;> omega
    · rcases he with rfl|rfl <;> omega
end Vision
end

/- UnitsCM -/
section
namespace Vision

theorem unitCast {p : ℕ} (pp : p.Prime) {m : ℤ} (h : ¬ (p:ℤ) ∣ m) :
    IsUnit (m : ZMod (p^3)) := by
  have cp := (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr h
  have c : IsCoprime ((p:ℤ)^3) m := cp.pow_left
  obtain ⟨a,b,hab⟩ := c
  have eq := congrArg (Int.cast : ℤ → ZMod (p^3)) hab
  push_cast at eq
  rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_add] at eq
  exact ⟨⟨_,_,(mul_comm _ _).trans eq,eq⟩,rfl⟩

theorem chooseUnit (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (a s : ℤ) (ha : ¬(p:ℤ) ∣ a) (x : ZMod (p^3)) (hx : x^2 = -39) :
    ∃ w : ZMod (p^3), w^2 = -39 ∧ IsUnit ((a : ZMod (p^3)) + (s : ZMod (p^3))*w) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ pp.ne_zero⟩
  by_cases h : (p:ℤ) ∣ a + s*x.val
  · have h' : ¬ (p:ℤ) ∣ a - s*x.val := by
      intro bad
      have hy : (p:ℤ) ∣ 2*a := by
        rw [show 2*a = (a+s*x.val)+(a-s*x.val) by ring]
        exact dvd_add h bad
      rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd hy with hh|hh
      · have htwo : p ∣ 2 := by exact_mod_cast hh
        have := Nat.le_of_dvd (by decide) htwo
        omega
      · exact ha hh
    refine ⟨-x,by rw [neg_sq,hx],?_⟩
    simpa [sub_eq_add_neg, ZMod.natCast_zmod_val] using unitCast pp h'
  · exact ⟨x,hx,by simpa [ZMod.natCast_zmod_val] using unitCast pp h⟩

/-- The data required by the two determinant calculations in Proposition 4.10.
The same p-adic unit is used at both CM points. -/
structure Data (p : ℕ) where
  e : ℤ
  r : ℤ
  s : ℤ
  w : ZMod (p^3)
  level : e = 1 ∨ e = 3
  norm : (e*r)^2 + 39*s^2 = e*p
  rad : w^2 = -39
  unit : IsUnit (((e*r:ℤ) : ZMod (p^3)) + (s : ZMod (p^3))*w)
  alpha : Frame p e 48 (-6) 1 (e*r-3*s) s
  beta : Frame p e 96 (-42) 5 (e*r-21*s) s

theorem setup (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1)
    (x : ZMod (p^3)) (hx : x^2 = -39) : Nonempty (Data p) := by
  obtain ⟨r,s,hrs⟩ := represent p pp hp h3 h13
  obtain ⟨e,he,hn⟩ : ∃ e : ℤ, (e=1 ∨ e=3) ∧ (e*r)^2 + 39*s^2 = e*p := by
    rcases hrs with h|h
    · exact ⟨1,Or.inl rfl,by rw [h]; ring⟩
    · exact ⟨3,Or.inr rfl,by rw [h]; ring⟩
  obtain ⟨h0,h1,h2⟩ := star p pp hp e r s he hn
  obtain ⟨w,hw,hu⟩ := chooseUnit p pp hp (e*r) s h0 x hx
  obtain ⟨ha,hb⟩ := paired he hn ((Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr h1)
    ((Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr h2)
  exact ⟨⟨e,r,s,w,he,hn,hw,hu,ha,hb⟩⟩
end Vision
end

/- Join -/
section
namespace Vision
open OMA.S_mo_497120
def U (p : ℕ) : ℤ := ∑ k ∈ Finset.range p, D k * u k

def GoalAt (p : ℕ) : Prop :=
  ((jacobiSym p 3 = 1 ∨ jacobiSym p 13 = 1) → (p:ℤ)^2 ∣ U p) ∧
  (jacobiSym p 3 = 1 → jacobiSym p 13 = 1 → (p:ℤ)^3 ∣ U p)

private theorem signs {p q : ℕ} (pp : p.Prime) (hq : 1 ≤ q) (lt : q < p) :
    jacobiSym p q = 1 ∨ jacobiSym p q = -1 := by
  rcases jacobiSym.trichotomy p q with h|h|h
  · exact False.elim ((jacobiSym.eq_zero_iff.mp h).2
      (pp.coprime_iff_not_dvd.mpr fun hd => lt.not_ge (Nat.le_of_dvd hq hd)))
  · exact Or.inl h
  · exact Or.inr h

theorem assemble (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (cube : jacobiSym p 3 = 1 → jacobiSym p 13 = 1 → (p:ℤ)^3 ∣ U p) :
    GoalAt p := by
  refine ⟨fun h => ?_,cube⟩
  by_cases hpos : jacobiSym p 3 = 1 ∧ jacobiSym p 13 = 1
  · exact dvd_trans (pow_dvd_pow (p:ℤ) (by decide : 2 ≤ 3)) (cube hpos.1 hpos.2)
  have h3 := signs (q:=3) pp (by decide) (by omega)
  have h13 := signs (q:=13) pp (by decide) (by omega)
  exact mixed p pp hp (by omega)

end Vision
end

/- Transfer -/
section
/- Specialization without a choice of p-adic embedding. Coefficients in
Z[√-39] are reduced by a ring homomorphism only after the two complex
evaluations force both coefficients of a linear remainder to vanish. -/
noncomputable section
namespace Vision.Transfer
open Polynomial
abbrev K := Zsqrtd (-39)
variable {R : Type} [CommRing R]

def lift (w : R) (hw : w^2 = -39) : K →+* R :=
  Zsqrtd.lift ⟨w,by rw [← sq,hw]; norm_num⟩

theorem lift_inj (w : ℂ) (hw : w^2 = -39) : Function.Injective (lift w hw) := by
  apply Zsqrtd.lift_injective
  intro n h
  nlinarith [sq_nonneg n]

def quad (z : R) : Prop := z^2+11*z+1=0

private theorem lin (P : K[X]) :
    ∃ a b : K, ∀ (S : Type) [CommRing S] (f : K →+* S) (z : S), quad z →
       P.eval₂ f z = f a*z + f b := by
  induction P using Polynomial.induction_on' with
  | add P Q h g =>
    obtain ⟨a,b,h⟩ := h
    obtain ⟨c,d,g⟩ := g
    refine ⟨a+c,b+d,?_⟩
    intro S _ f z hz
    rw [eval₂_add,h S f z hz,g S f z hz,map_add,map_add]
    ring
  | monomial n u =>
    induction n with
    | zero =>
      refine ⟨0,u,?_⟩
      intro S _ f z hz
      simp
    | succ n ih =>
      obtain ⟨a,b,h⟩ := ih
      refine ⟨b-11*a,-a,?_⟩
      intro S _ f z hz
      have h' := h S f z hz
      rw [eval₂_monomial] at h'
      rw [eval₂_monomial,pow_succ,← mul_assoc,h',map_sub,map_mul,map_ofNat,map_neg]
      unfold quad at hz
      linear_combination f a * hz

theorem descend (P : K[X]) (i : K →+* ℂ) (hi : Function.Injective i)
    (u v : ℂ) (hu : quad u) (hv : quad v) (hne : u ≠ v)
    (pu : P.eval₂ i u = 0) (pv : P.eval₂ i v = 0)
    (j : K →+* R) (z : R) (hz : quad z) : P.eval₂ j z = 0 := by
  obtain ⟨a,b,h⟩ := lin P
  rw [h ℂ i u hu] at pu
  rw [h ℂ i v hv] at pv
  have ha : i a = 0 := (mul_eq_zero.mp (show i a * (u-v) = 0 by
    linear_combination pu-pv)).resolve_right (sub_ne_zero.mpr hne)
  have hb : i b = 0 := by simpa [ha] using pu
  have a0 : a = 0 := hi (ha.trans (map_zero i).symm)
  have b0 : b = 0 := hi (hb.trans (map_zero i).symm)
  simp [h R j z hz,a0,b0]

def reduce (T : ℤ[X][X]) (S : Type) [CommRing S] : S[X][X] :=
  T.map (mapRingHom (Int.castRingHom S))

def atPoint (T : ℤ[X][X]) (x y : R) : R :=
  ((reduce T R).eval (C x)).eval y

theorem move (T : ℤ[X][X]) (u : K) (j : K →+* R) (z : R) :
    ((reduce T K).eval (C u)).eval₂ j z = atPoint T (j u) z := by
  unfold atPoint reduce
  rw [eval₂_eq_eval_map]
  have aux (P : K[X][X]) :
      (P.eval (C u)).map j = (P.map (mapRingHom j)).eval (C (j u)) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial n a => simp
  rw [aux,Polynomial.map_map]
  have eq : (mapRingHom j).comp (mapRingHom (Int.castRingHom K)) =
      mapRingHom (Int.castRingHom R) := by
    ext <;> simp
  rw [eq]
end Vision.Transfer

namespace Vision.Transfer
open Polynomial
variable {R : Type} [CommRing R]

/-- The real quadratic parameter cannot lie in the imaginary quadratic
coefficient field. One exact CM evaluation therefore suffices for BOTH
Lucas roots, without any evaluation at the second CM point. -/
theorem one_point (P : K[X]) (w : ℂ) (hw : w^2 = -39)
    (hre : w.re = 0) (hi : 0 < w.im) (t : ℝ) (ht : quad (t:ℂ))
    (irr : Irrational t) (h : P.eval₂ (lift w hw) (t:ℂ) = 0)
    (j : K →+* R) (z : R) (hz : quad z) : P.eval₂ j z = 0 := by
  obtain ⟨a,b,l⟩ := lin P
  rw [l ℂ _ _ ht] at h
  have ind (x y : ℤ) (he : (x:ℝ)*t+y = 0) : x=0 := by
    by_contra hn
    apply irr.ne_rational (-y) x
    rw [eq_div_iff (by exact_mod_cast hn : (x:ℝ) ≠ 0), Int.cast_neg]
    linarith
  change ((a.re:ℂ)+(a.im:ℂ)*w)*(t:ℂ) + ((b.re:ℂ)+(b.im:ℂ)*w) = 0 at h
  have hr := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [hre] at hr him
  have ha : a = 0 := by
    apply Zsqrtd.ext
    · exact ind _ b.re hr
    · apply ind _ b.im
      apply mul_left_cancel₀ hi.ne'
      rw [mul_zero]
      linear_combination him
  rw [ha] at h
  have hb : b = 0 := lift_inj w hw (by rw [map_zero]; change (b.re:ℂ)+(b.im:ℂ)*w=0; simpa using h)
  rw [l R j z hz,ha,hb,map_zero,zero_mul,zero_add]

theorem parameter_irrational (t : ℝ) (ht : quad (t:ℂ)) : Irrational t := by
  have h : t^2 + 11*t + 1 = 0 := by
    unfold quad at ht
    exact_mod_cast ht
  have hsq : (2*t+11)^2 = (3*Real.sqrt 13)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith
  have irr : Irrational (Real.sqrt 13) := by
    simpa using (show Nat.Prime 13 by decide).irrational_sqrt
  intro hh
  obtain ⟨q,hq⟩ := hh
  rw [← hq] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e|e
  · apply irr.ne_rat ((2*q+11)/3)
    push_cast
    linarith
  · apply irr.ne_rat (-(2*q+11)/3)
    push_cast
    linarith
end Vision.Transfer
end
end

/- Modular -/
section
/-!
Finite characteristic version of F. Beukers, Supercongruences using
modular forms, arXiv:2403.03301, Proposition 5.1(iv), Theorem 1.13 and
Corollary 5.3.  Variable X of T is the unit root; the inner variable
is the twisted parameter. For application R = ZMod (p^3).
-/
noncomputable section
namespace Vision.Modular
open Polynomial OMA.S_mo_497120
variable {p : ℕ} {R : Type} [CommRing R]

def F (R : Type) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun k => (-1:R)^k * (D k : R)

/-- Data before CM specialization. The series V is the weight-two
quotient F(t)/F(t^sigma), where F(t^sigma) has shape 1+t^p W(t).
The sparse polynomial is the reduction of the modular polynomial
modulo p³ for an eta-product. Constructing these data from the
modular correspondences is a separate obligation. -/
structure Certificate (p : ℕ) (R : Type) [CommRing R] where
  T : Polynomial (Polynomial R)
  A : Polynomial R
  V : PowerSeries R
  W : PowerSeries R
  pos : 0 < p
  shape : T = X^p * (X + C A)
  degree : A.natDegree < p
  quotient : V * (1 + PowerSeries.X^p * W) = F R
  relation : T.eval₂ Polynomial.coeToPowerSeries.ringHom V = 0

theorem low (M : Certificate p R) (i : ℕ) (hi : i < p) :
    PowerSeries.coeff i M.V = (-1:R)^i * (D i : R) := by
  have h := congrArg (PowerSeries.coeff (R:=R) i) M.quotient
  rw [mul_add, mul_one, mul_left_comm M.V, map_add, PowerSeries.coeff_X_pow_mul',
    if_neg hi.not_ge, add_zero, F, PowerSeries.coeff_mk] at h
  exact h

theorem invertible (M : Certificate p R) : IsUnit M.V := by
  have h := low M 0 M.pos
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h
  rw [PowerSeries.isUnit_iff_constantCoeff,h]
  simp [D]

theorem identify (M : Certificate p R) :
    PowerSeries.trunc p (F R) = - M.A := by
  have h := M.relation
  rw [M.shape, eval₂_mul, eval₂_pow, eval₂_X, eval₂_add, eval₂_X, eval₂_C,
    Polynomial.coeToPowerSeries.ringHom_apply] at h
  have hV : M.V = -(M.A : PowerSeries R) := by
    apply eq_neg_of_add_eq_zero_left
    exact ((invertible M).pow p).mul_left_cancel (h.trans (mul_zero _).symm)
  ext i
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_neg]
  by_cases hi : i < p
  · rw [if_pos hi, F, PowerSeries.coeff_mk, ← low M i hi, hV, map_neg, Polynomial.coeff_coe]
  · rw [if_neg hi, coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le M.degree (le_of_not_gt hi)), neg_zero]

theorem twisted (p : ℕ) (z : R) :
    (PowerSeries.trunc p (F R)).eval (-z) = MO497120CorrectionTransfer.dombValue p z := by
  rw [eval, PowerSeries.eval₂_trunc_eq_sum_range]
  unfold MO497120CorrectionTransfer.dombValue
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F, PowerSeries.coeff_mk, RingHom.id_apply, neg_pow]
  calc
    _ = ((-1:R)*(-1))^i * ((D i:R)*z^i) := by rw [mul_pow]; ring
    _ = _ := by simp

theorem specialize (M : Certificate p R) (z v : R) (hv : IsUnit v)
    (h : (M.T.eval (Polynomial.C v)).eval (-z) = 0) :
    MO497120CorrectionTransfer.dombValue p z = v := by
  rw [M.shape, eval_mul, eval_pow, eval_X, eval_add, eval_X, eval_C,
    eval_mul, eval_pow, eval_C, eval_add, eval_C] at h
  have he : v + M.A.eval (-z) = 0 :=
    (hv.pow p).mul_left_cancel (h.trans (mul_zero _).symm)
  rw [← twisted, identify M, eval_neg]
  exact (eq_neg_of_add_eq_zero_left he).symm

end Vision.Modular
end
end

/- Sparse -/
section
/-!
Algebraic part of Beukers, arXiv:2403.03301 §5. A modular product
in the q^(1/p)-chart becomes sparse in characteristic p³. The
reciprocal factors are a common scalar times a root-of-unity orbit.
-/
noncomputable section
namespace Vision.Modular
open Polynomial
variable {p : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem linear_prod (x t : S) (a : ℕ → S) (ht : t^2 = 0) (n : ℕ) :
    (∏ i ∈ Finset.range (n+1), (x + t*a i)) =
    x^(n+1) + t * (∑ i ∈ Finset.range (n+1), a i) * x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ _ (n+1)]
    rw [pow_succ x (n+1), pow_succ x n]
    linear_combination (∑ i ∈ Finset.range (n+1), a i) * x^n * a (n+1) * ht

theorem norm_prod [CharP S (p^3)] (a w : ℕ → S)
    (inv : ∀ i < p, a i * w i = 1)
    (trace : (p:S) ∣ ∑ i ∈ Finset.range p, w i) :
    (∏ i ∈ Finset.range p, (C ((p:S)^2) + C (a i) * X)) =
    C (∏ i ∈ Finset.range p, a i) * X^p := by
  have h3 : (p:S)^3 = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero S (p^3)]
  let t := C ((p:S)^2)
  have ht : t^2 = 0 := by
    unfold t
    rw [← _root_.map_pow, ← pow_mul, show 2*2 = 3+1 by rfl, pow_succ, h3, zero_mul, _root_.map_zero]
  have hs : t * (∑ i ∈ Finset.range p, C (w i)) = 0 := by
    rw [← _root_.map_sum]
    obtain ⟨u,hu⟩ := trace
    unfold t
    rw [hu, ← _root_.map_mul, ← mul_assoc, ← pow_succ, h3, zero_mul, _root_.map_zero]
  have hh : (∏ i ∈ Finset.range p, (X + t*C (w i))) = X^p := by
    cases p with
    | zero => simp
    | succ n => rw [linear_prod X t (fun i => C (w i)) ht n, hs, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ Finset.range p, C (a i) * (X + t*C (w i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [mul_add, mul_left_comm (C (a i)) t, ← _root_.map_mul, inv i (Finset.mem_range.mp hi),
        _root_.map_one, mul_one, add_comm]
    _ = _ := by rw [Finset.prod_mul_distrib, hh, _root_.map_prod]

theorem shape_of_product [CharP S (p^3)]
    (T : Polynomial (Polynomial R)) (A : Polynomial R)
    (f : Polynomial R →+* S) (hf : Function.Injective f)
    (b : S) (a w : ℕ → S) (inv : ∀ i < p, a i * w i = 1)
    (trace : (p:S) ∣ ∑ i ∈ Finset.range p, w i)
    (norm : (∏ i ∈ Finset.range p, a i) * b = 1)
    (nextCoeff : f A = ∏ i ∈ Finset.range p, a i)
    (prod : T.map f = (1 + C b * X) * ∏ i ∈ Finset.range p, (C ((p:S)^2) + C (a i) * X)) :
    T = X^p * (X + C A) := by
  apply Polynomial.map_injective f hf
  rw [prod, norm_prod a w inv trace, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_add, map_X, map_C, nextCoeff]
  have h := congrArg (Polynomial.C (R:=S)) norm
  rw [_root_.map_mul, _root_.map_one] at h
  linear_combination X^p * X * h
end Vision.Modular
end
end

/- Orbit -/
section
/-!
Power series at the q^(1/p) cusp.  Cancellation via permutation of
exponents works even in characteristic p³ with many zero divisors.
-/
noncomputable section
namespace Vision.Modular
variable {p : ℕ} {S : Type} [CommRing S]

theorem orbit_orthogonal (pp : p.Prime) (z : S) (hz : z^p = 1)
    (hs : ∑ i ∈ Finset.range p, z^i = 0) (n : ℕ) :
    (∑ i ∈ Finset.range p, (z^i)^n) = if p ∣ n then (p:S) else 0 := by
  split_ifs with hn
  · obtain ⟨k,hk⟩ := hn
    have one (i : ℕ) : (z^i)^n = 1 := by
      rw [hk, ← pow_mul, mul_left_comm i, pow_mul, hz, one_pow]
    simp [one]
  · let g (i : ℕ) := i*n%p
    have inj : Set.InjOn g ↑(Finset.range p) := by
      intro i hi j hj eq
      have hij : i % p = j % p :=
        Nat.ModEq.cancel_right_of_coprime (pp.coprime_iff_not_dvd.mpr hn) eq
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hij
    have im : (Finset.range p).image g = Finset.range p := by
      refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn inj).ge
      exact Finset.image_subset_iff.mpr fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pp.pos)
    calc
      _ = ∑ i ∈ Finset.range p, z^(g i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul]
        exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz).symm
      _ = _ := by rw [← Finset.sum_image inj, im, hs]

theorem orbit_trace (pp : p.Prime) (z : S) (hz : z^p = 1)
    (hs : ∑ i ∈ Finset.range p, z^i = 0) (B G : PowerSeries S) :
    (p : PowerSeries S) ∣ ∑ i ∈ Finset.range p, B * PowerSeries.rescale (z^i) G := by
  rw [← Finset.mul_sum]
  apply dvd_mul_of_dvd_right
  refine ⟨PowerSeries.mk fun i => if p ∣ i then PowerSeries.coeff i G else 0, ?_⟩
  ext n
  rw [map_sum, ← map_natCast (PowerSeries.C (R:=S)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_rescale]
  rw [← Finset.sum_mul, orbit_orthogonal pp z hz hs n]
  split_ifs <;> simp

end Vision.Modular
end
end

/- Cusp -/
section
/-!
A q-expansion input to the eta-product argument in Beukers §5.
No unit-root congruence or Domb evaluation is assumed.  The remaining
modular hypotheses are a polynomial realizing the cusp product with
specified degrees and leading coefficient, together with its CM roots.
-/
noncomputable section
namespace Vision.Modular
open Polynomial
variable {p : ℕ}

structure Cusp (p : ℕ) (T : Polynomial (Polynomial (ZMod (p^3)))) where
  S : Type
  [comm : CommRing S]
  [ch : CharP S (p^3)]
  z : S
  root : z^p = 1
  orbit : ∑ i ∈ Finset.range p, z^i = 0
  g : PowerSeries (ZMod (p^3)) →+* PowerSeries S
  inj : Function.Injective g
  W : PowerSeries (ZMod (p^3))
  G : PowerSeries S
  a : ℕ → PowerSeries S
  b : PowerSeries S
  reciprocal : ∀ i < p, a i * (-(g (F (ZMod (p^3)))) * PowerSeries.rescale (z^i) G) = 1
  leading : T.coeff (p+1) = 1
  degree : (T.coeff p).natDegree < p
  ratio : b * g (F (ZMod (p^3))) = -g (1 + PowerSeries.X^p * W)
  product : T.map (g.comp Polynomial.coeToPowerSeries.ringHom) =
    (1 + C b * X) * ∏ i ∈ Finset.range p, (C ((p:PowerSeries S)^2) + C (a i) * X)

variable {T : Polynomial (Polynomial (ZMod (p^3)))}

theorem Cusp.build (pp : p.Prime) (h : Cusp p T) :
    ∃ M : Certificate p (ZMod (p^3)), M.T = T := by
  let _ := h.comm
  let _ := h.ch
  let _ : CharP (PowerSeries h.S) (p^3) :=
    charP_of_injective_ringHom PowerSeries.C_injective _
  let f := h.g.comp Polynomial.coeToPowerSeries.ringHom
  let w (i : ℕ) := -(h.g (F (ZMod (p^3)))) * PowerSeries.rescale (h.z^i) h.G
  let A := ∏ i ∈ Finset.range p, h.a i
  have ht : (p : PowerSeries h.S) ∣ ∑ i ∈ Finset.range p, w i :=
    orbit_trace pp h.z h.root h.orbit _ _
  have hp : T.map f = C A * X^p + C (A*h.b) * X^(p+1) := by
    rw [show T.map f = _ from h.product, norm_prod h.a w h.reciprocal ht, _root_.map_mul]
    unfold A
    ring
  have upper : A * h.b = 1 := by
    have hu := congrArg (fun q => Polynomial.coeff q (p+1)) hp
    simp only [coeff_map, coeff_add, coeff_C_mul_X_pow, h.leading] at hu
    simp at hu
    exact hu.symm
  have lower : f (T.coeff p) = A := by
    have hl := congrArg (fun q => Polynomial.coeff q p) hp
    simp only [coeff_map, coeff_add, coeff_C_mul_X_pow] at hl
    simpa using hl
  have fi : Function.Injective f := by
    intro a b hab
    have := h.inj hab
    ext i
    simpa using congrArg (PowerSeries.coeff (R:=ZMod (p^3)) i) this
  have shape := shape_of_product T (T.coeff p) f fi h.b h.a w h.reciprocal ht upper lower h.product
  let U := (1 + PowerSeries.X^p * h.W)
  have unit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [U, pp.ne_zero]
  obtain ⟨i, hi⟩ := unit.exists_right_inv
  let V := i * F (ZMod (p^3))
  have q : V*U = F (ZMod (p^3)) := by
    unfold V
    rw [mul_comm, ← mul_assoc, hi, one_mul]
  have ratio : 1 + h.b * h.g V = 0 := by
    apply (unit.map h.g).mul_right_cancel
    rw [add_mul, one_mul, mul_assoc, ← _root_.map_mul, q, h.ratio, zero_mul]
    exact add_neg_cancel _
  have rel : T.eval₂ Polynomial.coeToPowerSeries.ringHom V = 0 := by
    apply h.inj
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, h.product, eval_mul, eval_add, eval_one,
      eval_mul, eval_C, eval_X, ratio, zero_mul, _root_.map_zero]
  exact ⟨⟨T, T.coeff p, V, h.W, pp.pos, shape, h.degree, q, rel⟩, rfl⟩

end Vision.Modular
end
end

/- Eta -/
section
noncomputable section
namespace Vision.Modular
variable {p : ℕ} {S : Type} [CommRing S]

/-- Euler product through n, with q shifted by z^i. -/
def euler (z x : S) (n : ℕ) := ∏ j ∈ Finset.range n, (1 - (z*x)^(j+1))

theorem factor (pp : p.Prime) (z x : S)
    (hz : z^p = 1) (hc : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p)
    (n : ℕ) (hn : ¬ p ∣ n) :
    (∏ i ∈ Finset.range p, (1-(z^i*x)^n)) = 1-(x^p)^n := by
  let g (i : ℕ) := i*n%p
  have inj : Set.InjOn g ↑(Finset.range p) := by
    intro i hi j hj eq
    have hij : i % p = j % p :=
      Nat.ModEq.cancel_right_of_coprime (pp.coprime_iff_not_dvd.mpr hn) eq
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hij
  have im : (Finset.range p).image g = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn inj).ge
    exact Finset.image_subset_iff.mpr fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pp.pos)
  calc
    _ = ∏ i ∈ Finset.range p, (1-z^(g i)*x^n) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, ← pow_mul, show z^(g i) = z^(i*n) from pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz]
    _ = _ := by
      rw [← Finset.prod_image (f := fun i => 1-z^i*x^n) inj, im, hc, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem euler_norm (pp : p.Prime) (z x : S)
    (hz : z^p = 1) (hc : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p)
    (n : ℕ) :
    (∏ i ∈ Finset.range p, euler (z^i) x n) * euler 1 ((x^p)^p) (n/p) =
    euler 1 (x^p) n * (euler 1 (x^p) (n/p))^p := by
  induction n with
  | zero => simp [euler]
  | succ n h =>
    have step (u y : S) (k : ℕ) : euler u y (k+1) = euler u y k * (1-(u*y)^(k+1)) :=
      Finset.prod_range_succ _ _
    simp_rw [step _ _ n]
    rw [Finset.prod_mul_distrib]
    by_cases hn : p ∣ n+1
    · have mom (i : ℕ) : (z^i*x)^(n+1) = x^(n+1) := by
        rw [mul_pow, ← pow_mul, show z^(i*(n+1)) = 1 by
          obtain ⟨k,hk⟩ := hn
          rw [hk,mul_left_comm i,pow_mul,hz,one_pow], one_mul]
      have hp : (x^p)^(n/p+1) = x^(n+1) := by
        rw [← Nat.succ_div_of_dvd hn, ← pow_mul, Nat.mul_div_cancel' hn]
      have hp' : ((x^p)^p)^(n/p+1) = (x^p)^(n+1) := by
        rw [← Nat.succ_div_of_dvd hn, ← pow_mul, Nat.mul_div_cancel' hn]
      simp_rw [mom, Finset.prod_const, Finset.card_range, Nat.succ_div_of_dvd hn,
        step _ _ (n/p), one_mul, hp', hp, mul_pow]
      linear_combination (1-x^(n+1))^p * (1-(x^p)^(n+1)) * h
    · rw [Nat.succ_div_of_not_dvd hn, factor pp z x hz hc _ hn, one_mul]
      linear_combination (1-(x^p)^(n+1)) * h

end Vision.Modular
namespace Vision.Modular
variable {p : ℕ} {S : Type} [CommRing S]
open Polynomial

theorem leading_of_norm {T : Polynomial (Polynomial (ZMod (p^3)))}
    (g : PowerSeries (ZMod (p^3)) →+* PowerSeries S) (inj : Function.Injective g)
    (a : ℕ → PowerSeries S) (b : PowerSeries S)
    (norm : (∏ i ∈ Finset.range p, a i) * b = 1)
    (prod : T.map (g.comp Polynomial.coeToPowerSeries.ringHom) =
    (1 + C b * X) * ∏ i ∈ Finset.range p, (C ((p:PowerSeries S)^2) + C (a i) * X)) :
    T.coeff (p+1) = 1 := by
  have aux (n : ℕ) : ∃ q : Polynomial (PowerSeries S),
      (1 + C b * X) * (∏ i ∈ Finset.range n, (C ((p:PowerSeries S)^2) + C (a i) * X)) = q ∧
      q.natDegree ≤ n+1 ∧ q.coeff (n+1) = (∏ i ∈ Finset.range n, a i)*b := by
    induction n with
    | zero =>
      refine ⟨_,rfl, ?_, ?_⟩
      · simp only [Finset.range_zero, Finset.prod_empty,mul_one]
        compute_degree!
      · simp [Polynomial.coeff_one]
    | succ n ih =>
      obtain ⟨q,hq,hd,hc⟩ := ih
      rw [Finset.prod_range_succ,← mul_assoc,hq]
      refine ⟨_,rfl,?_,?_⟩
      · apply le_trans (natDegree_mul_le)
        apply Nat.add_le_add hd
        compute_degree!
      · rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,
          coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd),hc,Finset.prod_range_succ]
        ring
  obtain ⟨q,hq,_,hc⟩ := aux p
  rw [norm,← hq,← prod,coeff_map] at hc
  have eq := inj (hc.trans (map_one g).symm)
  ext i
  simpa [Polynomial.coeff_one] using congrArg (PowerSeries.coeff (R:=ZMod (p^3)) i) eq
end Vision.Modular

namespace Vision.Modular
variable {p : ℕ} {S : Type} [CommRing S]

/-- Cusp normalization for a single Euler factor.
In each finite q-adic quotient, choose n large enough that truncation
through n/p already suffices for the unshifted Euler product. -/
def EulerRatio (p : ℕ) (a : ℕ → S) (b : S) : Prop :=
  ∀ u : S, u ≠ 1 → ∃ (B : Type) (_ : CommRing B) (f : S →+* B)
    (z x : B) (n : ℕ),
    f u ≠ 1 ∧ z^p = 1 ∧ (∀ y : B, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p) ∧
    IsUnit (euler 1 (x^p) n) ∧ euler 1 (x^p) n = euler 1 (x^p) (n/p) ∧
    f b * euler 1 (x^p) n = euler 1 ((x^p)^p) (n/p) ∧
    ∀ i < p, f (a i) * euler 1 (x^p) n = euler (z^i) x n

theorem EulerRatio.norm (pp : p.Prime) {a : ℕ → S} {b : S} (h : EulerRatio p a b) :
    (∏ i ∈ Finset.range p, a i)*b = 1 := by
  by_contra hn
  obtain ⟨B,inst,f,z,x,n,hf,hz,hc,hu,hs,hb,ha⟩ := h _ hn
  apply hf
  apply (hu.pow (p+1)).mul_right_cancel
  have hprod : (∏ i ∈ Finset.range p, f (a i)) * euler 1 (x^p) n ^p =
      ∏ i ∈ Finset.range p, euler (z^i) x n := by
    have h' := Finset.prod_congr (s₁:=Finset.range p) rfl (fun i hi => ha i (Finset.mem_range.mp hi))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range] at h'
    exact h'
  have he := euler_norm pp z x hz hc n
  rw [← hs, ← hb, ← hprod] at he
  rw [map_mul,map_prod,pow_succ]
  linear_combination he

/-- The four ratios occur at arguments q, q², q³ and q⁶ in the eta
quotient for the twisted Domb family. The first and third are raised
to the fourth power. The second and sixth occur in the denominator. -/
def EtaFactors (p : ℕ) (a : ℕ → S) (b : S) : Prop :=
  ∃ (r : ℕ → ℕ → S) (s : ℕ → S),
    (∀ k ∈ ({1,2,3,6} : Finset ℕ), EulerRatio p (r k) (s k)) ∧
    (∀ i < p, a i * ((r 2 i)^2 * (r 6 i)^2) = -((r 1 i)^4 * (r 3 i)^4)) ∧
    b * (s 2^2 * s 6^2) = -(s 1^4 * s 3^4)

theorem EtaFactors.norm (pp : p.Prime) (odd : Odd p) {a : ℕ → S} {b : S}
    (h : EtaFactors p a b) : (∏ i ∈ Finset.range p, a i)*b = 1 := by
  obtain ⟨r,s,hr,ha,hb⟩ := h
  have h₁ := EulerRatio.norm pp (hr 1 (by decide))
  have h₂ := EulerRatio.norm pp (hr 2 (by decide))
  have h₃ := EulerRatio.norm pp (hr 3 (by decide))
  have h₆ := EulerRatio.norm pp (hr 6 (by decide))
  have h' := Finset.prod_congr (s₁:=Finset.range p) rfl (fun i hi => ha i (Finset.mem_range.mp hi))
  conv_rhs at h' => arg 2; ext; rw [← neg_one_mul]
  simp_rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const,
    Finset.card_range, odd.neg_one_pow] at h'
  calc
    _ = ((∏ i ∈ Finset.range p, a i) * ((∏ i ∈ Finset.range p, r 2 i)^2 *
      (∏ i ∈ Finset.range p, r 6 i)^2)) * (b * (s 2^2 * s 6^2)) := by
        conv_lhs => rw [← mul_one ((∏ i ∈ Finset.range p, a i)*b)]
        nth_rw 1 [show (1:S) = ((∏ i ∈ Finset.range p, r 2 i)*s 2)^2 *
          ((∏ i ∈ Finset.range p, r 6 i)*s 6)^2 by rw [h₂,h₆]; simp]
        ring
    _ = ((∏ i ∈ Finset.range p, r 1 i)*s 1)^4 * ((∏ i ∈ Finset.range p, r 3 i)*s 3)^4 := by
        rw [h',hb]; ring
    _ = 1 := by rw [h₁,h₃]; simp
end Vision.Modular

namespace Vision.Modular
open Polynomial
variable {p : ℕ}

structure EtaCusp (p : ℕ) (T : Polynomial (Polynomial (ZMod (p^3)))) where
  S : Type
  [comm : CommRing S]
  [ch : CharP S (p^3)]
  z : S
  root : z^p = 1
  orbit : ∑ i ∈ Finset.range p, z^i = 0
  g : PowerSeries (ZMod (p^3)) →+* PowerSeries S
  inj : Function.Injective g
  W : PowerSeries (ZMod (p^3))
  G : PowerSeries S
  a : ℕ → PowerSeries S
  b : PowerSeries S
  reciprocal : ∀ i < p, a i * (-(g (F (ZMod (p^3)))) * PowerSeries.rescale (z^i) G) = 1
  eta : EtaFactors p a b
  degree : (T.coeff p).natDegree < p
  ratio : b * g (F (ZMod (p^3))) = -g (1 + PowerSeries.X^p * W)
  product : T.map (g.comp Polynomial.coeToPowerSeries.ringHom) =
    (1 + C b * X) * ∏ i ∈ Finset.range p, (C ((p:PowerSeries S)^2) + C (a i) * X)

variable {T : Polynomial (Polynomial (ZMod (p^3)))}


theorem EtaCusp.toCusp (pp : p.Prime) (odd : Odd p) (h : EtaCusp p T) : Nonempty (Cusp p T) := by
  let _ := h.comm
  let _ := h.ch
  exact ⟨⟨h.S,h.z,h.root,h.orbit,h.g,h.inj,h.W,h.G,h.a,h.b,h.reciprocal,
    leading_of_norm h.g h.inj h.a h.b (h.eta.norm pp odd) h.product,
    h.degree,h.ratio,h.product⟩⟩

end Vision.Modular
end
end

/- CM -/
section
/- Calderon §§2 and 4. Choose the embedding where d + Asτ is the unit.
The denominator cτ + d* is then its conjugate. All characteristic-zero
calculations below precede specialization, so we never divide by p mod p³. -/
noncomputable section
namespace Vision.Transfer
open Polynomial
variable {p : ℕ}

def candidate (d : Data p) (chi : ℤ) : K :=
  ⟨chi * (d.e*d.r^2 - (39/d.e)*d.s^2), chi * (2*d.r*d.s)⟩

theorem value {R : Type} [CommRing R] (d : Data p) (chi : ℤ) (w : R) (hw : w^2 = -39) :
    (d.e:R) * lift w hw (candidate d chi) =
      (chi:R) * (((d.e*d.r:ℤ):R) + (d.s:R)*w)^2 := by
  change (d.e:R) * (((chi * (d.e*d.r^2 - (39/d.e)*d.s^2):ℤ):R) +
    ((chi*(2*d.r*d.s):ℤ):R)*w) = _
  have hdiv : d.e * (39/d.e) = 39 := by
    rcases d.level with h|h <;> rw [h] <;> decide
  have hc := congrArg (Int.cast : ℤ → R) hdiv
  push_cast at hc ⊢
  linear_combination -(chi:R)*(d.s:R)^2 * hc - (chi:R)*(d.s:R)^2 * hw

theorem value_unit (d : Data p) (chi : ℤ) (hc : chi^2=1) :
    IsUnit (lift d.w d.rad (candidate d chi)) := by
  have hu : IsUnit (chi : ZMod (p^3)) := by
    have eq : (chi:ZMod (p^3))*(chi:ZMod (p^3))=1 := by rw [← sq, ← Int.cast_pow, hc, Int.cast_one]
    exact ⟨⟨_,_,eq,eq⟩,rfl⟩
  apply isUnit_of_mul_isUnit_right (x := (d.e:ZMod (p^3)))
  rw [value]
  exact hu.mul (d.unit.pow 2)

theorem ratio (d : Data p) (chi : ℤ) (hc : chi^2=1) (w : ℂ) (hw : w^2 = -39)
    (F G : ℂ) (hg : G ≠ 0)
    (slash : (d.e:ℂ) * G = (chi:ℂ) * (((d.e*d.r:ℤ):ℂ) - (d.s:ℂ)*w)^2 * F) :
    (p:ℂ)^2 * F / G = lift w hw (candidate d chi) := by
  have hn := congrArg (Int.cast : ℤ → ℂ) d.norm
  have hchi := congrArg (Int.cast : ℤ → ℂ) hc
  push_cast at hn hchi
  let a : ℂ := ((d.e*d.r:ℤ):ℂ) + (d.s:ℂ)*w
  let b : ℂ := ((d.e*d.r:ℤ):ℂ) - (d.s:ℂ)*w
  have hab : a*b = (d.e:ℂ)*p := by
    unfold a b
    push_cast
    linear_combination hn - (d.s:ℂ)^2*hw
  have he : (d.e:ℂ) ≠ 0 := by rcases d.level with h|h <;> rw [h] <;> norm_num
  apply (div_eq_iff hg).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  symm
  calc
    _ = ((d.e:ℂ)*lift w hw (candidate d chi))*((d.e:ℂ)*G) := by ring
    _ = ((chi:ℂ)*a^2)*((chi:ℂ)*b^2*F) := by rw [value,slash]
    _ = (chi:ℂ)^2*(a*b)^2*F := by ring
    _ = _ := by rw [hchi,hab]; ring

def tau (A h : ℤ) (w : ℂ) : ℂ := ((h:ℂ)+w)/A

/-- Transformation law and translated-root property, still required from
the modular forms. Only the first CM point is needed. -/
structure Laws (p : ℕ) (T : ℤ[X][X]) where
  theta : ℂ → ℂ
  param : ℂ → ℂ
  character : ℤ → ℤ
  sign : ∀ e, e = 1 ∨ e = 3 → (character e)^2 = 1
  parameter : ∀ w : ℂ, w^2 = -39 → 0 < w.im →
    ∃ t : ℝ, param (tau 48 3 w) = (t:ℂ) ∧ quad (t:ℂ)
  slash : ∀ (e a b c d : ℤ) (z : ℂ), 0 < z.im → e = 1 ∨ e = 3 →
    a*d-b*c=e → 6 ∣ c → e ∣ a → e ∣ d →
    (e:ℂ)*theta ((a*z+b)/(c*z+d)) = (character e:ℂ)*(c*z+d)^2*theta z
  nonzero : ∀ z : ℂ, 0 < z.im → theta z ≠ 0
  -- The p consecutive shifts can start at any integer by periodicity.
  product : ∀ (z : ℂ) (k : ℤ), 0 < z.im → ∀ x : ℂ,
    atPoint T x (param z) = (1 - theta (p*z) / theta z * x) *
      ∏ i ∈ Finset.range p, ((p:ℂ)^2 - theta ((z+k+i)/p) / theta z * x)
end Vision.Transfer

namespace Vision.Transfer
open Polynomial
variable {p : ℕ}

theorem evaluateAt {T : ℤ[X][X]} (L : Laws p T) (d : Data p) (pp : p.Prime)
    (w : ℂ) (hw : w^2 = -39) (A h C : ℤ) (z : ℂ)
    (hz : 0 < z.im) (hθ : L.theta z ≠ 0) (eq : (A:ℂ)*z = h+w)
    (quadEq : (A:ℂ)*z^2 + ((-2*h:ℤ):ℂ)*z + C = 0)
    (fr : Frame p d.e A (-2*h) C (d.e*d.r-h*d.s) d.s) :
    atPoint T (lift w hw (candidate d (L.character d.e))) (L.param z) = 0 := by
  obtain ⟨a,b,k,_,_,det,hc,ha,hd,frac⟩ := fr
  let c := -A*d.s
  let D := d.e*d.r-h*d.s-(-2*h)*d.s
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have den : (c:ℂ)*z+D = ((d.e*d.r:ℤ):ℂ) - (d.s:ℂ)*w := by
    unfold c D
    push_cast
    linear_combination -(d.s:ℂ)*eq
  have ne : (c:ℂ)*z+D ≠ 0 := by
    have hn := congrArg (Int.cast : ℤ → ℂ) d.norm
    push_cast at hn
    have hnorm : ((c:ℂ)*z+D)*(((d.e*d.r:ℤ):ℂ)+(d.s:ℂ)*w) = (d.e:ℂ)*p := by
      rw [den]
      push_cast
      linear_combination hn - (d.s:ℂ)^2*hw
    have he : (d.e:ℂ) ≠ 0 := by rcases d.level with g|g <;> rw [g] <;> norm_num
    exact left_ne_zero_of_mul (hnorm.symm ▸ mul_ne_zero he hp : ((c:ℂ)*z+D)*_ ≠ 0)
  have action : ((a:ℂ)*z+b)/(c*z+D) = (z+k)/p := by
    apply (div_eq_div_iff ne hp).mpr
    have t := frac ℂ z quadEq
    unfold c D
    push_cast at t ⊢
    rw [mul_comm _ (p:ℂ)]
    exact t.symm
  have hs := L.slash d.e a b c D z hz d.level det hc ha hd
  rw [action,den] at hs
  have hg := L.nonzero ((z+k)/p) (by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    simp only [Complex.add_im,Complex.intCast_im,add_zero]
    exact div_pos hz (by exact_mod_cast pp.pos))
  have ht : atPoint T ((p:ℂ)^2 * L.theta z / L.theta ((z+k)/p)) (L.param z) = 0 := by
    rw [L.product z k hz, Finset.prod_eq_zero (Finset.mem_range.mpr pp.pos),mul_zero]
    simp only [Nat.cast_zero,add_zero]
    field_simp
    <;> ring
  rw [ratio d _ (L.sign _ d.level) w hw _ _ hg hs] at ht
  exact ht

theorem common {T : ℤ[X][X]} (L : Laws p T) (d : Data p) (pp : p.Prime)
    (z : ZMod (p^3)) (hz : z^2 = 11*z-1) :
    atPoint T (lift d.w d.rad (candidate d (L.character d.e))) (-z) = 0 := by
  let w : ℂ := (Real.sqrt 39 : ℂ) * Complex.I
  have hw : w^2 = -39 := by
    unfold w
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hi : 0 < w.im := by simp [w]
  obtain ⟨t,ht,hq⟩ := L.parameter w hw hi
  have pos : 0 < (tau 48 3 w).im := by
    norm_num [tau,Complex.div_re,Complex.div_im]; positivity
  have h1 := evaluateAt L d pp w hw 48 3 1 (tau 48 3 w) pos (L.nonzero _ pos)
    (by norm_num [tau]; ring) (by norm_num [tau]; linear_combination hw/48) d.alpha
  rw [ht, ← move] at h1
  rw [← move]
  exact one_point _ w hw (by simp [w]) hi t hq (parameter_irrational t hq) h1 _ _
    (by unfold quad; linear_combination hz)

end Vision.Transfer
end
end

/- Series -/
section
/-!
A cubic first integral for the truncated *untwisted* Domb series.
The exact integer polynomial boundary terms in its Picard–Fuchs
equation make it possible to recover a full congruence modulo p^3.
-/
namespace Vision.Series
open Polynomial OMA.S_mo_497120
noncomputable section

def F (p : ℕ) : ℤ[X] := ∑ k ∈ Finset.range p, C (D k) * X^k

theorem coeff_F (p n : ℕ) : (F p).coeff n = if n < p then D n else 0 := by
  simp [F]

def θ (f : ℤ[X]) := X * derivative f

theorem theta_coeff (f : ℤ[X]) (n : ℕ) : (θ f).coeff n = (n:ℤ)*f.coeff n := by
  cases n with
  | zero => simp [θ]
  | succ n => rw [θ, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

def L (f : ℤ[X]) :=
  θ (θ (θ f)) - X * (20*θ (θ (θ f))+30*θ (θ f)+18*θ f+4*f) +
  X^2 * (64*θ (θ (θ f))+192*θ (θ f)+192*θ f+64*f)

def A : ℤ[X] := 1-20*X+64*X^2
def B : ℤ[X] := 64*X^2-8*X

def I (f : ℤ[X]) := 2*A*f*θ (θ f) - A*(θ f)^2 + θ A*f*θ f + B*f^2

set_option maxHeartbeats 1500000 in
theorem first_integral (f : ℤ[X]) : θ (I f) = 2 * f * L f := by
  simp only [θ, I, L, A, B, map_add, map_sub, derivative_mul, derivative_pow,
    derivative_X, derivative_one, derivative_ofNat]
  norm_num
  ring

theorem coeff_L (f : ℤ[X]) (n : ℕ) :
    (L f).coeff (n+2) =
    ((n:ℤ)+2)^3*f.coeff (n+2) -
    2*MO497120DombRecurrence.M ((n:ℤ)+2)*f.coeff (n+1) +
    64*((n:ℤ)+1)^3*f.coeff n := by
  simp only [L, coeff_add, coeff_sub, coeff_X_mul, coeff_X_pow_mul,
    coeff_ofNat_mul, theta_coeff, MO497120DombRecurrence.M, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  ring

theorem boundary (p : ℕ) (hp : 2 ≤ p) :
    L (F p) = C (-(p:ℤ)^3 * D p) * X^p + C (64*(p:ℤ)^3 * D (p-1)) * X^(p+1) := by
  ext j
  rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  match j with
  | 0 => simp [L, θ, show 0 ≠ p by omega]
  | 1 =>
    have h2 (g : ℤ[X]) : (X^2*g).coeff 1 = 0 := by rw [coeff_X_pow_mul']; simp
    have hD : D 0 = 1 ∧ D 1 = 4 := by decide +kernel
    simp [L, h2, coeff_X_mul, coeff_ofNat_mul, theta_coeff, coeff_F, hD.1, hD.2,
      show 0 < p by omega, show 1 < p by omega, show 1 ≠ p by omega, show p ≠ 0 by omega]
  | n+2 =>
    rw [coeff_L, coeff_F, coeff_F, coeff_F]
    have recn := MO497120DombRecurrence.recurrence n
    simp only [MO497120H2Adapter.domb_eq_D] at recn
    by_cases h : n+2 < p
    · simp only [if_pos h, if_pos (show n+1 < p by omega), if_pos (show n < p by omega),
        if_neg (show n+2 ≠ p by omega), if_neg (show n+2 ≠ p+1 by omega)]
      linear_combination recn
    by_cases he : n+2 = p
    · subst p
      simp only [lt_self_iff_false, if_false, if_pos (show n+1 < n+2 by omega),
        if_pos (show n < n+2 by omega), if_neg (show n+2 ≠ n+2+1 by omega),
        if_true, Nat.cast_add, Nat.cast_ofNat]
      linear_combination recn
    by_cases he' : n+1 = p
    · subst p
      simp
    · simp [show ¬n < p by omega, show ¬n+1 < p by omega, h, he, he']

def correction (p : ℕ) : ℤ[X] :=
  C (-2 * (p:ℤ)^2 * D p)*X^p + C (64 * (p:ℤ)^2 * D (p-1)^2)*X^(2*p)

theorem scaled (p n : ℕ) (hp : 2 ≤ p) :
    (n : ℤ) * (I (F p)).coeff n = (p:ℤ)^3 *
      ( (-2 * D p) * (if p ≤ n then (F p).coeff (n-p) else 0) +
       (128 * D (p-1)) * (if p+1 ≤ n then (F p).coeff (n-(p+1)) else 0)) := by
  rw [← theta_coeff, first_integral, boundary p hp]
  rw [show 2*F p*(C (-(p:ℤ)^3 * D p)*X^p + C (64*(p:ℤ)^3 * D (p-1))*X^(p+1)) =
      C (-2*(p:ℤ)^3 * D p) * (F p * X^p) +
      C (128*(p:ℤ)^3 * D (p-1)) * (F p * X^(p+1)) by simp only [map_mul, map_neg, map_pow, map_ofNat]; ring]
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_pow']
  ring

theorem at_p (p : ℕ) (hp : 2 ≤ p) :
    (I (F p)).coeff p = -2*(p:ℤ)^2 * D p := by
  apply Int.eq_of_mul_eq_mul_left (a:=(p:ℤ)) (by omega)
  rw [scaled _ _ hp]
  simp [coeff_F, show 0 < p by omega, show D 0 = 1 by decide +kernel]
  ring

theorem at_two_p (p : ℕ) (hp : 2 ≤ p) :
    (I (F p)).coeff (2*p) = 64*(p:ℤ)^2 * D (p-1)^2 := by
  apply Int.eq_of_mul_eq_mul_left (a:=((2*p:ℕ):ℤ)) (by omega)
  rw [scaled _ _ hp]
  simp only [if_pos (show p ≤ 2*p by omega), if_pos (show p+1 ≤ 2*p by omega),
    coeff_F, show 2*p-p=p by omega, show 2*p-(p+1)=p-1 by omega,
    lt_self_iff_false, if_false, if_pos (show p-1 < p by omega), Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem cubic_coeff (p n : ℕ) (pp : p.Prime) :
    (p:ℤ)^3 ∣ (I (F p)).coeff n - (correction p).coeff n := by
  rw [correction, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have hp := pp.two_le
  by_cases he : n=p
  · subst n
    rw [if_pos rfl,if_neg (show p ≠ 2*p by omega),at_p p hp]
    simp
  by_cases hd : n = 2*p
  · subst n
    rw [if_neg he,if_pos rfl,at_two_p p hp]
    simp
  rw [if_neg he, if_neg hd, add_zero, sub_zero]
  by_cases h0 : n = 0
  · subst n
    simp [I, θ, B, sq]
  have hs := scaled p n hp
  by_cases hgt : 2*p < n
  · have hv : (I (F p)).coeff n = 0 := by
      apply Int.eq_of_mul_eq_mul_left (a:=(n:ℤ)) (by omega)
      rw [hs]
      simp [coeff_F, show ¬ n-p < p by omega, show ¬ n-(p+1) < p by omega]
    rw [hv]
    exact dvd_zero _
  have cop : IsCoprime (p:ℤ) (n:ℤ) := by
    apply Nat.isCoprime_iff_coprime.mpr
    apply pp.coprime_iff_not_dvd.mpr
    rintro ⟨k,rfl⟩
    have hk : k < 3 := by nlinarith
    interval_cases k <;> simp_all [mul_comm]
  exact (IsCoprime.pow_left cop).dvd_of_dvd_mul_left (by rw [hs]; exact dvd_mul_right _ _)


theorem cubic_poly (p : ℕ) (pp : p.Prime) :
    (I (F p)).map (Int.castRingHom (ZMod (p^3))) =
    (correction p).map (Int.castRingHom (ZMod (p^3))) := by
  ext n
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, Int.coe_castRingHom]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast cubic_coeff p n pp


def moment (p j : ℕ) (z : ZMod (p^3)) : ZMod (p^3) :=
  ∑ k ∈ Finset.range p, (k : ZMod (p^3))^j * (D k : ZMod (p^3)) * z^k

theorem cubic_moments (p : ℕ) (pp : p.Prime) (z : ZMod (p^3)) :
    let f := MO497120CorrectionTransfer.dombValue p z
    let g := moment p 1 z
    let h := moment p 2 z
    let a := 1-20*z+64*z^2
    2*a*f*h - a*g^2 + (128*z^2-20*z)*f*g + (64*z^2-8*z)*f^2 =
    (p : ZMod (p^3))^2 * (64*(D (p-1) : ZMod (p^3))^2*z^(2*p) - 2*(D p : ZMod (p^3))*z^p) := by
  let e := eval₂RingHom (Int.castRingHom (ZMod (p^3))) z
  have ev : e X = z := eval₂_X _ _
  have ec (n : ℤ) : e (C n) = (n : ZMod (p^3)) := eval₂_C _ _
  have ef : e (F p) = MO497120CorrectionTransfer.dombValue p z := by
    simp only [F,MO497120CorrectionTransfer.dombValue,map_sum,map_mul,ec,map_pow,ev]
  have mono (k : ℕ) : θ (C (D k)*X^k) = (k : ℤ[X]) * (C (D k)*X^k) := by
    ext j
    rw [theta_coeff, coeff_natCast_mul, coeff_C_mul_X_pow]
    split <;> simp_all
  have mono' (k : ℕ) : θ ((k : ℤ[X]) * (C (D k)*X^k)) =
      (k : ℤ[X])^2 * (C (D k)*X^k) := by
    rw [θ, derivative_mul, derivative_natCast,zero_mul,zero_add,mul_left_comm, ← θ, mono,sq,mul_assoc]
  have ex (f : ℕ → ℤ[X]) : θ (∑ k ∈ Finset.range p, f k) = ∑ k ∈ Finset.range p, θ (f k) := by
    simp only [θ,map_sum,Finset.mul_sum]
  have eg : e (θ (F p)) = moment p 1 z := by
    simp only [F, ex, mono, map_sum, map_mul, map_natCast, ec, map_pow, ev, moment, pow_one, mul_assoc]
  have eh : e (θ (θ (F p))) = moment p 2 z := by
    simp only [F, ex, mono, mono', map_sum, map_mul, map_natCast, ec, map_pow, ev, moment, mul_assoc]
  have i : e (I (F p)) = e (correction p) := by
    change eval₂ _ _ _ = eval₂ _ _ _
    rw [eval₂_eq_eval_map,eval₂_eq_eval_map,cubic_poly p pp]
  have ta : θ A = 128*X^2-20*X := by
    simp [A,θ]
    ring
  rw [I,ta] at i
  simp only [A,B,correction,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow,ef,eg,eh,
    ec,ev] at i
  push_cast at i
  dsimp only
  linear_combination i

end
end Vision.Series
end

/- Proposition -/
section
/- A one-CM-point route to Calderon Proposition 4.10. The two interfaces
below remain to be instantiated for the same integral modular polynomial.
No sign of the Atkin-Lehner character has to be chosen. -/
namespace Vision
open Polynomial Transfer

def Correspondence (p : ℕ) : Prop :=
  ∃ T : ℤ[X][X], Nonempty (Laws p T) ∧
    Nonempty (Modular.Cusp p (reduce T (ZMod (p^3))))

/-- The two evaluations are equal to one unit, even for arbitrary
roots in the finite ring. Integrality of the polynomial is essential. -/
theorem prop410 (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1)
    (H : Correspondence p) :
    ∃ v : ZMod (p^3), IsUnit v ∧ ∀ z : ZMod (p^3), z^2 = 11*z-1 →
      MO497120CorrectionTransfer.dombValue p z = v := by
  obtain ⟨T,⟨L⟩,⟨Q⟩⟩ := H
  obtain ⟨M,hm⟩ := Modular.Cusp.build pp Q
  obtain ⟨x,_,hx,_⟩ := cubic_roots p pp hp h3 h13
  obtain ⟨d⟩ := setup p pp hp h3 h13 x hx
  have hu := value_unit d _ (L.sign _ d.level)
  refine ⟨_,hu,fun z hz => Modular.specialize M z _ hu ?_⟩
  rw [hm]
  exact common L d pp z hz

theorem cubic_from_correspondence (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1)
    (H : Correspondence p) : (p:ℤ)^3 ∣ U p := by
  obtain ⟨_,_,eq⟩ := prop410 p pp hp h3 h13 H
  obtain ⟨a,b,s,ha,hb⟩ := lucas_roots p pp hp h13
  exact exact_u p 3 pp hp a b s ha hb ((eq a ha).trans (eq b hb).symm)

end Vision
end

/- Theta -/
section
/- Concrete eta quotients of Calderon (2.26) and Appendix A. -/
noncomputable section
namespace Vision
open Polynomial Transfer Vision.Modular
open ModularForm (eta)

def theta (z : ℂ) : ℂ :=
  ModularForm.eta z ^ 4 * ModularForm.eta (3*z) ^ 4 / (ModularForm.eta (2*z) ^ 2 * ModularForm.eta (6*z) ^ 2)

def tDomb (z : ℂ) : ℂ :=
  (ModularForm.eta (2*z) * ModularForm.eta (6*z) / (ModularForm.eta z * ModularForm.eta (3*z))) ^ 6

theorem theta_ne (z : ℂ) (hz : 0 < z.im) : theta z ≠ 0 := by
  have h1 := ModularForm.eta_ne_zero (z:=z) hz
  have h2 := ModularForm.eta_ne_zero (z:=2*z) (by change 0 < ((2:ℂ)*z).im; norm_num; positivity)
  have h3 := ModularForm.eta_ne_zero (z:=3*z) (by change 0 < ((3:ℂ)*z).im; norm_num; positivity)
  have h6 := ModularForm.eta_ne_zero (z:=6*z) (by change 0 < ((6:ℂ)*z).im; norm_num; positivity)
  unfold theta
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h3))
    (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h6))

def sign (e : ℤ) := 2-e

/-- Inputs still needed from the theory of modular functions. -/
def CMParameter : Prop :=
  ∀ w : ℂ, w^2 = -39 → 0 < w.im →
    ∃ t : ℝ, tDomb (tau 48 3 w) = (t:ℂ) ∧ quad (t:ℂ)

def Slash : Prop :=
  ∀ (e a b c d : ℤ) (z : ℂ), 0 < z.im → e = 1 ∨ e = 3 →
    a*d-b*c=e → 6 ∣ c → e ∣ a → e ∣ d →
    (e:ℂ)*theta ((a*z+b)/(c*z+d)) = (sign e:ℂ)*(c*z+d)^2*theta z

def ModularProduct (p : ℕ) : Prop :=
  ∃ T : ℤ[X][X], Nonempty (EtaCusp p (reduce T (ZMod (p^3)))) ∧
    ∀ (z : ℂ) (k : ℤ), 0 < z.im → ∀ x : ℂ,
    atPoint T x (tDomb z) = (1 - theta (p*z) / theta z * x) *
      ∏ i ∈ Finset.range p, ((p:ℂ)^2 - theta ((z+k+i)/p) / theta z * x)

theorem correspondence_of_eta (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (ht : CMParameter) (hs : Slash) (hm : ModularProduct p) :
    Correspondence p := by
  obtain ⟨T,⟨C⟩,h⟩ := hm
  refine ⟨T,⟨⟨theta,tDomb,sign,?_,ht,hs,theta_ne,h⟩⟩,
    EtaCusp.toCusp pp (pp.odd_of_ne_two (by omega)) C⟩
  intro e he
  rcases he with rfl|rfl <;> decide

end Vision
end
end

/- SlashChar -/
section
namespace Vision.Char

def f3 (a b c d : ZMod 3) : ZMod 3 := if c = 0 then a*(b-c) else c*(d+a)

def f4 (a b c d : ZMod 4) : ZMod 4 := if a*a = 1 then a*(b-c)+a-1 else -3+c*(d+a)+c-1


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem step3 : ∀ a b c d q : ZMod 3, a*d-b*c=1 →
    f3 a b c d = q - 3 + f3 c d (q*c-a) (q*d-b) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem step4 : ∀ a b c d q : ZMod 4, a*d-b*c=1 →
    f4 a b c d = q - 3 + f4 c d (q*c-a) (q*d-b) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem base3 : ∀ a b d : ZMod 3, a*d=1 → f3 a b 0 d = a*b := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem base4 : ∀ a b d : ZMod 4, a*d=1 → f4 a b 0 d = a*b + a-1 := by decide +kernel

end Vision.Char
end

/- Slash -/
section
/- The multiplier for eta squared, from the translation and inversion laws.
The Euclidean algorithm gives a word in T,S. Tracking its abelianization
modulo 3 and 4 avoids any Dedekind-sum formulas. -/
namespace Vision.Char

theorem denominator (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    (c:ℂ)*z+d ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  have hc : c=0 := him.resolve_right hz.ne'
  subst c
  simp at h det
  simp [h] at det

theorem positive (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    0 < (((a:ℂ)*z+b)/(c*z+d)).im := by
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (denominator a b c d det z hz))
  have h := congrArg (Int.cast : ℤ → ℝ) det
  push_cast at h
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re]
  apply lt_of_lt_of_eq hz
  linear_combination -z.im * h

theorem etaShift (ξ : ℂ) (hn : ξ ≠ 0)
    (etaT : ∀ z : ℂ, 0 < z.im → ModularForm.eta (z+1)^2 = ξ*ModularForm.eta z^2)
    (z : ℂ) (hz : 0 < z.im) (n : ℤ) :
    ModularForm.eta (z+n)^2 = ξ^n*ModularForm.eta z^2 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,← add_assoc,etaT _ (by simpa using hz),ih,zpow_add₀ hn,zpow_one]
    ring
  | pred i ih =>
    have h := etaT (z + ((-(i:ℤ)-1:ℤ):ℂ)) (by simpa using hz)
    rw [add_assoc,Int.cast_sub,Int.cast_one,sub_add_cancel,ih] at h
    rw [zpow_sub₀ hn,zpow_one,div_mul_eq_mul_div,eq_div_iff hn,mul_comm]
    rw [Int.cast_sub,Int.cast_one]
    exact h.symm

set_option maxHeartbeats 1000000 in
theorem etaGeneral (ξ : ℂ) (xi6 : ξ^6= -1)
    (etaS : ∀ z : ℂ, 0 < z.im → ModularForm.eta (-1/z)^2 = ξ^(-3:ℤ)*z*ModularForm.eta z^2)
    (etaT : ∀ z : ℂ, 0 < z.im → ModularForm.eta (z+1)^2 = ξ*ModularForm.eta z^2)
    (a b c d : ℤ) (det : a*d-b*c=1) (z : ℂ) (hz : 0 < z.im) :
    ∃ n : ℤ, (n : ZMod 3) = f3 a b c d ∧ (n : ZMod 4) = f4 a b c d ∧
      ModularForm.eta ((a*z+b)/(c*z+d))^2 = ξ^n*(c*z+d)*ModularForm.eta z^2 := by
  have hn : ξ ≠ 0 := by intro h; simp [h] at xi6
  have sh := etaShift ξ hn etaT
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero, sub_zero] at det
    let u : ℤˣ := ⟨a,d,det,(mul_comm _ _).trans det⟩
    have ha : a=1 ∨ a= -1 := by
      rcases Int.units_eq_one_or u with h|h
      · exact Or.inl (congrArg (fun x : ℤˣ => (x:ℤ)) h)
      · exact Or.inr (congrArg (fun x : ℤˣ => (x:ℤ)) h)
    rcases ha with rfl|rfl
    · have : d = 1 := by omega
      subst d
      refine ⟨b,?_,?_,?_⟩
      · simp [f3]
      · simp [f4]
      · simpa using sh z hz b
    · have : d = -1 := by omega
      subst d
      refine ⟨-b+6,?_,?_,?_⟩
      · norm_num [f3]; decide
      · norm_num [f4]; ring_nf; rw [show (6 : ZMod 4) = -2 by decide]
      · rw [show (((-1:ℤ):ℂ)*z+b)/(((0:ℤ):ℂ)*z+((-1:ℤ):ℂ)) = z+((-b:ℤ):ℂ) by
              push_cast; ring, sh z hz (-b), zpow_add₀ hn, zpow_ofNat, xi6]
        push_cast
        ring
  · let q := a / c
    have hlt : (q*c-a).natAbs < c.natAbs := by
      have h1 := Int.emod_add_mul_ediv a c
      have h2 := Int.emod_lt a hc
      have h3 := Int.emod_nonneg a hc
      have e : q*c-a = -(a%c) := by unfold q; rw [mul_comm]; omega
      rw [e,Int.natAbs_neg]
      omega
    have hd : c*(q*d-b)-d*(q*c-a)=1 := by linear_combination det
    obtain ⟨n,n3,n4,h⟩ := etaGeneral ξ xi6 etaS etaT c d (q*c-a) (q*d-b) hd z hz
    refine ⟨q-3+n,?_,?_,?_⟩
    · have de := congrArg (Int.cast : ℤ → ZMod 3) det
      push_cast at de n3 ⊢
      rw [step3 _ _ _ _ q de, n3]
    · have de := congrArg (Int.cast : ℤ → ZMod 4) det
      push_cast at de n4 ⊢
      rw [step4 _ _ _ _ q de, n4]
    · let y := ((c:ℂ)*z+d)/(((q*c-a:ℤ):ℂ)*z+((q*d-b:ℤ):ℂ))
      have hy : 0 < y.im := positive _ _ _ _ hd z hz
      have hy0 : y ≠ 0 := fun e => by simp [e] at hy
      have hy' : 0 < (-1/y).im := by
        simpa using (positive 0 (-1) 1 0 (by decide) y hy)
      have he := denominator _ _ _ _ hd z hz
      have he' := denominator _ _ _ _ det z hz
      have et : ((a:ℂ)*z+b)/(c*z+d) = -1/y+q := by
        unfold y
        rw [div_div_eq_mul_div]
        apply (div_eq_iff he').mpr
        rw [add_mul, div_mul_cancel₀ _ he']
        push_cast
        ring
      rw [et,sh _ hy' q,etaS y hy,h,zpow_add₀ hn,zpow_sub₀ hn,
        zpow_neg]
      have mul : y * (((q*c-a:ℤ):ℂ)*z+((q*d-b:ℤ):ℂ)) = (c:ℂ)*z+d := div_mul_cancel₀ _ he
      rw [← mul,div_eq_mul_inv]
      ring
termination_by c.natAbs
decreasing_by exact hlt

end Vision.Char
end

/- Generators -/
section
noncomputable section
namespace Vision
open Complex hiding eta
open ModularForm

def ξ : ℂ := exp (Real.pi / 6 * I)
theorem xi6 : ξ^6 = -1 := by
  rw [ξ, ← exp_nat_mul, show (↑(6:ℕ):ℂ)*(Real.pi / 6 * I) = Real.pi * I by ring, exp_pi_mul_I]
theorem xi_ne : ξ ≠ 0 := exp_ne_zero _
theorem xi12 : ξ^12 = 1 := by rw [show 12=6*2 by decide, pow_mul,xi6]; norm_num

private theorem sqrt2 (z : ℂ) (h : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp h, ← exp_nat_mul, show (↑(2:ℕ):ℂ)*(log z/2)=log z by ring, exp_log h]

theorem etaS (z : ℂ) (hz : 0 < z.im) : eta (-1/z)^2 = ξ^(-3:ℤ)*z*eta z^2 := by
  have he : eta (-1/z) = (sqrt I)⁻¹ * (sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  have hx : ξ^(-3:ℤ) = I⁻¹ := by
    rw [zpow_neg,show (3:ℤ) = (↑(3:ℕ):ℤ) by rfl,zpow_natCast,ξ,← exp_nat_mul,
      show (↑(3:ℕ):ℂ)*(Real.pi / 6 * I) = Real.pi / 2 * I by ring,exp_pi_div_two_mul_I]
  rw [he,mul_pow,inv_pow,sqrt2 I I_ne_zero,mul_pow,sqrt2 z (by rintro rfl; simp at hz),hx,mul_assoc]

theorem etaT (z : ℂ) (_hz : 0 < z.im) : eta (z+1)^2 = ξ*eta z^2 := by
  have hq : (fun n => eta_q n (z+1)) = (fun n => eta_q n z) := by
    funext n
    rw [eta_q_eq_pow,eta_q_eq_pow,mul_add,mul_one,exp_periodic]
  unfold eta
  simp_rw [show ∀ n, eta_q n (z+1) = eta_q n z from fun n => congrFun hq n]
  rw [mul_pow,mul_pow,← mul_assoc]
  congr 1
  unfold Function.Periodic.qParam ξ
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring
end Vision
end
end

/- Phase -/
section
namespace Vision
open Vision.Char
def phaseTest {S : Type} [CommRing S] [DecidableEq S]
    (f : S → S → S → S → S) (e m a b k d : S) : Prop :=
  let u := f a b (2*m*k) (e*d)
  let v := f a (2*b) (m*k) (e*d)
  let w := f (e*a) (m*b) (2*k) d
  let t := f (e*a) (2*m*b) k d
  2*u-v+2*w-t=3*(e-1) ∧ 3*(v+t-u-w)=0

instance {S : Type} [CommRing S] [DecidableEq S] (f : S → S → S → S → S)
    (e m a b k d : S) : Decidable (phaseTest f e m a b k d) := by
  unfold phaseTest
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem check3 : ∀ a b k d : ZMod 3,
    (a*d-6*b*k=1 → phaseTest f3 1 3 a b k d) ∧
    (3*a*d-2*b*k=1 → phaseTest f3 3 1 a b k d) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem check4 : ∀ a b k d : ZMod 4,
    (a*d-6*b*k=1 → phaseTest f4 1 3 a b k d) ∧
    (3*a*d-2*b*k=1 → phaseTest f4 3 1 a b k d) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem xi_triv (n : ℤ) (h3 : (n : ZMod 3)=0) (h4 : (n : ZMod 4)=0) :
    ξ^n=1 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3 h4
  norm_num at h3 h4
  obtain ⟨q,hq⟩ : (12:ℤ) ∣ n := by omega
  rw [hq,zpow_mul,show ξ^(12:ℤ)=1 by exact_mod_cast xi12,one_zpow]

def phase (a b c d u : ℤ) : Prop :=
  (u:ZMod 3)=f3 a b c d ∧ (u:ZMod 4)=f4 a b c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem phases (e m a b k d u v w t : ℤ) (em : (e=1 ∧ m=3) ∨ (e=3 ∧ m=1))
    (hd : e*a*d - 2*m*b*k = 1)
    (hu : phase a b (2*m*k) (e*d) u) (hv : phase a (2*b) (m*k) (e*d) v)
    (hw : phase (e*a) (m*b) (2*k) d w) (ht : phase (e*a) (2*m*b) k d t) :
    ξ^(2*u-v+2*w-t) = (sign e:ℂ) ∧ ξ^(3*(v+t-u-w)) = 1 := by
  have aux3 : phaseTest f3 (e:ZMod 3) m a b k d := by
    rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast
    · apply (check3 _ _ _ _).1; norm_num at hd; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hd
    · apply (check3 _ _ _ _).2; norm_num at hd; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hd
  have aux4 : phaseTest f4 (e:ZMod 4) m a b k d := by
    rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> push_cast
    · apply (check4 _ _ _ _).1; norm_num at hd; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hd
    · apply (check4 _ _ _ _).2; norm_num at hd; exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hd
  unfold phase at hu hv hw ht
  obtain ⟨u3,u4⟩ := hu
  obtain ⟨v3,v4⟩ := hv
  obtain ⟨w3,w4⟩ := hw
  obtain ⟨t3,t4⟩ := ht
  push_cast at u3 u4 v3 v4 w3 w4 t3 t4
  have h := xi_triv (2*u-v+2*w-t-3*(e-1)) (by
    push_cast; rw [u3,v3,w3,t3]; exact sub_eq_zero.mpr aux3.1) (by
    push_cast; rw [u4,v4,w4,t4]; exact sub_eq_zero.mpr aux4.1)
  rw [zpow_sub₀ xi_ne,div_eq_iff (zpow_ne_zero _ xi_ne),one_mul] at h
  refine ⟨h.trans ?_,xi_triv _ ?_ ?_⟩
  · rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sign,xi6]
  · push_cast; rw [u3,v3,w3,t3]; exact aux3.2
  · push_cast; rw [u4,v4,w4,t4]; exact aux4.2
end Vision
end

/- Combine -/
section
noncomputable section
namespace Vision
open ModularForm (eta)

def E (z : ℂ) := eta z ^ 2

theorem tForm (z : ℂ) : tDomb z = (E (2*z)*E (6*z)/(E z*E (3*z)))^3 := by
  unfold tDomb E
  rw [show 6=2*3 by decide,pow_mul,div_pow,mul_pow,mul_pow]

theorem thetaForm (z : ℂ) : theta z = (E z * E (3*z))^2/(E (2*z)*E (6*z)) := by
  unfold theta E
  ring

theorem assembleEta (z y : ℂ) (e m u v w t : ℤ)
    (em : (e=1 ∧ m=3) ∨ (e=3 ∧ m=1))
    (q : ℂ) (hq : q ≠ 0)
    (h1 : E y = ξ^u*(e*q)*E (e*z))
    (h2 : E (2*y) = ξ^v*(e*q)*E (2*e*z))
    (h3 : E (3*y) = ξ^w*q*E (m*z))
    (h6 : E (6*y) = ξ^t*q*E (2*m*z))
    (ph : ξ^(2*u-v+2*w-t) = (sign e:ℂ) ∧ ξ^(3*(v+t-u-w)) = 1) :
    (e:ℂ)*theta y = (sign e:ℂ)*(e*q)^2*theta z ∧ tDomb y = tDomb z := by
  have he : (e:ℂ) ≠ 0 := by rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have h13 : E y * E (3*y) = ξ^(u+w) * ((e:ℂ)*q^2) * (E z * E (3*z)) := by
    rw [h1,h3,zpow_add₀ xi_ne]
    rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> ring
  have h26 : E (2*y) * E (6*y) = ξ^(v+t) * ((e:ℂ)*q^2) * (E (2*z) * E (6*z)) := by
    rw [h2,h6,zpow_add₀ xi_ne]
    rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;>
      ring
  have nu := zpow_ne_zero (u+w) xi_ne
  have nv := zpow_ne_zero (v+t) xi_ne
  constructor
  · rw [thetaForm,thetaForm,h13,h26,←ph.1,
      show 2*u-v+2*w-t=2*(u+w)-(v+t) by ring,zpow_sub₀ xi_ne,mul_comm (2:ℤ),zpow_mul]
    norm_num
    rw [mul_pow,mul_pow,mul_div_mul_comm]
    field_simp
    <;> ring
  · rw [tForm,tForm,h26,h13,mul_div_mul_comm,mul_div_mul_right _ _ (mul_ne_zero he (pow_ne_zero 2 hq)), mul_pow]
    have h := ph.2
    rw [mul_comm (3:ℤ),zpow_mul,show v+t-u-w = v+t-(u+w) by ring,zpow_sub₀ xi_ne] at h
    norm_num at h
    rw [h,one_mul]
end Vision

namespace Vision
def ERule : Prop := ∀ a b c d : ℤ, a*d-b*c=1 → ∀ z : ℂ, 0 < z.im →
  ∃ n : ℤ, phase a b c d n ∧ E ((a*z+b)/(c*z+d))=ξ^n*(c*z+d)*E z

theorem applyEta (law : ERule) (e m a b k d : ℤ)
    (em : (e=1 ∧ m=3) ∨ (e=3 ∧ m=1))
    (hd : e*a*d-2*m*b*k=1) (z : ℂ) (hz : 0 < z.im) :
    let y := (((e*a:ℤ):ℂ)*z + b)/(((6*k:ℤ):ℂ)*z + ((e*d:ℤ):ℂ))
    (e:ℂ)*theta y = (sign e:ℂ)*(((6*k:ℤ):ℂ)*z + ((e*d:ℤ):ℂ))^2*theta z ∧ tDomb y = tDomb z := by
  dsimp only
  have eq : e*m = 3 := by rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have ep : 0 < (e:ℝ) := by rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  have mp : 0 < (m:ℝ) := by rcases em with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  obtain ⟨u,hu,H1⟩ := law a b (2*m*k) (e*d) (by linear_combination hd) (e*z) (by simp; positivity)
  obtain ⟨v,hv,H2⟩ := law a (2*b) (m*k) (e*d) (by linear_combination hd) (2*e*z) (by simp; positivity)
  obtain ⟨w,hw,H3⟩ := law (e*a) (m*b) (2*k) d (by linear_combination hd) (m*z) (by simp; positivity)
  obtain ⟨t,ht,H6⟩ := law (e*a) (2*m*b) k d (by linear_combination hd) (2*m*z) (by simp; positivity)
  let q := (2:ℂ)*m*k*z+d
  have hq : q ≠ 0 := by
    intro h
    have ii := congrArg Complex.im h
    simp [q] at ii
    have hk : k=0 := by
      by_contra hk
      have mn : m ≠ 0 := by intro hm; subst m; simp at eq
      simp [mn,hk,hz.ne'] at ii
    have hd0 : d=0 := by simpa [q,hk] using h
    simp [hk,hd0] at hd
  have hden : ((6*k:ℤ):ℂ)*z + ((e*d:ℤ):ℂ) = e*q := by
    unfold q
    push_cast
    have h : (e:ℂ)*m=3 := by exact_mod_cast eq
    linear_combination -2*(k:ℂ)*z*h
  have he : (e:ℂ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hq' := mul_ne_zero he hq
  have eq' : (e:ℂ)*m=3 := by exact_mod_cast eq
  rw [hden]
  apply assembleEta z _ e m u v w t em q hq _ _ _ _ (phases _ _ _ _ _ _ _ _ _ _ em hd hu hv hw ht)
  · rw [show ((2*m*k:ℤ):ℂ)*(e*z)+((e*d:ℤ):ℂ)=e*q by unfold q; push_cast; ring] at H1
    convert H1 using 3
    push_cast; ring
  · rw [show ((m*k:ℤ):ℂ)*(2*e*z)+((e*d:ℤ):ℂ)=e*q by unfold q; push_cast; ring] at H2
    rw [← H2]; congr 1; push_cast; ring
  · rw [show ((2*k:ℤ):ℂ)*(m*z)+d=q by unfold q; push_cast; ring] at H3
    rw [← H3]; congr 1; push_cast; field_simp
    linear_combination -((e:ℂ)*a*z+b)*eq'
  · rw [show (k:ℂ)*(2*m*z)+d=q by unfold q; ring] at H6
    rw [← H6]; congr 1; push_cast; field_simp
    linear_combination -2*((e:ℂ)*a*z+b)*eq'
end Vision
end
end

/- WThree -/
section
namespace Vision
theorem rule : ERule := by
  intro a b c d h z hz
  obtain ⟨n,h3,h4,H⟩ := Char.etaGeneral ξ xi6 etaS etaT a b c d h z hz
  exact ⟨n,⟨h3,h4⟩,H⟩

theorem tW (z : ℂ) (hz : 0 < z.im) : tDomb ((3*z-2)/(6*z-3)) = tDomb z := by
  have h := (applyEta rule 3 1 1 (-2) 1 (-1) (by decide) (by decide) z hz).2
  norm_num [sub_eq_add_neg] at h ⊢
  exact h

theorem both (e a b c d : ℤ) (z : ℂ) (hz : 0 < z.im) (he : e = 1 ∨ e = 3)
    (det : a*d-b*c=e) (c6 : 6∣c) (ha : e∣a) (hd : e∣d) :
    (e:ℂ)*theta ((a*z+b)/(c*z+d)) = (sign e:ℂ)*(c*z+d)^2*theta z ∧
    tDomb ((a*z+b)/(c*z+d)) = tDomb z := by
  obtain ⟨k,rfl⟩ := c6
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hd
  rcases he with rfl | rfl
  · exact applyEta rule 1 3 a b k d (by decide) (by linear_combination det) z hz
  · exact applyEta rule 3 1 a b k d (by decide) (by linarith [det]) z hz

theorem slash_proved : Slash := by
  intro e a b c d z hz he det c6 ha hd
  exact (both e a b c d z hz he det c6 ha hd).1

end Vision
end

/- ParameterBound -/
section
noncomputable section
namespace Vision.Param
open Function.Periodic ModularForm Real Filter Topology

def plus (q : ℂ) := ∏' n : ℕ, (1+q^(n+1))

theorem plus_mult {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1+q^(n+1) :=
  by
    apply multipliable_one_add_of_summable (f:=fun n : ℕ => q^(n+1))
    simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

theorem plus_bound {q : ℂ} (hq : ‖q‖ ≤ 1/20) : ‖plus q‖ ≤ 19/18 := by
  have h := (plus_mult (lt_of_le_of_lt hq (by norm_num))).hasProd.tendsto_prod_nat.norm
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro n
  rw [norm_prod]
  calc
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (((1:ℝ)/20)^(i+1)) := by
      apply Finset.prod_le_prod (by intros; positivity)
      intro i _
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_pow,add_comm]
      exact (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hq (i+1)) _).trans
        (Real.add_one_le_exp _)
    _ ≤ Real.exp (1/19) := by
      rw [←Real.exp_sum,Real.exp_le_exp]
      simp_rw [pow_succ]
      rw [← Finset.sum_mul,geom_sum_eq (show (1:ℝ)/20 ≠ 1 by norm_num)]
      norm_num; linarith [show 0 ≤ ((1:ℝ)/20)^n by positivity]
    _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem qpos {z : ℂ} (hz : 0 < z.im) : ‖qParam 1 z‖ < 1 := by
  rw [norm_qParam,Real.exp_lt_one_iff]
  simp; positivity

theorem eta_dbl (z : ℂ) (hz : 0 < z.im) :
    eta (2*z) = qParam 24 z * eta z * plus (qParam 1 z) := by
  have h := qpos hz
  have mult := multipliable_one_sub_pow h
  have hp := plus_mult h
  have h24 : qParam 24 (2*z) = qParam 24 z * qParam 24 z := by
    unfold qParam; rw [←Complex.exp_add]; congr 1; ring
  have hd : qParam 1 (2*z) = qParam 1 z ^ 2 := by
    unfold qParam; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
  unfold eta eta_q plus
  rw [h24, hd, ← mul_assoc, mul_assoc, mul_assoc, ← mult.tprod_mul hp, ← mul_assoc]
  congr 1
  apply tprod_congr
  intro n
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  ring

theorem t_eq (z : ℂ) (hz : 0 < z.im) :
    tDomb z = qParam 1 z * (plus (qParam 1 z) * plus (qParam 1 (3*z)))^6 := by
  have h3 : 0 < (3*z).im := by norm_num; positivity
  have h1n := eta_ne_zero (z:=z) hz
  have h3n := eta_ne_zero (z:=3*z) h3
  have he : (qParam 24 z * qParam 24 (3*z))^6 = qParam 1 z := by
    unfold qParam
    rw [← Complex.exp_add,← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  unfold tDomb
  rw [show 6*z=2*(3*z) by ring,eta_dbl _ hz,eta_dbl _ h3,←he]
  field_simp
  <;> ring

theorem t_bound (z : ℂ) (hz : (1:ℝ)/2 < z.im) : ‖tDomb z‖ < 1/8 := by
  have hb (u : ℂ) (hu : (1:ℝ)/2 < u.im) : ‖qParam 1 u‖ ≤ 1/20 := by
    rw [norm_qParam]
    calc
      _ ≤ Real.exp (-3) := by rw [Real.exp_le_exp]; nlinarith [Real.pi_gt_three]
      _ ≤ 1/20 := by
        rw [Real.exp_neg, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
        rw [← Real.exp_nat_mul] at h
        norm_num at h
        linarith
  have h := hb z hz
  have h' := hb (3*z) (by norm_num; linarith)
  rw [t_eq z (by linarith), norm_mul,norm_pow,norm_mul]
  refine lt_of_le_of_lt (mul_le_mul h (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (plus_bound h) (plus_bound h') (by positivity) (by norm_num)) 6)
    (by positivity) (by norm_num)) ?_
  norm_num
end Vision.Param
end
end

/- ParameterDefs -/
section
noncomputable section
namespace Vision.Param
open Function.Periodic ModularForm Real
open Complex (I)
def char (z : ℂ) (k : ℤ) := Complex.exp (π*I*(k:ℂ)^2*z)
def half (z : ℂ) (k : ℤ) := Complex.exp (2*π*I*((k:ℂ)+1/2)^2*z)
def Formulas : Prop := ∀ z : ℂ, 0 < z.im →
    (∑' n : ℤ, half z n) = 2*eta (4*z)^2 / eta (2*z) ∧
    (∑' n : ℤ, char (2*z) n) = eta (2*z)^5 / (eta z ^2 * eta (4*z)^2) ∧
    (∑' n : ℤ, char (2*z+1) n) = eta z ^2 / eta (2*z)
end Vision.Param
end
end

/- ParameterLattice -/
section
noncomputable section
namespace Vision.Param
open Real
open Complex (I)

theorem char_sum {z : ℂ} (hz : 0 < z.im) : Summable (char z) := by
  unfold char; simpa [jacobiTheta₂_term] using
    (hasSum_jacobiTheta₂_term 0 hz).summable

theorem half_sum {z : ℂ} (hz : 0 < z.im) : Summable (half z) := by
  have h : 0 < (2*z).im := by norm_num; positivity
  apply ((hasSum_jacobiTheta₂_term z h).summable.mul_left
    (Complex.exp (π*I*z/2))).congr
  intro n
  unfold jacobiTheta₂_term half
  rw [← Complex.exp_add]
  congr 1; ring
end Vision.Param
end
end

/- ParameterCM -/
section
noncomputable section
namespace Vision.Param
open Transfer ModularForm

def Duplication : Prop := ∀ u : ℂ, 0 < u.im →
   tDomb u * tDomb (u+1/2) = -tDomb (2*u) ∧
   tDomb u + tDomb (u+1/2) = 12*tDomb (2*u) + 64*tDomb (2*u)^2

theorem algebra (x y z v : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ < 1/8)
    (h : x*z = -y) (h' : x+z=12*y+64*y^2)
    (k : y*v = -z) (k' : y+v=12*z+64*z^2) :
    ∃ t : ℝ, x = (t:ℂ) ∧ quad (t:ℂ) := by
  have hy : y = -(x*z) := by linear_combination h
  subst y
  have g : x^2*z-1+12*x*z+64*x*z^2=0 := by
    apply mul_left_cancel₀ hz
    linear_combination -(x*z)*k' - k
  have eq : (x+1)*(x^2+11*x+1)=0 := by
    apply mul_left_cancel₀ hz
    linear_combination x*g + h'
  rcases mul_eq_zero.mp eq with e | e
  · have ex : x = -1 := by linear_combination e
    subst x
    have a := congrArg Complex.re h'
    have b := congrArg Complex.im h'
    norm_num [pow_two] at a b
    have hi : z.im ≠ 0 := by
      intro hz'
      rw [hz'] at a
      nlinarith [sq_nonneg (128*z.re+11)]
    have hr : 128*z.re+11=0 := by
      apply mul_left_cancel₀ hi; linear_combination -b
    have hn := pow_lt_pow_left₀ hzn (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    nlinarith [congrArg (fun u : ℝ => u*z.re) hr]
  · have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    norm_num [pow_two] at a b
    have hi : x.im = 0 := by
      by_contra hne
      have hr : 2*x.re+11=0 := by
        apply mul_left_cancel₀ hne; linear_combination b
      nlinarith [sq_nonneg x.im, congrArg (fun u : ℝ => u^2) hr]
    have hx : x = (x.re:ℂ) := by apply Complex.ext <;> simp [hi]
    exact ⟨_,hx,by rw [←hx]; exact e⟩

theorem cm (tw : ∀ z : ℂ, 0 < z.im → tDomb ((3*z-2)/(6*z-3)) = tDomb z)
    (dup : Duplication) : CMParameter := by
  intro w hw hw'
  let u := tau 48 3 w
  have hu : 0 < u.im := by simp [u,tau]; positivity
  have h2 : 0 < (2*u).im := by norm_num; positivity
  have h4 : (1:ℝ)/2 < (4*u).im := by
    have a := congrArg Complex.re hw
    norm_num [pow_two] at a
    norm_num [u,tau]
    nlinarith [sq_nonneg w.re]
  have h4' : 0 < (4*u).im := by linarith
  have hz : tDomb (4*u) ≠ 0 := by
    unfold tDomb
    apply pow_ne_zero
    apply div_ne_zero <;> apply mul_ne_zero <;> apply eta_ne_zero <;> norm_num <;> positivity
  have e : (3*(4*u)-2)/(6*(4*u)-3) = u+1/2 := by
    have d : 6*(4*u)-3 ≠ 0 := by
      intro he
      have a := congrArg Complex.im he
      norm_num at a
      linarith
    apply (div_eq_iff d).mpr
    simp only [u,tau]
    push_cast
    linear_combination -1/96 * hw
  have h := tw _ h4'
  rw [e] at h
  have h₁ := dup _ hu
  rw [h] at h₁
  have h₂ := dup _ h2
  rw [show 2*(2*u)=4*u by ring] at h₂
  exact algebra _ _ _ _ hz (t_bound _ h4) h₁.1 h₁.2 h₂.1 h₂.2
end Vision.Param
end
end

/- SlashTriple -/
section
noncomputable section
open Filter Topology
namespace Vision.Triple
def P (q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1-q^(2*(i+1)))
def V (q : ℂ) (k : ℤ) := if 0 ≤ k then (P q k.toNat)⁻¹ else 0
def B (q : ℂ) (n m : ℕ) (k : ℤ) := P q (n+m)*V q (n-k)*V q (m+k)
def term (q x : ℂ) (n m : ℕ) (k : ℤ) := B q n m k * (q^(k^2)*x^k)
def S (q x : ℂ) (n m : ℕ) := ∑' k : ℤ, term q x n m k
def A (q x : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1+q^(2*i+1)*x)
variable {q x : ℂ}

lemma fac (hq : ‖q‖ < 1) (i : ℕ) : 1-q^(2*(i+1)) ≠ 0 := by
  intro h
  have l : ‖q^(2*(i+1))‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [← sub_eq_zero.mp h, norm_one] at l
  exact lt_irrefl _ l

lemma stepV (hq : ‖q‖ < 1) (k : ℤ) :
    V q (k-1) = (1-q^(2*k))*V q k := by
  rcases lt_trichotomy k 0 with h|h|h
  · simp only [V, if_neg (show ¬0 ≤ k-1 by omega), if_neg (not_le.mpr h), mul_zero]
  · subst k; norm_num [V]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ↑(n+1 : ℕ) := ⟨(k-1).toNat, by omega⟩
  have a := fac hq n
  rw [show ((↑(n+1 : ℕ) : ℤ)-1) = n by omega]
  simp only [V, Int.natCast_nonneg, if_true, Int.toNat_natCast, P, Finset.prod_range_succ,
    show (2:ℤ)*↑(n+1 : ℕ) = ↑(2*(n+1) : ℕ) by omega, zpow_natCast]
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ a, one_mul]

lemma stepB (hq : ‖q‖ < 1) (qn : q ≠ 0) (n m : ℕ) (k : ℤ) :
    B q (n+1) m k = B q n m k + q^(2*((n:ℤ)+1-k))*B q n m (k-1) := by
  have p : P q (n+1+m) = P q (n+m)*(1-q^(2*((n:ℤ)+1-k))*q^(2*((m:ℤ)+k))) := by
    rw [← zpow_add₀ qn, show 2*((n:ℤ)+1-k)+2*((m:ℤ)+k)=↑(2*(n+m+1):ℕ) by omega,
      zpow_natCast, show n+1+m=n+m+1 by omega]
    exact Finset.prod_range_succ _ _
  unfold B
  rw [p, Nat.cast_add, Nat.cast_one, show (n:ℤ)-k=n+1-k-1 by omega,
    show (n:ℤ)-(k-1)=n+1-k by omega, show (m:ℤ)+(k-1)=m+k-1 by omega,
    stepV hq (n+1-k), stepV hq (m+k)]
  ring

lemma outside (q x : ℂ) (n m : ℕ) (k : ℤ) (h : k ∉ Finset.Icc (-(m:ℤ)) (n:ℤ)) :
    term q x n m k = 0 := by
  simp only [Finset.mem_Icc] at h
  by_cases a : 0 ≤ (n:ℤ)-k
  · simp [term, B, V, if_neg (show ¬0 ≤ (m:ℤ)+k by omega)]
  · simp only [term, B, V, if_neg a, mul_zero, zero_mul]

lemma stepS (hq : ‖q‖ < 1) (qn : q ≠ 0) (xn : x ≠ 0) (n m : ℕ) :
    S q x (n+1) m = (1+q^(2*n+1)*x)*S q x n m := by
  have t : Summable (term q x n m) := summable_of_ne_finset_zero (outside q x n m)
  let e := Equiv.subRight (1:ℤ)
  have t' := (e.summable_iff.mpr t).mul_left (q^(2*n+1)*x)
  unfold S
  rw [add_mul, one_mul, ← e.tsum_eq (term q x n m)] 
  rw [e.tsum_eq, show (q^(2*n+1)*x)*(∑' k, term q x n m k) =
    ∑' k, (q^(2*n+1)*x)*((term q x n m ∘ e) k) by rw [tsum_mul_left]; simp only [Function.comp_apply, e.tsum_eq],
    ← t.tsum_add t']
  apply tsum_congr
  intro k
  change term q x (n+1) m k = term q x n m k + q^(2*n+1)*x*term q x n m (k-1)
  have a : q^(2*((n:ℤ)+1-k))*q^(k^2) = q^(2*n+1)*q^((k-1)^2) := by
    rw [← zpow_natCast q (2*n+1), ← zpow_add₀ qn, ← zpow_add₀ qn]
    push_cast
    ring_nf
  have b : x^k = x*x^(k-1) := by
    conv_rhs => lhs; rw [← zpow_one x]
    rw [← zpow_add₀ xn, show 1+(k-1)=k by omega]
  unfold term
  rw [stepB hq qn, add_mul]
  congr 1
  rw [b]
  linear_combination B q n m (k-1) * (x*x^(k-1)) * a

lemma symS (q x : ℂ) (n m : ℕ) : S q x n m = S q x⁻¹ m n := by
  unfold S
  rw [← (Equiv.neg ℤ).tsum_eq (term q x n m)]
  apply tsum_congr
  intro k
  change term q x n m (-k) = _
  simp only [term, B, sub_neg_eq_add, ← sub_eq_add_neg, neg_sq, zpow_neg, inv_zpow, add_comm n m]
  ring

lemma expandS (hq : ‖q‖ < 1) (qn : q ≠ 0) (xn : x ≠ 0) (n m : ℕ) :
    S q x n m = A q x n * S q x 0 m := by
  induction n with
  | zero => simp [A]
  | succ n ih => rw [stepS hq qn xn, ih]; unfold A; rw [Finset.prod_range_succ]; ring

lemma finite (hq : ‖q‖ < 1) (qn : q ≠ 0) (xn : x ≠ 0) (n m : ℕ) :
    S q x n m = A q x n * A q x⁻¹ m := by
  rw [expandS hq qn xn, symS q x 0 m, expandS hq qn (inv_ne_zero xn)]
  suffices S q x⁻¹ 0 0 = 1 by rw [this, mul_one]
  unfold S
  rw [tsum_eq_single 0]
  · simp [term,B,V,P]
  · intro k h
    apply outside
    simp; omega

def L (q : ℂ) := ∏' n : ℕ, (1-q^(2*(n+1)))
lemma geom (hq : ‖q‖ < 1) : Summable (fun i : ℕ => (q^2)^i) :=
  summable_geometric_of_norm_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide))
lemma L_props (hq : ‖q‖ < 1) : L q ≠ 0 ∧ Tendsto (P q) atTop (𝓝 (L q)) := by
  have sm : Summable (fun i : ℕ => ‖-(q^(2*(i+1)))‖) := by
    apply Summable.norm
    refine (((geom hq).mul_right (q^2)).neg).congr ?_
    intro n
    rw [pow_mul q 2 (n+1),pow_succ (q^2) n]
  unfold L P
  simp only [sub_eq_add_neg]
  exact ⟨tprod_one_add_ne_zero_of_summable (f := fun i : ℕ => -(q^(2*(i+1))))
    (fun i => by simpa [sub_eq_add_neg] using fac hq i) sm,
    (multipliable_one_add_of_summable (f := fun i : ℕ => -(q^(2*(i+1)))) sm).tendsto_prod_tprod_nat⟩

lemma A_lim (hq : ‖q‖ < 1) (x : ℂ) : Tendsto (A q x) atTop (𝓝 (∏' n : ℕ, (1+q^(2*n+1)*x))) := by
  apply Multipliable.tendsto_prod_tprod_nat
  apply multipliable_one_add_of_summable
  apply Summable.norm
  simpa only [pow_succ, pow_mul] using ((geom hq).mul_right q).mul_right x

lemma Vlim (hq : ‖q‖ < 1) (k : ℤ) : Tendsto (fun n : ℕ => V q (n+k)) atTop (𝓝 (L q)⁻¹) := by
  obtain ⟨hn,ht⟩ := L_props hq
  have t : Tendsto (fun n : ℕ => ((n:ℤ)+k).toNat) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+(-k).toNat)] with n hn'
    omega
  apply ((ht.inv₀ hn).comp t).congr'
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn'
  simp only [Function.comp_apply, V, if_pos (show 0 ≤ (n:ℤ)+k by omega)]

theorem triple (q x : ℂ) (hq : ‖q‖ < 1) (qn : q ≠ 0) (xn : x ≠ 0)
    (hsum : Summable (fun k : ℤ => q^(k^2)*x^k)) :
    (∑' k : ℤ, q^(k^2)*x^k) = (∏' n : ℕ, (1-q^(2*(n+1)))) *
      (∏' n : ℕ, (1+q^(2*n+1)*x)) * (∏' n : ℕ, (1+q^(2*n+1)*x⁻¹)) := by
  obtain ⟨hn,ht⟩ := L_props hq
  obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
  obtain ⟨D,hD⟩ := (ht.inv₀ hn).norm.bddAbove_range
  have hp (n : ℕ) : ‖P q n‖ ≤ C := hC ⟨n,rfl⟩
  have hv (k : ℤ) : ‖V q k‖ ≤ D := by
    unfold V
    split
    · exact hD ⟨k.toNat,rfl⟩
    · rw [norm_zero]
      exact (norm_nonneg ((P q 0)⁻¹)).trans (hD ⟨0,rfl⟩)
  have lim : Tendsto (fun n : ℕ => S q x n n) atTop
      (𝓝 (∑' k : ℤ, (L q)⁻¹ * (q^(k^2)*x^k))) := by
    unfold S
    apply tendsto_tsum_of_dominated_convergence (hsum.norm.mul_left (C*D*D))
    · intro k
      have t : Tendsto (fun n : ℕ => n+n) atTop atTop :=
        tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n n) tendsto_id
      have b : Tendsto (fun n : ℕ => B q n n k) atTop (𝓝 (L q)⁻¹) := by
        have h := ((ht.comp t).mul (Vlim hq (-k))).mul (Vlim hq k)
        rw [mul_inv_cancel₀ hn, one_mul] at h
        simpa only [B,Function.comp_apply,sub_eq_add_neg] using h
      exact b.mul_const _
    · filter_upwards with n k
      simp only [term,B,norm_mul]
      have hC0 := (norm_nonneg _).trans (hp 0)
      have hD0 := (norm_nonneg _).trans (hv 0)
      gcongr
      all_goals first | apply hp | apply hv
  simp only [finite hq qn xn, tsum_mul_left] at lim
  have eq := tendsto_nhds_unique lim ((A_lim hq x).mul (A_lim hq x⁻¹))
  rw [mul_assoc, ← eq, ← mul_assoc]
  change _ = L q * (L q)⁻¹ * _
  rw [mul_inv_cancel₀ hn,one_mul]

end Vision.Triple
end
end

/- Formulas -/
section
noncomputable section
namespace Vision.Param
open Function.Periodic ModularForm Real
open Complex (I)
def JTP : Prop := ∀ q x : ℂ, ‖q‖ < 1 → q ≠ 0 → x ≠ 0 →
    Summable (fun k : ℤ => q^(k^2)*x^k) →
    (∑' k : ℤ, q^(k^2)*x^k) = (∏' n : ℕ, (1-q^(2*(n+1)))) *
      (∏' n : ℕ, (1+q^(2*n+1)*x)) * (∏' n : ℕ, (1+q^(2*n+1)*x⁻¹))
def B (q : ℂ) := ∏' n : ℕ, (1-q^(2*(n+1)))
def M (q : ℂ) := ∏' n : ℕ, (1-q^(2*n+1))
def N (q : ℂ) := ∏' n : ℕ, (1+q^(2*n+1))
theorem splits (q : ℂ) (hq : ‖q‖ < 1) :
    M q * B q = (∏' n : ℕ, (1-q^(n+1))) ∧ N q * plus (q^2) = plus q := by
  have hs := summable_geometric_of_norm_lt_one hq
  have h (j : ℕ) : Summable fun k : ℕ => q^(2*k+j) :=
    hs.comp_injective (i:= fun k => 2*k+j) (by intro i k h; dsimp at h; omega)
  constructor
  · unfold M B
    simp_rw [show ∀ n : ℕ, 2*(n+1)=2*n+1+1 by intro; omega]
    apply tprod_even_mul_odd (f:=fun k => 1-q^(k+1))
    · simp_rw [sub_eq_add_neg]; exact multipliable_one_add_of_summable (h 1).neg.norm
    · simp_rw [sub_eq_add_neg,add_assoc]; exact multipliable_one_add_of_summable (h 2).neg.norm
  · unfold N plus
    simp_rw [← pow_mul,show ∀ n : ℕ, 2*(n+1)=2*n+1+1 by intro; omega]
    apply tprod_even_mul_odd (f:=fun k => 1+q^(k+1))
    · exact multipliable_one_add_of_summable (h 1).norm
    · simp_rw [add_assoc]; exact multipliable_one_add_of_summable (h 2).norm

theorem char_triple (j : JTP) (z : ℂ) (s : Summable (char z))
    (q : ℂ) (h : Complex.exp (π*I*z) = q) (hq : ‖q‖ < 1) :
    (∑' k : ℤ, char z k) = B q * N q * N q := by
  have e : char z = fun k : ℤ => q^(k^2)*(1:ℂ)^k := by
    funext k
    rw [← h,← Complex.exp_int_mul,one_zpow,mul_one,char]
    push_cast; congr 1; ring
  rw [e] at s ⊢
  simpa only [inv_one,mul_one,B,N] using
    j q 1 hq (h ▸ Complex.exp_ne_zero _) one_ne_zero s

theorem half_triple (j : JTP) (z : ℂ) (hz : 0 < z.im) (s : Summable (half z)) :
    let q := qParam 1 z
    (∑' k : ℤ, half z k) = qParam 24 z ^ 6 * (B q * plus (q^2) * (2*plus (q^2))) := by
  let q := qParam 1 z
  let u := qParam 24 z
  have qn : q ≠ 0 := qParam_ne_zero _
  have un : u ≠ 0 := qParam_ne_zero _
  have e : half z = fun k : ℤ => u^6 * (q^(k^2)*q^k) := by
    funext k
    unfold half u q qParam
    rw [← Complex.exp_nat_mul,← Complex.exp_int_mul,← Complex.exp_int_mul,
      ← Complex.exp_add,← Complex.exp_add]
    push_cast; congr 1; ring
  rw [e] at s ⊢
  have ss := s.mul_left (u^6)⁻¹
  simp only [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 6 un),one_mul] at ss
  have mult := plus_mult (show ‖q^2‖ < 1 by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (qpos hz) (by decide))
  have a : (∏' n : ℕ, (1+q^(2*n+1)*q)) = plus (q^2) := by
    apply tprod_congr; intro n
    rw [←pow_succ,←pow_mul]; ring_nf
  have b : (∏' n : ℕ, (1+q^(2*n+1)*q⁻¹)) = 2*plus (q^2) := by
    simp_rw [show ∀ n : ℕ, q^(2*n+1)*q⁻¹=(q^2)^n by intro n; rw [pow_succ,mul_inv_cancel_right₀ qn,pow_mul]]
    rw [tprod_eq_zero_mul' (f:=fun n : ℕ => 1+(q^2)^n) mult]
    simp only [pow_zero,one_add_one_eq_two,plus]
  rw [tsum_mul_left,j q q (qpos hz) qn qn ss,a,b]; rfl

theorem formulas (j : JTP) : Formulas := by
  intro z hz
  let q := qParam 1 z
  let u := qParam 24 z
  have hq : ‖q‖ < 1 := qpos hz
  have h2 : 0 < (2*z).im := by norm_num; positivity
  have h4 : 0 < (4*z).im := by norm_num; positivity
  have h3 : 0 < (2*z+1).im := by norm_num; positivity
  have q2 : qParam 1 (2*z) = q^2 := by
    unfold q qParam; rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have u2 : qParam 24 (2*z) = u^2 := by
    unfold u qParam; rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have e1 : eta z = u * (M q * B q) := by rw [(splits q hq).1]; rfl
  have e2 : eta (2*z) = u^2 * B q := by
    unfold eta eta_q
    rw [q2,u2]; simp_rw [← pow_mul]; rfl
  have e3 : eta (2*z) = u * eta z * (N q * plus (q^2)) := by
    rw [(splits q hq).2]; exact eta_dbl z hz
  have e4 : eta (4*z) = u^2 * eta (2*z) * plus (q^2) := by
    rw [show 4*z=2*(2*z) by ring,eta_dbl _ h2,q2,u2]
  have a := char_triple j _ (char_sum h2) q (by unfold q qParam; congr 1; push_cast; ring) hq
  have b := char_triple j _ (char_sum h3) (-q) (by
    rw [show (π:ℂ)*I*(2*z+1)=π*I+2*π*I*z/1 by ring,Complex.exp_add,Complex.exp_pi_mul_I]
    simp [q,qParam]) (by rwa [norm_neg])
  have be : B (-q) = B q := by unfold B; simp_rw [pow_mul,neg_sq]
  have ne : N (-q) = M q := by
    unfold N M; simp_rw [pow_succ,pow_mul,neg_sq,mul_neg,←sub_eq_add_neg]
  rw [be,ne] at b
  have n1 := eta_ne_zero (z:=z) hz
  have n2 := eta_ne_zero (z:=2*z) h2
  have n4 := eta_ne_zero (z:=4*z) h4
  rw [half_triple j z hz (half_sum hz),a,b]
  change u^6 * (B q * plus (q^2) * (2 * plus (q^2))) = _ ∧ _
  refine ⟨(eq_div_iff n2).mpr ?_,(eq_div_iff (mul_ne_zero (pow_ne_zero _ n1) (pow_ne_zero _ n4))).mpr ?_,(eq_div_iff n2).mpr ?_⟩
  · rw [e4,e2]; ring
  · rw [e4]
    calc
      _ = (u^2 * B q) * (u * eta z * (N q * plus (q^2)))^2 * eta (2*z)^2 := by ring
      _ = _ := by rw [←e2,←e3]; ring
  · rw [e1,e2]; ring
theorem formulas_proved : Formulas := formulas Vision.Triple.triple
end Vision.Param
end
end

/- ParameterParity -/
section
noncomputable section
namespace Vision.Param
open Real
open Complex (I)
def same : Set (ℤ × ℤ) := {v | (v.1+v.2)%2=0}

def flip : same ≃ ↥sameᶜ where
  toFun := fun ⟨⟨r,t⟩,h⟩ => ⟨(-1-r,t), by simp [same] at *; omega⟩
  invFun := fun ⟨⟨r,t⟩,h⟩ => ⟨(-1-r,t), by simp [same] at *; omega⟩
  left_inv := by rintro ⟨⟨r,t⟩,h⟩; simp
  right_inv := by rintro ⟨⟨r,t⟩,h⟩; simp

def rot : same ≃ ↥sameᶜ where
  toFun := fun ⟨⟨r,t⟩,h⟩ => ⟨((r+3*t+2)/2,(r-t)/2), by simp [same] at *; omega⟩
  invFun := fun ⟨⟨r,t⟩,h⟩ => ⟨((r+3*t-1)/2,(r-t-1)/2), by simp [same] at *; omega⟩
  left_inv := by rintro ⟨⟨r,t⟩,h⟩; change (r+t)%2=0 at h; apply Subtype.ext; apply Prod.ext <;> simp <;> omega
  right_inv := by rintro ⟨⟨r,t⟩,h⟩; change ¬(r+t)%2=0 at h; apply Subtype.ext; apply Prod.ext <;> simp <;> omega

theorem parity_sq (n : ℤ) : n^2 % 2 = n%2 := by
  rw [pow_two, Int.mul_emod]
  rcases (by omega : n%2 = 0 ∨ n%2 = 1) with h|h <;> rw [h] <;> decide

theorem parity (r t : ℤ) : Complex.exp (π*I*((r:ℂ)^2+t^2)) =
    if (r+t)%2=0 then 1 else -1 := by
  have h : (r^2+t^2)%2 = (r+t)%2 := by
    rw [Int.add_emod,parity_sq,parity_sq,←Int.add_emod]
  let k := (r^2+t^2)/2
  split_ifs with hs
  · have a : r^2+t^2 = k*2 := by unfold k; omega
    have b : (r:ℂ)^2+t^2 = k*2 := by exact_mod_cast a
    rw [b,show π*I*((k:ℂ)*2)=k*(2*π*I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  · have a : r^2+t^2 = k*2+1 := by unfold k; omega
    have b : (r:ℂ)^2+t^2 = k*2+1 := by exact_mod_cast a
    rw [b,show π*I*((k:ℂ)*2+1)=k*(2*π*I)+π*I by ring,Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]

theorem pair_sum {f g : ℤ → ℂ} (hf : Summable f) (hg : Summable g) :
    Summable (fun i : ℤ × ℤ => f i.1 * g i.2) := by
  apply summable_norm_iff.mp
  simp_rw [norm_mul]
  exact hf.norm.mul_of_nonneg hg.norm (fun i => norm_nonneg _) (fun i => norm_nonneg _)

theorem parity_char (u : ℂ) (r t : ℤ) :
    char (2*u+1) r * char (2*(3*u)+1) t =
       char (2*u) r * char (2*(3*u)) t * (if (r+t)%2=0 then 1 else -1) := by
  unfold char
  rw [←parity,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1; ring
def A (u : ℂ) := (∑' n, half u n) * (∑' n, half (3*u) n)
def BB (u : ℂ) := (∑' n, char (2*u) n) * (∑' n, char (2*(3*u)) n)
def C (u : ℂ) := (∑' n, char (2*u+1) n) * (∑' n, char (2*(3*u)+1) n)

set_option maxHeartbeats 1000000 in
theorem degree_three (u : ℂ) (hu : 0 < u.im) : A u = BB u - C u := by
  have h₁ := half_sum hu
  have h₂ := half_sum (show 0 < (3*u).im by norm_num; positivity)
  have h₃ := char_sum (show 0 < (2*u).im by norm_num; positivity)
  have h₄ := char_sum (show 0 < (2*(3*u)).im by norm_num; positivity)
  have h₅ := char_sum (show 0 < (2*u+1).im by norm_num; positivity)
  have h₆ := char_sum (show 0 < (2*(3*u)+1).im by norm_num; positivity)
  unfold A BB C
  rw [tsum_mul_tsum_of_summable_norm h₁.norm h₂.norm,
      tsum_mul_tsum_of_summable_norm h₃.norm h₄.norm,
      tsum_mul_tsum_of_summable_norm h₅.norm h₆.norm,
      ←(pair_sum h₃ h₄).tsum_sub (pair_sum h₅ h₆),
      ←(pair_sum h₁ h₂).tsum_subtype_add_tsum_subtype_compl same,
      ←((pair_sum h₃ h₄).sub (pair_sum h₅ h₆)).tsum_subtype_add_tsum_subtype_compl same,
      ← flip.tsum_eq,← rot.tsum_eq]
  rw [←Summable.tsum_add,←Summable.tsum_add]
  · apply tsum_congr
    rintro ⟨⟨r,t⟩,h⟩
    have he : (r+t)%2=0 := h
    have ho := (rot ⟨(r,t),h⟩).property
    change ¬ (_+_)%2=0 at ho
    rw [parity_char,parity_char,if_pos he,if_neg ho]
    have hf : half u (-1-r) = half u r := by
      unfold half; congr 1; push_cast; ring
    have hr : half u r * half (3*u) t =
        char (2*u) ((r+3*t+2)/2) * char (2*(3*u)) ((r-t)/2) := by
      have ha : ((((r+3*t+2)/2 : ℤ):ℂ))*2=r+3*(t:ℂ)+2 := by
        exact_mod_cast (show ((r+3*t+2)/2)*2=r+3*t+2 by omega)
      have hb : ((((r-t)/2 : ℤ):ℂ))*2=r-(t:ℂ) := by
        exact_mod_cast (show ((r-t)/2)*2=r-t by omega)
      unfold half char
      rw [←Complex.exp_add,←Complex.exp_add, (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ha,
         (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr hb]
      congr 1; ring
    dsimp [flip,rot]
    rw [hf,hr]
    ring
  · exact ((pair_sum h₃ h₄).sub (pair_sum h₅ h₆)).subtype _
  · exact rot.summable_iff.mpr (((pair_sum h₃ h₄).sub (pair_sum h₅ h₆)).subtype _)
  · exact (pair_sum h₁ h₂).subtype _
  · exact flip.summable_iff.mpr ((pair_sum h₁ h₂).subtype _)
end Vision.Param
end
end

/- Parameter -/
section
noncomputable section
namespace Vision.Param
open ModularForm Real
open Complex (I)

theorem periodic (z : ℂ) (k : ℤ) :
    (∑' n, char (z+k*2) n) = (∑' n, char z n) := by
  apply tsum_congr
  intro n
  unfold char
  rw [show π*I*(n:ℂ)^2*(z+k*2) = π*I*(n:ℂ)^2*z + ((k*n^2:ℤ):ℂ)*(2*π*I) by
        push_cast; ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem swap (u : ℂ) : BB (u+1/2) = C u ∧ C (u+1/2) = BB u := by
  unfold BB C
  constructor
  · rw [show 2*(u+1/2)=2*u+1 by ring,
        show 2*(3*(u+1/2))=2*(3*u)+1+((1:ℤ):ℂ)*2 by push_cast; ring,periodic]
  · rw [show 2*(u+1/2)+1=2*u+((1:ℤ):ℂ)*2 by push_cast; ring,
        show 2*(3*(u+1/2))+1=2*(3*u)+((2:ℤ):ℂ)*2 by push_cast; ring,periodic,periodic]

set_option maxHeartbeats 1200000 in
theorem express (fs : Formulas) (u : ℂ) (hu : 0 < u.im) :
    BB u ≠ 0 ∧ C u ≠ 0 ∧ tDomb u = A u * BB u / (4*C u^2) ∧
    tDomb (2*u) = A u ^2 / (16*BB u*C u) := by
  obtain ⟨ha,hb,hc⟩ := fs u hu
  obtain ⟨ha',hb',hc'⟩ := fs (3*u) (by norm_num; positivity)
  have n1 := eta_ne_zero (z:=u) hu
  have n2 := eta_ne_zero (z:=2*u) (by norm_num; positivity)
  have n3 := eta_ne_zero (z:=3*u) (by norm_num; positivity)
  have n4 := eta_ne_zero (z:=4*u) (by norm_num; positivity)
  have n6 := eta_ne_zero (z:=2*(3*u)) (by norm_num; positivity)
  have n12 := eta_ne_zero (z:=4*(3*u)) (by norm_num; positivity)
  unfold A BB C tDomb
  rw [ha,hb,hc,ha',hb',hc',
      show 6*u=2*(3*u) by ring,show 2*(2*u)=4*u by ring,
      show 6*(2*u)=4*(3*u) by ring,show 3*(2*u)=2*(3*u) by ring]
  refine ⟨mul_ne_zero (div_ne_zero (pow_ne_zero _ n2) (mul_ne_zero (pow_ne_zero _ n1) (pow_ne_zero _ n4)))
    (div_ne_zero (pow_ne_zero _ n6) (mul_ne_zero (pow_ne_zero _ n3) (pow_ne_zero _ n12))),
    mul_ne_zero (div_ne_zero (pow_ne_zero _ n1) n2) (div_ne_zero (pow_ne_zero _ n3) n6),?_,?_⟩
  all_goals
    generalize eta u = a at n1 ⊢
    generalize eta (2*u) = b at n2 ⊢
    generalize eta (3*u) = c at n3 ⊢
    generalize eta (4*u) = d at n4 ⊢
    generalize eta (2*(3*u)) = e at n6 ⊢
    generalize eta (4*(3*u)) = f at n12 ⊢
    field_simp [n1,n2,n3,n4,n6,n12]; ring

theorem dup (fs : Formulas) : Duplication := by
  intro u hu
  obtain ⟨nb,nc,h,h2⟩ := express fs u hu
  have hv : 0 < (u+1/2).im := by norm_num; exact hu
  have hs := (express fs _ hv).2.2.1
  rw [degree_three _ hv,(swap u).1,(swap u).2] at hs
  rw [h,h2,hs,degree_three _ hu]
  constructor <;> field_simp <;> ring

theorem parameter (fs : Formulas) : CMParameter := cm tW (dup fs)
end Vision.Param
theorem Vision.parameter_proved : Vision.CMParameter := Vision.Param.parameter Vision.Param.formulas_proved
end
end

/- Product -/
section
/- Coset permutation behind Beukers' weight-two modular polynomial, §5. -/
noncomputable section
namespace Vision.Product
variable {p : ℕ}

abbrev Index (p : ℕ) := Option (Fin p)

def x (a c : ℤ) : Index p → ℤ
| none => c
| some i => a+i.val*c

def y (b d : ℤ) : Index p → ℤ
| none => d
| some i => b+i.val*d

def maps (a b c d : ℤ) (i : Index p) : Index p → Prop
| none => (p:ℤ) ∣ x a c i
| some j => (p:ℤ) ∣ y b d i - x a c i*j.val

private theorem select (pp : p.Prime) (u v : ℤ) (h : ¬ (p:ℤ) ∣ u) :
    ∃ j : Fin p, (p:ℤ) ∣ v - u*j.val := by
  obtain ⟨r,s,hrs⟩ := (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr h
  have pos : 0 < (p:ℤ) := by exact_mod_cast pp.pos
  let j := (s*v) % p
  have h₁ : 0 ≤ j := Int.emod_nonneg _ pos.ne'
  have h₂ : j < p := Int.emod_lt_of_pos _ pos
  refine ⟨⟨j.toNat,by omega⟩,r*v+u*((s*v)/p),?_⟩
  rw [Int.toNat_of_nonneg h₁]
  unfold j
  linear_combination -v * hrs - u * Int.emod_add_mul_ediv (s*v) p

private theorem cross {a b c d : ℤ} {i k j : Index p}
    (hi : maps a b c d i j) (hk : maps a b c d k j) :
    (p:ℤ) ∣ x a c i*y b d k - x a c k*y b d i := by
  cases j with
  | none => exact dvd_sub (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_left hk _)
  | some j =>
    change (p:ℤ) ∣ y b d i - x a c i*j.val at hi
    change (p:ℤ) ∣ y b d k - x a c k*j.val at hk
    rw [show x a c i*y b d k - x a c k*y b d i =
      x a c i*(y b d k - x a c k*j.val) - x a c k*(y b d i - x a c i*j.val) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hk _) (dvd_mul_of_dvd_right hi _)

theorem bijective (pp : p.Prime) {a b c d : ℤ} (h : IsCoprime (p:ℤ) (a*d-b*c))
    (f : Index p → Index p) (hf : ∀ i, maps a b c d i (f i)) :
    Function.Bijective f := by
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
  intro i k he
  have H := cross (hf i) (he.symm ▸ hf k : maps a b c d k (f i))
  have hn : ¬(p:ℤ) ∣ a*d-b*c := by
    intro bad
    exact (Nat.prime_iff_prime_int.mp pp).not_isUnit (h.isUnit_of_dvd bad)
  cases i <;> cases k <;> simp only [x,y] at H
  · rfl
  · apply False.elim; apply hn
    convert (dvd_neg.mp (show (p:ℤ) ∣ -(a*d-b*c) by convert H using 1; ring))
  · apply False.elim; apply hn
    convert H using 1; ring
  · rename_i i j
    have hd : (p:ℤ) ∣ (a*d-b*c)*((j.val:ℤ)-i.val) := by convert H using 1; ring
    have hm := Int.modEq_iff_dvd.mpr (h.dvd_of_dvd_mul_left hd)
    unfold Int.ModEq at hm
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hm
    exact congrArg some (Fin.ext (by omega))

def δ (p : ℕ) : Index p → ℂ
| none => 1
| some _ => p

def point (p : ℕ) (z : ℂ) : Index p → ℂ
| none => p*z
| some i => (z+i.val)/p

def mob (a b c d : ℤ) (z : ℂ) := ((a:ℂ)*z+b)/(c*z+d)

def Valid (e a b c d : ℤ) : Prop :=
  a*d-b*c=e ∧ 6 ∣ c ∧ e ∣ a ∧ e ∣ d

def Matches (e a b c d : ℤ) (i j : Index p) : Prop :=
  ∃ A B C D : ℤ, Valid e A B C D ∧
    ∀ z : ℂ, (c:ℂ)*z+d ≠ 0 →
      point p (mob a b c d z) i = mob A B C D (point p z j) ∧
      ((C:ℂ)*point p z j+D)*δ p j = δ p i*((c:ℂ)*z+d)

private theorem mob_eq (A B C D : ℤ) (t z l v : ℂ) (hn : v ≠ 0)
    (h : ((C:ℂ)*z+D)*l = v) (g : t*v = ((A:ℂ)*z+B)*l) :
    t = mob A B C D z := by
  have f : (C:ℂ)*z+D ≠ 0 := left_ne_zero_of_mul (h.symm ▸ hn)
  have hl : l ≠ 0 := right_ne_zero_of_mul (h.symm ▸ hn)
  apply (eq_div_iff f).mpr
  apply mul_right_cancel₀ hl
  rw [mul_assoc,h,g]

set_option maxHeartbeats 900000 in
theorem permutation (pp : p.Prime) (hp : 5 ≤ p) (e a b c d : ℤ) (he : e = 1 ∨ e = 3)
    (h : Valid e a b c d) (i : Index p) :
    ∃ j, maps a b c d i j ∧ Matches e a b c d i j := by
  obtain ⟨det,hc,ha,hd⟩ := h
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have pn' : (p:ℤ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have cp : IsCoprime e (p:ℤ) := by
    apply IsCoprime.symm
    apply (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr
    intro dv
    have := Int.le_of_dvd (by omega : 0 < e) dv
    omega
  have ec : e ∣ c := dvd_trans (by rcases he with rfl|rfl <;> decide) hc
  cases i with
  | none =>
    by_cases h : (p:ℤ) ∣ c
    · obtain ⟨C,rfl⟩ := h
      refine ⟨none, dvd_mul_right _ _,a,p*b,C,d,⟨?_,?_,ha,hd⟩,?_⟩
      · linear_combination det
      · have cp6 : IsCoprime 6 (p:ℤ) := by
          have h6 : Nat.Coprime p 6 := by
            rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
            constructor <;> apply pp.coprime_iff_not_dvd.mpr <;>
              intro hh <;> have := Nat.le_of_dvd (by decide) hh <;> omega
          exact_mod_cast Nat.isCoprime_iff_coprime.mpr h6.symm
        exact cp6.dvd_of_dvd_mul_left hc
      · intro z hn
        simp only [point,δ,mob,Int.cast_mul,Int.cast_natCast]
        rw [show (C:ℂ)*(p*z)+d=p*C*z+d by ring,mul_div_assoc',mul_add]
        constructor <;> ring
    obtain ⟨j,D,hD⟩ := select pp c d h
    refine ⟨some j,⟨D,hD⟩,p*a,b-a*j.val,c,D,⟨?_,hc,dvd_mul_of_dvd_right ha _,
      cp.dvd_of_dvd_mul_left (hD ▸ dvd_sub hd (dvd_mul_of_dvd_left ec _))⟩,?_⟩
    · linear_combination det - a*hD
    intro z hn
    have hD' := congrArg (Int.cast : ℤ → ℂ) hD
    push_cast at hD'
    have H : ((c:ℂ)*point p z (some j)+D)*δ p (some j) = δ p none*((c:ℂ)*z+d) := by
      simp only [point,δ,one_mul]
      field_simp
      linear_combination -hD'
    refine ⟨mob_eq _ _ _ _ _ _ _ _ (by simpa [δ] using hn) H ?_,H⟩
    simp only [point,δ,mob,one_mul]
    rw [mul_assoc,div_mul_cancel₀ _ hn]
    push_cast
    field_simp
    ring
  | some i =>
    by_cases h : (p:ℤ) ∣ a+i.val*c
    · obtain ⟨A,hA⟩ := h
      refine ⟨none,⟨A,hA⟩,A,b+i.val*d,c,p*d,⟨?_,hc,
        cp.dvd_of_dvd_mul_left (hA ▸ dvd_add ha (dvd_mul_of_dvd_right ec _)),dvd_mul_of_dvd_right hd _⟩,?_⟩
      · linear_combination det - d*hA
      intro z hn
      have hA' := congrArg (Int.cast : ℤ → ℂ) hA
      push_cast at hA'
      have H : ((c:ℂ)*point p z none+↑((p:ℤ)*d))*δ p none = δ p (some i)*((c:ℂ)*z+d) := by
        simp only [point,δ]; push_cast; ring
      refine ⟨mob_eq _ _ _ _ _ _ _ _ (mul_ne_zero pn hn) H ?_,H⟩
      simp only [point,δ,mob]
      rw [←mul_assoc,div_mul_cancel₀ _ pn,add_mul,div_mul_cancel₀ _ hn]
      push_cast
      field_simp
      linear_combination z*hA'
    obtain ⟨j,B,hB⟩ := select pp (a+i.val*c) (b+i.val*d) h
    refine ⟨some j,⟨B,hB⟩,a+i.val*c,B,p*c,d-c*j.val,⟨?_,dvd_mul_of_dvd_right hc _,
      dvd_add ha (dvd_mul_of_dvd_right ec _),dvd_sub hd (dvd_mul_of_dvd_left ec _)⟩,?_⟩
    · linear_combination det + c*hB
    intro z hn
    have hB' := congrArg (Int.cast : ℤ → ℂ) hB
    push_cast at hB'
    have H : ((↑((p:ℤ)*c):ℂ)*point p z (some j)+↑(d-c*j.val))*δ p (some j) =
        δ p (some i)*((c:ℂ)*z+d) := by
      simp only [point,δ]; push_cast; field_simp; ring
    refine ⟨mob_eq _ _ _ _ _ _ _ _ (mul_ne_zero pn hn) H ?_,H⟩
    simp only [point,δ,mob]
    rw [←mul_assoc,div_mul_cancel₀ _ pn,add_mul,div_mul_cancel₀ _ hn]
    push_cast
    field_simp
    linear_combination hB'

def ratio (p : ℕ) (z : ℂ) (i : Index p) :=
  theta (point p z i)/(δ p i ^ 2 * theta z)

def normProduct (p : ℕ) (z X : ℂ) :=
  ((p:ℂ)^2)^p * ∏ i:Index p, (1-ratio p z i*X)

theorem point_pos (pp : p.Prime) {z : ℂ} (hz : 0 < z.im) (i : Index p) :
    0 < (point p z i).im := by
  have := pp.pos
  cases i <;> simp [point,Complex.div_im] <;> positivity

theorem invariant (pp : p.Prime) (hp : 5 ≤ p) (hs : Slash)
    (e a b c d : ℤ) (he : e = 1 ∨ e = 3) (h : Valid e a b c d)
    (z X : ℂ) (hz : 0 < z.im) :
    normProduct p (mob a b c d z) X = normProduct p z X := by
  choose f hmap hmatch using permutation pp hp e a b c d he h
  obtain ⟨det,hc,ha,hd⟩ := h
  have hf : Function.Bijective f := by
    refine bijective pp ?_ f hmap
    rw [det]
    apply (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr
    intro dv
    have := Int.le_of_dvd (by omega : 0 < e) dv
    omega
  have hn : (c:ℂ)*z+d ≠ 0 := by
    intro bad
    have H := congrArg Complex.im bad
    simp [hz.ne'] at H
    subst c
    simp at bad
    subst d
    omega
  have en : (e:ℂ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  have sn : (sign e:ℂ) ≠ 0 := by unfold sign; exact_mod_cast (by omega : 2-e ≠ 0)
  have dn (i : Index p) : δ p i ≠ 0 := by cases i <;> simp [δ,pp.ne_zero]
  unfold normProduct
  congr 1
  refine Fintype.prod_bijective f hf _ _ ?_
  intro i
  obtain ⟨A,B,C,D,⟨hdet,hC,hA,hD⟩,H⟩ := hmatch i
  obtain ⟨hm,hδ⟩ := H z hn
  have h₁ := hs e a b c d z hz he det hc ha hd
  have h₂ := hs e A B C D _ (point_pos pp hz (f i)) he hdet hC hA hD
  unfold ratio
  rw [hm]
  unfold mob
  rw [← mul_div_mul_left (theta _) _ en,h₂, mul_left_comm (e:ℂ),h₁]
  have hv := (eq_div_iff (dn (f i))).mpr hδ
  rw [hv]
  have := dn i
  have := dn (f i)
  have := theta_ne z hz
  field_simp


theorem periodic (hs : Slash) {z : ℂ} (hz : 0 < z.im) (k : ℤ) :
    theta (z+k) = theta z := by
  have h := hs 1 1 k 0 1 z hz (.inl rfl) (by ring) (by simp) (by simp) (by simp)
  norm_num [sign] at h
  exact h

theorem shift (pp : p.Prime) (hp : 5 ≤ p) (hs : Slash) (z X : ℂ) (k : ℤ) (hz : 0 < z.im) :
    normProduct p z X = (1 - theta (p*z) / theta z * X) *
      ∏ i ∈ Finset.range p, ((p:ℂ)^2 - theta ((z+k+i)/p) / theta z * X) := by
  have h := invariant pp hp hs 1 1 k 0 1 (.inl rfl) (by simp [Valid]) z X hz
  norm_num [mob] at h
  rw [← h]
  have hpz : 0 < ((p:ℂ)*z).im := by have := pp.pos; simp; positivity
  have hper : theta (p*(z+k)) = theta (p*z) := by
    simpa [mul_add] using periodic hs hpz (p*k)
  unfold normProduct
  rw [Fintype.prod_option]
  simp only [ratio,point,δ,hper,periodic hs hz k,one_pow,one_mul]
  rw [mul_left_comm]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => ((p:ℂ)^2 - theta ((z+k+i)/p) / theta z * X)),
     show ((p:ℂ)^2)^p = ∏ _i : Fin p, (p:ℂ)^2 by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := theta_ne z hz
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  field_simp


open Polynomial Transfer Vision.Modular CongruenceSubgroup
open scoped Manifold

def remainder (p : ℕ) (T : ℤ[X][X]) (x : ℂ) (z : UpperHalfPlane) :=
  atPoint T x (tDomb z) - normProduct p z x

def Certificate (p : ℕ) : Prop :=
  ∃ T : ℤ[X][X], Nonempty (EtaCusp p (reduce T (ZMod (p^3)))) ∧
    ∀ x : ℂ, (∀ {c : OnePoint ℝ}, IsCusp c (Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) →
        c.IsBoundedAt (remainder p T x) 0) ∧
      0 ∈ closure (Set.range (remainder p T x))

private theorem holo_eta {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ theta z ∧ DifferentiableAt ℂ tDomb z := by
  have hd := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z:=z) hz
  have hm (n : ℂ) (hn : 0 < (n*z).im) :
      DifferentiableAt ℂ (fun y => ModularForm.eta (n*y)) z :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z:=n*z) hn).comp z
      (differentiableAt_const n |>.mul differentiableAt_id)
  have h2 := hm 2 (by norm_num; positivity)
  have h3 := hm 3 (by norm_num; positivity)
  have h6 := hm 6 (by norm_num; positivity)
  have hn := ModularForm.eta_ne_zero (z:=z) hz
  have hn2 := ModularForm.eta_ne_zero (z:=2*z) (by change 0 < ((2:ℂ)*z).im; norm_num; positivity)
  have hn3 := ModularForm.eta_ne_zero (z:=3*z) (by change 0 < ((3:ℂ)*z).im; norm_num; positivity)
  have hn6 := ModularForm.eta_ne_zero (z:=6*z) (by change 0 < ((6:ℂ)*z).im; norm_num; positivity)
  exact ⟨((hd.pow 4).mul (h3.pow 4)).div ((h2.pow 2).mul (h6.pow 2))
      (mul_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ hn6)),
    (((h2.mul h6).div (hd.mul h3) (mul_ne_zero hn hn3))).pow 6⟩

theorem holo (pp : p.Prime) (T : ℤ[X][X]) (x : ℂ) :
    MDiff (remainder p T x) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have H : DifferentiableOn ℂ (fun z : ℂ => atPoint T x (tDomb z) - normProduct p z x)
      {z | 0 < z.im} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.sub (((reduce T ℂ).eval (C x)).differentiable.differentiableAt.comp z
      (holo_eta hz).2) ?_
    unfold normProduct
    refine DifferentiableAt.mul (differentiableAt_const _) (DifferentiableAt.fun_finsetProd ?_)
    intro i _
    have hi : DifferentiableAt ℂ (fun w => point p w i) z := by
      cases i <;> simp only [point] <;> fun_prop
    have hd := (holo_eta (point_pos pp hz i)).1.comp z hi
    have dn : δ p i ≠ 0 := by cases i <;> simp [δ,pp.ne_zero]
    exact (differentiableAt_const _).sub ((hd.div ((differentiableAt_const _).mul
      (holo_eta hz).1) (mul_ne_zero (pow_ne_zero _ dn) (theta_ne z hz))).mul (differentiableAt_const x))
  apply H.congr
  intro z hz
  simp [remainder,UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]

theorem modularProduct (pp : p.Prime) (hp : 5 ≤ p) (hs : Slash) (h : Certificate p) :
    ModularProduct p := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T,hT,?_⟩
  intro z k hz x
  rw [← shift pp hp hs z x k hz]
  obtain ⟨hb,hzero⟩ := h x
  let f : ModularForm (Gamma0 6) 0 := {
    toFun := remainder p T x
    holo' := holo pp T x
    bdd_at_cusps' := hb
    slash_action_eq' := by
      intro g hg
      obtain ⟨a,ha,rfl⟩ := hg
      funext w
      change SlashAction.map (0:ℤ) a (remainder p T x) w = _
      rw [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one]
      have hd := a.property
      rw [Matrix.det_fin_two] at hd
      have hc : (6:ℤ) ∣ a.1 1 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (Gamma0_mem.mp ha)
      have ht := (both 1 _ _ _ _ w w.2 (.inl rfl) hd hc (one_dvd _) (one_dvd _)).2
      have hn := invariant pp hp hs 1 _ _ _ _ (.inl rfl) ⟨hd,hc,one_dvd _,one_dvd _⟩ w x w.2
      unfold remainder
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [algebraMap_int_eq, Int.coe_castRingHom,Complex.ofReal_intCast]
      unfold mob at hn
      rw [ht,hn]
  }
  obtain ⟨c,hc⟩ := ModularForm.eq_const_of_weight_zero f
  change remainder p T x = Function.const UpperHalfPlane c at hc
  rw [hc,← Function.const_def,Set.range_const,closure_singleton,Set.mem_singleton_iff] at hzero
  have hval := congrFun hc (⟨z,hz⟩ : UpperHalfPlane)
  exact sub_eq_zero.mp (hval.trans hzero.symm)

end Vision.Product
end
end

/- ProductLimit -/
section
noncomputable section
namespace Vision.Product
open Polynomial Transfer Vision.Modular CongruenceSubgroup Filter Function Periodic UpperHalfPlane
open scoped Topology

variable {p : ℕ}

def Normalized (p : ℕ) : Prop :=
  ∃ T : ℤ[X][X], Nonempty (EtaCusp p (reduce T (ZMod (p^3)))) ∧
    ∀ x : ℂ, (∀ {c : OnePoint ℝ}, IsCusp c (Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) →
        c.IsBoundedAt (remainder p T x) 0) ∧
      atPoint T x 0 = (1-x)*((p:ℂ)^2-x)^p


def E (z : ℂ) := ∏' n : ℕ, (1 - ModularForm.eta_q n z)

theorem eta_mul (z : ℂ) (n : ℕ) : ModularForm.eta (n*z) = qParam 24 z ^ n * E (n*z) := by
  unfold ModularForm.eta
  congr 1
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem E_limit (n : ℕ) (hn : 0 < n) : Tendsto (fun z : ℂ => E (n*z)) (comap Complex.im atTop) (𝓝 1) := by
  have h : Tendsto (fun z : ℂ => n*z) (comap Complex.im atTop) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simp only [comp_def,Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
    exact tendsto_comap.const_mul_atTop (by positivity)
  have hc := ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.continuousAt
    (Metric.isOpen_ball.mem_nhds (show (0:ℂ) ∈ Metric.ball 0 1 by simp))
  have hq := (qParam_tendsto (show (0:ℝ) < 1 by norm_num)).mono_right nhdsWithin_le_nhds
  simpa [E,comp_def,ModularForm.eta_q] using hc.tendsto.comp (hq.comp h)

theorem limits : Tendsto theta (comap Complex.im atTop) (𝓝 1) ∧ Tendsto tDomb (comap Complex.im atTop) (𝓝 0) := by
  have h1 : Tendsto E (comap Complex.im atTop) (𝓝 1) := by simpa using E_limit 1 (by decide)
  have h2 := E_limit 2 (by decide)
  have h3 := E_limit 3 (by decide)
  have h6 := E_limit 6 (by decide)
  norm_num at h2 h3 h6
  have hq := (qParam_tendsto (show (0:ℝ) < 24 by norm_num)).mono_right nhdsWithin_le_nhds
  have fac (z : ℂ) :
      ModularForm.eta z = qParam 24 z * E z ∧
      ModularForm.eta (2*z) = qParam 24 z ^ 2 * E (2*z) ∧
      ModularForm.eta (3*z) = qParam 24 z ^ 3 * E (3*z) ∧
      ModularForm.eta (6*z) = qParam 24 z ^ 6 * E (6*z) := by
    exact ⟨by simpa using eta_mul z 1, by simpa using eta_mul z 2,
      by simpa using eta_mul z 3, by simpa using eta_mul z 6⟩
  constructor
  · have h := ((h1.pow 4).mul (h3.pow 4)).div ((h2.pow 2).mul (h6.pow 2)) (by simp)
    simp only [one_pow,one_mul,div_one] at h
    refine h.congr' (Eventually.of_forall fun z => ?_)
    obtain ⟨a,b,c,d⟩ := fac z
    unfold theta
    simp only [Pi.div_apply]
    rw [a,b,c,d,← mul_div_mul_left _ _ (pow_ne_zero 16 (qParam_ne_zero (h:=24) z))]
    congr 1 <;> ring
  · have h := (((hq.pow 4).mul (h2.mul h6)).div (h1.mul h3) (by simp)).pow 6
    norm_num at h
    refine h.congr' (Eventually.of_forall fun z => ?_)
    obtain ⟨a,b,c,d⟩ := fac z
    unfold tDomb
    rw [a,b,c,d,← mul_div_mul_left _ _ (pow_ne_zero 4 (qParam_ne_zero (h:=24) z))]
    congr 2 <;> ring

theorem product_limit (pp : p.Prime) (x : ℂ) :
    Tendsto (fun z : ℂ => normProduct p z x) (comap Complex.im atTop) (𝓝 ((1-x)*((p:ℂ)^2-x)^p)) := by
  have hi (i : Index p) : Tendsto (fun z : ℂ => point p z i) (comap Complex.im atTop) (comap Complex.im atTop) := by
    have := pp.pos
    rw [tendsto_comap_iff]
    cases i with
    | none =>
      simp only [comp_def,point,Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
      exact tendsto_comap.const_mul_atTop (by positivity)
    | some i =>
      simp [comp_def,point,Complex.div_im]
      exact (tendsto_comap.atTop_mul_const (by positivity)).atTop_div_const (by positivity)
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have ht := limits.1
  have h (i : Index p) : Tendsto (fun z : ℂ => 1-ratio p z i*x) (comap Complex.im atTop) (𝓝 (1-1/(δ p i)^2*x)) := by
    have hd : δ p i ≠ 0 := by cases i <;> simp [δ,hn]
    simpa only [ratio,Pi.div_apply,comp_def,mul_one] using
      (((ht.comp (hi i)).div (ht.const_mul (δ p i ^ 2)) (by simp [hd])).mul_const x).const_sub (1:ℂ)
  have hv := (tendsto_finsetProd Finset.univ fun i _ => h i).const_mul (((p:ℂ)^2)^p)
  rw [Fintype.prod_option (fun i : Index p => 1-1/(δ p i)^2*x)] at hv
  simp only [δ,one_pow,div_one,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
  rw [mul_left_comm,← mul_pow,show (p:ℂ)^2 * (1-1/(p:ℂ)^2*x) = (p:ℂ)^2-x by field_simp] at hv
  exact hv

theorem certificate (pp : p.Prime) (h : Normalized p) : Certificate p := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T,hT,fun x => ⟨(h x).1,?_⟩⟩
  have hl : Tendsto (fun z : ℂ => atPoint T x (tDomb z)) (comap Complex.im atTop) (𝓝 (atPoint T x 0)) :=
    ((reduce T ℂ).eval (C x)).differentiable.continuous.continuousAt.tendsto.comp limits.2
  rw [(h x).2] at hl
  have hr := (hl.sub (product_limit pp x)).comp tendsto_coe_atImInfty
  rw [sub_self] at hr
  exact mem_closure_of_tendsto hr (Eventually.of_forall fun z => ⟨z,rfl⟩)

end Vision.Product
end
end

/- Fricke -/
section
noncomputable section
namespace Vision.Product
variable {p : ℕ}

open ModularForm (eta eta_ne_zero)

theorem t_ne {z : ℂ} (hz : 0 < z.im) : tDomb z ≠ 0 := by
  unfold tDomb
  apply pow_ne_zero
  apply div_ne_zero <;> apply mul_ne_zero <;> apply eta_ne_zero <;>
    change 0 < Complex.im _ <;> norm_num <;> positivity

set_option maxHeartbeats 800000 in
theorem fricke (z : ℂ) (hz : 0 < z.im) :
    tDomb (-1/(6*z)) = 1/(64*tDomb z) ∧ theta (-1/(6*z)) = -48*z^2*theta z*tDomb z := by
  have zn : z ≠ 0 := by rintro rfl; simp at hz
  have n₁ := eta_ne_zero (z:=z) hz
  have h₂ : 0 < ((2:ℂ)*z).im := by norm_num; positivity
  have h₃ : 0 < ((3:ℂ)*z).im := by norm_num; positivity
  have h₆ : 0 < ((6:ℂ)*z).im := by norm_num; positivity
  have n₂ := eta_ne_zero (z:=2*z) h₂
  have n₃ := eta_ne_zero (z:=3*z) h₃
  have n₆ := eta_ne_zero (z:=6*z) h₆
  let a := ξ^(-3:ℤ)
  have an : a ≠ 0 := zpow_ne_zero _ xi_ne
  have aa : a^2 = -1 := by
    unfold a
    rw [zpow_neg,show (3:ℤ) = (↑(3:ℕ):ℤ) by rfl,zpow_natCast,inv_pow,←pow_mul,xi6]
    simp
  have ft (w : ℂ) : tDomb w = ((eta (2*w)^2 * eta (6*w)^2)/(eta w^2 * eta (3*w)^2))^3 := by
    unfold tDomb
    rw [show 6 = 2*3 by decide, pow_mul, div_pow, mul_pow, mul_pow]
  have fθ (w : ℂ) : theta w = ((eta w^2)^2 * (eta (3*w)^2)^2)/(eta (2*w)^2 * eta (6*w)^2) := by
    unfold theta
    ring
  rw [ft (-1/(6*z)),fθ (-1/(6*z)),show (2:ℂ)*(-1/(6*z)) = -1/(3*z) by field_simp; ring,
    show (3:ℂ)*(-1/(6*z)) = -1/(2*z) by field_simp; ring,
    show (6:ℂ)*(-1/(6*z)) = -1/z by field_simp,etaS _ h₆,etaS _ h₃,etaS _ h₂,etaS _ hz]
  rw [show ξ^(-3:ℤ)=a from rfl]
  unfold theta tDomb
  constructor
  · field_simp; ring
  · field_simp
    rw [aa]
    ring

private theorem cp6 (pp : p.Prime) (hp : 5 ≤ p) : IsCoprime (p:ℤ) 6 := by
  apply (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr
  rw [show (6:ℤ)=2*3 by decide]
  intro h
  rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd h with h|h
  · have := Int.le_of_dvd (by decide : (0:ℤ)<2) h; omega
  · have := Int.le_of_dvd (by decide : (0:ℤ)<3) h; omega

def Matched6 (p : ℕ) (i j : Index p) : Prop :=
  ∀ z : ℂ, 0 < z.im →
  (δ p j)^2 * theta (point p (-1/(6*z)) i) =
  (δ p i)^2 * (-48*z^2)*theta (point p z j)*tDomb (point p z j)

private theorem perm6 (pp : p.Prime) (hp : 5 ≤ p) (hs : Slash) (i : Index p) :
    ∃ j, maps 0 (-1) 6 0 i j ∧ Matched6 p i j := by
  have pn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  let o : Fin p := ⟨0, pp.pos⟩
  cases i with
  | none =>
    refine ⟨some o, by simp [maps,x,y,o],?_⟩
    intro z hz
    have h := point_pos pp hz (some o)
    simp only [point,o,Nat.cast_zero,add_zero,δ] at h ⊢
    have zn : z ≠ 0 := by rintro rfl; simp at hz
    rw [show (p:ℂ)*(-1/(6*z)) = -1/(6*(z/p)) by field_simp, (fricke _ h).2]
    field_simp
  | some i =>
    by_cases hi : i.val = 0
    · refine ⟨none,by simp [maps,x,hi],?_⟩
      intro z hz
      have h := point_pos pp hz none
      simp only [point,hi,Nat.cast_zero,add_zero,δ] at h ⊢
      have zn : z ≠ 0 := by rintro rfl; simp at hz
      rw [show (-1/(6*z))/(p:ℂ) = -1/(6*(p*z)) by field_simp, (fricke _ h).2]
      ring
    have ci : IsCoprime (p:ℤ) i.val := by
      apply (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr
      intro h
      have := Int.le_of_dvd (by omega : 0 < (i.val:ℤ)) h
      omega
    obtain ⟨r,s,he⟩ := ci.mul_right (cp6 pp hp)
    let j := (-s) % (p:ℤ)
    have pos : 0 < (p:ℤ) := by omega
    have jl : 0 ≤ j := Int.emod_nonneg _ pos.ne'
    have ju : j < (p:ℤ) := Int.emod_lt_of_pos _ pos
    let k : Fin p := ⟨j.toNat,by omega⟩
    have hk : (k.val:ℤ)=j := Int.toNat_of_nonneg jl
    let A : ℤ := r-i.val*6*((-s)/(p:ℤ))
    have det : A*p-i.val*(6*(k.val:ℤ))=1 := by
      rw [hk]; unfold A j
      linear_combination he - i.val*6 * Int.emod_add_mul_ediv (-s) (p:ℤ)
    refine ⟨some k,?_,?_⟩
    · simp only [maps,x,y]
      exact ⟨-A,by linear_combination det⟩
    intro z hz
    let w := point p z (some k)
    have hw : 0 < w.im := point_pos pp hz _
    have wn : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
    have zn : z ≠ 0 := by rintro rfl; simp at hz
    have hu : 0 < (-1/(6*w)).im := by
      rw [Complex.div_im]
      norm_num
      rw [neg_div,neg_lt_zero]
      exact div_pos (by positivity) (mul_pos (by norm_num) (Complex.normSq_pos.mpr wn))
    have H := hs 1 A i.val (6*(k.val:ℤ)) p _ hu (.inl rfl) det (dvd_mul_right _ _) (one_dvd _) (one_dvd _)
    norm_num [sign] at H
    have pw : (p:ℂ)*w=z+k.val := by unfold w point; field_simp
    have den : 6*(k.val:ℂ)*(-1/(6*w))+p = z/w := by field_simp; linear_combination pw
    have dc := congrArg (Int.cast : ℤ → ℂ) det
    push_cast at dc
    have eq : ((A:ℂ)*(-1/(6*w))+i.val)/(z/w) = (-1/(6*z)+i.val)/p := by
      field_simp
      linear_combination -dc + 6*(i.val:ℂ)*pw
    rw [den,eq,(fricke w hw).2] at H
    change (p:ℂ)^2 * theta ((-1/(6*z)+i.val)/p) = (p:ℂ)^2 * (-48*z^2)*theta w*tDomb w
    rw [H]
    field_simp

theorem fricke_norm (pp : p.Prime) (hp : 5 ≤ p) (hs : Slash) (z X : ℂ) (hz : 0 < z.im) :
    normProduct p (-1/(6*z)) X = ((p:ℂ)^2)^p *
    ∏ i:Index p, (1-ratio p z i*(tDomb (point p z i)/tDomb z)*X) := by
  choose f hf he using perm6 pp hp hs
  have hb := bijective pp (a:=0) (b:=-1) (c:=6) (d:=0) (by simpa using cp6 pp hp) f hf
  unfold normProduct
  congr 1
  refine Fintype.prod_bijective f hb _ _ ?_
  intro i
  have dn (j : Index p) : δ p j ≠ 0 := by cases j <;> simp [δ, pp.ne_zero]
  have zn : z ≠ 0 := by rintro rfl; simp at hz
  have tn := t_ne hz
  have θn := theta_ne z hz
  unfold ratio
  rw [(fricke z hz).2]
  congr 2
  have ni := dn i
  have nj := dn (f i)
  have h := he i z hz
  generalize theta (point p (-1/(6*z)) i) = y at h ⊢
  field_simp
  linear_combination -h

end Vision.Product
end
end

/- ProductDecay -/
section
noncomputable section
namespace Vision.Product
open Polynomial Transfer Vision.Modular Filter Function Periodic
open scoped Topology
variable {p : ℕ}

def unitPart (z : ℂ) := (E (2*z)*E (6*z)/(E z*E (3*z)))^6

theorem t_formula (z : ℂ) : tDomb z = qParam 24 z ^ 24 * unitPart z := by
  have fac :
      ModularForm.eta z = qParam 24 z * E z ∧
      ModularForm.eta (2*z) = qParam 24 z ^ 2 * E (2*z) ∧
      ModularForm.eta (3*z) = qParam 24 z ^ 3 * E (3*z) ∧
      ModularForm.eta (6*z) = qParam 24 z ^ 6 * E (6*z) := by
    exact ⟨by simpa using eta_mul z 1, by simpa using eta_mul z 2,
      by simpa using eta_mul z 3, by simpa using eta_mul z 6⟩
  obtain ⟨a,b,c,d⟩ := fac
  unfold tDomb unitPart
  rw [a,b,c,d,show 24 = 4*6 by decide, pow_mul,← mul_pow,← mul_div_assoc,
      ← mul_div_mul_left (qParam 24 z ^ 4 * _) _ (pow_ne_zero 4 (qParam_ne_zero (h:=24) z))]
  congr 2 <;> ring

theorem unit_limit : Tendsto unitPart (comap Complex.im atTop) (𝓝 1) := by
  have h1 : Tendsto E (comap Complex.im atTop) (𝓝 1) := by simpa using E_limit 1 (by decide)
  have h2 := E_limit 2 (by decide)
  have h3 := E_limit 3 (by decide)
  have h6 := E_limit 6 (by decide)
  unfold unitPart
  simpa [Pi.div_apply] using (((h2.mul h6).div (h1.mul h3) (by simp)).pow 6)

theorem point_limit (pp : p.Prime) (i : Index p) : Tendsto (fun z : ℂ => point p z i) (comap Complex.im atTop) (comap Complex.im atTop) := by
  have := pp.pos
  rw [tendsto_comap_iff]
  cases i with
  | none =>
    simp only [comp_def,point,Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
    exact tendsto_comap.const_mul_atTop (by positivity)
  | some i =>
    simp [comp_def,point,Complex.div_im]
    exact (tendsto_comap.atTop_mul_const (by positivity)).atTop_div_const (by positivity)

theorem t_ratio_limit (pp : p.Prime) :
    Tendsto (fun z : ℂ => tDomb (p*z)/tDomb z) (comap Complex.im atTop) (𝓝 0) := by
  have hq := (qParam_tendsto (show (0:ℝ) < 24 by norm_num)).mono_right nhdsWithin_le_nhds
  have hp : 24*p-24 ≠ 0 := by have := pp.two_le; omega
  have hv := (hq.pow (24*p-24)).mul
    ((unit_limit.comp (point_limit pp none)).div unit_limit (by simp))
  rw [zero_pow hp,zero_mul] at hv
  refine hv.congr' (Eventually.of_forall fun z => ?_)
  have he : qParam 24 (p*z) = qParam 24 z ^ p := by
    unfold qParam
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp only [Pi.div_apply,comp_def,point]
  rw [t_formula,t_formula,he,←pow_mul,Nat.mul_comm p,pow_sub₀ _ (qParam_ne_zero z) (by omega)]
  ring

theorem t_nonzero {z : ℂ} (hz : 0 < z.im) : tDomb z ≠ 0 := by
  have hn := ModularForm.eta_ne_zero (z:=z) hz
  have hn2 := ModularForm.eta_ne_zero (z:=2*z) (by change 0 < ((2:ℂ)*z).im; norm_num; positivity)
  have hn3 := ModularForm.eta_ne_zero (z:=3*z) (by change 0 < ((3:ℂ)*z).im; norm_num; positivity)
  have hn6 := ModularForm.eta_ne_zero (z:=6*z) (by change 0 < ((6:ℂ)*z).im; norm_num; positivity)
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero hn2 hn6) (mul_ne_zero hn hn3))

theorem decay_poly (P : ℂ[X]) (hd : P.natDegree < p) :
    Tendsto (fun z : ℂ => P.eval (1/(64*tDomb z)) / (1/(64*tDomb z))^p) (comap Complex.im atTop) (𝓝 0) := by
  have h (i : ℕ) (hi : i ∈ Finset.range p) :
      Tendsto (fun z : ℂ => P.coeff i * (64*tDomb z)^(p-i)) (comap Complex.im atTop) (𝓝 0) := by
    have : p-i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simpa [this] using (((limits.2.const_mul 64).pow (p-i)).const_mul (P.coeff i))
  have hv := tendsto_finsetSum (Finset.range p) h
  rw [Finset.sum_const_zero] at hv
  apply hv.congr'
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  rw [eval_eq_sum_range' hd,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_sub₀ _ (mul_ne_zero (by norm_num) (t_nonzero hz)) (Finset.mem_range.mp hi).le,
    one_div,inv_pow,inv_pow,div_inv_eq_mul]
  ring

theorem ratio_limit (pp : p.Prime) (i : Index p) :
    Tendsto (fun z : ℂ => ratio p z i) (comap Complex.im atTop) (𝓝 (1/(δ p i)^2)) := by
  have hd : δ p i ≠ 0 := by cases i <;> simp [δ,pp.ne_zero]
  simpa only [ratio,Pi.div_apply,comp_def,mul_one] using!
    ((limits.1.comp (point_limit pp i)).div (limits.1.const_mul (δ p i ^ 2)) (by simp [hd]))

theorem decay_prod (pp : p.Prime) (x : ℂ) :
    Tendsto (fun z : ℂ => (((p:ℂ)^2)^p * ∏ i:Index p,
      (1-ratio p z i*(tDomb (point p z i)/tDomb z)*x)) / (1/(64*tDomb z))^p) (comap Complex.im atTop) (𝓝 0) := by
  have h (i : Fin p) (_ : i ∈ Finset.univ) :
      Tendsto (fun z : ℂ => tDomb z - ratio p z (some i)*tDomb (point p z (some i))*x) (comap Complex.im atTop)
        (𝓝 0) := by
    simpa [comp_def] using limits.2.sub
      (((ratio_limit pp (some i)).mul (limits.2.comp (point_limit pp (some i)))).mul_const x)
  have hn := (((ratio_limit pp none).mul (t_ratio_limit pp)).mul_const x).const_sub (1:ℂ)
  have hv := ((hn.mul (tendsto_finsetProd Finset.univ h)).const_mul (((p:ℂ)^2)^p*64^p))
  simp only [mul_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    zero_pow pp.ne_zero] at hv
  apply hv.congr'
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  have ht := t_nonzero hz
  rw [Fintype.prod_option]
  have he : (∏ i:Fin p, (tDomb z - ratio p z (some i)*tDomb (point p z (some i))*x)) =
      (∏ i:Fin p, (1-ratio p z (some i)*(tDomb (point p z (some i))/tDomb z)*x)) * tDomb z ^ p := by
    rw [show tDomb z ^ p = ∏ _ : Fin p, tDomb z by simp,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [he,one_div,inv_pow,div_inv_eq_mul,mul_pow (64:ℂ)]
  simp only [point]
  ring

end Vision.Product
end
end

/- ProductZero -/
section
namespace Vision.Product
open Polynomial Transfer Filter
open scoped Topology

theorem fricke_limit {p : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (T : ℤ[X][X]) (x : ℂ)
    (hd : ((reduce T ℂ).eval (C x)).natDegree < p) :
    Tendsto (fun z : ℂ =>
      (atPoint T x (tDomb (-1/(6*z))) - normProduct p (-1/(6*z)) x) /
        tDomb (-1/(6*z))^p) (comap Complex.im atTop) (𝓝 0) := by
  have h := (decay_poly _ hd).sub (decay_prod pp x)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  rw [(fricke z hz).1,fricke_norm pp hp slash_proved z x hz,sub_div]
  rfl

end Vision.Product
end

/- JetShape -/
section
noncomputable section
namespace Vision.Jet
open Vision.Modular Polynomial

variable {p : ℕ} {S : Type} [CommRing S]

def Shape (p : ℕ) (T : (ZMod (p^3))[X][X]) :=
  T = X^p * (X - C (PowerSeries.trunc p (Modular.F (ZMod (p^3)))))

theorem specialize {T : (ZMod (p^3))[X][X]} (h : Shape p T)
    (z v : ZMod (p^3)) (hv : IsUnit v) (he : (T.eval (Polynomial.C v)).eval (-z) = 0) :
    MO497120CorrectionTransfer.dombValue p z = v := by
  unfold Shape at h
  rw [h, eval_mul, eval_pow, eval_X, eval_sub, eval_X, eval_C, eval_mul, eval_pow, eval_C, eval_sub, eval_C] at he
  rw [← twisted]
  exact (sub_eq_zero.mp ((hv.pow p).mul_left_cancel (he.trans (mul_zero _).symm))).symm

/-- Orthogonality in a finite quotient, allowing nilpotents. -/
theorem trace (pp : p.Prime) {z : S} (hz : z^p = 1)
    (hs : ∑ i ∈ Finset.range p, z^i = 0) (x : S) (V : S[X]) :
    (p:S) ∣ ∑ i ∈ Finset.range p, V.eval (z^i*x) := by
  induction V using Polynomial.induction_on' with
  | add a b ha hb => simp only [eval_add,Finset.sum_add_distrib]; exact dvd_add ha hb
  | monomial n a =>
    simp only [eval_monomial,mul_pow,← Finset.mul_sum,← Finset.sum_mul,orbit_orthogonal pp z hz hs]
    split
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · simp

def E (p : ℕ) (x : S) := euler 1 x (p*p)

lemma Eunit {x : S} (hx : x^p = 0) : IsUnit (E p x) := by
  unfold E euler
  rw [IsUnit.prod_iff]
  intro i _
  apply IsNilpotent.isUnit_one_sub
  exact ⟨p,by rw [one_mul, ← pow_mul, Nat.mul_comm, pow_mul, hx,zero_pow (by omega : i+1 ≠ 0)]⟩

lemma normE (pp : p.Prime) {z x : S} (hz : z^p = 1) (hx : (x^p)^p = 0)
    (hc : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p) :
    (∏ i ∈ Finset.range p, E p (z^i*x)) = E p (x^p) ^ (p+1) := by
  have h := euler_norm pp z x hz hc (p*p)
  rw [Nat.mul_div_cancel p pp.pos, hx] at h
  have he : euler 1 (0:S) p = 1 := by simp [euler]
  have eq : euler 1 (x^p) (p*p) = euler 1 (x^p) p := by
    have hm : p ≤ p*p := Nat.le_mul_of_pos_right p pp.pos
    unfold euler
    rw [← Nat.add_sub_of_le hm, Finset.prod_range_add]
    refine (congrArg (fun a => _ * a) ?_).trans (mul_one _)
    change (∏ i ∈ Finset.range (p*p-p), (1 - (1*x^p)^(p+i+1))) = 1
    apply Finset.prod_eq_one
    intro i _
    rw [one_mul, pow_eq_zero_of_le (by omega : p ≤ p+i+1) hx, sub_zero]
  rw [he, mul_one, ← eq, ← pow_succ'] at h
  simpa only [E,euler,one_mul] using h

def EtaAt (p : ℕ) (U : S[X]) (x : S) : Prop :=
  U.eval x * (E p (x^2)^2 * E p (x^6)^2) = E p (x^1)^4 * E p (x^3)^4

structure Data (p : ℕ) (T : (ZMod (p^3))[X][X]) where
  S : Type
  [comm : CommRing S]
  [ch : CharP S (p^3)]
  z : S
  x : S
  nil : (x^p)^p = 0
  root : z^p = 1
  orbit : ∑ i ∈ Finset.range p, z^i = 0
  cyclo : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p
  f : (ZMod (p^3))[X] →+* S
  inj : ∀ A B, A.natDegree < p → B.natDegree < p → f A = f B → A = B
  degree : ∀ i, (T.coeff i).natDegree < p
  U : S[X]
  V : S[X]
  theta : f (PowerSeries.trunc p (Modular.F (ZMod (p^3)))) = U.eval (x^p)
  inverse : U.eval (x^p) * V.eval (x^p) = 1
  shifted : ∀ i < p, U.eval (z^i*x) * V.eval (z^i*x) = 1
  base : EtaAt p U (x^p)
  eta : ∀ i < p, EtaAt p U (z^i*x)
  product : T.map f = (1 + C (-V.eval (x^p)) * X) *
    ∏ i ∈ Finset.range p, (C ((p:S)^2) + C (-(U.eval (z^i*x) * V.eval (x^p))) * X)

lemma normEk (pp : p.Prime) {z x : S} (hz : z^p = 1) (hx : (x^p)^p = 0)
    (hc : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p)
    (k : ℕ) (hk : ¬p ∣ k) :
    (∏ i ∈ Finset.range p, E p ((z^i*x)^k)) = E p ((x^p)^k) ^ (p+1) := by
  have eq (a : S) (i : ℕ) : (a^i)^k = (a^k)^i := by rw [←pow_mul,Nat.mul_comm,pow_mul]
  have kn : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
  simp only [mul_pow,eq z,eq x]
  refine normE pp (by rw [←eq z,hz,one_pow]) (by rw [←eq x,←eq,hx,zero_pow kn]) ?_
  intro y
  let g (i : ℕ) := i*k%p
  have inj : Set.InjOn g ↑(Finset.range p) := by
    intro i hi j hj h
    have hij : i % p = j % p :=
      Nat.ModEq.cancel_right_of_coprime (pp.coprime_iff_not_dvd.mpr hk) h
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hij
  have im : (Finset.range p).image g = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn inj).ge
    exact Finset.image_subset_iff.mpr fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ pp.pos)
  calc
    _ = ∏ i ∈ Finset.range p, (1-z^(g i)*y) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [←eq z,←pow_mul,show z^(g i) = z^(i*k) from pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz]
    _ = _ := by rw [← Finset.prod_image (f := fun i => 1-z^i*y) inj, im, hc]

lemma normU (pp : p.Prime) (hp : 5 ≤ p) {z x : S} (hz : z^p = 1) (hx : (x^p)^p = 0)
    (hc : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p)
    (U : S[X]) (base : EtaAt p U (x^p)) (eta : ∀ i < p, EtaAt p U (z^i*x)) :
    (∏ i ∈ Finset.range p, U.eval (z^i*x)) = U.eval (x^p) ^ (p+1) := by
  have h := Finset.prod_congr (s₁:=Finset.range p) rfl (fun i hi => eta i (Finset.mem_range.mp hi))
  have n1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have n2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have n3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have n6 : ¬ p ∣ 6 := fun h => (pp.dvd_or_dvd (show p ∣ 2*3 from h)).elim n2 n3
  simp only [Finset.prod_mul_distrib, Finset.prod_pow,normEk pp hz hx hc 1 n1,
    normEk pp hz hx hc 2 n2,normEk pp hz hx hc 3 n3,normEk pp hz hx hc 6 n6] at h
  have unit (i : ℕ) (hi : i ≠ 0) : IsUnit (E p ((x^p)^i)) := by
    apply Eunit
    rw [← pow_mul,Nat.mul_comm,pow_mul,hx,zero_pow hi]
  apply ((((unit 2 (by decide)).pow 2).mul ((unit 6 (by decide)).pow 2)).pow (p+1)).mul_right_cancel
  rw [←mul_pow (U.eval (x^p)) _ (p+1),show _ = _ from base,mul_pow,mul_pow]
  simpa only [←pow_mul,Nat.mul_comm (p+1)] using h

theorem shape (pp : p.Prime) (hp : 5 ≤ p) {T : (ZMod (p^3))[X][X]} (h : Nonempty (Data p T)) :
    Shape p T := by
  obtain ⟨d⟩ := h
  let _ := d.comm
  let _ := d.ch
  let a (i : ℕ) := -(d.U.eval (d.z^i*d.x) * d.V.eval (d.x^p))
  let w (i : ℕ) := -d.U.eval (d.x^p) * d.V.eval (d.z^i*d.x)
  have inv : ∀ i < p, a i * w i = 1 := by
    intro i hi
    unfold a w
    linear_combination d.U.eval (d.x^p) * d.V.eval (d.x^p) * d.shifted i hi + d.inverse
  have tr : (p:d.S) ∣ ∑ i ∈ Finset.range p, w i := by
    unfold w
    rw [← Finset.mul_sum]
    exact dvd_mul_of_dvd_right (trace pp d.root d.orbit d.x d.V) _
  have prod : (∏ i ∈ Finset.range p, a i) = - d.U.eval (d.x^p) := by
    unfold a
    conv_lhs => arg 2; ext i; rw [←neg_one_mul]
    simp_rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
      (pp.odd_of_ne_two (by omega)).neg_one_pow, normU pp hp d.root d.nil d.cyclo d.U d.base d.eta]
    rw [pow_succ',mul_assoc,← mul_pow,d.inverse,one_pow,mul_one,neg_one_mul]
  let A := PowerSeries.trunc p (Modular.F (ZMod (p^3)))
  have mapped : T.map d.f = (X^p * (X - C A)).map d.f := by
    rw [d.product,norm_prod a w inv tr,prod,Polynomial.map_mul,Polynomial.map_pow,map_X,
      Polynomial.map_sub,map_X,map_C,show d.f A = _ from d.theta]
    have hi := congrArg (Polynomial.C (R:=d.S)) d.inverse
    rw [_root_.map_mul,_root_.map_one] at hi
    simp only [_root_.map_neg]
    linear_combination X^p * X * hi
  have degA : A.natDegree < p := by
    unfold A
    cases p with
    | zero => omega
    | succ p => exact PowerSeries.natDegree_trunc_lt _ _
  unfold Shape
  apply Polynomial.ext
  intro n
  apply d.inj _ _ (d.degree n)
  · change ((X^p * (X - C A)).coeff n).natDegree < p
    rw [coeff_X_pow_mul']
    split
    · rw [coeff_sub,coeff_X,coeff_C]
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      split_ifs <;> simp [degA,pp.pos]
    · simp [pp.pos]
  · simpa only [coeff_map] using congrArg (fun P : d.S[X] => P.coeff n) mapped

end Vision.Jet
end
end

/- Interpolate -/
section
/- Integer change of uniformizer, truncated to order p. -/
noncomputable section
namespace Vision.Product
open Polynomial Transfer
variable {p : ℕ}

private theorem xd {Q : ℤ[X]} : X ∣ Q ↔ Q.eval 0 = 0 := by
  rw [X_dvd_iff,← coeff_zero_eq_eval_zero]

theorem interpolate_one (p : ℕ) (hp : 0 < p) (P U : ℤ[X]) (hu : U.eval 0 = 1) :
    ∃ Q : ℤ[X], Q.natDegree < p ∧ X^p ∣ P - Q.comp (X*U) := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨C (P.eval 0),by simp,by rw [pow_one,xd]; simp⟩
    obtain ⟨Q,hq,R,hr⟩ := ih (by omega)
    refine ⟨Q + C (R.eval 0) * X^n, Nat.lt_succ_of_le (natDegree_add_le_of_degree_le hq.le
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)),?_⟩
    rw [add_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← sub_sub,hr,pow_succ,
        mul_left_comm (C _),← mul_sub]
    apply mul_dvd_mul_left
    rw [xd]
    simp [hu]

theorem comp_cancel (p : ℕ) (Q U : ℤ[X]) (hu : U.eval 0 = 1)
    (h : X^p ∣ Q.comp (X*U)) : X^p ∣ Q := by
  induction p generalizing Q with
  | zero => simp
  | succ n ih =>
    have hq : X ∣ Q := by
      have hd := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero n)) h
      rw [xd,eval_comp] at hd
      rw [xd]
      simpa using hd
    obtain ⟨R,rfl⟩ := hq
    rw [mul_comp,X_comp,mul_assoc,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at h
    rw [pow_succ',mul_dvd_mul_iff_left X_ne_zero]
    have hc : IsCoprime X U := by
      obtain ⟨V,hV⟩ := xd.mpr (show (U-1).eval 0 = 0 by simp [hu])
      exact ⟨-V,1,by linear_combination hV⟩
    exact ih R (((hc.pow_left : IsCoprime (X^n) U)).dvd_of_dvd_mul_left h)

theorem unique_one (p : ℕ) (P U Q R : ℤ[X]) (hu : U.eval 0 = 1)
    (hq : Q.natDegree < p ∧ X^p ∣ P - Q.comp (X*U))
    (hr : R.natDegree < p ∧ X^p ∣ P - R.comp (X*U)) : Q = R := by
  by_contra bad
  have h : X^p ∣ (Q-R).comp (X*U) := by
    rw [sub_comp]
    convert dvd_sub hr.2 hq.2 using 1
    ring
  have H := natDegree_le_of_dvd (comp_cancel p _ _ hu h) (sub_ne_zero.mpr bad)
  rw [natDegree_X_pow] at H
  exact (max_lt hq.1 hr.1).not_ge (H.trans (natDegree_sub_le _ _))

theorem interpolate (p : ℕ) (hp : 0 < p) (P : ℤ[X][X]) (U : ℤ[X]) (hu : U.eval 0 = 1) :
    ∃! T : ℤ[X][X], ∀ i, (T.coeff i).natDegree < p ∧ X^p ∣ P.coeff i - (T.coeff i).comp (X*U) := by
  choose Q hq hd using fun i => interpolate_one p hp (P.coeff i) U hu
  let T := ∑ i ∈ P.support, C (Q i) * X^i
  have eq (i : ℕ) : T.coeff i = Q i := by
    unfold T
    rw [finsetSum_coeff]
    by_cases hi : i ∈ P.support
    · simp [hi]
    · have h : P.coeff i = 0 := notMem_support_iff.mp hi
      rw [show Q i = 0 from unique_one p _ U (Q i) 0 hu ⟨hq i,hd i⟩ (by simp [h,hp])]
      simp [hi]
  refine ⟨T,fun i => by rw [eq]; exact ⟨hq i,hd i⟩,?_⟩
  intro S hs
  ext i : 1
  rw [eq]
  exact unique_one p _ U _ _ hu (hs i) ⟨hq i,hd i⟩


theorem eval_degree {T : ℤ[X][X]} (h : ∀ i, (T.coeff i).natDegree < p) (x : ℂ) :
    ((reduce T ℂ).eval (C x)).natDegree < p := by
  have hp := h 0
  unfold reduce
  rw [eval_map,eval₂_eq_sum_range]
  apply Nat.lt_of_le_pred
  · omega
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [←_root_.map_pow]
  apply (natDegree_mul_C_le _ _).trans
  exact natDegree_map_le.trans (Nat.le_pred_of_lt (h i))

theorem eval_dvd {P T : ℤ[X][X]} {U : ℤ[X]} (h : ∀ i,
    X^p ∣ P.coeff i - (T.coeff i).comp (X*U)) (x : ℂ) :
    X^p ∣ (reduce P ℂ).eval (C x) -
    ((reduce T ℂ).eval (C x)).comp ((X*U).map (Int.castRingHom ℂ)) := by
  let n := max P.natDegree T.natDegree + 1
  have h₁ : P.natDegree < n := by unfold n; omega
  have h₂ : T.natDegree < n := by unfold n; omega
  unfold reduce
  rw [eval_map,eval_map,eval₂_eq_sum_range' _ h₁,eval₂_eq_sum_range' _ h₂,sum_comp,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [mul_comp,pow_comp,C_comp,←sub_mul]
  apply dvd_mul_of_dvd_left
  have hd := map_dvd (mapRingHom (Int.castRingHom ℂ)) (h i)
  change (X^p).map (Int.castRingHom ℂ) ∣
    (P.coeff i - (T.coeff i).comp (X*U)).map (Int.castRingHom ℂ) at hd
  rw [Polynomial.map_pow,map_X,Polynomial.map_sub,map_comp] at hd
  exact hd

open Filter Function.Periodic Asymptotics
open scoped Topology

theorem eval_change {a b g : ℂ → ℂ} {u v : ℂ} (ha : Tendsto a (comap Complex.im atTop) (𝓝 u))
    (hb : Tendsto b (comap Complex.im atTop) (𝓝 v)) (h : (fun z => a z - b z) =O[(comap Complex.im atTop)] g) (R : ℂ[X]) :
    (fun z => R.eval (a z) - R.eval (b z)) =O[(comap Complex.im atTop)] g := by
  induction R using Polynomial.induction_on with
  | C c => simp only [eval_C,sub_self]; exact isBigO_zero _ _
  | add P Q hP hQ =>
    apply (hP.add hQ).congr_left
    intro z; rw [eval_add,eval_add]; ring
  | monomial n c ih =>
    have h₁ := ih.mul (ha.isBigO_one ℂ)
    have h₂ := h.mul (((hb.pow n).const_mul c).isBigO_one ℂ)
    apply (h₁.add h₂).congr
    · intro z; simp only [eval_mul,eval_C,eval_pow,eval_X]; ring
    · intro z; simp

theorem jet_eval {P T : ℤ[X][X]} {U : ℤ[X]}
    (h : ∀ i, (T.coeff i).natDegree < p ∧ X^p ∣ P.coeff i - (T.coeff i).comp (X*U))
    (x : ℂ)
    (ht : (fun z => tDomb z - ((X*U).map (Int.castRingHom ℂ)).eval (qParam 1 z)) =O[(comap Complex.im atTop)]
      fun z => qParam 1 z ^ p)
    (hn : (fun z => atPoint P x (qParam 1 z) - normProduct p z x) =O[(comap Complex.im atTop)] fun z => qParam 1 z ^ p) :
    ((reduce T ℂ).eval (C x)).natDegree < p ∧
    (fun z => atPoint T x (tDomb z) - normProduct p z x) =O[(comap Complex.im atTop)] fun z => qParam 1 z ^ p := by
  refine ⟨eval_degree (fun i => (h i).1) x,?_⟩
  have hq := (qParam_tendsto (show (0:ℝ) < 1 by norm_num)).mono_right nhdsWithin_le_nhds
  have hc (R : ℂ[X]) : Tendsto (fun z => R.eval (qParam 1 z)) (comap Complex.im atTop) (𝓝 (R.eval 0)) :=
    R.differentiable.continuous.continuousAt.tendsto.comp hq
  have h₁ := eval_change limits.2 (hc _) ht ((reduce T ℂ).eval (C x))
  obtain ⟨R,hR⟩ := eval_dvd (fun i => (h i).2) x
  have h₂ := (isBigO_refl (fun z => qParam 1 z ^ p) (comap Complex.im atTop)).mul ((hc R).isBigO_one ℂ)
  simp only [mul_one] at h₂
  apply ((h₁.sub h₂).add hn).congr_left
  intro z
  have he := congrArg (eval (qParam 1 z)) hR
  rw [eval_sub,eval_comp,eval_mul,eval_pow,eval_X] at he
  unfold atPoint
  linear_combination he

end Vision.Product
end
end

/- Global -/
section
noncomputable section
namespace Vision.Product
open Matrix SpecialLinearGroup UpperHalfPlane Filter Polynomial OnePoint CongruenceSubgroup
open scoped MatrixGroups LinearAlgebra.Projectivization ModularForm Manifold Topology

theorem affine (a b c d A B C D : ℤ) (det : a*d-b*c=1)
    (pos : 0 < A*D-B*C) (col : A*c=C*a) :
    ∃ g : ℍ → ℂ, (∀ z, 0 < (g z).im) ∧ Tendsto g atImInfty (comap Complex.im atTop) ∧
    ∀ z : ℍ, mob a b c d z = mob A B C D (g z) := by
  let r := D*a-B*c
  let s := D*b-B*d
  let t := A*d-C*b
  have rt : r*t=A*D-B*C := by
    unfold r t
    linear_combination (A*D-B*C)*det + (D*b-B*d)*col
  have ht : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by intro h; rw [h,mul_zero] at rt; omega)
  have pr : 0 < (r:ℝ) / t := by
    have h : (0:ℝ) < (r:ℝ)*t := by exact_mod_cast (show 0 < r*t by omega)
    rcases mul_pos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · exact div_pos a b
    · exact div_pos_of_neg_of_neg a b
  let g (z : ℍ) := ((r:ℂ)*z+s)/t
  have gi (z : ℍ) : (g z).im = (r:ℝ)/t*z.im := by
    have tn : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by intro h; rw [h,mul_zero] at rt; omega)
    simp [g,div_eq_mul_inv]; field_simp
  refine ⟨g,fun z => by rw [gi]; exact mul_pos pr z.2,?_,?_⟩
  · rw [tendsto_comap_iff,Function.comp_def]
    simp_rw [gi]
    exact tendsto_comap.const_mul_atTop pr
  intro z
  have e1 : A*r=(A*D-B*C)*a := by unfold r; linear_combination -B*col
  have e2 : A*s+B*t=(A*D-B*C)*b := by unfold s t; ring
  have e3 : C*r=(A*D-B*C)*c := by unfold r; linear_combination -D*col
  have e4 : C*s+D*t=(A*D-B*C)*d := by unfold s t; ring
  let v : ℂ := ((A*D-B*C:ℤ):ℂ)
  have nv : v ≠ 0 := by unfold v; exact_mod_cast pos.ne'
  have eq (U V u w : ℤ) (e : U*r=(A*D-B*C)*u) (f : U*s+V*t=(A*D-B*C)*w) :
      (U:ℂ)*g z+V=v/t*((u:ℂ)*z+w) := by
    have h : (U:ℂ)*r=v*u := by unfold v; exact_mod_cast e
    have k : (U:ℂ)*s+V*t=v*w := by unfold v; exact_mod_cast f
    unfold g
    field_simp
    linear_combination (z:ℂ)*h+k
  unfold mob
  rw [eq A B a b e1 e2,eq C D c d e3 e4,mul_div_mul_left _ _ (div_ne_zero nv ht)]

theorem wpos {z : ℂ} (hz : 0 < z.im) : 0 < (-1/(6*z)).im := by
  have zn : z ≠ 0 := by intro h; simp [h] at hz
  have hp := Complex.normSq_pos.mpr (show (6:ℂ)*z≠0 by exact mul_ne_zero (by norm_num) zn)
  rw [Complex.div_im]
  simp only [Complex.neg_im,Complex.one_im,neg_zero,zero_mul,zero_div,zero_sub,
    Complex.neg_re,Complex.one_re,neg_mul,one_mul,neg_div,neg_neg]
  apply div_pos _ hp
  norm_num; positivity

theorem twoCusps (f : ℂ → ℂ)
    (inv : ∀ e A B C D, e = 1 ∨ e = 3 → Valid e A B C D → ∀ z : ℂ, 0 < z.im →
      f (mob A B C D z) = f z)
    (hinf : BoundedAtFilter (comap Complex.im atTop) f)
    (h0 : Tendsto (fun z : ℂ => f (-1/(6*z))) (comap Complex.im atTop) (𝓝 0))
    (cls : ∀ a c : ℤ, IsCoprime a c → ∃ e A B C D, (e=1 ∨ e=3) ∧ Valid e A B C D ∧
      (A*c=C*a ∨ B*c=D*a))
    {v : OnePoint ℝ} (hv : IsCusp v (Gamma0 6 : Subgroup (GL (Fin 2) ℝ))) :
    v.IsBoundedAt (fun z : ℍ => f z) 0 := by
  apply (isBoundedAt_iff_forall_SL2Z ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hv)).mpr
  intro γ _
  have h := γ.property
  rw [Matrix.det_fin_two] at h
  rw [← show (fun z : ℍ => (((fun w : ℍ => f w) ∣[(0:ℤ)] γ) z)) = ((fun w : ℍ => f w) ∣[(0:ℤ)] γ) from rfl]
  simp only [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one,coe_specialLinearGroup_apply,
    algebraMap_int_eq,Int.coe_castRingHom,Complex.ofReal_intCast]
  suffices H : ∀ a b c d : ℤ, a*d-b*c=1 →
      IsBoundedAtImInfty (fun z : ℍ => f (mob a b c d z)) from H _ _ _ _ h
  intro a b c d det
  obtain ⟨e,A,B,C,D,he,hd,hh⟩ := cls a c ⟨d,-b,by linear_combination det⟩
  have hp : 0 < A*D-B*C := by rw [hd.1]; omega
  rcases hh with h1|h2
  · obtain ⟨g,hg,gt,eq⟩ := affine a b c d A B C D det hp h1
    simp_rw [eq,fun z => inv _ _ _ _ _ he hd _ (hg z)]
    exact Asymptotics.IsBigO.comp_tendsto hinf gt
  · obtain ⟨g,hg,gt,eq⟩ := affine a b c d (6*B) (-A) (6*D) (-C) det
      (by linarith) (by linear_combination 6*h2)
    have eq' (z : ℍ) : f (mob a b c d z) = f (-1/(6*g z)) := by
      rw [eq,←inv _ _ _ _ _ he hd _ (wpos (hg z))]
      unfold mob
      have gn : g z ≠ 0 := by intro heq; have := hg z; simp [heq] at this
      rw [←mul_div_mul_left _ _ (show (6:ℂ)*g z ≠ 0 by exact mul_ne_zero (by norm_num) gn)]
      push_cast
      congr 1 <;> field_simp <;> ring
    simp_rw [eq']
    exact (h0.comp gt).isBigO_one ℝ
private theorem holo_both {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ theta z ∧ DifferentiableAt ℂ tDomb z := by
  have hd := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z:=z) hz
  have hm (n : ℂ) (hn : 0 < (n*z).im) :
      DifferentiableAt ℂ (fun y => ModularForm.eta (n*y)) z :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z:=n*z) hn).comp z
      (differentiableAt_const n |>.mul differentiableAt_id)
  have h2 := hm 2 (by norm_num; positivity)
  have h3 := hm 3 (by norm_num; positivity)
  have h6 := hm 6 (by norm_num; positivity)
  have hn := ModularForm.eta_ne_zero (z:=z) hz
  have hn2 := ModularForm.eta_ne_zero (z:=2*z) (by change 0 < ((2:ℂ)*z).im; norm_num; positivity)
  have hn3 := ModularForm.eta_ne_zero (z:=3*z) (by change 0 < ((3:ℂ)*z).im; norm_num; positivity)
  have hn6 := ModularForm.eta_ne_zero (z:=6*z) (by change 0 < ((6:ℂ)*z).im; norm_num; positivity)
  exact ⟨((hd.pow 4).mul (h3.pow 4)).div ((h2.pow 2).mul (h6.pow 2))
      (mul_ne_zero (pow_ne_zero _ hn2) (pow_ne_zero _ hn6)),
    (((h2.mul h6).div (hd.mul h3) (mul_ne_zero hn hn3))).pow 6⟩

open Transfer Function.Periodic Asymptotics
variable {p : ℕ}
def errorTerm (p : ℕ) (T : ℤ[X][X]) (x z : ℂ) :=
  (atPoint T x (tDomb z) - normProduct p z x) / tDomb z ^ p

theorem error_bounded {T : ℤ[X][X]} {x : ℂ}
    (h : (fun z : ℂ => atPoint T x (tDomb z) - normProduct p z x) =O[(comap Complex.im atTop)]
      fun z => qParam 1 z ^ p) : BoundedAtFilter (comap Complex.im atTop) (errorTerm p T x) := by
  have u := ((unit_limit.pow p).inv₀ (by simp)).isBigO_one ℝ
  have b := h.mul (isBigO_refl (fun z : ℂ => (qParam 1 z ^ p)⁻¹) (comap Complex.im atTop))
  have b' := (b.congr_right (g₂:=fun _ => (1:ℂ)) (fun z => mul_inv_cancel₀ (pow_ne_zero _ (qParam_ne_zero z)))).norm_right
  apply (b'.mul u).congr
  · intro z
    have eq : qParam 24 z ^ 24 = qParam 1 z := by
      unfold qParam; rw [←Complex.exp_nat_mul]; push_cast; congr 1; ring
    unfold errorTerm
    rw [show tDomb z ^ p = qParam 1 z ^ p * unitPart z ^ p by rw [t_formula,eq,mul_pow],div_eq_mul_inv,mul_inv]
    ring
  · intro z; simp

theorem global_eq (pp : p.Prime) (hp : 5 ≤ p) (T : ℤ[X][X]) (x : ℂ)
    (hd : ((reduce T ℂ).eval (C x)).natDegree < p)
    (h : (fun z : ℂ => atPoint T x (tDomb z) - normProduct p z x) =O[(comap Complex.im atTop)]
      fun z => qParam 1 z ^ p)
    (cls : ∀ a c : ℤ, IsCoprime a c → ∃ e A B C D, (e=1 ∨ e=3) ∧ Valid e A B C D ∧
      (A*c=C*a ∨ B*c=D*a))
    (z : ℂ) (hz : 0 < z.im) :
    atPoint T x (tDomb z) = normProduct p z x := by
  let f := errorTerm p T x
  have inv : ∀ e A B C D, e = 1 ∨ e = 3 → Valid e A B C D → ∀ z : ℂ, 0 < z.im →
      f (mob A B C D z) = f z := by
    intro e A B C D he valid w hw
    have ht := (both e A B C D w hw he valid.1 valid.2.1 valid.2.2.1 valid.2.2.2).2
    change tDomb (mob A B C D w) = _ at ht
    unfold f errorTerm
    rw [ht,invariant pp hp slash_proved _ _ _ _ _ he valid w x hw]
  have hm : MDiff (fun z : ℍ => tDomb z) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have H : DifferentiableOn ℂ tDomb {z | 0 < z.im} :=
      fun _ hz => (holo_both hz).2.differentiableWithinAt
    apply H.congr
    intro w hw
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  have hz0 : Tendsto (fun w : ℂ => f (-1/(6*w))) (comap Complex.im atTop) (𝓝 0) := fricke_limit pp hp T x hd
  let F : ModularForm (Gamma0 6) 0 := {
    toFun := fun w => f w
    holo' := (holo pp T x).div (hm.pow p) (fun w => pow_ne_zero p (t_ne w.2))
    bdd_at_cusps' := twoCusps f inv (error_bounded h) hz0 cls
    slash_action_eq' := by
      intro g hg
      obtain ⟨a,ha,rfl⟩ := hg
      funext w
      change SlashAction.map (0:ℤ) a (fun u : ℍ => f u) w = _
      rw [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one]
      have det := a.property
      rw [Matrix.det_fin_two] at det
      have hc : (6:ℤ) ∣ a.1 1 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (Gamma0_mem.mp ha)
      simp only [coe_specialLinearGroup_apply,algebraMap_int_eq, Int.coe_castRingHom,Complex.ofReal_intCast]
      exact inv 1 _ _ _ _ (.inl rfl) ⟨det,hc,one_dvd _,one_dvd _⟩ w w.2
  }
  obtain ⟨c,hc⟩ := ModularForm.eq_const_of_weight_zero F
  have eq (w : ℂ) (hw : 0 < w.im) : f w = c := congrFun hc (⟨w,hw⟩ : ℍ)
  have ht : Tendsto (fun w : ℍ => f (-1/(6*(w:ℂ)))) atImInfty (𝓝 0) :=
    hz0.comp (show Tendsto (fun w : ℍ => (w:ℂ)) atImInfty (comap Complex.im atTop) from tendsto_comap_iff.mpr tendsto_comap)
  simp_rw [fun w : ℍ => eq _ (wpos w.2)] at ht
  have zero : c = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  have hh := (eq z hz).trans zero
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero p (t_ne hz)))
end Vision.Product
end
end

/- Lift -/
section
noncomputable section
namespace Vision.Jet
open Polynomial Vision.Transfer
variable {p : ℕ} {S : Type} [CommRing S]

theorem commute (f g : (ZMod (p^3))[X] →+* S) (U : ℤ[X])
    (hf : f X = g ((X*U).map (Int.castRingHom _))) (Q : ℤ[X]) :
    f (Q.map (Int.castRingHom _)) = g ((Q.comp (X*U)).map (Int.castRingHom _)) := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp only [add_comp,Polynomial.map_add,map_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,map_mul,map_pow,hf]
    simp [eq_intCast]

theorem lift (P T : ℤ[X][X]) (U : ℤ[X]) (f g : (ZMod (p^3))[X] →+* S)
    (hf : f X = g ((X*U).map (Int.castRingHom _))) (hg : (g X)^p = 0)
    (hi : ∀ i, (T.coeff i).natDegree < p ∧ X^p ∣ P.coeff i - (T.coeff i).comp (X*U)) :
    (reduce T (ZMod (p^3))).map f = (reduce P (ZMod (p^3))).map g ∧
    ∀ i, ((reduce T (ZMod (p^3))).coeff i).natDegree < p := by
  constructor
  · ext i
    simp only [reduce, coeff_map]
    change f ((T.coeff i).map (Int.castRingHom _)) = g ((P.coeff i).map (Int.castRingHom _))
    rw [commute f g U hf]
    obtain ⟨R,hr⟩ := (hi i).2
    have h := congrArg (fun Q : ℤ[X] => g (Q.map (Int.castRingHom _))) hr
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
      map_sub,map_mul,map_pow,hg,zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  · intro i
    simp only [reduce,coeff_map]
    exact lt_of_le_of_lt natDegree_map_le (hi i).1
end Vision.Jet
end
end

/- Scaled -/
section
namespace Vision.Jet
open Polynomial
variable {S : Type} [CommRing S] [Nontrivial S]

private theorem reflX (p : ℕ) (x : S) :
    reflect p (X^p - C x) = 1 - C x * X^p := by
  rw [reflect_sub, reflect_C, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]

private theorem reflProd (f : ℕ → S) (p : ℕ) :
    reflect p (∏ i ∈ Finset.range p, (X-C (f i))) =
      ∏ i ∈ Finset.range p, (1-C (f i)*X) := by
  induction p with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty]
    simpa using (reflect_C (1:S) 0)
  | succ p ih =>
    have d : (∏ i ∈ Finset.range p, (X-C (f i))).natDegree ≤ p := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have a : reflect 1 (X - C (f p)) = 1-C (f p)*X := by simpa using reflX 1 (f p)
    rw [Finset.prod_range_succ,Finset.prod_range_succ,
      reflect_mul _ _ d (show (X-C (f p)).natDegree ≤ 1 by simp),ih,a]

theorem scaled {p : ℕ} (_hp : 0 < p) (z x : S)
    (h : (∏ i ∈ Finset.range p, (X-C (z^i))) = X^p - 1) :
    (∏ i ∈ Finset.range p, (X-C (z^i*x))) = X^p - C (x^p) := by
  have a := reflProd (fun i => z^i) p
  rw [h,←map_one C,reflX,map_one,one_mul] at a
  have b := congrArg (fun f : S[X] => f.comp (C x * X)) a.symm
  rw [prod_comp,sub_comp,one_comp,pow_comp,X_comp,mul_pow,←map_pow] at b
  simp only [sub_comp,one_comp,mul_comp,C_comp,X_comp,←mul_assoc,←map_mul] at b
  apply (Function.LeftInverse.injective (show Function.LeftInverse (reflect p) (reflect p : S[X] → S[X]) from fun _ => reflect_reflect))
  rw [reflProd (fun i => z^i*x),reflX]
  exact b

theorem roots_prod {R : Type} [CommRing R] [IsDomain R] {p : ℕ} (hp : 0 < p)
    {z : R} (hz : IsPrimitiveRoot z p) :
    (∏ i ∈ Finset.range p, (X-C (z^i))) = X^p - 1 := by
  classical
  haveI : NeZero p := ⟨hp.ne'⟩
  have a : nthRootsFinset p (1:R) = (Finset.range p).image (fun i => z^i) := by
    ext u
    rw [mem_nthRootsFinset hp, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := hz.eq_pow_of_pow_eq_one h
      exact ⟨i,Finset.mem_range.mpr hi,rfl⟩
    · rintro ⟨i,_,rfl⟩
      rw [←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  rw [X_pow_sub_one_eq_prod hp hz,a,Finset.prod_image hz.injOn_pow]

theorem complex_roots_prod {p : ℕ} (hp : 0 < p) :
    (∏ i ∈ Finset.range p, (X-C ((Complex.exp (2 * Real.pi * Complex.I / p))^i))) = X^p - 1 :=
  roots_prod hp (Complex.isPrimitiveRoot_exp p hp.ne')

end Vision.Jet
end

/- Resultant -/
section
noncomputable section
namespace Vision.Jet
open Polynomial Vision.Transfer

def kernelPoly (p : ℕ) (U V : ℤ[X]) : ℤ[X][X][X] :=
  C ((p:ℤ[X][X])^2) - U.map (Int.castRingHom _) * C (C V * X)

def integral (p : ℕ) (U V : ℤ[X]) : ℤ[X][X] :=
  (1 - C V * X) * resultant (X^p - C (C X)) (kernelPoly p U V) p U.natDegree

variable {S : Type} [CommRing S] [Nontrivial S] {p : ℕ}

theorem split_res (hp : 0 < p) (z x : S)
    (h : (∏ i ∈ Finset.range p, (X - C (z^i*x))) = X^p - C (x^p))
    (G : S[X]) (n : ℕ) (hn : G.natDegree ≤ n) :
    resultant (X^p - C (x^p)) G p n =
      ∏ i ∈ Finset.range p, G.eval (z^i*x) := by
  have e := resultant_prod_left (Finset.range p) (fun i => X - C (z^i*x)) G n (by simp only [leadingCoeff_X_sub_C,Finset.prod_const_one]; exact one_ne_zero) hn
  rw [h,natDegree_X_pow_sub_C] at e
  simpa only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn] using e

theorem integral_map (hp : 0 < p) (z x : S)
    (h : (∏ i ∈ Finset.range p, (X - C (z^i*x))) = X^p - C (x^p))
    (U V : ℤ[X]) (g : ℤ[X] →+* S) (hg : g X=x^p) :
    (integral p U V).map g =
      (1 + C (-g V) * X) *
      ∏ i ∈ Finset.range p, (C ((p:S)^2) +
        C (-((U.map (Int.castRingHom S)).eval (z^i*x) * g V)) * X) := by
  let φ := mapRingHom g
  have hn : (kernelPoly p U V).natDegree ≤ U.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le (Nat.zero_le _) ((natDegree_mul_C_le _ _).trans natDegree_map_le)
  have eq : (∏ i ∈ Finset.range p, (X - C ((C z)^i*C x))) = X^p - C ((C x)^p) := by
    have ht := congrArg (mapRingHom (C : S →+* S[X])) h
    simp only [_root_.map_prod, _root_.map_sub, _root_.map_pow] at ht
    simpa only [coe_mapRingHom,map_X,map_C,map_pow,map_mul] using ht
  unfold integral
  rw [Polynomial.map_mul,Polynomial.map_sub, Polynomial.map_one,Polynomial.map_mul,map_X,map_C]
  change _ * φ (resultant _ _ _ _) = _
  rw [← resultant_map_map]
  have m : (X^p - C (C (X:ℤ[X]))).map φ = X^p - C ((C x)^p) := by
    simp [φ,hg]
  rw [m,split_res hp (C z) (C x) eq _ _ (natDegree_map_le.trans hn)]
  congr 1
  · simp [sub_eq_add_neg]
  apply Finset.prod_congr rfl
  intro i _
  have hc : φ.comp (Int.castRingHom _) = C.comp (Int.castRingHom S) := by
    ext; simp
  unfold kernelPoly
  rw [Polynomial.map_sub, Polynomial.map_mul, map_C,map_C,map_map,hc,←map_map]
  simp only [eval_sub,eval_mul,eval_C,φ,coe_mapRingHom,Polynomial.map_mul,map_C,map_X,
    Polynomial.map_pow,Polynomial.map_natCast]
  rw [←map_pow,←map_mul,eval_map,eval₂_at_apply]
  simp [sub_eq_add_neg,mul_assoc]
end Vision.Jet
end
end

/- EulerJet -/
section
noncomputable section
namespace Vision.Product
open Polynomial Filter Function.Periodic Asymptotics
open scoped Topology


def ep (n k : ℕ) : ℤ[X] := ∏ i ∈ Finset.range n, (1-X^(k*(i+1)))
def geo (n : ℕ) (Q : ℤ[X]) := ∑ i ∈ Finset.range n, (1-Q)^i
def tU (n : ℕ) := (ep n 2 * ep n 6 * geo n (ep n 1 * ep n 3))^6
def thetaU (n : ℕ) := ep n 1^4 * ep n 3^4 * geo n (ep n 2^2 * ep n 6^2)

private theorem tail (n m : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖(∏ i ∈ Finset.range m, (1-w^(n+i+1))) - 1‖ ≤ 2*‖w‖^n := by
  have hw' : ‖w‖ < 1 := by linarith
  have hs : (∑ i ∈ Finset.range m, ‖-w^(n+i+1)‖) ≤ ‖w‖^n := by
    have h := (summable_geometric_of_lt_one (norm_nonneg w) hw').sum_le_tsum
      (Finset.range m) (fun i _ => by positivity)
    rw [tsum_geometric_of_lt_one (norm_nonneg w) hw'] at h
    have hb : (∑ i ∈ Finset.range m, ‖w‖^i) ≤ 2 :=
      h.trans (by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖w‖)]; linarith)
    simp only [norm_neg,norm_pow]
    simp only [pow_add,pow_one,mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_right hb (norm_nonneg w)).trans
      (by linarith))
  have hn : 0 ≤ ∑ i ∈ Finset.range m, ‖-w^(n+i+1)‖ := by positivity
  have hx := Real.abs_exp_sub_one_le (x:=∑ i ∈ Finset.range m, ‖-w^(n+i+1)‖)
    (by rw [abs_of_nonneg hn]; exact hs.trans (pow_le_one₀ (norm_nonneg _) hw'.le))
  rw [abs_of_nonneg hn] at hx
  simp only [sub_eq_add_neg]
  exact ((Finset.range m).norm_prod_one_add_sub_one_le (fun i => -w^(n+i+1))).trans
    ((le_abs_self _).trans (hx.trans (by linarith)))

private theorem finiteE (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖(∏' i : ℕ, (1-w^(i+1))) - (∏ i ∈ Finset.range n, (1-w^(i+1)))‖ ≤
      ‖(∏ i ∈ Finset.range n, (1-w^(i+1)))‖ * (2*‖w‖^n) := by
  have ht := (ModularForm.multipliable_one_sub_pow (show ‖w‖ < 1 by linarith)).tendsto_prod_tprod_nat
  apply le_of_tendsto (ht.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.prod_range_add,← mul_sub_one,norm_mul]
  exact mul_le_mul_of_nonneg_left (tail n k w hw) (norm_nonneg _)

def ev (P : ℤ[X]) (z : ℂ) := (P.map (Int.castRingHom ℂ)).eval ((qParam 1) z)

theorem q_limit : Tendsto (qParam 1) (comap Complex.im atTop) (𝓝 0) :=
  (qParam_tendsto (show (0:ℝ) < 1 by norm_num)).mono_right nhdsWithin_le_nhds

theorem ev_limit (P : ℤ[X]) : Tendsto (ev P) (comap Complex.im atTop) (𝓝 ((P.eval 0 : ℤ) : ℂ)) := by
  have h := (P.map (Int.castRingHom ℂ)).differentiable.continuous.continuousAt.tendsto.comp q_limit
  have e : (P.map (Int.castRingHom ℂ)).eval 0 = ((P.eval 0 : ℤ) : ℂ) := by
    rw [eval_map]
    simpa using (eval₂_at_apply (p:=P) (Int.castRingHom ℂ) 0)
  rw [e] at h
  exact h

theorem ep_zero (n k : ℕ) (hk : 0 < k) : (ep n k).eval 0 = 1 := by
  change evalRingHom 0 (ep n k) = 1
  simp [ep,_root_.map_prod,Nat.ne_of_gt hk]

theorem ep_eval (n k : ℕ) (z : ℂ) :
    ev (ep n k) z = ∏ i ∈ Finset.range n, (1-((qParam 1) z ^ k)^(i+1)) := by
  simp [ev,ep,eval_map,eval₂_finsetProd,eval₂_pow,pow_mul]

def Approx (n : ℕ) (f : ℂ → ℂ) (P : ℤ[X]) :=
  P.eval 0 = 1 ∧ Tendsto f (comap Complex.im atTop) (𝓝 1) ∧ (fun z => f z - ev P z) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ n

theorem approx_ep (n k : ℕ) (hk : 0 < k) :
    Approx n (fun z : ℂ => E (k*z)) (ep n k) := by
  refine ⟨ep_zero n k hk,E_limit k hk,IsBigO.of_bound 4 ?_⟩
  have he := (ev_limit (ep n k)).norm
  rw [ep_zero n k hk,Int.cast_one,norm_one] at he
  filter_upwards [he.eventually_le_const (by norm_num : (1:ℝ) < 2),
    q_limit.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖ < 1/2)] with z hz hq
  have hqk : ‖(qParam 1) z ^ k‖ ≤ ‖(qParam 1) z‖ := by
    rw [norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (by linarith) hk.ne'
  have hw := finiteE n ((qParam 1) z ^ k) (hqk.trans hq)
  have hkz : (qParam 1) (k*z) = (qParam 1) z ^ k := by
    unfold qParam
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [← ep_eval] at hw
  simp only [E,ModularForm.eta_q,hkz,norm_pow ((qParam 1) z) n]
  exact hw.trans ((mul_le_mul hz (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) hqk n) (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by norm_num)).trans
    (by linarith))

variable {n : ℕ} {f g : ℂ → ℂ} {P Q : ℤ[X]}

theorem Approx.mul (a : Approx n f P) (b : Approx n g Q) :
    Approx n (fun z => f z * g z) (P*Q) := by
  refine ⟨by simp [a.1,b.1],by simpa using a.2.1.mul b.2.1,?_⟩
  have h₁ := a.2.2.mul (b.2.1.isBigO_one ℂ)
  have h₂ := b.2.2.mul ((ev_limit P).isBigO_one ℂ)
  apply (h₁.add h₂).congr
  · intro z; simp only [ev,Polynomial.map_mul,eval_mul]; ring
  · intro z; simp

theorem Approx.pow (a : Approx n f P) (k : ℕ) : Approx n (fun z => f z^k) (P^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨by simp,tendsto_const_nhds,?_⟩
    simpa [ev] using (isBigO_zero (E':=ℂ) (fun z => (qParam 1) z^n) (comap Complex.im atTop))
  | succ k ih =>
    simpa only [pow_succ] using ih.mul a

theorem Approx.inv (a : Approx n f P) (hn : 0 < n) :
    Approx n (fun z => (f z)⁻¹) (geo n P) := by
  have hgeo : geo n P * P = 1 - (1-P)^n := by simpa [geo] using geom_sum_mul_neg (1-P) n
  have h0 := congrArg (eval 0) hgeo
  simp [a.1,hn.ne'] at h0
  have hv := a.2.1.inv₀ (by simp)
  rw [inv_one] at hv
  refine ⟨h0,hv,?_⟩
  obtain ⟨V,hV⟩ := X_dvd_iff.mpr (show (1-P).coeff 0 = 0 by rw [coeff_zero_eq_eval_zero];simp [a.1])
  have h₁ := a.2.2.mul ((ev_limit (geo n P)).isBigO_one ℂ)
  have h₂ := (isBigO_refl (fun z => (qParam 1) z^n) (comap Complex.im atTop)).mul (((ev_limit V).pow n).isBigO_one ℂ)
  have h := (h₂.sub h₁).mul (hv.isBigO_one ℂ)
  simp only [mul_one] at h
  apply h.congr'
  · filter_upwards [a.2.1.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    rw [hV] at hgeo
    have he := congrArg (fun Q => ev Q z) hgeo
    simp only [ev,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,
      map_X,eval_sub,eval_one,eval_mul,eval_pow,eval_X,mul_pow] at he
    unfold ev
    field_simp
    linear_combination he
  · exact Filter.EventuallyEq.rfl

theorem tApprox (n : ℕ) (hn : 0 < n) :
    (tU n).eval 0 = 1 ∧ (fun z => tDomb z - ((X*tU n).map (Int.castRingHom ℂ)).eval ((qParam 1) z))
      =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ n := by
  have h := ((approx_ep n 2 (by decide)).mul (approx_ep n 6 (by decide))).mul
    (((approx_ep n 1 (by decide)).mul (approx_ep n 3 (by decide))).inv hn)
  have ht : Approx n unitPart (tU n) := by
    unfold unitPart tU
    simpa [div_eq_mul_inv] using h.pow 6
  refine ⟨ht.1,?_⟩
  apply (ht.2.2.mul (q_limit.isBigO_one ℂ)).congr
  · intro z
    have eq : qParam 24 z ^ 24 = (qParam 1) z := by
      unfold qParam; rw [←Complex.exp_nat_mul]; push_cast; congr 1; ring
    rw [t_formula,eq,Polynomial.map_mul,map_X,eval_mul,eval_X]
    unfold ev; ring
  · intro z; simp

theorem theta_formula (z : ℂ) :
    theta z = (E z^4*E (3*z)^4) / (E (2*z)^2*E (6*z)^2) := by
  have fac :
      ModularForm.eta z = qParam 24 z * E z ∧
      ModularForm.eta (2*z) = qParam 24 z ^ 2 * E (2*z) ∧
      ModularForm.eta (3*z) = qParam 24 z ^ 3 * E (3*z) ∧
      ModularForm.eta (6*z) = qParam 24 z ^ 6 * E (6*z) := by
    exact ⟨by simpa using eta_mul z 1, by simpa using eta_mul z 2,
      by simpa using eta_mul z 3, by simpa using eta_mul z 6⟩
  obtain ⟨a,b,c,d⟩ := fac
  symm
  unfold theta
  rw [a,b,c,d,← mul_div_mul_left _ _ (pow_ne_zero 16 (qParam_ne_zero (h:=24) z))]
  congr 1 <;> ring

theorem thetaApprox (n : ℕ) (hn : 0 < n) :
    (thetaU n).eval 0 = 1 ∧ (fun z => theta z - ((thetaU n).map (Int.castRingHom ℂ)).eval ((qParam 1) z))
      =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ n := by
  have h := (((approx_ep n 1 (by decide)).pow 4).mul ((approx_ep n 3 (by decide)).pow 4)).mul
    ((((approx_ep n 2 (by decide)).pow 2).mul ((approx_ep n 6 (by decide)).pow 2)).inv hn)
  refine ⟨h.1,?_⟩
  apply h.2.2.congr_left
  intro z
  simp [theta_formula,thetaU,ev,div_eq_mul_inv]

end Vision.Product
end
end

/- EulerRing -/
section
namespace Vision.Jet
open Vision.Product Polynomial
variable {S : Type} [CommRing S] {p : ℕ}

theorem geoInv {n : ℕ} (y : S) (hy : y^n = 0) (Q : ℤ[X]) (hq : Q.eval 0 = 1) :
    (Q.map (Int.castRingHom S)).eval y *
      ((geo n Q).map (Int.castRingHom S)).eval y = 1 := by
  have hgeo : Q * geo n Q = 1 - (1-Q)^n := by
    rw [mul_comm]
    simpa [geo] using geom_sum_mul_neg (1-Q) n
  obtain ⟨V,hV⟩ := X_dvd_iff.mpr
    (show (1-Q).coeff 0 = 0 by rw [coeff_zero_eq_eval_zero];simp [hq])
  rw [hV] at hgeo
  have he := congrArg (fun A => (A.map (Int.castRingHom S)).eval y) hgeo
  simpa only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,
    map_X,eval_sub,eval_mul,eval_X,eval_pow,eval_one,mul_pow,hy,zero_mul,sub_zero] using he

theorem epEq (y : S) (k : ℕ) :
    ((ep (p*p) k).map (Int.castRingHom S)).eval y = E p (y^k) := by
  simp [ep, E, Modular.euler,eval_map,eval₂_finsetProd,eval₂_pow,pow_mul]

theorem etaAt (pp : p.Prime) (y : S) (hy : (y^p)^p = 0) :
    EtaAt p ((thetaU (p*p)).map (Int.castRingHom S)) y ∧
    ((thetaU (p*p)).map (Int.castRingHom S)).eval y *
      ((geo (p*p) (thetaU (p*p))).map (Int.castRingHom S)).eval y = 1 := by
  rw [←pow_mul] at hy
  refine ⟨?_,geoInv y hy _ (thetaApprox _ (Nat.mul_pos pp.pos pp.pos)).1⟩
  have h := geoInv y hy (ep (p*p) 2^2 * ep (p*p) 6^2)
    (by simp [ep_zero _ 2 (by decide),ep_zero _ 6 (by decide)])
  simp only [Polynomial.map_mul,Polynomial.map_pow,eval_mul,eval_pow,epEq] at h
  unfold EtaAt thetaU
  simp only [Polynomial.map_mul,Polynomial.map_pow,eval_mul,eval_pow,epEq]
  rw [mul_assoc,mul_comm _ (E p (y^2)^2 * E p (y^6)^2),h,mul_one]

end Vision.Jet
end

/- CuspClass -/
section
namespace Vision.Product

theorem classify (a c : ℤ) (h : IsCoprime a c) :
    ∃ e A B C D, (e=1 ∨ e=3) ∧ Valid e A B C D ∧ (A*c=C*a ∨ B*c=D*a) := by
  by_cases h₂ : 2 ∣ c
  · by_cases h₃ : 3 ∣ c
    · obtain ⟨r,s,t⟩ := h
      refine ⟨1,a,-s,c,r,Or.inl rfl,⟨?_,by omega,one_dvd _,one_dvd _⟩,Or.inl (mul_comm _ _)⟩
      linear_combination t
    · obtain ⟨r,s,t⟩ := (Int.prime_three.coprime_iff_not_dvd.mpr h₃).mul_left h
      refine ⟨3,3*a,-s,3*c,3*r,Or.inr rfl,⟨?_,by omega,dvd_mul_right _ _,dvd_mul_right _ _⟩,
        Or.inl (by ring)⟩
      linear_combination 3*t
  · have h₂' := Int.prime_two.coprime_iff_not_dvd.mpr h₂
    by_cases h₃ : 3 ∣ c
    · obtain ⟨s,r,t⟩ := h₂'.mul_left h
      refine ⟨3,3*r,a,6*(-s),c,Or.inr rfl,⟨?_,dvd_mul_right _ _,dvd_mul_right _ _,h₃⟩,
        Or.inr (mul_comm _ _)⟩
      linear_combination 3*t
    · have h₆ : IsCoprime 6 c := by
        rw [show (6:ℤ)=2*3 by norm_num]; exact h₂'.mul_left (Int.prime_three.coprime_iff_not_dvd.mpr h₃)
      obtain ⟨s,r,t⟩ := h₆.mul_left h
      refine ⟨1,r,a,6*(-s),c,Or.inl rfl,⟨?_,dvd_mul_right _ _,one_dvd _,one_dvd _⟩,
        Or.inr (mul_comm _ _)⟩
      linear_combination t

end Vision.Product
end

/- JetRing -/
section
noncomputable section
namespace Vision.Jet
open Polynomial AdjoinRoot
variable {p : ℕ} {S : Type} [CommRing S]

structure Chart (p : ℕ) where
  S : Type
  [comm : CommRing S]
  [ch : CharP S (p^3)]
  z : S
  x : S
  nil : (x^p)^p = 0
  root : z^p = 1
  orbit : ∑ i ∈ Finset.range p, z^i = 0
  cyclo : ∀ y : S, (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p
  factor : (∏ i ∈ Finset.range p, (X-C (z^i))) = X^p - 1
  g : (ZMod (p^3))[X] →+* S
  gx : g X = x^p
  inj : ∀ A B, A.natDegree < p → B.natDegree < p → g A = g B → A = B

theorem of_inj (f : S[X]) (hf : f.Monic) (pos : 0 < f.natDegree) :
    Function.Injective (AdjoinRoot.of f) := by
  intro a b h
  rw [← mk_C,← mk_C,mk_eq_mk,←map_sub] at h
  by_contra ne
  exact hf.not_dvd_of_natDegree_lt (C_ne_zero.mpr (sub_ne_zero.mpr ne))
    (by simpa using pos) h

theorem primitive_factor [IsDomain S] (hp : 0 < p) {z : S} (hz : IsPrimitiveRoot z p) :
    (∏ i ∈ Finset.range p, (X-C (z^i))) = X^p - 1 := by
  classical
  have inj : Set.InjOn (fun i : ℕ => z^i) ↑(Finset.range p) :=
    fun _ hi _ hj h => hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  have eq : (Finset.range p).image (fun i : ℕ => z^i) = nthRootsFinset p (1:S) := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.image_subset_iff.mpr (fun i _ => (Polynomial.mem_nthRootsFinset hp _).mpr ?_)
      rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    · rw [Finset.card_image_of_injOn inj,hz.card_nthRootsFinset,Finset.card_range]
  rw [X_pow_sub_one_eq_prod hp hz,←eq,Finset.prod_image inj]

theorem factor_of_orbit (pp : p.Prime) {z : S} (hs : ∑ i ∈ Finset.range p, z^i = 0) :
    (∏ i ∈ Finset.range p, (X-C (z^i))) = X^p - 1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let f := cyclotomic p ℤ
  let R := AdjoinRoot f
  let _ : IsDomain R := AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible pp.pos).prime
  have inj := of_inj f (cyclotomic.monic p ℤ)
    (by unfold f; rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr pp.pos)
  let _ : NeZero (p:R) := ⟨by
    intro h
    have h' : (p:ℤ) = 0 := inj (by rw [map_natCast,map_zero]; exact h)
    exact (Int.ofNat_ne_zero.mpr pp.ne_zero) h'⟩
  have hp : IsPrimitiveRoot (root f) p := by
    apply isRoot_cyclotomic_iff.mp
    simpa only [f,map_cyclotomic] using isRoot_root f
  have h : eval₂ (Int.castRingHom S) z f = 0 := by
    rw [eval₂_eq_eval_map]
    unfold f
    rw [map_cyclotomic,cyclotomic_prime]
    simpa [eval_finsetSum] using hs
  have e := congrArg (Polynomial.map (AdjoinRoot.lift _ _ h)) (primitive_factor pp.pos hp)
  simpa only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
    Polynomial.map_one,_root_.map_pow,lift_root] using e

theorem reverse_factor (z : S) (n : ℕ) :
    reflect n (∏ i ∈ Finset.range n, (X-C (z^i))) =
      (∏ i ∈ Finset.range n, (1-C (z^i)*X)) := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have deg : (∏ i ∈ Finset.range n, (X-C (z^i))).natDegree ≤ n := by
      refine (natDegree_prod_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun i _ => natDegree_X_sub_C_le (z^i))).trans (by simp)
    rw [Finset.prod_range_succ,Finset.prod_range_succ,reflect_mul _ _ deg (natDegree_X_sub_C_le _),
      ih,reflect_sub,reflect_one_X,reflect_C,pow_one]

theorem cyclo_of_orbit (pp : p.Prime) {z : S} (hs : ∑ i ∈ Finset.range p, z^i = 0)
    (y : S) : (∏ i ∈ Finset.range p, (1-z^i*y)) = 1-y^p := by
  have e := reverse_factor z p
  rw [factor_of_orbit pp hs,reflect_sub,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,reflect_one] at e
  simpa [eval_prod] using congrArg (eval y) e.symm

lemma chart_aux (pp : p.Prime) [Nontrivial S] [CharP S (p^3)]
    (z : S) (hs : ∑ i ∈ Finset.range p, z^i = 0)
    (f : ZMod (p^3) →+* S) (hf : Function.Injective f) : Nonempty (Chart p) := by
  let F : S[X] := X^(p*p)
  let j := AdjoinRoot.of F
  have hj : Function.Injective j := of_inj F (monic_X_pow _)
    (by unfold F; rw [natDegree_X_pow]; exact Nat.mul_pos pp.pos pp.pos)
  let _ : CharP (AdjoinRoot F) (p^3) := charP_of_injective_ringHom hj _
  let g := (AdjoinRoot.mk F).comp ((expand S p).toRingHom.comp (mapRingHom f))
  have hs' : ∑ i ∈ Finset.range p, (j z)^i = 0 := by simp only [←_root_.map_pow,←_root_.map_sum,hs,_root_.map_zero]
  have hp : z^p = 1 := by
    have he := geom_sum_mul z p
    rw [hs,zero_mul] at he
    exact sub_eq_zero.mp he.symm
  refine ⟨⟨AdjoinRoot F,j z,root F,?_,by rw [←_root_.map_pow,hp,_root_.map_one],hs',
    cyclo_of_orbit pp hs',factor_of_orbit pp hs',g,?_,?_⟩⟩
  · rw [←pow_mul,←mk_X,←_root_.map_pow,mk_eq_zero]
  · simp [g,expand_X]
  intro A B hA hB he
  change AdjoinRoot.mk F (expand S p (A.map f)) = AdjoinRoot.mk F (expand S p (B.map f)) at he
  rw [mk_eq_mk] at he
  apply Polynomial.map_injective f hf
  apply expand_injective pp.pos
  apply sub_eq_zero.mp
  by_contra h
  refine (show F.Monic from monic_X_pow _).not_dvd_of_natDegree_lt h ?_ he
  refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
  unfold F
  rw [natDegree_X_pow,natDegree_expand,natDegree_expand]
  exact max_lt (Nat.mul_lt_mul_of_pos_right (natDegree_map_le.trans_lt hA) pp.pos)
    (Nat.mul_lt_mul_of_pos_right (natDegree_map_le.trans_lt hB) pp.pos)

theorem chart (pp : p.Prime) : Nonempty (Chart p) := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero (p^3) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let _ : Fact (1 < p^3) := ⟨one_lt_pow₀ pp.one_lt (by decide)⟩
  let F := cyclotomic p (ZMod (p^3))
  have hj := of_inj F (cyclotomic.monic _ _)
    (by unfold F; rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr pp.pos)
  let _ : CharP (AdjoinRoot F) (p^3) := charP_of_injective_ringHom hj _
  let _ : Nontrivial (AdjoinRoot F) := Function.Injective.nontrivial hj
  refine chart_aux pp (root F) ?_ _ hj
  have h := AdjoinRoot.eval₂_root F
  rw [eval₂_eq_eval_map] at h
  rw [show F.map (AdjoinRoot.of F) = ∑ i ∈ Finset.range p, X^i by unfold F; rw [map_cyclotomic]; exact cyclotomic_prime _ _] at h
  simpa [eval_finsetSum] using h

private theorem cancel_uniformizer (n : ℕ) (Q U : S[X]) (hu : U.eval 0 = 1)
    (h : X^n ∣ Q.comp (X*U)) : X^n ∣ Q := by
  have xd (A : S[X]) : X ∣ A ↔ A.eval 0 = 0 := by rw [X_dvd_iff,←coeff_zero_eq_eval_zero]
  induction n generalizing Q with
  | zero => simp
  | succ n ih =>
    have hq : X ∣ Q := by
      have hd := dvd_trans (dvd_pow_self X (Nat.succ_ne_zero n)) h
      rw [xd,eval_comp] at hd
      rw [xd]
      simpa using hd
    obtain ⟨R,rfl⟩ := hq
    rw [mul_comp,X_comp,mul_assoc,pow_succ'] at h
    obtain ⟨V,hV⟩ := h
    rw [mul_assoc] at hV
    have hd : X^n ∣ U * R.comp (X*U) := by
      refine ⟨V,?_⟩
      ext i
      simpa only [coeff_X_mul] using congrArg (fun P : S[X] => P.coeff (i+1)) hV
    have hc : IsCoprime X U := by
      obtain ⟨W,hW⟩ := (xd _).mpr (show (U-1).eval 0 = 0 by simp [hu])
      exact ⟨-W,1,by linear_combination hW⟩
    rw [pow_succ']
    exact mul_dvd_mul_left X (ih R ((hc.pow_left : IsCoprime (X^n) U).dvd_of_dvd_mul_left hd))

theorem substitute {R : Type} [CommRing R] [Nontrivial R] (pp : p.Prime) (g : R[X] →+* S)
    (nil : (g X)^p = 0)
    (inj : ∀ A B, A.natDegree < p → B.natDegree < p → g A = g B → A = B)
    (U : R[X]) (hu : U.eval 0 = 1) :
    ∃ f : R[X] →+* S, f X = g (X*U) ∧ ∀ A B, A.natDegree < p → B.natDegree < p → f A = f B → A = B := by
  refine ⟨g.comp (compRingHom (X*U)), by simp, ?_⟩
  intro A B hA hB he
  let Q := (A-B).comp (X*U)
  have hQ : g Q = 0 := by
    rw [show Q = _ from sub_comp, _root_.map_sub]
    exact sub_eq_zero.mpr he
  have dvd : X^p ∣ Q := by
    apply (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mp
    apply inj
    · conv_rhs => rw [←natDegree_X_pow (R:=R) p]
      apply natDegree_modByMonic_lt _ (monic_X_pow _)
      intro e
      have h := congrArg natDegree e
      simp [pp.ne_zero] at h
    · simp [pp.pos]
    · have h := congrArg g (modByMonic_add_div Q (X^p))
      simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,nil,zero_mul,add_zero,hQ,
        _root_.map_zero] using h
  by_contra bad
  exact (monic_X_pow p).not_dvd_of_natDegree_lt (sub_ne_zero.mpr bad)
    (by rw [natDegree_X_pow]; exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hA hB))
    (cancel_uniformizer p _ _ hu dvd)

end Vision.Jet
end
end

/- Approx -/
section
noncomputable section
namespace Vision.Jet
open Polynomial Vision.Transfer Vision.Product Filter Function Function.Periodic Asymptotics
open scoped Topology
variable {p : ℕ} {f g u v : ℂ → ℂ}

private def Near (p : ℕ) (f g : ℂ → ℂ) :=
  ∃ a b, Tendsto f (comap Complex.im atTop) (𝓝 a) ∧ Tendsto g (comap Complex.im atTop) (𝓝 b) ∧
    (fun z => f z - g z) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p

private theorem Near.mul (a : Near p f g) (b : Near p u v) :
    Near p (fun z => f z * u z) (fun z => g z * v z) := by
  obtain ⟨l,r,hf,hg,h⟩ := a
  obtain ⟨l',r',hu,hv,k⟩ := b
  refine ⟨_,_,hf.mul hu,hg.mul hv,?_⟩
  apply ((h.mul (hu.isBigO_one ℂ)).add (k.mul (hg.isBigO_one ℂ))).congr
  · intro z; ring
  · intro z; simp

private theorem Near.const (p : ℕ) (a : ℂ) : Near p (fun _ => a) (fun _ => a) := by
  refine ⟨a,a,tendsto_const_nhds,tendsto_const_nhds,?_⟩
  simp only [sub_self]
  exact isBigO_zero _ _

private theorem Near.sub (a : Near p f g) (c : ℂ) :
    Near p (fun z => c-f z) (fun z => c-g z) := by
  obtain ⟨l,r,hf,hg,h⟩ := a
  refine ⟨_,_,hf.const_sub c,hg.const_sub c,?_⟩
  apply h.neg_left.congr_left
  intro z; ring

private theorem Near.prod (s : Finset ℕ) (a b : ℕ → ℂ → ℂ)
    (h : ∀ i ∈ s, Near p (a i) (b i)) :
    Near p (fun z => ∏ i ∈ s, a i z) (fun z => ∏ i ∈ s, b i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using Near.const p 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

private theorem theta_tail : (fun z => theta z - 1) =O[(comap Complex.im atTop)] (qParam 1) := by
  obtain ⟨a,b⟩ := thetaApprox 1 (by decide)
  simp only [pow_one] at b
  have c : (fun z => (qParam 1) z - (0:ℂ)) =O[(comap Complex.im atTop)] (qParam 1) := by simpa using isBigO_refl (qParam 1) (comap Complex.im atTop)
  have d := eval_change q_limit (tendsto_const_nhds (x:=(0:ℂ))) c
    ((thetaU 1).map (Int.castRingHom ℂ))
  have e : ((thetaU 1).map (Int.castRingHom ℂ)).eval 0 = 1 := by
    have t := eval₂_at_apply (p:=thetaU 1) (Int.castRingHom ℂ) 0
    simpa [eval_map,a] using t
  apply (b.add d).congr_left
  intro z; rw [e]; ring

private theorem theta_front (pp : p.Prime) :
    Near p (fun z => theta (p*z)) (fun _ => 1) := by
  have h : Tendsto (fun z : ℂ => p*z) (comap Complex.im atTop) (comap Complex.im atTop) := point_limit pp none
  refine ⟨1,1,limits.1.comp h,tendsto_const_nhds,?_⟩
  apply (theta_tail.comp_tendsto h).congr_right
  intro z
  simp only [comp_apply,qParam,←Complex.exp_nat_mul]
  congr 1; ring

private theorem theta_inv (pp : p.Prime) :
    Near p (fun z => (theta z)⁻¹) (ev (geo (p*p) (thetaU (p*p)))) := by
  have hp := Nat.mul_pos pp.pos pp.pos
  have ht := thetaApprox (p*p) hp
  have ht' : Approx (p*p) theta (thetaU (p*p)) := ⟨ht.1,limits.1,ht.2⟩
  have hi := ht'.inv hp
  refine ⟨_,_,hi.2.1,ev_limit _,hi.2.2.trans ?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [q_limit.norm.eventually_le_const (by norm_num : ‖(0:ℂ)‖ < 1)] with z hz
  rw [one_mul,norm_pow,norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hz (Nat.le_mul_of_pos_right _ pp.pos)

private theorem theta_inner (pp : p.Prime) (i : ℕ) (hi : i < p) :
    Near p (fun z => theta ((z+i)/p)) (fun z => ev (thetaU (p*p)) ((z+i)/p)) := by
  have h : Tendsto (fun z : ℂ => (z+i)/p) (comap Complex.im atTop) (comap Complex.im atTop) := point_limit pp (some ⟨i,hi⟩)
  refine ⟨1,_,limits.1.comp h,(ev_limit _).comp h,?_⟩
  apply ((thetaApprox (p*p) (Nat.mul_pos pp.pos pp.pos)).2.comp_tendsto h).congr_right
  intro z
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  simp only [comp_apply,pow_mul,qParam,Complex.ofReal_one]
  congr 1
  rw [←Complex.exp_nat_mul,show (p:ℂ) * (2 * Real.pi * Complex.I * ((z+i)/p) / 1) =
      2 * Real.pi * Complex.I * z / 1 + i * (2 * Real.pi * Complex.I) by field_simp,
      Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]

private theorem mapped (P : ℤ[X][X]) (x y : ℂ) :
    atPoint P x y = (P.map ((evalRingHom y).comp (mapRingHom (Int.castRingHom ℂ)))).eval x := by
  have h := eval_map_apply (p:=reduce P ℂ) (evalRingHom y) (C x)
  simp only [coe_evalRingHom,eval_C,reduce,Polynomial.map_map] at h
  exact h.symm

private theorem formal_eval (pp : p.Prime) (x z : ℂ) (U V : ℤ[X]) :
    atPoint (integral p U V) x ((qParam 1) z) =
      (1-1*ev V z*x) * ∏ i ∈ Finset.range p, ((p:ℂ)^2-ev U ((z+i)/p)*ev V z*x) := by
  let g := (evalRingHom ((qParam 1) z)).comp (mapRingHom (Int.castRingHom ℂ))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  let w := (qParam 1) (z/p)
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have hg : g X = w^p := by
    simp only [g,RingHom.comp_apply,coe_mapRingHom,map_X,coe_evalRingHom,eval_X,w,
      qParam,←Complex.exp_nat_mul]
    congr 1; field_simp
  have hw (i : ℕ) : ζ^i * w = (qParam 1) ((z+i)/p) := by
    unfold ζ w qParam
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1; simp only [Complex.ofReal_one]; ring
  rw [mapped,integral_map pp.pos ζ w (scaled pp.pos ζ w (complex_roots_prod pp.pos)) U V g hg,
    eval_mul,eval_prod]
  simp only [eval_add,eval_one,eval_mul,eval_C,eval_X,hw,g,RingHom.comp_apply,coe_mapRingHom,
    coe_evalRingHom,ev,sub_eq_add_neg,neg_mul,one_mul]

theorem approx (pp : p.Prime) (hp : 5 ≤ p) (x : ℂ) :
    (fun z => atPoint (integral p (thetaU (p*p)) (geo (p*p) (thetaU (p*p)))) x ((qParam 1) z) -
      normProduct p z x) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
  let U := thetaU (p*p)
  let V := geo (p*p) U
  have hinv := theta_inv pp
  have fr := (((theta_front pp).mul hinv).mul (Near.const p x)).sub 1
  have prod := Near.prod (p:=p) (Finset.range p)
    (fun i z => (p:ℂ)^2-theta ((z+i)/p)*(theta z)⁻¹*x)
    (fun i z => (p:ℂ)^2-ev U ((z+i)/p)*ev V z*x)
    (fun i hi => (((theta_inner pp i (Finset.mem_range.mp hi)).mul hinv).mul
      (Near.const p x)).sub _)
  obtain ⟨_,_,_,_,h⟩ := fr.mul prod
  apply h.neg_left.congr'
  · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    rw [formal_eval pp,shift pp hp slash_proved z x 0 hz]
    simp only [Int.cast_zero,add_zero,div_eq_mul_inv,U,V,neg_sub]
  · exact EventuallyEq.rfl
end Vision.Jet
end
end

/- DombJet -/
section
noncomputable section
namespace Vision.Jet
open Polynomial Filter Function.Periodic Asymptotics Vision.Product
open scoped Topology

def atF (p : ℕ) (z : ℂ) := ((PowerSeries.trunc p (Modular.F ℤ)).map (Int.castRingHom ℂ)).eval z

theorem dvd_of_bigO (p : ℕ) (P : ℤ[X]) (h : ev P =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p) :
    X^p ∣ P := by
  induction p generalizing P with
  | zero => simp
  | succ p ih =>
    have ht : Tendsto (fun r : ℝ => (r:ℂ)*Complex.I) atTop (comap Complex.im atTop) := by
      rw [tendsto_comap_iff]
      simp [Function.comp_def]; exact tendsto_id
    let _ : NeBot (comap Complex.im atTop) := ht.neBot
    have t := q_limit.pow (p+1)
    rw [zero_pow (by omega : p+1 ≠ 0)] at t
    have e : P.eval 0 = 0 := by exact_mod_cast tendsto_nhds_unique (ev_limit P) (h.trans_tendsto t)
    have hd : X ∣ P := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,e]
    obtain ⟨R,rfl⟩ := hd
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply ih
    obtain ⟨c,hc⟩ := h.bound
    apply IsBigO.of_bound c
    filter_upwards [hc] with z hz
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (qParam_ne_zero (h:=1) z))
    rw [ev,Polynomial.map_mul,map_X,eval_mul,eval_X,norm_mul,mul_comm ‖(qParam 1) z‖,pow_succ,
      norm_mul,← mul_assoc] at hz
    exact hz

theorem dvd_of_approx (p : ℕ) (hp : 0 < p)
    (h : (fun z : ℂ => theta z - atF p (tDomb z)) =O[(comap Complex.im atTop)] fun z => qParam 1 z ^ p) :
    X^p ∣ thetaU (p*p) - (PowerSeries.trunc p (Modular.F ℤ)).comp (X*tU p) := by
  apply dvd_of_bigO
  have hq : (fun z : ℂ => (qParam 1) z ^ (p*p)) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
    have he : p*p-p+p = p*p := Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hp)
    apply (((q_limit.pow (p*p-p)).isBigO_one ℂ).mul (isBigO_refl (fun z => (qParam 1) z ^ p) (comap Complex.im atTop))).congr
    · intro z; rw [←pow_add,he]
    · intro z; simp
  have t := (thetaApprox (p*p) (Nat.mul_pos hp hp)).2.trans hq
  have u := eval_change limits.2 (ev_limit (X*tU p)) (tApprox p hp).2
    ((PowerSeries.trunc p (Modular.F ℤ)).map (Int.castRingHom ℂ))
  apply ((h.sub t).add u).congr_left
  intro z
  simp only [ev,atF,Polynomial.map_sub,Polynomial.map_comp,eval_sub,eval_comp]
  ring

end Vision.Jet
end
end

/- Unique -/
section
noncomputable section
namespace Vision.Series
open Polynomial

private theorem theta_diff (n : ℕ) (f g Q : ℤ[X]) (h : f-g=X^n*Q) :
    θ f - θ g = X^n * ((n:ℤ[X])*Q + θ Q) := by
  have eq : θ (X^n) = X^n * (n:ℤ[X]) := by
    ext i
    rw [theta_coeff,← C_eq_natCast,coeff_mul_C,coeff_X_pow]
    split_ifs with hi
    · subst i; simp
    · simp
  calc
    _ = θ (f-g) := by simp only [θ,map_sub,mul_sub]
    _ = θ (X^n)*Q + X^n*θ Q := by rw [h]; unfold θ; rw [derivative_mul]; ring
    _ = _ := by rw [eq]; ring

set_option maxHeartbeats 800000 in
theorem uniqueIntegral (p : ℕ) (a b c f g : ℤ[X])
    (ha : a.eval 0 = 1) (hb : b.eval 0 = 0) (hc : c.eval 0 = 0)
    (hf : f.eval 0 = 1) (hg : g.eval 0 = 1)
    (h : X^p ∣ (2*a*f*θ (θ f)-a*(θ f)^2+b*f*θ f+c*f^2) -
      (2*a*g*θ (θ g)-a*(θ g)^2+b*g*θ g+c*g^2)) : X^p ∣ f-g := by
  induction p with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      rw [pow_one,X_dvd_iff, coeff_zero_eq_eval_zero,eval_sub,hf,hg,sub_self]
    obtain ⟨Q,e⟩ := ih (dvd_trans (pow_dvd_pow X (Nat.le_succ n)) h)
    let R := (n:ℤ[X])*Q + θ Q
    let S := (n:ℤ[X])*R + θ R
    have er : θ f-θ g=X^n*R := theta_diff n f g Q e
    have es : θ (θ f)-θ (θ g)=X^n*S := theta_diff n _ _ R er
    let D := 2*a*(f*S+Q*θ (θ g)) - a*(θ f+θ g)*R + b*(f*R+Q*θ g)+c*(f+g)*Q
    have hd : (2*a*f*θ (θ f)-a*(θ f)^2+b*f*θ f+c*f^2) -
      (2*a*g*θ (θ g)-a*(θ g)^2+b*g*θ g+c*g^2) = X^n*D := by
      unfold D
      linear_combination 2*a*f*es + (b*f-a*(θ f+θ g))*er + (2*a*θ (θ g)+b*θ g+c*(f+g))*e
    rw [hd,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero n X_ne_zero),X_dvd_iff,coeff_zero_eq_eval_zero] at h
    have eQ : Q.eval 0 = 0 := by
      simpa [D,S,R,θ,ha,hb,hc,hf,hn] using h
    rw [e,pow_succ]
    apply mul_dvd_mul_left
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
end Vision.Series
end
end

/- Assembly -/
section
noncomputable section
namespace Vision.Jet
open Vision.Product Vision.Transfer Polynomial
variable {p : ℕ}

private theorem trunc_reduce (p : ℕ) : PowerSeries.trunc p (Modular.F (ZMod (p^3))) =
    (PowerSeries.trunc p (Modular.F ℤ)).map (Int.castRingHom _) := by
  ext i
  by_cases h : i < p <;> simp [coeff_map,PowerSeries.coeff_trunc,Modular.F,h]

private theorem eval_cast {S : Type} [CommRing S] (g : (ZMod (p^3))[X] →+* S)
    (P : ℤ[X]) : g (P.map (Int.castRingHom _)) = (P.map (Int.castRingHom S)).eval (g X) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add,map_add,eval_add,ha,hb]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    simp [eq_intCast]

theorem assembly (pp : p.Prime) (hp : 5 ≤ p)
    (hd : (X:ℤ[X])^p ∣ thetaU (p*p) - (PowerSeries.trunc p (Modular.F ℤ)).comp (X*tU p))
    (T : ℤ[X][X])
    (hi : ∀ i, (T.coeff i).natDegree < p ∧ X^p ∣
      (integral p (thetaU (p*p)) (geo (p*p) (thetaU (p*p)))).coeff i -
        (T.coeff i).comp (X*tU p)) : Shape p (reduce T (ZMod (p^3))) := by
  obtain ⟨a⟩ := chart pp
  letI := a.comm
  letI := a.ch
  haveI : Fact (1 < p^3) := ⟨one_lt_pow₀ (by omega) (by decide)⟩
  haveI : Nontrivial a.S := by
    refine ⟨a.g 0,a.g 1,?_⟩
    intro h
    exact zero_ne_one (a.inj 0 1 (by simp [pp.pos]) (by simp [pp.pos]) h)
  have nil : (a.g X)^p = 0 := by rw [a.gx,a.nil]
  have hu : ((tU p).map (Int.castRingHom (ZMod (p^3)))).eval 0 = 1 := by
    simpa [eval_map,(tApprox p pp.pos).1] using
      eval₂_at_apply (p:=tU p) (Int.castRingHom (ZMod (p^3))) 0
  obtain ⟨f,hf,inj⟩ := substitute pp a.g nil a.inj _ hu
  have hf' : f X = a.g ((X*tU p).map (Int.castRingHom _)) := by
    rw [Polynomial.map_mul,map_X,hf]
  obtain ⟨he,deg⟩ := lift _ T (tU p) f a.g hf' nil hi
  have hb := etaAt pp (a.x^p) (by rw [a.nil,zero_pow pp.ne_zero])
  have hs (i : ℕ) : ((a.z^i*a.x)^p)^p = 0 := by
    rw [mul_pow,mul_pow,a.nil,mul_zero]
  apply shape pp hp
  refine ⟨{
    S := a.S, z := a.z, x := a.x, nil := a.nil, root := a.root, orbit := a.orbit,
    cyclo := a.cyclo, f := f, inj := inj, degree := deg,
    U := (thetaU (p*p)).map (Int.castRingHom a.S),
    V := (geo (p*p) (thetaU (p*p))).map (Int.castRingHom a.S),
    theta := ?_, inverse := hb.2, shifted := fun i _ => (etaAt pp _ (hs i)).2,
    base := hb.1, eta := fun i _ => (etaAt pp _ (hs i)).1, product := ?_ }⟩
  · rw [trunc_reduce,commute f a.g _ hf',←a.gx,←eval_cast]
    obtain ⟨R,hr⟩ := hd
    have h := congrArg (fun Q : ℤ[X] => a.g (Q.map (Int.castRingHom _))) hr
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,
      map_sub,map_mul,map_pow,nil,zero_mul] at h
    exact (sub_eq_zero.mp h).symm
  · rw [he,reduce,map_map]
    let G := a.g.comp (mapRingHom (Int.castRingHom (ZMod (p^3))))
    have hg : G X = a.x^p := by simp [G,a.gx]
    rw [integral_map pp.pos a.z a.x (scaled pp.pos _ _ a.factor) _ _ G hg]
    simp only [G,RingHom.comp_apply,coe_mapRingHom,eval_cast,a.gx]

end Vision.Jet
end
end

/- DombAnalytic -/
section
noncomputable section
namespace Vision.Product
open Filter Function.Periodic Asymptotics ModularForm
open scoped Topology

def sParam (z : ℂ) := (theta (2*z)/theta z-1)/4

set_option maxHeartbeats 1200000 in
theorem theta_dup (z : ℂ) (hz : 0 < z.im) :
    theta z = Param.C z ^ 2 ∧ theta (2*z) = Param.BB z * Param.C z := by
  obtain ⟨_,hb,hc⟩ := Param.formulas_proved z hz
  obtain ⟨_,hb',hc'⟩ := Param.formulas_proved (3*z) (by norm_num; positivity)
  have n1 := eta_ne_zero (z:=z) hz
  have n2 := eta_ne_zero (z:=2*z) (by norm_num; positivity)
  have n3 := eta_ne_zero (z:=3*z) (by norm_num; positivity)
  have n4 := eta_ne_zero (z:=4*z) (by norm_num; positivity)
  have n6 := eta_ne_zero (z:=2*(3*z)) (by norm_num; positivity)
  have n12 := eta_ne_zero (z:=4*(3*z)) (by norm_num; positivity)
  unfold theta Param.C Param.BB
  rw [hb,hc,hb',hc',
      show 6*z=2*(3*z) by ring,show 2*(2*z)=4*z by ring,
      show 6*(2*z)=4*(3*z) by ring,show 3*(2*z)=2*(3*z) by ring]
  constructor
  all_goals
    generalize eta z = a at n1 ⊢
    generalize eta (2*z) = b at n2 ⊢
    generalize eta (3*z) = c at n3 ⊢
    generalize eta (4*z) = d at n4 ⊢
    generalize eta (2*(3*z)) = e at n6 ⊢
    generalize eta (4*(3*z)) = f at n12 ⊢
    field_simp [n1,n2,n3,n4,n6,n12]

theorem parametrization (z : ℂ) (hz : 0 < z.im) :
    tDomb z = sParam z*(1+4*sParam z) ∧
    tDomb (2*z) = sParam z^2/(1+4*sParam z) ∧
    theta (2*z) = (1+4*sParam z)*theta z := by
  obtain ⟨nb,nc,h,h2⟩ := Param.express Param.formulas_proved z hz
  obtain ⟨a,b⟩ := theta_dup z hz
  have eq : 1+4*sParam z = Param.BB z / Param.C z := by
    unfold sParam
    rw [a,b]
    field_simp
    ring
  rw [h,h2,Param.degree_three z hz,a,b,eq]
  unfold sParam
  rw [a,b]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem twice : Tendsto (fun z : ℂ => 2*z) (comap Complex.im atTop) (comap Complex.im atTop) := by
  rw [tendsto_comap_iff]
  norm_num [Function.comp_def]
  exact tendsto_comap.const_mul_atTop (by norm_num)

theorem s_limit : Tendsto sParam (comap Complex.im atTop) (𝓝 0) := by
  have h := (((limits.1.comp twice).div limits.1 (by simp)).sub_const 1).div_const 4
  norm_num at h
  exact h

theorem q_twice (z : ℂ) : (qParam 1) (2*z) = (qParam 1) z ^ 2 := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem t_big : tDomb =O[(comap Complex.im atTop)] (qParam 1) := by
  have eq (z : ℂ) : qParam 24 z ^ 24 = (qParam 1) z := by
    unfold qParam; rw [←Complex.exp_nat_mul]; push_cast; congr 1; ring
  apply ((isBigO_refl (qParam 1) (comap Complex.im atTop)).mul (unit_limit.isBigO_one ℂ)).congr
  · intro z; rw [t_formula,eq]
  · intro z; simp

theorem s_big : sParam =O[(comap Complex.im atTop)] (qParam 1) := by
  have h := ((tendsto_const_nhds (x:=(1:ℂ))).add (s_limit.const_mul 4)).inv₀ (by simp)
  have h' := t_big.mul (h.isBigO_one ℂ)
  simp only [mul_one] at h'
  apply h'.congr'
  · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    obtain ⟨he,_,hθ⟩ := parametrization z hz
    have ne := theta_ne (2*z) (by norm_num; positivity)
    rw [hθ] at ne
    rw [he,mul_assoc,mul_inv_cancel₀ (left_ne_zero_of_mul ne),mul_one]
  · exact Filter.EventuallyEq.rfl

open Polynomial
private def u (z : ℂ) := 1 + 4*sParam z
private def v (p : ℕ) (z : ℂ) := (geo p (1+4*X)).eval₂ (Int.castRingHom ℂ) (sParam z)
private theorem ulimit : Tendsto u (comap Complex.im atTop) (𝓝 1) := by
  simpa [u] using! ((tendsto_const_nhds (x:=(1:ℂ))).add (s_limit.const_mul 4))
private theorem une (z : ℂ) (hz : 0 < z.im) : u z ≠ 0 := by
  have ne := theta_ne (2*z) (by norm_num; positivity)
  rw [(parametrization z hz).2.2] at ne
  exact left_ne_zero_of_mul ne

private theorem inverse_err (p : ℕ) :
    (fun z => -(sParam z ^ 2 * v p z) - -tDomb (2*z)) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
  have h₁ := ((s_big.const_mul_left (-4)).pow p).mul ((s_limit.pow 2).isBigO_one ℂ)
  have h₂ := h₁.mul ((ulimit.inv₀ (by simp)).isBigO_one ℂ)
  simp only [mul_one] at h₂
  apply h₂.congr'
  · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    have he : v p z * u z = 1 - (-4*sParam z)^p := by
      have h : geo p (1+4*X) * (1+4*X) = 1 - (1-(1+4*X))^p := by
        simpa only [sub_sub_cancel,geo] using geom_sum_mul_neg (1-(1+4*X : ℤ[X])) p
      have h' := congrArg (eval₂ (Int.castRingHom ℂ) (sParam z)) h
      simp only [eval₂_mul,eval₂_add,eval₂_ofNat,eval₂_one,eval₂_X,eval₂_sub,eval₂_pow,
        show 1-(1+4*sParam z) = -4*sParam z by ring] at h'
      exact h'
    rw [(parametrization z hz).2.1]
    change _ = -(sParam z ^ 2 * v p z) - -(sParam z ^ 2 / u z)
    have hu := une z hz
    field_simp
    linear_combination sParam z ^ 2 * he
  · exact Filter.EventuallyEq.rfl

private theorem evs (R : ℤ[X]) :
    Tendsto (fun z => R.eval₂ (Int.castRingHom ℂ) (sParam z)) (comap Complex.im atTop)
      (𝓝 ((R.map (Int.castRingHom ℂ)).eval 0)) := by
  simp only [←eval_map]
  exact (R.map (Int.castRingHom ℂ)).differentiable.continuous.continuousAt.tendsto.comp s_limit

private theorem recurrence (p : ℕ) (F : ℤ[X])
    (hd : X^p ∣ (1+4*X)*F.comp (-(X*(1+4*X))) - F.comp (-(X^2*geo p (1+4*X)))) :
    (fun z => u z * F.eval₂ (Int.castRingHom ℂ) (-tDomb z) -
      F.eval₂ (Int.castRingHom ℂ) (-tDomb (2*z))) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
  obtain ⟨R,hR⟩ := hd
  have h₁ := (s_big.pow p).mul ((evs R).isBigO_one ℂ)
  simp only [mul_one] at h₁
  have h₂ := eval_change (((s_limit.pow 2).mul (evs (geo p (1+4*X)))).neg)
    (limits.2.comp twice).neg (inverse_err p) (F.map (Int.castRingHom ℂ))
  apply (h₁.add h₂).congr'
  · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    have he := congrArg (eval₂ (Int.castRingHom ℂ) (sParam z)) hR
    simp only [eval₂_mul,eval₂_add,eval₂_ofNat,eval₂_one,eval₂_X,eval₂_sub,eval₂_pow,
      eval₂_comp,eval₂_neg] at he
    rw [(parametrization z hz).1]
    simp only [eval_map,Function.comp_def,u]
    linear_combination -he
  · exact Filter.EventuallyEq.rfl

private theorem theta_first : (fun z => theta z - 1) =O[(comap Complex.im atTop)] (qParam 1) := by
  obtain ⟨h0,h⟩ := thetaApprox 1 (by decide)
  simp only [pow_one] at h
  have hh := eval_change q_limit (tendsto_const_nhds (x:=(0:ℂ)))
    (show (fun z => (qParam 1) z - 0) =O[(comap Complex.im atTop)] (qParam 1) by simp; exact isBigO_refl _ _) ((thetaU 1).map (Int.castRingHom ℂ))
  have hz : ((thetaU 1).map (Int.castRingHom ℂ)).eval 0 = 1 := by
    rw [eval_map]
    simpa [h0] using (eval₂_at_apply (p:=thetaU 1) (Int.castRingHom ℂ) 0)
  apply (h.add hh).congr_left
  intro z
  rw [hz]
  ring

private theorem weaker {m n : ℕ} (h : m ≤ n) :
    (fun z => (qParam 1) z ^ n) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  apply ((isBigO_refl (fun z => (qParam 1) z^m) (comap Complex.im atTop)).mul ((q_limit.pow k).isBigO_one ℂ)).congr
  · intro z; rw [pow_add]
  · intro z; simp

private theorem iterate_err {f : ℂ → ℂ} {p : ℕ} (h₁ : f =O[(comap Complex.im atTop)] (qParam 1))
    (hr : (fun z => f (2*z) - u z * f z) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p)
    (n : ℕ) (hn : 1 ≤ n) (hp : n ≤ p) : f =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ n := by
  induction n,hn using Nat.le_induction with
  | base => simpa using h₁
  | succ n hn ih =>
    have hd := (ih (by omega)).comp_tendsto twice
    have he : (fun z => f (2*z)) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ (n+1) := by
      apply hd.trans
      apply (weaker (show n+1 ≤ 2*n by omega)).congr_left
      intro z; simp only [Function.comp_def,q_twice,pow_mul]
    have hu := (he.sub (hr.trans (weaker hp))).mul ((ulimit.inv₀ (by simp)).isBigO_one ℂ)
    simp only [mul_one] at hu
    apply hu.congr'
    · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
      rw [sub_sub_cancel,mul_comm (u z),mul_assoc,mul_inv_cancel₀ (une z hz),mul_one]
    · exact Filter.EventuallyEq.rfl

theorem approximate_F (p : ℕ) (hp : 2 ≤ p)
    (hd : X^p ∣ (1+4*X)*(Series.F p).comp (-(X*(1+4*X))) -
        (Series.F p).comp (-(X^2*geo p (1+4*X)))) :
    (fun z => theta z - (Series.F p).eval₂ (Int.castRingHom ℂ) (-tDomb z))
      =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
  apply iterate_err _ _ p (by omega) le_rfl
  · have h0 : (Series.F p).eval 0 = 1 := by
      rw [←coeff_zero_eq_eval_zero,Series.coeff_F,if_pos (by omega)]
      simp [OMA.S_mo_497120.D]
    have hz : ((Series.F p).map (Int.castRingHom ℂ)).eval 0 = 1 := by
      rw [eval_map]
      simpa [h0] using (eval₂_at_apply (p:=Series.F p) (Int.castRingHom ℂ) 0)
    have hb := eval_change limits.2.neg (tendsto_const_nhds (x:=(0:ℂ)))
      (show (fun z => -tDomb z - 0) =O[(comap Complex.im atTop)] (qParam 1) by simpa using t_big.neg_left)
      ((Series.F p).map (Int.castRingHom ℂ))
    apply (theta_first.sub hb).congr_left
    intro z; rw [hz,eval_map]; ring
  · apply (recurrence p _ hd).congr'
    · filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0:ℝ))] with z hz
      rw [(parametrization z hz).2.2]
      unfold u; ring
    · exact Filter.EventuallyEq.rfl


theorem atF_eq (p : ℕ) (z : ℂ) :
    Jet.atF p z = (Series.F p).eval₂ (Int.castRingHom ℂ) (-z) := by
  unfold Jet.atF Series.F
  rw [eval_map,PowerSeries.eval₂_trunc_eq_sum_range,eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,neg_eq_neg_one_mul z,mul_pow]
  simp [Modular.F,eval₂_pow]
  ring

theorem dombApprox (p : ℕ) (hp : 2 ≤ p)
    (hd : X^p ∣ (1+4*X)*(Series.F p).comp (-(X*(1+4*X))) -
        (Series.F p).comp (-(X^2*geo p (1+4*X)))) :
    (fun z => theta z - Jet.atF p (tDomb z)) =O[(comap Complex.im atTop)] fun z => (qParam 1) z ^ p := by
  simp only [atF_eq]
  exact approximate_F p hp hd

end Vision.Product
end
end

/- Pullback -/
section
noncomputable section
namespace Vision.Series
open Polynomial Product

def u : ℤ[X] := 1+4*X
def a : ℤ[X] := (1+4*X+16*X^2)*u^2
def b : ℤ[X] := (4*X+32*X^2)*u^2
def c : ℤ[X] := 256*X^4+32*X^2*u
def J (f : ℤ[X]) := 2*a*f*θ (θ f)-a*(θ f)^2+b*f*θ f+c*f^2

set_option maxHeartbeats 4000000 in
theorem lowI (p : ℕ) (hp : 2 ≤ p) : X^p ∣ I (F p) := by
  rw [X_pow_dvd_iff]
  intro n hn
  by_cases h : n = 0
  · subst n; simp [coeff_zero_eq_eval_zero,I,A,B,θ]
  have eq := scaled p n hp
  rw [if_neg (by omega),if_neg (by omega)] at eq
  simpa [h] using eq

def proj (p : ℕ) := Ideal.Quotient.mk (Ideal.span ({(X:ℤ[X])^p} : Set ℤ[X]))
variable {p : ℕ}
set_option maxHeartbeats 4000000 in
theorem same {P Q : ℤ[X]} : proj p P = proj p Q ↔ X^p ∣ P-Q := by
  rw [←sub_eq_zero,←map_sub,proj,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

set_option maxHeartbeats 4000000 in
theorem times (A B : ℤ[X]) : θ (A*B)=θ A*B+A*θ B := by
  rw [θ,θ,θ,derivative_mul]; ring

set_option maxHeartbeats 4000000 in
theorem derivSame {P Q : ℤ[X]} (h : proj p P = proj p Q) : proj p (θ P) = proj p (θ Q) := by
  rw [same] at h ⊢
  obtain ⟨R,hr⟩ := h
  rw [show θ P-θ Q = θ (P-Q) by simp [θ,mul_sub],hr,times]
  apply dvd_add _ (dvd_mul_right _ _)
  apply dvd_mul_of_dvd_left
  cases p with
  | zero => simp
  | succ k =>
    rw [θ,derivative_pow, Nat.succ_sub_one]
    use C ((k+1:ℕ):ℤ) * derivative X
    ring

set_option maxHeartbeats 4000000 in
theorem chain {Y r : ℤ[X]} (h : proj p (u*θ Y) = proj p (r*Y)) (G : ℤ[X]) :
    proj p (u*θ (G.comp Y)) = proj p (r*(θ G).comp Y) := by
  have e := congrArg (fun t => t * proj p ((derivative G).comp Y)) h
  simp only [θ,derivative_comp,mul_comp,X_comp,map_mul] at e ⊢
  convert e using 1 <;> ring

set_option maxHeartbeats 4000000 in
theorem chain2 {Y r : ℤ[X]} (h : proj p (u*θ Y) = proj p (r*Y)) (G : ℤ[X]) :
    proj p (u^2*θ (θ (G.comp Y))) =
      proj p ((u*θ r-θ u*r)*(θ G).comp Y + r^2*(θ (θ G)).comp Y) := by
  have h1 := chain h G
  have h2 := chain h (θ G)
  have h3 := derivSame h1
  rw [times,times] at h3
  simp only [map_mul,map_add,map_sub,map_pow] at h1 h2 h3 ⊢
  linear_combination proj p u*h3 - proj p (θ u)*h1 + proj p r*h2

set_option maxHeartbeats 4000000 in
theorem zeroI (hp : 2 ≤ p) (Y : ℤ[X]) (hy : X ∣ Y) :
    proj p ((I (F p)).comp Y) = 0 := by
  obtain ⟨Q,hq⟩ := lowI p hp
  rw [hq,mul_comp,pow_comp,X_comp,proj,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy p) _

def K {R : Type} [CommRing R] (t f g h : R) :=
  2*(1-20*t+64*t^2)*f*h-(1-20*t+64*t^2)*g^2+(-20*t+128*t^2)*f*g+(64*t^2-8*t)*f^2

set_option maxHeartbeats 4000000 in
theorem Kzero (hp : 2 ≤ p) (Y : ℤ[X]) (hy : X ∣ Y) :
    K (proj p Y) (proj p ((F p).comp Y)) (proj p ((θ (F p)).comp Y))
      (proj p ((θ (θ (F p))).comp Y)) = 0 := by
  have h := zeroI hp Y hy
  have he : θ A = -20*X+128*X^2 := by simp [θ,A,derivative_mul,derivative_pow]; ring
  rw [I,he] at h
  simpa only [A,B,add_comp,sub_comp,mul_comp,pow_comp,neg_comp,X_comp,one_comp,
    ofNat_comp,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,map_natCast,Nat.cast_ofNat,K] using h

set_option maxHeartbeats 4000000 in
theorem leftAlg {R : Type} [CommRing R] (x f g h m n : R)
    (hi : K (-(x*(1+4*x))) f g h = 0)
    (hm : (1+4*x)*m = (1+8*x)*g)
    (hn : (1+4*x)^2*n = ((1+4*x)*(8*x)-4*x*(1+8*x))*g+(1+8*x)^2*h) :
    let u := 1+4*x
    let a := (1+4*x+16*x^2)*u^2
    let b := (4*x+32*x^2)*u^2
    let c := 256*x^4+32*x^2*u
    2*a*(u*f)*(4*x*f+2*(4*x)*m+u*n)-a*(4*x*f+u*m)^2+b*(u*f)*(4*x*f+u*m)+c*(u*f)^2=0 := by
  dsimp only
  rw [hm]
  unfold K at hi
  let u := 1+4*x
  let d := 1+4*x+16*x^2
  linear_combination u^2*hi + 2*d*u^2*f*hn + 16*d*x*u^2*f*hm

set_option maxHeartbeats 4000000 in
theorem rightAlg {R : Type} [CommRing R] (x y f g h m n : R)
    (hi : K y f g h = 0) (hy : (1+4*x)*y = -x^2)
    (hm : (1+4*x)*m = (2+4*x)*g)
    (hn : (1+4*x)^2*n = ((1+4*x)*(4*x)-4*x*(2+4*x))*g+(2+4*x)^2*h) :
    let u := 1+4*x
    let a := (1+4*x+16*x^2)*u^2
    let b := (4*x+32*x^2)*u^2
    let c := 256*x^4+32*x^2*u
    2*a*f*n-a*m^2+b*f*m+c*f^2=0 := by
  dsimp only
  let u := 1+4*x
  let d := 1+4*x+16*x^2
  have t : 4*u^2*K y f g h = 0 := by rw [hi,mul_zero]
  have e : 4*u^2*K y f g h =
      4*((u^2-20*u*(u*y)+64*(u*y)^2)*(2*f*h-g^2)+(-20*u*(u*y)+128*(u*y)^2)*f*g+
      (64*(u*y)^2-8*u*(u*y))*f^2) := by unfold K; ring
  rw [e,show u*y = -x^2 from hy] at t
  linear_combination t + 2*d*f*hn + ((4*x+32*x^2)*u*f-d*(u*m+(2+4*x)*g))*hm

set_option maxHeartbeats 4000000 in
theorem du : θ u = 4*X := by simp [θ,u,derivative_mul]; ring

set_option maxHeartbeats 4000000 in
theorem leftJ (hp : 2 ≤ p) : proj p (J (u*(F p).comp (-(X*u)))) = 0 := by
  let Y : ℤ[X] := -(X*u)
  let r : ℤ[X] := 1+8*X
  have ht : proj p (u*θ Y) = proj p (r*Y) := by
    congr 1
    simp [Y,r,u,θ,derivative_mul]
    ring
  have H := Kzero hp Y (dvd_neg.mpr (dvd_mul_right _ _))
  have h1 := chain ht (F p)
  have h2 := chain2 ht (F p)
  have hr : θ r = 8*X := by simp [r,θ,derivative_mul]; ring
  rw [du,hr] at h2
  have hd : θ (4*X) = 4*X := by simp [θ,derivative_mul]; ring
  change proj p (J (u*(F p).comp Y)) = 0
  have j (P : ℤ[X]) : θ (θ (u*P)) = 4*X*P+2*(4*X)*θ P + u*θ (θ P) := by
    rw [times,du,show ∀ f g, θ (f+g) = θ f+θ g by intros; simp [θ,mul_add],times (4*X) P,times u (θ P),du,hd]
    ring
  rw [J,j,times,du]
  simp only [a,b,c,r,u,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_neg] at h1 h2 ⊢
  change K (proj p (-(X*u))) _ _ _ = 0 at H
  rw [map_neg,map_mul,show proj p u = 1+4*proj p X by simp only [u,map_add,map_one,map_mul,map_ofNat]] at H
  exact leftAlg _ _ _ _ _ _ H h1 h2

def yy (p : ℕ) := -(X^2*geo p u)

set_option maxHeartbeats 4000000 in
theorem rightJ (hp : 2 ≤ p) : proj p (J ((F p).comp (yy p))) = 0 := by
  let r : ℤ[X] := 2+4*X
  have hy : proj p (u*yy p) = proj p (-(X^2)) := by
    have h : u*geo p u = 1-(1-u)^p := by
      rw [mul_comm]; simpa [geo] using geom_sum_mul_neg (1-u) p
    rw [same,yy,show u * -(X^2 * geo p u) - -X^2 = X^2 * (1-u)^p by
      linear_combination -X^2*h]
    rw [show 1-u = X*(-4) by unfold u; ring,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have ht : proj p (u*θ (yy p)) = proj p (r*yy p) := by
    have e := derivSame hy
    rw [times,du,show θ (-(X^2)) = 2*(-X^2) by simp [θ,derivative_pow]; ring] at e
    simp only [r,u,map_add,map_mul,map_one,map_ofNat] at e hy ⊢
    linear_combination e - 2*hy
  have H := Kzero hp (yy p) (dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
  have h1 := chain ht (F p)
  have h2 := chain2 ht (F p)
  have hr : θ r = 4*X := by simp [r,θ,derivative_mul]; ring
  rw [du,hr] at h2
  simp only [J,a,b,c,r,u,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_neg] at h1 h2 hy ⊢
  exact rightAlg _ _ _ _ _ _ _ H hy h1 h2

set_option maxHeartbeats 4000000 in
theorem duplication (p : ℕ) (hp : 2 ≤ p) : X^p ∣
    (1+4*X)*(F p).comp (-(X*(1+4*X))) - (F p).comp (-(X^2*geo p (1+4*X))) := by
  have hf : (F p).eval 0 = 1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_F,if_pos (by omega)]
    decide +kernel
  apply uniqueIntegral p a b c
  · simp [a,u]
  · simp [b]
  · simp [c,u]
  · simp [eval_comp,hf]
  · simp [eval_comp,hf]
  · exact same.mp ((leftJ hp).trans (rightJ hp).symm)
end Vision.Series
end
end

/- Universal -/
section
/-! The two specializations of one integral resultant. The argument applies
to every prime in the stated range and uses no numerical cutoff. -/
namespace Vision
open Polynomial Transfer Product

theorem integral_correspondence (p : ℕ) (pp : p.Prime) (hp : 5 ≤ p) :
    ∃ T : ℤ[X][X], Nonempty (Laws p T) ∧ Jet.Shape p (reduce T (ZMod (p^3))) := by
  let P := Jet.integral p (thetaU (p*p)) (geo (p*p) (thetaU (p*p)))
  obtain ⟨hu,ht⟩ := tApprox p pp.pos
  obtain ⟨T,hi,_⟩ := interpolate p pp.pos P (tU p) hu
  have hd := Jet.dvd_of_approx p pp.pos (dombApprox p (by omega) (Series.duplication p (by omega)))
  refine ⟨T,⟨⟨theta,tDomb,sign,?_,parameter_proved,slash_proved,theta_ne,?_⟩⟩,
    Jet.assembly pp hp hd T hi⟩
  · intro e he
    rcases he with rfl|rfl <;> decide
  · intro z k hz x
    obtain ⟨deg,err⟩ := jet_eval hi x ht (Jet.approx pp hp x)
    exact (global_eq pp hp T x deg err Product.classify z hz).trans
      (shift pp hp slash_proved z x k hz)

theorem prop410_universal (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1) :
    ∃ v : ZMod (p^3), IsUnit v ∧ ∀ z : ZMod (p^3), z^2 = 11*z-1 →
      MO497120CorrectionTransfer.dombValue p z = v := by
  obtain ⟨T,⟨L⟩,hT⟩ := integral_correspondence p pp (by omega)
  obtain ⟨x,_,hx,_⟩ := cubic_roots p pp hp h3 h13
  obtain ⟨d⟩ := setup p pp hp h3 h13 x hx
  have hu := value_unit d _ (L.sign _ d.level)
  exact ⟨_,hu,fun z hz => Jet.specialize hT z _ hu (common L d pp z hz)⟩

theorem cubic_universal (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (h3 : jacobiSym p 3 = 1) (h13 : jacobiSym p 13 = 1) : (p:ℤ)^3 ∣ U p := by
  obtain ⟨_,_,eq⟩ := prop410_universal p pp hp h3 h13
  obtain ⟨a,b,s,ha,hb⟩ := lucas_roots p pp hp h13
  exact exact_u p 3 pp hp a b s ha hb ((eq a ha).trans (eq b hb).symm)

theorem h1_universal : OMA.R_mo_497120_R1.H1 := by
  intro p pp hp
  exact assemble p pp hp (cubic_universal p pp hp)

end Vision
end


theorem OMA.solution : type_of% @OMA.S_mo_497120.main :=
  OMA.R_mo_497120_R1.main Vision.h1_universal MO497120H2.main
