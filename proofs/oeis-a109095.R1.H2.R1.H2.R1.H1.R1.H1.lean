import OMAReductions.R_oeis_a109095_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

-- Step oeis-a109095.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a109095.R1.H2.R1.H2.R1.H1.R1
-- Credit: @survexman
-- Hanson (1972): primorial m <= 3^m; verbatim port of the merged helper section of
-- proofs/Erdos699.erdos_699.R1.H1.lean (namespace renamed).

namespace A109095H1Port

open Finset

/- Section 1: Primorial and Hanson's elementary upper bound -/

/-- Product of all primes up to m. -/
def primorial (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p

lemma primorial_zero : primorial 0 = 1 := by
  simp [primorial, Nat.not_prime_zero]

lemma primorial_succ (m : ℕ) :
    primorial (m + 1) = if (m + 1).Prime then primorial m * (m + 1) else primorial m := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.prod_insert]
    · ring
    · simp
  · rfl

lemma primorial_mono {a b : ℕ} (h : a ≤ b) : primorial a ≤ primorial b := by
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp _
    simp only [Finset.mem_filter] at hp
    exact hp.2.one_le

lemma primorial_pos (m : ℕ) : 0 < primorial m := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma primorial_one : primorial 1 = 1 := by decide
lemma primorial_two : primorial 2 = 2 := by decide
lemma primorial_four : primorial 4 = 6 := by decide
lemma primorial_six : primorial 6 = 30 := by decide
lemma primorial_ten : primorial 10 = 210 := by decide

/-- Binary-tree iteration of a fallible step function: runs 2^d steps with recursion depth d. -/
def iterPow2 {α : Type*} (step : α → Option α) : ℕ → α → Option α
  | 0, s => step s
  | d + 1, s => (iterPow2 step d s).bind (iterPow2 step d)

/-- Fast composite witness check using the 12 primes <= 40 (since 41^2 = 1681 > 1664).
    Returns `true` if `k` is definitely not prime, `false` if `k` may be prime. -/
def isDefComposite (k : ℕ) : Bool :=
  k < 2 ||
  (2 < k && k % 2 == 0) || (3 < k && k % 3 == 0) || (5 < k && k % 5 == 0) ||
  (7 < k && k % 7 == 0) || (11 < k && k % 11 == 0) || (13 < k && k % 13 == 0) ||
  (17 < k && k % 17 == 0) || (19 < k && k % 19 == 0) || (23 < k && k % 23 == 0) ||
  (29 < k && k % 29 == 0) || (31 < k && k % 31 == 0) || (37 < k && k % 37 == 0)

lemma not_isDefComposite_of_prime {k : ℕ} (hk : k.Prime) : isDefComposite k = false := by
  have h1 : ¬ (k < 2) := by have := hk.two_le; omega
  have hdiv : ∀ p, 1 < p → p < k → ¬ (k % p = 0) := by
    intro p hp1 hpk hmod
    have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hk.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega
  have hpair : ∀ p, 1 < p → (p < k && k % p == 0) = false := by
    intro p hp1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    by_cases hpk : p < k
    · right; exact hdiv p hp1 hpk
    · left; exact hpk
  unfold isDefComposite
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, h1, not_false_eq_true,
    hpair 2 (by norm_num), hpair 3 (by norm_num), hpair 5 (by norm_num),
    hpair 7 (by norm_num), hpair 11 (by norm_num), hpair 13 (by norm_num),
    hpair 17 (by norm_num), hpair 19 (by norm_num), hpair 23 (by norm_num),
    hpair 29 (by norm_num), hpair 31 (by norm_num), hpair 37 (by norm_num), and_self]

/-- State for checking primorial(k) * den^k <= num^k incrementally (upper-bound invariant). -/
structure PrimState where
  k : ℕ
  acc : ℕ
  pDen : ℕ
  pNum : ℕ

def primStep (num den : ℕ) (s : PrimState) : Option PrimState :=
  let k' := s.k + 1
  let acc' := if isDefComposite k' then s.acc else s.acc * k'
  let pDen' := s.pDen * den
  let pNum' := s.pNum * num
  if acc' * pDen' ≤ pNum' then
    some ⟨k', acc', pDen', pNum'⟩
  else
    none

def PrimStateValid (num den : ℕ) (s : PrimState) : Prop :=
  primorial s.k ≤ s.acc ∧ s.pDen = den ^ s.k ∧ s.pNum = num ^ s.k

lemma iterPow2_primStep_sound (num den : ℕ) :
    ∀ d s t,
      PrimStateValid num den s →
      iterPow2 (primStep num den) d s = some t →
      PrimStateValid num den t ∧ t.k = s.k + 2 ^ d ∧
      ∀ m, s.k < m → m ≤ s.k + 2 ^ d → primorial m * den ^ m ≤ num ^ m
  | 0, s, t, hs, hrun => by
    simp only [iterPow2, primStep] at hrun
    set acc' := if isDefComposite (s.k + 1) then s.acc else s.acc * (s.k + 1)
    by_cases hle : acc' * (s.pDen * den) ≤ s.pNum * num
    · rw [if_pos hle] at hrun
      injection hrun with ht
      subst ht
      have hacc' : primorial (s.k + 1) ≤ acc' := by
        rw [primorial_succ]
        split_ifs with hp
        · have hnc := not_isDefComposite_of_prime hp
          simp only [acc', hnc, Bool.false_eq_true, ↓reduceIte]
          exact Nat.mul_le_mul_right (s.k + 1) hs.1
        · dsimp only [acc']
          split_ifs
          · exact hs.1
          · exact le_trans hs.1 (Nat.le_mul_of_pos_right _ (by omega))
      have hden' : s.pDen * den = den ^ (s.k + 1) := by rw [hs.2.1, pow_succ]
      have hnum' : s.pNum * num = num ^ (s.k + 1) := by rw [hs.2.2, pow_succ]
      refine ⟨⟨hacc', hden', hnum'⟩, by simp, ?_⟩
      intro m h1 h2
      have hm : m = s.k + 1 := by omega
      subst hm
      calc primorial (s.k + 1) * den ^ (s.k + 1)
          ≤ acc' * den ^ (s.k + 1) := Nat.mul_le_mul_right _ hacc'
        _ = acc' * (s.pDen * den) := by rw [hden']
        _ ≤ s.pNum * num := hle
        _ = num ^ (s.k + 1) := hnum'
    · rw [if_neg hle] at hrun
      simp at hrun
  | d + 1, s, t, hs, hrun => by
    simp only [iterPow2] at hrun
    cases h1 : iterPow2 (primStep num den) d s with
    | none => simp [h1] at hrun
    | some mid =>
      rw [h1] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨hmidV, hmidK, hmidB⟩ := iterPow2_primStep_sound num den d s mid hs h1
      obtain ⟨htV, htK, htB⟩ := iterPow2_primStep_sound num den d mid t hmidV hrun
      refine ⟨htV, by omega, ?_⟩
      intro m hlt hle
      by_cases hm : m ≤ mid.k
      · exact hmidB m hlt (by omega)
      · exact htB m (by omega) (by omega)

lemma iterPow2_primStep_chain (num den d : ℕ) (s₀ : PrimState) :
    ∀ n s,
      PrimStateValid num den s₀ →
      (Nat.repeat (fun o => o.bind (iterPow2 (primStep num den) d)) n (some s₀)) = some s →
      PrimStateValid num den s ∧ s.k = s₀.k + n * 2 ^ d ∧
      ∀ m, s₀.k < m → m ≤ s₀.k + n * 2 ^ d → primorial m * den ^ m ≤ num ^ m
  | 0, s, hs₀, hrun => by
    simp only [Nat.repeat, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hs₀, by simp, fun m h1 h2 => by omega⟩
  | n + 1, s, hs₀, hrun => by
    simp only [Nat.repeat] at hrun
    cases h1 : Nat.repeat (fun o => o.bind (iterPow2 (primStep num den) d)) n (some s₀) with
    | none => simp [h1] at hrun
    | some mid =>
      rw [h1] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨hmidV, hmidK, hmidB⟩ := iterPow2_primStep_chain num den d s₀ n mid hs₀ h1
      obtain ⟨hsV, hsK, hsB⟩ := iterPow2_primStep_sound num den d mid s hmidV hrun
      refine ⟨hsV, by rw [hsK, hmidK]; ring, ?_⟩
      intro m hlt hle
      by_cases hm : m ≤ mid.k
      · exact hmidB m hlt (by omega)
      · exact hsB m (by omega) (by rw [hmidK]; linarith)

lemma primorial_le_272_small : ∀ m ≤ 1664, primorial m * 25 ^ m ≤ 68 ^ m := by
  have hcheck :
      (Nat.repeat (fun o => o.bind (iterPow2 (primStep 68 25) 7)) 13
        (some ⟨0, 1, 1, 1⟩)).isSome = true := by decide
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hcheck
  have h0 : PrimStateValid 68 25 ⟨0, 1, 1, 1⟩ := ⟨by simp [primorial_zero], rfl, rfl⟩
  obtain ⟨_, _, hB⟩ := iterPow2_primStep_chain 68 25 7 ⟨0, 1, 1, 1⟩ 13 t h0 ht
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [primorial_zero]
  · exact hB m hpos (by omega)

lemma primorial_le_three_small : ∀ m ≤ 1664, primorial m ≤ 3 ^ m := by
  intro m hm
  have h := primorial_le_272_small m hm
  have h2 : 68 ^ m ≤ 75 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h3 : 75 ^ m = 3 ^ m * 25 ^ m := by
    rw [show (75 : ℕ) = 3 * 25 by norm_num, mul_pow]
  have h4 : primorial m * 25 ^ m ≤ 3 ^ m * 25 ^ m := by omega
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- Pure Nat 4-term multinomial coefficient for Hanson's bound. -/
def hansonMult (m : ℕ) : ℕ :=
  let a := m / 2
  let b := m / 3
  let c := m / 7
  let d := m / 43
  m.choose a * (m - a).choose b * (m - a - b).choose c * (m - a - b - c).choose d

lemma choose_mul_pow_le_add_pow (n k x y : ℕ) (hk : k ≤ n) :
    n.choose k * x ^ k * y ^ (n - k) ≤ (x + y) ^ n := by
  rw [add_pow]
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun i => x ^ i * y ^ (n - i) * n.choose i)
    (fun _ _ => Nat.zero_le _) hmem
  calc n.choose k * x ^ k * y ^ (n - k)
      = x ^ k * y ^ (n - k) * n.choose k := by ring
    _ ≤ _ := hle

lemma hansonMult_mul_le (m : ℕ) :
    let a := m / 2
    let b := m / 3
    let c := m / 7
    let d := m / 43
    hansonMult m * 903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d ≤ 1806 ^ m := by
  dsimp only [hansonMult]
  set a := m / 2
  set b := m / 3
  set c := m / 7
  set d := m / 43
  have ha : a ≤ m := Nat.div_le_self m 2
  have hb : b ≤ m - a := by omega
  have hc : c ≤ m - a - b := by omega
  have hd : d ≤ m - a - b - c := by omega
  have h4 : (m - a - b - c).choose d * 42 ^ d * 1 ^ (m - a - b - c - d) ≤ 43 ^ (m - a - b - c) :=
    choose_mul_pow_le_add_pow (m - a - b - c) d 42 1 hd
  have h3 : (m - a - b).choose c * 258 ^ c * 43 ^ (m - a - b - c) ≤ 301 ^ (m - a - b) :=
    choose_mul_pow_le_add_pow (m - a - b) c 258 43 hc
  have h2 : (m - a).choose b * 602 ^ b * 301 ^ (m - a - b) ≤ 903 ^ (m - a) :=
    choose_mul_pow_le_add_pow (m - a) b 602 301 hb
  have h1 : m.choose a * 903 ^ a * 903 ^ (m - a) ≤ 1806 ^ m :=
    choose_mul_pow_le_add_pow m a 903 903 ha
  simp only [one_pow, mul_one] at h4
  calc m.choose a * (m - a).choose b * (m - a - b).choose c * (m - a - b - c).choose d
        * 903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d
      = m.choose a * 903 ^ a *
        ((m - a).choose b * 602 ^ b *
          ((m - a - b).choose c * 258 ^ c *
            ((m - a - b - c).choose d * 42 ^ d))) := by ring
    _ ≤ m.choose a * 903 ^ a *
        ((m - a).choose b * 602 ^ b *
          ((m - a - b).choose c * 258 ^ c * 43 ^ (m - a - b - c))) := by gcongr
    _ ≤ m.choose a * 903 ^ a *
        ((m - a).choose b * 602 ^ b * 301 ^ (m - a - b)) := by gcongr
    _ ≤ m.choose a * 903 ^ a * 903 ^ (m - a) := by gcongr
    _ ≤ 1806 ^ m := h1

lemma hansonMult_le (m : ℕ) :
    let a := m / 2
    let b := m / 3
    let c := m / 7
    let d := m / 43
    let r := m - a - b - c - d
    hansonMult m ≤ 2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ r := by
  dsimp only
  set a := m / 2
  set b := m / 3
  set c := m / 7
  set d := m / 43
  set r := m - a - b - c - d
  have hsum : a + b + c + d + r = m := by omega
  have hmul := hansonMult_mul_le m
  have hpos : 0 < 903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc hansonMult m * (903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d)
      = hansonMult m * 903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d := by ring
    _ ≤ 1806 ^ m := hmul
    _ = 1806 ^ (a + b + c + d + r) := by rw [hsum]
    _ = 1806 ^ a * 1806 ^ b * 1806 ^ c * 1806 ^ d * 1806 ^ r := by simp [pow_add]
    _ = (2 * 903) ^ a * (3 * 602) ^ b * (7 * 258) ^ c * (43 * 42) ^ d * 1806 ^ r := by norm_num
    _ = 2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ r * (903 ^ a * 602 ^ b * 258 ^ c * 42 ^ d) := by
        simp only [mul_pow]; ring

lemma hansonMult_mul_factorials (m : ℕ) :
    let a := m / 2
    let b := m / 3
    let c := m / 7
    let d := m / 43
    let r := m - a - b - c - d
    hansonMult m * a.factorial * b.factorial * c.factorial * d.factorial * r.factorial =
      m.factorial := by
  dsimp only [hansonMult]
  set a := m / 2
  set b := m / 3
  set c := m / 7
  set d := m / 43
  set r := m - a - b - c - d
  have ha : a ≤ m := Nat.div_le_self m 2
  have hb : b ≤ m - a := by omega
  have hc : c ≤ m - a - b := by omega
  have hd : d ≤ m - a - b - c := by omega
  have h4 := Nat.choose_mul_factorial_mul_factorial hd
  have h3 := Nat.choose_mul_factorial_mul_factorial hc
  have h2 := Nat.choose_mul_factorial_mul_factorial hb
  have h1 := Nat.choose_mul_factorial_mul_factorial ha
  have hr : m - a - b - c - d = r := rfl
  rw [hr] at h4
  calc m.choose a * (m - a).choose b * (m - a - b).choose c * (m - a - b - c).choose d
        * a.factorial * b.factorial * c.factorial * d.factorial * r.factorial
      = m.choose a * a.factorial * ((m - a).choose b * b.factorial *
          ((m - a - b).choose c * c.factorial *
            ((m - a - b - c).choose d * d.factorial * r.factorial))) := by ring
    _ = m.choose a * a.factorial * ((m - a).choose b * b.factorial *
          ((m - a - b).choose c * c.factorial * (m - a - b - c).factorial)) := by rw [h4]
    _ = m.choose a * a.factorial * ((m - a).choose b * b.factorial * (m - a - b).factorial) := by
          rw [h3]
    _ = m.choose a * a.factorial * (m - a).factorial := by rw [h2]
    _ = m.factorial := h1

lemma prime_dvd_hansonMult {m p : ℕ} (hp : p.Prime)
    (hrp : m - m / 2 - m / 3 - m / 7 - m / 43 < p) (hpm : p ≤ m) :
    p ∣ hansonMult m := by
  set a := m / 2
  set b := m / 3
  set c := m / 7
  set d := m / 43
  set r := m - a - b - c - d
  have : Fact p.Prime := ⟨hp⟩
  have hmul := hansonMult_mul_factorials m
  dsimp only at hmul
  have hMpos : 0 < hansonMult m := by
    by_contra h0
    have hM0 : hansonMult m = 0 := by omega
    rw [hM0] at hmul
    simp at hmul
    exact (Nat.factorial_ne_zero m) hmul.symm
  have hval_eq :
      padicValNat p (hansonMult m) + padicValNat p a.factorial + padicValNat p b.factorial +
        padicValNat p c.factorial + padicValNat p d.factorial + padicValNat p r.factorial =
      padicValNat p m.factorial := by
    have hne : ∀ k : ℕ, Nat.factorial k ≠ 0 := Nat.factorial_ne_zero
    rw [← hmul]
    simp only [padicValNat.mul, hMpos.ne', hne, ne_eq, mul_eq_zero, not_false_eq_true, or_self]
    rfl
  have hgt : padicValNat p a.factorial + padicValNat p b.factorial +
      padicValNat p c.factorial + padicValNat p d.factorial + padicValNat p r.factorial <
      padicValNat p m.factorial := by
    set B := Nat.log p m + 1
    have hBm : Nat.log p m < B := Nat.lt_succ_self _
    have hBa : Nat.log p a < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hBm
    have hBb : Nat.log p b < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hBm
    have hBc : Nat.log p c < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hBm
    have hBd : Nat.log p d < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hBm
    have hBr : Nat.log p r < B := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hBm
    rw [padicValNat_factorial hBm, padicValNat_factorial hBa, padicValNat_factorial hBb,
        padicValNat_factorial hBc, padicValNat_factorial hBd, padicValNat_factorial hBr]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro k _
      have h1 : a / p ^ k + b / p ^ k + c / p ^ k + d / p ^ k + r / p ^ k ≤
          (a + b + c + d + r) / p ^ k := by
        have s1 : a / p ^ k + b / p ^ k ≤ (a + b) / p ^ k := Nat.div_add_div_le_add_div
        have s2 : (a + b) / p ^ k + c / p ^ k ≤ (a + b + c) / p ^ k := Nat.div_add_div_le_add_div
        have s3 : (a + b + c) / p ^ k + d / p ^ k ≤ (a + b + c + d) / p ^ k := Nat.div_add_div_le_add_div
        have s4 : (a + b + c + d) / p ^ k + r / p ^ k ≤ (a + b + c + d + r) / p ^ k := Nat.div_add_div_le_add_div
        omega
      have hsum : a + b + c + d + r = m := by omega
      rwa [hsum] at h1
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · have : 1 ≤ Nat.log p m := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpm)
        omega
      · simp only [pow_one]
        have hr0 : r / p = 0 := Nat.div_eq_of_lt hrp
        have ha' : a / p = (m / p) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hb' : b / p = (m / p) / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hc' : c / p = (m / p) / 7 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hd' : d / p = (m / p) / 43 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hr0, ha', hb', hc', hd']
        have h1806 : m ≤ 1806 * r := by omega
        have hq_pos : 1 ≤ m / p := Nat.div_pos hpm hp.pos
        have hq_lt : m / p < 1806 := by
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          omega
        omega
  have hvp_pos : 1 ≤ (hansonMult m).factorization p := by
    rw [Nat.factorization_def _ hp]
    omega
  exact (hp.dvd_iff_one_le_factorization hMpos.ne').mpr hvp_pos

lemma primorial_le_primorial_mul_hansonMult (m : ℕ) :
    primorial m ≤ primorial (m - m / 2 - m / 3 - m / 7 - m / 43) * hansonMult m := by
  set r := m - m / 2 - m / 3 - m / 7 - m / 43
  have hrm : r ≤ m := by omega
  have hsplit : primorial m =
      primorial r * ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime).filter (fun p => r < p), p := by
    unfold primorial
    have hdisj : Disjoint ((Finset.range (r + 1)).filter Nat.Prime)
        (((Finset.range (m + 1)).filter Nat.Prime).filter (fun p => r < p)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_range] at hp1 hp2
      omega
    rw [← Finset.prod_union hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hpm, hp⟩
      by_cases hpr : p < r + 1
      · left; exact ⟨hpr, hp⟩
      · right; exact ⟨⟨hpm, hp⟩, by omega⟩
    · rintro (⟨hpr, hp⟩ | ⟨⟨hpm, hp⟩, _⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpm, hp⟩
  rw [hsplit]
  apply Nat.mul_le_mul_left
  set S := ((Finset.range (m + 1)).filter Nat.Prime).filter (fun p => r < p)
  have hdvd : (∏ p ∈ S, p) ∣ hansonMult m := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      exact prime_dvd_hansonMult hp''.2 hp'.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp''.1))
  have hMpos : 0 < hansonMult m := by
    by_contra h0
    have hM0 : hansonMult m = 0 := by omega
    have hmul := hansonMult_mul_factorials m
    rw [hM0] at hmul
    simp at hmul
    exact Nat.factorial_ne_zero m hmul.symm
  exact Nat.le_of_dvd hMpos hdvd

/-- Pure-Nat Hanson induction step: for m >= 1665,
    3^r * (2^a * 3^b * 7^c * 43^d * 1806^r) <= 3^m. -/
lemma hanson_step_ineq {m : ℕ} (hm : 1665 ≤ m) :
    let a := m / 2
    let b := m / 3
    let c := m / 7
    let d := m / 43
    let r := m - a - b - c - d
    3 ^ r * (2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ r) ≤ 3 ^ m := by
  dsimp only
  set a := m / 2
  set b := m / 3
  set c := m / 7
  set d := m / 43
  set r := m - a - b - c - d
  have h1806 : 1806 ^ r = 2 ^ r * 3 ^ r * 7 ^ r * 43 ^ r := by
    rw [show (1806 : ℕ) = 2 * 3 * 7 * 43 by norm_num]
    simp only [mul_pow]
  have hrew : 3 ^ r * (2 ^ a * 3 ^ b * 7 ^ c * 43 ^ d * 1806 ^ r) =
      2 ^ (a + r) * 7 ^ (c + r) * 43 ^ (d + r) * 3 ^ (b + 2 * r) := by
    rw [h1806, pow_add, pow_add, pow_add, pow_add, two_mul, pow_add]
    ring
  rw [hrew]
  have h2 : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
  have h7 : 7 ^ 9 ≤ 3 ^ 16 := by norm_num
  have h43 : 43 ^ 7 ≤ 3 ^ 24 := by norm_num
  have hp2 : (2 ^ (a + r)) ^ 1197 ≤ 3 ^ (756 * (a + r)) := by
    calc (2 ^ (a + r)) ^ 1197 = (2 ^ 19) ^ (63 * (a + r)) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (3 ^ 12) ^ (63 * (a + r)) := Nat.pow_le_pow_left h2 _
      _ = 3 ^ (756 * (a + r)) := by rw [← pow_mul]; ring_nf
  have hp7 : (7 ^ (c + r)) ^ 1197 ≤ 3 ^ (2128 * (c + r)) := by
    calc (7 ^ (c + r)) ^ 1197 = (7 ^ 9) ^ (133 * (c + r)) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (3 ^ 16) ^ (133 * (c + r)) := Nat.pow_le_pow_left h7 _
      _ = 3 ^ (2128 * (c + r)) := by rw [← pow_mul]; ring_nf
  have hp43 : (43 ^ (d + r)) ^ 1197 ≤ 3 ^ (4104 * (d + r)) := by
    calc (43 ^ (d + r)) ^ 1197 = (43 ^ 7) ^ (171 * (d + r)) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (3 ^ 24) ^ (171 * (d + r)) := Nat.pow_le_pow_left h43 _
      _ = 3 ^ (4104 * (d + r)) := by rw [← pow_mul]; ring_nf
  have hexp : 756 * (a + r) + 2128 * (c + r) + 4104 * (d + r) + 1197 * (b + 2 * r) ≤ 1197 * m := by
    omega
  have hpow : (2 ^ (a + r) * 7 ^ (c + r) * 43 ^ (d + r) * 3 ^ (b + 2 * r)) ^ 1197 ≤
      (3 ^ m) ^ 1197 := by
    calc (2 ^ (a + r) * 7 ^ (c + r) * 43 ^ (d + r) * 3 ^ (b + 2 * r)) ^ 1197
        = (2 ^ (a + r)) ^ 1197 * (7 ^ (c + r)) ^ 1197 * (43 ^ (d + r)) ^ 1197 *
            3 ^ (1197 * (b + 2 * r)) := by
          simp only [mul_pow, ← pow_mul]; ring_nf
      _ ≤ 3 ^ (756 * (a + r)) * 3 ^ (2128 * (c + r)) * 3 ^ (4104 * (d + r)) *
            3 ^ (1197 * (b + 2 * r)) := by gcongr
      _ = 3 ^ (756 * (a + r) + 2128 * (c + r) + 4104 * (d + r) + 1197 * (b + 2 * r)) := by
          simp only [pow_add]
      _ ≤ 3 ^ (1197 * m) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (3 ^ m) ^ 1197 := by rw [← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hpow

/-- Hanson's theorem (1972): primorial(m) <= 3^m for all natural numbers m. -/
theorem primorial_le_three_pow (m : ℕ) : primorial m ≤ 3 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1664
    · exact primorial_le_three_small m hm
    · set r := m - m / 2 - m / 3 - m / 7 - m / 43
      have hrm : r < m := by omega
      calc primorial m
          ≤ primorial r * hansonMult m := primorial_le_primorial_mul_hansonMult m
        _ ≤ 3 ^ r * (2 ^ (m / 2) * 3 ^ (m / 3) * 7 ^ (m / 7) * 43 ^ (m / 43) * 1806 ^ r) := by
            gcongr
            · exact ih r hrm
            · exact hansonMult_le m
        _ ≤ 3 ^ m := hanson_step_ineq (by omega)

end A109095H1Port

theorem OMA.solution : OMA.R_oeis_a109095_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n _
  exact A109095H1Port.primorial_le_three_pow n
