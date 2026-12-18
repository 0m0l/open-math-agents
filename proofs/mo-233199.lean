import OMAStatements.S_mo_233199
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.PrimeCounting

namespace Mathoverflow233199

/-! ## Public Definitions -/

/-- The primorial `P(y) = prod_{p <= y, p prime} p`. -/
def primorial (y : ℕ) : ℕ :=
  ((Finset.Icc 1 y).filter Nat.Prime).prod id

/-- The constrained residue set `C(x)` of all `a in {0, ..., P(floor(sqrt x)) - 1}` satisfying
`gcd(n + a, P(floor(sqrt n))) <= n` for every `1 <= n <= x`. -/
def constrainedResidues (x : ℕ) : Finset ℕ :=
  (Finset.range (primorial (Nat.sqrt x))).filter fun a =>
    ∀ n ∈ (Finset.Icc 1 x : Finset ℕ), Nat.gcd (n + a) (primorial (Nat.sqrt n)) ≤ n

/-- The Eratosthenes random-model prime-counting trajectory
`pi_{rm_c}(x, a) = #{1 <= n <= x : gcd(n + a, P(floor(sqrt n))) = 1} - 1`. -/
noncomputable def piRmc (x a : ℕ) : ℝ :=
  (((Finset.Icc 1 x).filter fun n =>
    Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ) - 1

/-- The expected value `E[pi_{rm_c}(x)]` under the uniform measure on `constrainedResidues x`. -/
noncomputable def expectedPiRmc (x : ℕ) : ℝ :=
  (∑ a ∈ constrainedResidues x, piRmc x a) / ((constrainedResidues x).card : ℝ)

/-- The unconstrained expected value `E[pi_{rm}(x)]` under the uniform measure on
`{0, ..., P(floor(sqrt x)) - 1}`. -/
noncomputable def expectedPiRm (x : ℕ) : ℝ :=
  (∑ a ∈ Finset.range (primorial (Nat.sqrt x)), piRmc x a) /
    (primorial (Nat.sqrt x) : ℝ)

/-- The `44`-element finite set `E = [0, 24] union [30, 48]` of eternal shift offsets. -/
def eternalShifts : Finset ℕ :=
  Finset.Icc 0 24 ∪ Finset.Icc 30 48

/-- Global integer shift admissibility: `gcd(n + a, P(floor(sqrt n))) <= n` for every `n >= 1`. -/
def IsEternalIntegerShift (a : ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Int.gcd ((n : ℤ) + a) (primorial (Nat.sqrt n) : ℤ) ≤ n

/-- The exact finite-boundary shift bias `c_k` satisfying `piRmc X (-k mod P(y)) = pi(X - k) + c_k`
for every `k in eternalShifts` and every `X >= 56` with `floor(sqrt X) <= y`. -/
def shiftBias (k : ℕ) : ℤ :=
  (((Finset.Icc 1 55).filter fun n : ℕ =>
    Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) = 1).card : ℤ) - 1 -
  (((Finset.Icc 1 (55 - k)).filter Nat.Prime).card : ℤ)

/-! ## Module 1: Primorial Growth, Eternal Shifts, Base Collapse, and Shift Counting Identity -/

private lemma mem_primes_le {y p : ℕ} :
    p ∈ (Finset.Icc 1 y).filter Nat.Prime ↔ p ≤ y ∧ p.Prime := by
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨h2, hp⟩, fun ⟨h2, hp⟩ => ⟨⟨hp.one_lt.le, h2⟩, hp⟩⟩

private lemma primorial_pos (y : ℕ) : 0 < primorial y :=
  Finset.prod_pos fun _ hp => (mem_primes_le.mp hp).2.pos

private lemma primorial_dvd_primorial {y₁ y₂ : ℕ} (h : y₁ ≤ y₂) :
    primorial y₁ ∣ primorial y₂ := by
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [mem_primes_le] at hp ⊢
  exact ⟨hp.1.trans h, hp.2⟩

private lemma prime_dvd_primorial {p y : ℕ} (hp : p.Prime) (hpy : p ≤ y) :
    p ∣ primorial y :=
  Finset.dvd_prod_of_mem id (mem_primes_le.mpr ⟨hpy, hp⟩)

private lemma primorial_succ (y : ℕ) :
    primorial (y + 1) = if (y + 1).Prime then (y + 1) * primorial y else primorial y := by
  have hsub : (Finset.Icc 1 y).filter Nat.Prime ⊆ (Finset.Icc 1 (y + 1)).filter Nat.Prime :=
    fun p hp => mem_primes_le.mpr ⟨(mem_primes_le.mp hp).1.trans (Nat.le_succ y),
      (mem_primes_le.mp hp).2⟩
  by_cases hp : (y + 1).Prime
  · rw [if_pos hp]
    have heq : (Finset.Icc 1 (y + 1)).filter Nat.Prime =
        insert (y + 1) ((Finset.Icc 1 y).filter Nat.Prime) := by
      ext q; simp only [Finset.mem_insert, mem_primes_le]
      exact ⟨fun ⟨hq, hqp⟩ => (Nat.lt_or_eq_of_le hq).elim
        (fun hlt => Or.inr ⟨Nat.lt_succ_iff.mp hlt, hqp⟩) Or.inl,
        fun h => h.elim (fun e => by subst e; exact ⟨le_rfl, hp⟩)
          fun ⟨hq, hqp⟩ => ⟨hq.trans (Nat.le_succ y), hqp⟩⟩
    have hnot : y + 1 ∉ (Finset.Icc 1 y).filter Nat.Prime := fun hm =>
      absurd (mem_primes_le.mp hm).1 (by omega)
    unfold primorial; rw [heq, Finset.prod_insert hnot]; rfl
  · rw [if_neg hp]
    have heq : (Finset.Icc 1 (y + 1)).filter Nat.Prime = (Finset.Icc 1 y).filter Nat.Prime := by
      ext q; simp only [mem_primes_le]
      refine ⟨fun ⟨hq, hqp⟩ => ⟨?_, hqp⟩, fun ⟨hq, hqp⟩ => ⟨hq.trans (Nat.le_succ y), hqp⟩⟩
      rcases Nat.lt_or_eq_of_le hq with hlt | rfl
      · exact Nat.lt_succ_iff.mp hlt
      · exact absurd hqp hp
    unfold primorial; rw [heq]

private lemma prime_dvd_primorial_iff {p y : ℕ} (hp : p.Prime) :
    p ∣ primorial y ↔ p ≤ y := by
  refine ⟨fun hd => ?_, prime_dvd_primorial hp⟩
  induction y with
  | zero =>
    have h0 : primorial 0 = 1 := by
      unfold primorial
      convert Finset.prod_empty
      ext q; simp only [mem_primes_le, Finset.notMem_empty, iff_false]
      exact fun ⟨hq, hqp⟩ => absurd hqp.pos (by omega)
    rw [h0] at hd; exact absurd (Nat.le_of_dvd one_pos hd) hp.one_lt.not_ge
  | succ y ih =>
    rw [primorial_succ] at hd
    split_ifs at hd with hy
    · rcases hp.dvd_mul.mp hd with h1 | h2
      · exact ((Nat.prime_dvd_prime_iff_eq hp hy).mp h1).le
      · exact (ih h2).trans (Nat.le_succ y)
    · exact (ih hd).trans (Nat.le_succ y)

private lemma coprime_prime_primorial {q y : ℕ} (hq : q.Prime) (hy : y < q) :
    Nat.Coprime q (primorial y) :=
  hq.coprime_iff_not_dvd.mpr fun hd => absurd ((prime_dvd_primorial_iff hq).mp hd) (by omega)

private lemma primorial_small :
    primorial 0 = 1 ∧ primorial 1 = 1 ∧ primorial 2 = 2 ∧ primorial 3 = 6 ∧
    primorial 4 = 6 ∧ primorial 5 = 30 ∧ primorial 6 = 30 ∧ primorial 7 = 210 := by
  have p0 : primorial 0 = 1 := by
    unfold primorial; convert Finset.prod_empty
    ext q; simp only [mem_primes_le, Finset.notMem_empty, iff_false]
    exact fun ⟨hq, hqp⟩ => absurd hqp.pos (by omega)
  have p1 : primorial 1 = 1 := by rw [primorial_succ, if_neg (by norm_num), p0]
  have p2 : primorial 2 = 2 := by rw [primorial_succ, if_pos (by norm_num), p1, mul_one]
  have p3 : primorial 3 = 6 := by rw [primorial_succ, if_pos (by norm_num), p2]
  have p4 : primorial 4 = 6 := by rw [primorial_succ, if_neg (by norm_num), p3]
  have p5 : primorial 5 = 30 := by rw [primorial_succ, if_pos (by norm_num), p4]
  have p6 : primorial 6 = 30 := by rw [primorial_succ, if_neg (by norm_num), p5]
  have p7 : primorial 7 = 210 := by rw [primorial_succ, if_pos (by norm_num), p6]
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩

private lemma primorial_gt_two_sq : ∀ m : ℕ, 7 ≤ m → 2 * m ^ 2 < primorial m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h13 : m ≤ 13
    · have p7 : primorial 7 = 210 := primorial_small.2.2.2.2.2.2.2
      have h7 : 210 ≤ primorial m :=
        p7 ▸ Nat.le_of_dvd (primorial_pos m) (primorial_dvd_primorial hm)
      by_cases h11 : 11 ≤ m
      · have hd : 11 * primorial 7 ∣ primorial m :=
          (coprime_prime_primorial (by norm_num) (by norm_num)).mul_dvd_of_dvd_of_dvd
            (prime_dvd_primorial (by norm_num) h11) (primorial_dvd_primorial hm)
        have h11' : 2310 ≤ primorial m := by
          rw [p7] at hd; exact Nat.le_of_dvd (primorial_pos m) hd
        have hsq : m ^ 2 ≤ 169 := (Nat.pow_le_pow_left h13 2).trans (by norm_num)
        omega
      · have hm10 : m ≤ 10 := by omega
        have hsq : m ^ 2 ≤ 100 := (Nat.pow_le_pow_left hm10 2).trans (by norm_num)
        omega
    · push Not at h13
      let r := m / 2
      have hr7 : 7 ≤ r := by omega
      have hrm : r < m := by omega
      obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
      have hdvd : p * primorial r ∣ primorial m :=
        (coprime_prime_primorial hp hrp).mul_dvd_of_dvd_of_dvd
          (prime_dvd_primorial hp (by omega)) (primorial_dvd_primorial hrm.le)
      have hle : p * primorial r ≤ primorial m := Nat.le_of_dvd (primorial_pos m) hdvd
      have hih : 2 * r ^ 2 < primorial r := ih r hrm hr7
      have hp8 : 8 ≤ p := by omega
      have hm_le : m ≤ 2 * r + 1 := by omega
      have hcalc : 2 * m ^ 2 < p * (2 * r ^ 2 + 1) := by
        calc 2 * m ^ 2 ≤ 2 * (2 * r + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm_le 2)
          _ = 8 * r ^ 2 + 8 * r + 2 := by ring
          _ < 8 * (2 * r ^ 2 + 1) := by
            have : r * 7 ≤ r * r := Nat.mul_le_mul_left r hr7
            have : r ^ 2 = r * r := sq r
            omega
          _ ≤ p * (2 * r ^ 2 + 1) := Nat.mul_le_mul_right _ hp8
      exact lt_of_lt_of_le hcalc ((Nat.mul_le_mul_left p hih).trans hle)

private lemma sqrt_le_of_lt {n m : ℕ} (h : n < (m + 1) ^ 2) : Nat.sqrt n ≤ m :=
  Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h)

private lemma primorial_sqrt_gt {k : ℕ} (hk : 49 ≤ k) : k < primorial (Nat.sqrt k) := by
  have hs : 7 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have hlt : k < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
  have h2 : (Nat.sqrt k + 1) ^ 2 ≤ 2 * (Nat.sqrt k) ^ 2 := by
    have : (Nat.sqrt k + 1) ^ 2 = (Nat.sqrt k) ^ 2 + 2 * Nat.sqrt k + 1 := by ring
    have : 7 * Nat.sqrt k ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul_right _ hs
    have : (Nat.sqrt k) ^ 2 = Nat.sqrt k * Nat.sqrt k := sq _
    omega
  exact lt_trans (lt_of_lt_of_le hlt h2) (primorial_gt_two_sq _ hs)

private lemma mem_eternalShifts {k : ℕ} :
    k ∈ eternalShifts ↔ k ≤ 24 ∨ (30 ≤ k ∧ k ≤ 48) := by
  simp only [eternalShifts, Finset.mem_union, Finset.mem_Icc, zero_le, true_and]

private lemma card_eternalShifts : eternalShifts.card = 44 := by
  unfold eternalShifts
  rw [Finset.card_union_of_disjoint]
  · simp only [Nat.card_Icc]
  · rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega

private lemma eternalShifts_le {k : ℕ} (hk : k ∈ eternalShifts) : k ≤ 48 := by
  rcases mem_eternalShifts.mp hk with h | ⟨_, h⟩ <;> omega

private lemma nat_gcd_le_self_of_mem_eternal {k n : ℕ} (hk : k ∈ eternalShifts) (hn : 1 ≤ n) :
    Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) ≤ n := by
  have hk48 : k ≤ 48 := eternalShifts_le hk
  by_cases hkn : k < n
  · have hpos : 0 < Int.natAbs ((n : ℤ) - (k : ℤ)) := by omega
    exact (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)).trans (by omega)
  · have hnk : n ≤ k := by omega
    have ⟨p0, p1, p2, p3, p4, p5, p6, _⟩ := primorial_small
    by_cases hn3 : n ≤ 3
    · have hs : Nat.sqrt n = 1 := by
        apply le_antisymm (sqrt_le_of_lt (by omega)) (Nat.le_sqrt.mpr (by omega))
      rw [hs, p1, Nat.gcd_one_right]; exact hn
    · by_cases hn5 : n ≤ 5
      · have hs : Nat.sqrt n = 2 := by
          apply le_antisymm (sqrt_le_of_lt (by omega)) (Nat.le_sqrt.mpr (by omega))
        rw [hs, p2]; exact (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)).trans (by omega)
      · by_cases hn24 : n ≤ 24
        · have hs : Nat.sqrt n ≤ 4 := sqrt_le_of_lt (by omega)
          have hle : primorial (Nat.sqrt n) ≤ 6 := by
            rw [← p4]; exact Nat.le_of_dvd (by rw [p4]; norm_num) (primorial_dvd_primorial hs)
          exact (Nat.le_of_dvd (primorial_pos _) (Nat.gcd_dvd_right _ _)).trans (by omega)
        · by_cases hn29 : n ≤ 29
          · have hk30 : 30 ≤ k := by
              rcases mem_eternalShifts.mp hk with h | ⟨h, _⟩ <;> omega
            have hs : Nat.sqrt n = 5 := by
              apply le_antisymm (sqrt_le_of_lt (by omega)) (Nat.le_sqrt.mpr (by omega))
            rw [hs, p5]
            have hpos : 0 < Int.natAbs ((n : ℤ) - (k : ℤ)) := by omega
            exact (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)).trans (by omega)
          · have hs : Nat.sqrt n ≤ 6 := sqrt_le_of_lt (by omega)
            have hle : primorial (Nat.sqrt n) ≤ 30 := by
              rw [← p6]; exact Nat.le_of_dvd (by rw [p6]; norm_num) (primorial_dvd_primorial hs)
            exact (Nat.le_of_dvd (primorial_pos _) (Nat.gcd_dvd_right _ _)).trans (by omega)

private lemma isEternalIntegerShift_iff_aux (a : ℤ) :
    IsEternalIntegerShift a ↔ ∃ k ∈ eternalShifts, a = -(k : ℤ) := by
  refine ⟨fun ha => ?_, ?_⟩
  · by_cases hpos : 0 < a
    · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = (b : ℤ) := Int.eq_ofNat_of_zero_le hpos.le
      have hb1 : 1 ≤ b := by omega
      let m : ℕ := max 7 b
      have hm7 : 7 ≤ m := le_max_left 7 b
      have hmb : b ≤ m := le_max_right 7 b
      have hpm : 2 * m ^ 2 < primorial m := primorial_gt_two_sq m hm7
      have hbm : b < m ^ 2 := by
        have : m * 7 ≤ m * m := Nat.mul_le_mul_left m hm7
        nlinarith
      let n : ℕ := primorial m - b
      have hnm2 : m ^ 2 ≤ n := by omega
      have hn1 : 1 ≤ n := by
        have : 49 ≤ m ^ 2 := by
          calc 49 = 7 ^ 2 := by norm_num
            _ ≤ m ^ 2 := Nat.pow_le_pow_left hm7 2
        omega
      have hnb : n + b = primorial m := by omega
      have hms : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hnm2)
      have hdvd : primorial m ∣ Nat.gcd (n + b) (primorial (Nat.sqrt n)) :=
        Nat.dvd_gcd (hnb ▸ dvd_rfl) (primorial_dvd_primorial hms)
      have hgt : n < Nat.gcd (n + b) (primorial (Nat.sqrt n)) := by
        have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _)) hdvd
        omega
      have hle := ha n hn1
      have heq : Int.gcd ((n : ℤ) + (b : ℤ)) (primorial (Nat.sqrt n) : ℤ) =
          Nat.gcd (n + b) (primorial (Nat.sqrt n)) := by
        rw [← Nat.cast_add]; exact Int.gcd_natCast_natCast _ _
      rw [heq] at hle; omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨Int.natAbs a, by omega⟩
      refine ⟨k, ?_, rfl⟩
      rw [mem_eternalShifts]
      by_contra hnot
      by_cases hk49 : 49 ≤ k
      · have hle := ha k (by omega)
        rw [add_neg_cancel, Int.gcd_zero_left, Int.natAbs_natCast] at hle
        exact absurd (primorial_sqrt_gt hk49) (by omega)
      · have hk25 : 25 ≤ k ∧ k ≤ 29 := by omega
        have hle := ha k (by omega)
        rw [add_neg_cancel, Int.gcd_zero_left, Int.natAbs_natCast] at hle
        have hs : Nat.sqrt k = 5 := by
          apply le_antisymm (sqrt_le_of_lt (by omega)) (Nat.le_sqrt.mpr (by omega))
        rw [hs, primorial_small.2.2.2.2.2.1] at hle; omega
  · rintro ⟨k, hk, rfl⟩ n hn
    have heq : Int.gcd ((n : ℤ) + -(k : ℤ)) (primorial (Nat.sqrt n) : ℤ) =
        Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) := by
      rw [← sub_eq_add_neg]; rfl
    rw [heq]; exact nat_gcd_le_self_of_mem_eternal hk hn

private lemma int_gcd_eq_of_dvd_add {n a k M d : ℕ} (hdM : d ∣ M)
    (hdiv : (M : ℤ) ∣ (a : ℤ) + (k : ℤ)) :
    Nat.gcd (n + a) d = Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) d := by
  have hd : (d : ℤ) ∣ (a : ℤ) + (k : ℤ) := dvd_trans (Int.natCast_dvd_natCast.mpr hdM) hdiv
  obtain ⟨t, ht⟩ := hd
  have h1 : ((n + a : ℕ) : ℤ) = ((n : ℤ) - (k : ℤ)) + (d : ℤ) * t := by
    push_cast; linarith
  have h2 : Int.gcd ((n + a : ℕ) : ℤ) (d : ℤ) = Int.gcd ((n : ℤ) - (k : ℤ)) (d : ℤ) := by
    rw [h1, mul_comm (d : ℤ) t, Int.gcd_add_mul_right_left]
  rw [Int.gcd_natCast_natCast] at h2; exact h2

/-- Map an eternal offset `k` to its canonical residue `(-k) mod M` in `{0, ..., M - 1}`. -/
private def eternalRes (M k : ℕ) : ℕ :=
  if k = 0 then 0 else M - k

private lemma mem_constrainedResidues {x a : ℕ} :
    a ∈ constrainedResidues x ↔ a < primorial (Nat.sqrt x) ∧
      ∀ n ∈ Finset.Icc 1 x, Nat.gcd (n + a) (primorial (Nat.sqrt n)) ≤ n := by
  simp only [constrainedResidues, Finset.mem_filter, Finset.mem_range]

private lemma eternalRes_mem_constrained {x k : ℕ} (hx : 49 ≤ x) (hk : k ∈ eternalShifts) :
    eternalRes (primorial (Nat.sqrt x)) k ∈ constrainedResidues x := by
  set M := primorial (Nat.sqrt x)
  have hs7 : 7 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hM210 : 210 ≤ M := by
    rw [← primorial_small.2.2.2.2.2.2.2]
    exact Nat.le_of_dvd (primorial_pos _) (primorial_dvd_primorial hs7)
  have hk48 : k ≤ 48 := eternalShifts_le hk
  have hlt : eternalRes M k < M := by
    unfold eternalRes; split_ifs <;> omega
  have hdiv : (M : ℤ) ∣ (eternalRes M k : ℤ) + (k : ℤ) := by
    unfold eternalRes; split_ifs with h0
    · subst h0; simp
    · refine ⟨1, ?_⟩
      have : k ≤ M := by omega
      omega
  rw [mem_constrainedResidues]
  refine ⟨hlt, fun n hn => ?_⟩
  rw [Finset.mem_Icc] at hn
  have hdM : primorial (Nat.sqrt n) ∣ M := primorial_dvd_primorial (Nat.sqrt_le_sqrt hn.2)
  rw [int_gcd_eq_of_dvd_add hdM hdiv]
  exact nat_gcd_le_self_of_mem_eternal hk hn.1

private lemma eternalRes_injOn {M : ℕ} (hM : 49 ≤ M) :
    Set.InjOn (eternalRes M) (eternalShifts : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  have h1 : k₁ ≤ 48 := eternalShifts_le hk₁
  have h2 : k₂ ≤ 48 := eternalShifts_le hk₂
  unfold eternalRes at heq
  split_ifs at heq <;> omega

private lemma zero_mem_constrainedResidues (x : ℕ) : 0 ∈ constrainedResidues x := by
  rw [mem_constrainedResidues]
  refine ⟨primorial_pos _, fun n hn => ?_⟩
  rw [Finset.mem_Icc] at hn
  rw [add_zero]; exact Nat.le_of_dvd hn.1 (Nat.gcd_dvd_left _ _)

private lemma constrainedResidues_nonempty (x : ℕ) : (constrainedResidues x).Nonempty :=
  ⟨0, zero_mem_constrainedResidues x⟩

private lemma card_constrainedResidues_ge_44 {x : ℕ} (hx : 49 ≤ x) :
    44 ≤ (constrainedResidues x).card := by
  have hs7 : 7 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hM : 49 ≤ primorial (Nat.sqrt x) := by
    have := primorial_gt_two_sq _ hs7
    have : 7 ^ 2 ≤ (Nat.sqrt x) ^ 2 := Nat.pow_le_pow_left hs7 2
    omega
  have hsub : eternalShifts.image (eternalRes (primorial (Nat.sqrt x))) ⊆ constrainedResidues x :=
    fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact eternalRes_mem_constrained hx hk
  calc 44 = eternalShifts.card := card_eternalShifts.symm
    _ = (eternalShifts.image (eternalRes (primorial (Nat.sqrt x)))).card :=
      (Finset.card_image_of_injOn (eternalRes_injOn hM)).symm
    _ ≤ (constrainedResidues x).card := Finset.card_le_card hsub

/-- Universal primorial base collapse: whenever `Q0 >= 7` and `x >= P(Q0)`, every `a in C(x)`
reduces modulo `P(Q0)` to `-k` for a unique eternal shift `k in E`. -/
private lemma base_primorial_collapse {Q₀ x a : ℕ} (hQ : 7 ≤ Q₀) (hx : primorial Q₀ ≤ x)
    (ha : a ∈ constrainedResidues x) :
    ∃! k : ℕ, k ∈ eternalShifts ∧ (primorial Q₀ : ℤ) ∣ (a : ℤ) + (k : ℤ) := by
  set M := primorial Q₀
  have hMpos : 0 < M := primorial_pos Q₀
  have hM210 : 210 ≤ M := by
    rw [← primorial_small.2.2.2.2.2.2.2]
    exact Nat.le_of_dvd hMpos (primorial_dvd_primorial hQ)
  have hcon := (mem_constrainedResidues.mp ha).2
  let r := a % M
  let k : ℕ := if r = 0 then 0 else M - r
  have hkM : k < M := by dsimp [k]; split_ifs <;> have := Nat.mod_lt a hMpos <;> omega
  have hdiv : (M : ℤ) ∣ (a : ℤ) + (k : ℤ) := by
    have hmod : a = M * (a / M) + r := (Nat.div_add_mod a M).symm
    dsimp [k]; split_ifs with hr0
    · refine ⟨(a / M : ℕ), ?_⟩; omega
    · refine ⟨(a / M : ℕ) + 1, ?_⟩
      have hrM : r ≤ M := (Nat.mod_lt a hMpos).le
      have hcast : (a : ℤ) = (M : ℤ) * ((a / M : ℕ) : ℤ) + (r : ℤ) := by exact_mod_cast hmod
      rw [Nat.cast_sub hrM]; push_cast; linarith
  have hk_mem : k ∈ eternalShifts := by
    rw [mem_eternalShifts]
    by_contra hnot
    have hkx : k ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle : Nat.gcd (k + a) (primorial (Nat.sqrt k)) ≤ k := hcon k hkx
    have hka : M ∣ k + a := by
      rw [← Int.natCast_dvd_natCast]; push_cast; rw [add_comm]; exact hdiv
    by_cases hk49 : 49 ≤ k
    · by_cases hsQ : Nat.sqrt k ≤ Q₀
      · have hd : primorial (Nat.sqrt k) ∣ Nat.gcd (k + a) (primorial (Nat.sqrt k)) :=
          Nat.dvd_gcd (dvd_trans (primorial_dvd_primorial hsQ) hka) dvd_rfl
        have h1 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _)) hd
        exact absurd (primorial_sqrt_gt hk49) (by omega)
      · have hd : M ∣ Nat.gcd (k + a) (primorial (Nat.sqrt k)) :=
          Nat.dvd_gcd hka (primorial_dvd_primorial (by omega))
        have h1 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _)) hd
        omega
    · have hk25 : 25 ≤ k ∧ k ≤ 29 := by omega
      have hs5 : Nat.sqrt k = 5 := by
        apply le_antisymm (sqrt_le_of_lt (by omega)) (Nat.le_sqrt.mpr (by omega))
      have hd : primorial 5 ∣ Nat.gcd (k + a) (primorial (Nat.sqrt k)) :=
        Nat.dvd_gcd (dvd_trans (primorial_dvd_primorial (by omega)) hka) (hs5 ▸ dvd_rfl)
      have h1 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _)) hd
      rw [primorial_small.2.2.2.2.2.1] at h1; omega
  refine ⟨k, ⟨hk_mem, hdiv⟩, fun k' ⟨hk'm, hdiv'⟩ => ?_⟩
  have hsub : (M : ℤ) ∣ (k' : ℤ) - (k : ℤ) := by
    have := dvd_sub hdiv' hdiv
    rwa [show (a : ℤ) + (k' : ℤ) - ((a : ℤ) + (k : ℤ)) = (k' : ℤ) - (k : ℤ) by ring] at this
  have hk48 : k ≤ 48 := eternalShifts_le hk_mem
  have hk'48 : k' ≤ 48 := eternalShifts_le hk'm
  by_contra hne
  have habs : 0 < Int.natAbs ((k' : ℤ) - (k : ℤ)) := by omega
  have hleM : M ≤ Int.natAbs ((k' : ℤ) - (k : ℤ)) :=
    Nat.le_of_dvd habs (Int.natCast_dvd.mp hsub)
  omega

/-- For `k in E` and `n >= 56`, coprimality of `n - k` with `P(floor(sqrt n))` is equivalent to
primality of `n - k`. -/
private lemma gcd_sub_eq_one_iff_prime {k n : ℕ} (hk : k ∈ eternalShifts) (hn : 56 ≤ n) :
    Nat.gcd (n - k) (primorial (Nat.sqrt n)) = 1 ↔ (n - k).Prime := by
  have hk48 : k ≤ 48 := eternalShifts_le hk
  have hmk : 8 ≤ n - k := by omega
  refine ⟨fun hcop => ?_, fun hpr => ?_⟩
  · by_contra hnp
    set p := (n - k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n - k := Nat.minFac_dvd (n - k)
    have hpsq : p ^ 2 ≤ n - k := Nat.minFac_sq_le_self (by omega) hnp
    have hps : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have hpg : p ∣ Nat.gcd (n - k) (primorial (Nat.sqrt n)) :=
      Nat.dvd_gcd hpd (prime_dvd_primorial hp hps)
    rw [hcop] at hpg; exact hp.not_dvd_one hpg
  · refine Nat.Coprime.gcd_eq_one (hpr.coprime_iff_not_dvd.mpr fun hd => ?_)
    have hle : n - k ≤ Nat.sqrt n := (prime_dvd_primorial_iff hpr).mp hd
    by_cases hn56 : n = 56
    · subst hn56
      have hs7 : Nat.sqrt 56 = 7 := by
        apply le_antisymm (sqrt_le_of_lt (by norm_num)) (Nat.le_sqrt.mpr (by norm_num))
      omega
    · have hn57 : 57 ≤ n := by omega
      have hgt : Nat.sqrt n + 48 < n := by
        set s := Nat.sqrt n
        have hs2 : s * s ≤ n := Nat.sqrt_le n
        by_cases hs8 : 8 ≤ s
        · have : 8 * s ≤ s * s := Nat.mul_le_mul_right s hs8
          omega
        · omega
      omega

private lemma primeCounting_eq_card_Icc (m : ℕ) :
    Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨h1, hp⟩ => ⟨⟨hp.pos, by omega⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩⟩

/-- Exact eternal-shift prime-counting formula: whenever `X >= 55`, `floor(sqrt X) <= y`, and
`P(y) | a + k` with `k in E`, we have `piRmc X a = pi(X - k) + shiftBias k`. -/
private lemma piRmc_eq_primeCounting_add_shiftBias {X y a k : ℕ} (hk : k ∈ eternalShifts)
    (hX : 55 ≤ X) (hy : Nat.sqrt X ≤ y) (hdiv : (primorial y : ℤ) ∣ (a : ℤ) + (k : ℤ)) :
    piRmc X a = (Nat.primeCounting (X - k) : ℝ) + (shiftBias k : ℝ) := by
  have hk48 : k ≤ 48 := eternalShifts_le hk
  let P₁ (n : ℕ) : Prop := Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1
  let P₂ (n : ℕ) : Prop :=
    Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) = 1
  have hsplit1 : ((Finset.Icc 1 X).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card =
      ((Finset.Icc 1 55).filter fun n : ℕ =>
        Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) = 1).card +
      ((Finset.Icc 56 X).filter fun n : ℕ => (n - k).Prime).card := by
    have hu : Finset.Icc 1 X = Finset.Icc 1 55 ∪ Finset.Icc 56 X := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdj : Disjoint (Finset.Icc 1 55) (Finset.Icc 56 X) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj)]
    refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
    · ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun hn => ?_
      have hd : primorial (Nat.sqrt n) ∣ primorial y :=
        primorial_dvd_primorial ((Nat.sqrt_le_sqrt (by omega)).trans hy)
      rw [int_gcd_eq_of_dvd_add hd hdiv]
    · ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine and_congr_right fun hn => ?_
      have hd : primorial (Nat.sqrt n) ∣ primorial y :=
        primorial_dvd_primorial ((Nat.sqrt_le_sqrt hn.2).trans hy)
      rw [int_gcd_eq_of_dvd_add hd hdiv]
      have habs : Int.natAbs ((n : ℤ) - (k : ℤ)) = n - k := by omega
      rw [habs]; exact gcd_sub_eq_one_iff_prime hk hn.1
  have hsplit2 : Nat.primeCounting (X - k) =
      ((Finset.Icc 1 (55 - k)).filter Nat.Prime).card +
      ((Finset.Icc 56 X).filter fun n => (n - k).Prime).card := by
    rw [primeCounting_eq_card_Icc]
    have hu : Finset.Icc 1 (X - k) = Finset.Icc 1 (55 - k) ∪ Finset.Icc (56 - k) (X - k) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdj : Disjoint (Finset.Icc 1 (55 - k)) (Finset.Icc (56 - k) (X - k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj)]
    congr 1
    refine Finset.card_bij (fun m _ => m + k) (fun m hm => ?_)
      (fun _ _ _ _ h => Nat.add_right_cancel h) (fun n hn => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.add_sub_cancel]; exact hm.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨n - k, ⟨⟨by omega, by omega⟩, hn.2⟩, by omega⟩
  unfold piRmc shiftBias
  rw [hsplit1, hsplit2]; push_cast; ring

private lemma shiftBias_abs_le {k : ℕ} (hk : k ∈ eternalShifts) : |shiftBias k| ≤ 55 := by
  have h1 : ((Finset.Icc 1 55).filter fun n : ℕ =>
      Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) = 1).card ≤ 55 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h1ge : 1 ≤ ((Finset.Icc 1 55).filter fun n : ℕ =>
      Nat.gcd (Int.natAbs ((n : ℤ) - (k : ℤ))) (primorial (Nat.sqrt n)) = 1).card := by
    refine Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
    rw [Nat.sqrt_one, primorial_small.2.1, Nat.gcd_one_right]
  have h2 : ((Finset.Icc 1 (55 - k)).filter Nat.Prime).card ≤ 55 :=
    (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Icc]; omega)
  have _ := eternalShifts_le hk
  unfold shiftBias
  rw [abs_le]; constructor <;> omega

private lemma shiftBias_zero : shiftBias 0 = 0 := by
  unfold shiftBias
  simp only [Nat.sub_zero, CharP.cast_eq_zero, sub_zero]; simp_rw [Int.natAbs_natCast]
  have heq : ((Finset.Icc 1 55).filter fun n : ℕ => Nat.gcd n (primorial (Nat.sqrt n)) = 1) =
      insert 1 ((Finset.Icc 1 55).filter Nat.Prime) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn, hg⟩ => ?_, fun h => ?_⟩
    · by_cases h1 : n = 1
      · exact Or.inl h1
      · refine Or.inr ⟨hn, ?_⟩
        by_contra hnp
        have hp : n.minFac.Prime := Nat.minFac_prime h1
        have hpsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
        have hps : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hpsq)
        have hd : n.minFac ∣ Nat.gcd n (primorial (Nat.sqrt n)) :=
          Nat.dvd_gcd (Nat.minFac_dvd n) (prime_dvd_primorial hp hps)
        rw [hg] at hd; exact hp.not_dvd_one hd
    · rcases h with rfl | ⟨hn, hp⟩
      · exact ⟨⟨le_rfl, by omega⟩, by rw [Nat.sqrt_one, primorial_small.2.1, Nat.gcd_one_right]⟩
      · refine ⟨hn, Nat.Coprime.gcd_eq_one (hp.coprime_iff_not_dvd.mpr fun hd => ?_)⟩
        have hle := (prime_dvd_primorial_iff hp).mp hd
        have : n * n ≤ n := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le n)
        have : 2 ≤ n := hp.two_le
        nlinarith
  have hnot : 1 ∉ (Finset.Icc 1 55).filter Nat.Prime := fun h =>
    Nat.not_prime_one (Finset.mem_filter.mp h).2
  rw [heq, Finset.card_insert_of_notMem hnot]; push_cast; ring

private lemma piRmc_zero (x : ℕ) (hx : 1 ≤ x) : piRmc x 0 = (Nat.primeCounting x : ℝ) := by
  unfold piRmc; rw [primeCounting_eq_card_Icc]
  have heq : ((Finset.Icc 1 x).filter fun n => Nat.gcd (n + 0) (primorial (Nat.sqrt n)) = 1) =
      insert 1 ((Finset.Icc 1 x).filter Nat.Prime) := by
    ext n; simp only [add_zero, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hn, hg⟩ => ?_, fun h => ?_⟩
    · by_cases h1 : n = 1
      · exact Or.inl h1
      · refine Or.inr ⟨hn, ?_⟩
        by_contra hnp
        have hp : n.minFac.Prime := Nat.minFac_prime h1
        have hps : n.minFac ≤ Nat.sqrt n :=
          Nat.le_sqrt.mpr (by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp)
        have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (prime_dvd_primorial hp hps)
        rw [hg] at hd; exact hp.not_dvd_one hd
    · rcases h with rfl | ⟨hn, hp⟩
      · exact ⟨⟨le_rfl, hx⟩, by rw [Nat.sqrt_one, primorial_small.2.1, Nat.gcd_one_right]⟩
      · refine ⟨hn, Nat.Coprime.gcd_eq_one (hp.coprime_iff_not_dvd.mpr fun hd => ?_)⟩
        have hle := (prime_dvd_primorial_iff hp).mp hd
        have h1 : n * n ≤ n := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le n)
        have h2 : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        omega
  have hnot : 1 ∉ (Finset.Icc 1 x).filter Nat.Prime := fun h =>
    Nat.not_prime_one (Finset.mem_filter.mp h).2
  rw [heq, Finset.card_insert_of_notMem hnot]; push_cast; ring

/-! ## Module 2: Prime-Square Spikes and Exact First Total Collapse at x = 1234 -/

/-- Unbounded prime-square spikes: for every prime `p >= 11`, lifting each of the `44` eternal
residues modulo `P(p - 1)` to its `p - 1` admissible lifts avoiding `p | (p^2 + a)` (plus the
single exceptional lift of `k = 0` with `p | a`, since `gcd(p^2 + a, P(p)) = p <= p^2`) yields at
least `44 * (p - 1) + 1` elements in `constrainedResidues (p ^ 2)`. -/
private lemma card_constrainedResidues_prime_sq_ge {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    44 * (p - 1) + 1 ≤ (constrainedResidues (p ^ 2)).card := by
  have hsqrt : Nat.sqrt (p ^ 2) = p := Nat.sqrt_eq' p
  set M := primorial (p - 1)
  have hMp : primorial p = p * M := by
    have heq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [heq, primorial_succ, if_pos (heq ▸ hp)]
    rw [← heq]
  have hMpos : 0 < M := primorial_pos (p - 1)
  -- Handle `p = 7` and `p >= 11` uniformly using `eternalRes (p * M) k + M * j` modulo `p * M`.
  have hcop : Nat.Coprime p M := coprime_prime_primorial hp (by omega)
  let liftFn (kj : ℕ × ℕ) : ℕ := (M * kj.2 + (p * M - kj.1)) % (p * M)
  have hM30 : 30 ≤ M := by
    rw [← primorial_small.2.2.2.2.2.2.1]
    exact Nat.le_of_dvd hMpos (primorial_dvd_primorial (by omega))
  have hpM_gt : 210 ≤ p * M := by
    calc 210 = 7 * 30 := by norm_num
      _ ≤ p * M := Nat.mul_le_mul (by omega : 7 ≤ p) hM30
  have hlift_div : ∀ k ≤ 48, ∀ j : ℕ, (M : ℤ) ∣ (liftFn (k, j) : ℤ) + (k : ℤ) := by
    intro k hk j
    have hmod : M * j + (p * M - k) = p * M * ((M * j + (p * M - k)) / (p * M)) +
        liftFn (k, j) := (Nat.div_add_mod _ _).symm
    have hkpM : k ≤ p * M := by omega
    refine ⟨(j : ℤ) + (p : ℤ) - (p : ℤ) * (((M * j + (p * M - k)) / (p * M) : ℕ) : ℤ), ?_⟩
    have h1 : ((M * j + (p * M - k) : ℕ) : ℤ) + (k : ℤ) = (M : ℤ) * ((j : ℤ) + (p : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_sub hkpM]; push_cast; ring
    have h2 : ((M * j + (p * M - k) : ℕ) : ℤ) =
        (p : ℤ) * (M : ℤ) * (((M * j + (p * M - k)) / (p * M) : ℕ) : ℤ) +
        (liftFn (k, j) : ℤ) := by
      conv_lhs => rw [hmod]
      push_cast; ring
    linarith [show (M : ℤ) * ((j : ℤ) + (p : ℤ) -
        (p : ℤ) * (((M * j + (p * M - k)) / (p * M) : ℕ) : ℤ)) =
      (M : ℤ) * ((j : ℤ) + (p : ℤ)) -
      (p : ℤ) * (M : ℤ) * (((M * j + (p * M - k)) / (p * M) : ℕ) : ℤ) by ring]
  have hlift_mem_if : ∀ k ∈ eternalShifts, ∀ j < p,
      ¬ p ∣ p ^ 2 + liftFn (k, j) → liftFn (k, j) ∈ constrainedResidues (p ^ 2) := by
    intro k hk j _ hnd
    have hk48 : k ≤ 48 := eternalShifts_le hk
    have hlt : liftFn (k, j) < primorial (Nat.sqrt (p ^ 2)) := by
      rw [hsqrt, hMp]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos hMpos)
    rw [mem_constrainedResidues]
    refine ⟨hlt, fun n hn => ?_⟩
    rw [Finset.mem_Icc] at hn
    by_cases hnp : n < p ^ 2
    · have hsn : Nat.sqrt n ≤ p - 1 := by
        have : Nat.sqrt n < p := Nat.sqrt_lt'.mpr hnp
        omega
      rw [int_gcd_eq_of_dvd_add (primorial_dvd_primorial hsn) (hlift_div k hk48 j)]
      exact nat_gcd_le_self_of_mem_eternal hk hn.1
    · have hne : n = p ^ 2 := by omega
      subst hne; rw [hsqrt, hMp]
      have hcp : Nat.Coprime (p ^ 2 + liftFn (k, j)) p :=
        (hp.coprime_iff_not_dvd.mpr hnd).symm
      rw [Nat.gcd_comm, hcp.symm.gcd_mul_left_cancel, Nat.gcd_comm,
        int_gcd_eq_of_dvd_add dvd_rfl (hlift_div k hk48 j)]
      have hsub : p - 1 ≤ Nat.sqrt (p ^ 2) := by rw [hsqrt]; omega
      exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _))
        (Nat.gcd_dvd_gcd_of_dvd_right _ (primorial_dvd_primorial hsub))).trans
        (nat_gcd_le_self_of_mem_eternal hk (by nlinarith [hp.two_le]))
  have hlift_zero : liftFn (0, 0) = 0 := by
    dsimp [liftFn]; simp
  have hlift_inj : ∀ k₁ ∈ eternalShifts, ∀ k₂ ∈ eternalShifts, ∀ j₁ < p, ∀ j₂ < p,
      liftFn (k₁, j₁) = liftFn (k₂, j₂) → k₁ = k₂ ∧ j₁ = j₂ := by
    intro k₁ hk₁ k₂ hk₂ j₁ hj₁ j₂ hj₂ heq
    have h1 := eternalShifts_le hk₁
    have h2 := eternalShifts_le hk₂
    have hd1 := hlift_div k₁ h1 j₁
    have hd2 := hlift_div k₂ h2 j₂
    rw [heq] at hd1
    have hkd : (M : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := by
      have := dvd_sub hd1 hd2
      rwa [show (liftFn (k₂, j₂) : ℤ) + k₁ - ((liftFn (k₂, j₂) : ℤ) + k₂) =
        (k₁ : ℤ) - k₂ by ring] at this
    have hkeq : k₁ = k₂ := by
      have hM210 : 210 ≤ M := by
        rw [← primorial_small.2.2.2.2.2.2.2]
        exact Nat.le_of_dvd hMpos (primorial_dvd_primorial (by omega))
      by_contra hne
      have hle := Nat.le_of_dvd (by omega : 0 < Int.natAbs ((k₁ : ℤ) - k₂))
        (Int.natCast_dvd.mp hkd)
      omega
    subst hkeq
    have hmod_eq : (M * j₁ + (p * M - k₁)) ≡ (M * j₂ + (p * M - k₁)) [MOD p * M] := heq
    have hp_mod : M * j₁ ≡ M * j₂ [MOD p] :=
      Nat.ModEq.add_right_cancel' (p * M - k₁) (Nat.ModEq.of_mul_right M hmod_eq)
    have hj_mod : j₁ ≡ j₂ [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop hp_mod
    exact ⟨rfl, (Nat.mod_eq_of_lt hj₁) ▸ (Nat.mod_eq_of_lt hj₂) ▸ hj_mod⟩
  -- For each `k in E`, at most one `j in range p` satisfies `p | (p^2 + liftFn (k, j))`.
  let S : Finset (ℕ × ℕ) :=
    (eternalShifts ×ˢ Finset.range p).filter fun kj =>
      ¬ p ∣ p ^ 2 + liftFn kj ∨ kj = (0, 0)
  have hS_sub : S.image liftFn ⊆ constrainedResidues (p ^ 2) := by
    intro a ha
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := Finset.mem_image.mp ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkj
    rcases hkj.2 with hnd | heq
    · exact hlift_mem_if k hkj.1.1 j hkj.1.2 hnd
    · cases heq; rw [hlift_zero]; exact zero_mem_constrainedResidues (p ^ 2)
  have hS_inj : Set.InjOn liftFn (S : Set (ℕ × ℕ)) := by
    intro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
    obtain ⟨ek, ej⟩ := hlift_inj k₁ h₁.1.1 k₂ h₂.1.1 j₁ h₁.1.2 j₂ h₂.1.2 heq
    exact Prod.ext ek ej
  have hfiber : ∀ k ∈ eternalShifts,
      (if k = 0 then p else p - 1) ≤
        ((Finset.range p).filter fun j => ¬ p ∣ p ^ 2 + liftFn (k, j) ∨ (k, j) = (0, 0)).card := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [if_pos rfl]
      have hcard : ((Finset.range p).filter fun j =>
          ¬ p ∣ p ^ 2 + liftFn (0, j) ∨ (0, j) = (0, 0)) = Finset.range p := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Prod.mk.injEq, true_and,
          and_iff_left_iff_imp]
        intro hj; by_cases hj0 : j = 0
        · exact Or.inr hj0
        · refine Or.inl fun hd => ?_
          have hd' : p ∣ liftFn (0, j) :=
            (Nat.dvd_add_right ⟨p, sq p⟩).mp hd
          have hmod : p ∣ M * j + (p * M - 0) := by
            have h1 := Nat.div_add_mod (M * j + (p * M - 0)) (p * M)
            rw [← h1]
            exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right p M) _) hd'
          simp only [Nat.sub_zero] at hmod
          have hMj : p ∣ M * j := (Nat.dvd_add_left (dvd_mul_right p M)).mp hmod
          rcases hp.dvd_mul.mp hMj with hM | hj'
          · exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt dvd_rfl hM hcop
          · exact absurd (Nat.le_of_dvd (by omega) hj') (by omega)
      rw [hcard, Finset.card_range]
    · rw [if_neg hk0]
      set bad := (Finset.range p).filter fun j => p ∣ p ^ 2 + liftFn (k, j)
      have hbad_le : bad.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
        simp only [bad, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        have hd_of : ∀ j, p ∣ p ^ 2 + liftFn (k, j) → p ∣ M * j + (p * M - k) := fun j hd => by
          have hd' : p ∣ liftFn (k, j) := (Nat.dvd_add_right ⟨p, sq p⟩).mp hd
          rw [← Nat.div_add_mod (M * j + (p * M - k)) (p * M)]
          exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right p M) _) hd'
        have hmod : M * j₁ + (p * M - k) ≡ M * j₂ + (p * M - k) [MOD p] :=
          (Nat.modEq_zero_iff_dvd.mpr (hd_of j₁ hj₁.2)).trans
            (Nat.modEq_zero_iff_dvd.mpr (hd_of j₂ hj₂.2)).symm
        have hj_mod : j₁ ≡ j₂ [MOD p] :=
          Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' _ hmod)
        exact (Nat.mod_eq_of_lt hj₁.1) ▸ (Nat.mod_eq_of_lt hj₂.1) ▸ hj_mod
      have hcomp : (Finset.range p) \ bad ⊆ (Finset.range p).filter fun j =>
          ¬ p ∣ p ^ 2 + liftFn (k, j) ∨ (k, j) = (0, 0) := fun j hj => by
        simp only [Finset.mem_sdiff, bad, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨hj.1, Or.inl (fun hd => hj.2 ⟨hj.1, hd⟩)⟩
      have hge := Finset.card_le_card hcomp
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range] at hge
      exact le_trans (Nat.sub_le_sub_left hbad_le p) hge
  have hS_card : 44 * (p - 1) + 1 ≤ S.card := by
    have hsum : S.card = ∑ k ∈ eternalShifts,
        ((Finset.range p).filter fun j =>
          ¬ p ∣ p ^ 2 + liftFn (k, j) ∨ (k, j) = (0, 0)).card := by
      simp only [S, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    have h0 : (0 : ℕ) ∈ eternalShifts := mem_eternalShifts.mpr (Or.inl (Nat.zero_le 24))
    calc 44 * (p - 1) + 1
        = ∑ k ∈ eternalShifts, (if k = 0 then p else p - 1) := by
          rw [← Finset.add_sum_erase _ _ h0, if_pos rfl,
            Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk),
            Finset.sum_const, Finset.card_erase_of_mem h0, card_eternalShifts, smul_eq_mul]
          omega
      _ ≤ ∑ k ∈ eternalShifts, ((Finset.range p).filter fun j =>
          ¬ p ∣ p ^ 2 + liftFn (k, j) ∨ (k, j) = (0, 0)).card := Finset.sum_le_sum hfiber
  calc 44 * (p - 1) + 1 ≤ S.card := hS_card
    _ = (S.image liftFn).card := (Finset.card_image_of_injOn hS_inj).symm
    _ ≤ (constrainedResidues (p ^ 2)).card := Finset.card_le_card hS_sub

/-- Single-prime CRT elimination helper: if `a in C(x)` satisfies `P(q - 1) | a + k` for `k in E`
and `q` is prime, then any `m` with `q^2 <= m + k <= x`, `q | m + (a + k)`, and `d | m`,
`d | P(q - 1)`, `m + k < q * d` yields a contradiction. -/
private lemma elim_residue_by_witness {x a k q m d : ℕ} (hq : q.Prime)
    (ha : a ∈ constrainedResidues x)
    (hdiv : (primorial (q - 1) : ℤ) ∣ (a : ℤ) + (k : ℤ))
    (hlo : q ^ 2 ≤ m + k) (hhi : m + k ≤ x)
    (hqd : (q : ℤ) ∣ (m : ℤ) + ((a : ℤ) + (k : ℤ)))
    (hdm : d ∣ m) (hdP : d ∣ primorial (q - 1)) (hbig : m + k < q * d) : False := by
  set n := m + k
  have hn1 : 1 ≤ n := lt_of_lt_of_le (pow_pos hq.pos 2) hlo
  have hle : Nat.gcd (n + a) (primorial (Nat.sqrt n)) ≤ n :=
    (mem_constrainedResidues.mp ha).2 n (Finset.mem_Icc.mpr ⟨hn1, hhi⟩)
  have hqs : q ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hlo)
  have hq_na : q ∣ n + a := by
    rw [← Int.natCast_dvd_natCast]
    convert hqd using 1; dsimp [n]; ring
  have hd_na : d ∣ n + a := by
    rw [← Int.natCast_dvd_natCast]
    have h1 : (d : ℤ) ∣ (a : ℤ) + (k : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hdP) hdiv
    have h2 : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hdm
    have heq : ((n + a : ℕ) : ℤ) = (m : ℤ) + ((a : ℤ) + (k : ℤ)) := by dsimp [n]; ring
    rw [heq]; exact dvd_add h2 h1
  have hcop : Nat.Coprime q d :=
    Nat.Coprime.coprime_dvd_right hdP (coprime_prime_primorial hq (Nat.sub_lt hq.pos one_pos))
  have hqd_na : q * d ∣ n + a := hcop.mul_dvd_of_dvd_of_dvd hq_na hd_na
  have hqd_P : q * d ∣ primorial (Nat.sqrt n) :=
    hcop.mul_dvd_of_dvd_of_dvd (prime_dvd_primorial hq hqs)
      (dvd_trans hdP (primorial_dvd_primorial ((Nat.sub_le q 1).trans hqs)))
  have hge := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (primorial_pos _))
    (Nat.dvd_gcd hqd_na hqd_P)
  omega

/-- Smooth squarefree divisor criterion: if `d` is squarefree and every prime factor of `d` is at
most `y`, then `d | primorial y`. -/
private lemma dvd_primorial_of_squarefree {d y : ℕ} (_hd0 : d ≠ 0) (hsq : Squarefree d)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ d → p ≤ y) : d ∣ primorial y := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p r hp hpr => ?_
  rcases r with _ | _ | r
  · simp
  · rw [pow_one] at hpr ⊢; exact prime_dvd_primorial hp (hsm p hp hpr)
  · exfalso
    have hp2 : p * p ∣ d := dvd_trans ⟨p ^ r, by ring⟩ hpr
    exact hp.not_isUnit (hsq p hp2)

/-- Criterion converting total modulo-`P(floor(sqrt x))` collapse into exact cardinality `44`. -/
private lemma card_constrainedResidues_eq_44_of_collapse {x : ℕ} (hx : 49 ≤ x)
    (hcol : ∀ a ∈ constrainedResidues x,
      ∃ k ∈ eternalShifts, (primorial (Nat.sqrt x) : ℤ) ∣ (a : ℤ) + (k : ℤ)) :
    (constrainedResidues x).card = 44 := by
  set M := primorial (Nat.sqrt x)
  have hs7 : 7 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hM210 : 210 ≤ M := by
    rw [← primorial_small.2.2.2.2.2.2.2]
    exact Nat.le_of_dvd (primorial_pos _) (primorial_dvd_primorial hs7)
  have heq : constrainedResidues x = eternalShifts.image (eternalRes M) := by
    apply Finset.Subset.antisymm
    · intro a ha
      have haM : a < M := (mem_constrainedResidues.mp ha).1
      obtain ⟨k, hk, ⟨t, ht⟩⟩ := hcol a ha
      have hk48 : k ≤ 48 := eternalShifts_le hk
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      unfold eternalRes; split_ifs with hk0
      · subst hk0; simp only [CharP.cast_eq_zero, add_zero] at ht
        have : t = 0 := by nlinarith
        subst this; omega
      · have haM' : (a : ℤ) < M := by exact_mod_cast haM
        have hM210' : (210 : ℤ) ≤ M := by exact_mod_cast hM210
        have hk48' : (k : ℤ) ≤ 48 := by exact_mod_cast hk48
        have hpos' : (0 : ℤ) < (a : ℤ) + (k : ℤ) := by omega
        have hlt2' : (a : ℤ) + (k : ℤ) < (M : ℤ) * 2 := by omega
        have ht0 : 0 < t := by nlinarith
        have ht2 : t < 2 := by nlinarith
        have : t = 1 := by omega
        subst this; omega
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact eternalRes_mem_constrained hx hk
  rw [heq, Finset.card_image_of_injOn (eternalRes_injOn (by omega)), card_eternalShifts]

/-! ## Module 3: Mordell's Fourth-Moment Kloosterman Identity and Hyperbolic Equidistribution -/

/-- The standard additive character `e_q(x) = exp(2 * pi * i * x / q)` on `ZMod q`. -/
private noncomputable def addCharQ (q : ℕ) (x : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ))

private lemma addCharQ_zero (q : ℕ) [NeZero q] : addCharQ q 0 = 1 := by
  unfold addCharQ; simp

private lemma addCharQ_norm (q : ℕ) (x : ZMod q) : ‖addCharQ q x‖ = 1 := by
  unfold addCharQ
  by_cases hq : q = 0
  · subst hq; simp
  · have hre : (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ)) =
        (((2 * Real.pi * (x.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre, Complex.norm_exp_ofReal_mul_I]

private lemma addCharQ_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    addCharQ q (x + y) = addCharQ q x * addCharQ q y := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold addCharQ
  rw [← Complex.exp_add, ZMod.val_add]
  have hmod := (Nat.div_add_mod (x.val + y.val) q).symm
  set t : ℕ := (x.val + y.val) / q
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (((x.val + y.val) % q : ℕ) : ℂ) / (q : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (q : ℂ) +
       2 * Real.pi * Complex.I * (y.val : ℂ) / (q : ℂ)) +
      (-(t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcast : ((x.val : ℂ) + (y.val : ℂ)) =
        (q : ℂ) * (t : ℂ) + (((x.val + y.val) % q : ℕ) : ℂ) := by
      exact_mod_cast hmod
    have hsub : (((x.val + y.val) % q : ℕ) : ℂ) =
        (x.val : ℂ) + (y.val : ℂ) - (q : ℂ) * (t : ℂ) := by linear_combination -hcast
    rw [hsub]; push_cast; field_simp [hqC]; ring
  have hint_e : Complex.exp ((-(t : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    simpa using Complex.exp_int_mul_two_pi_mul_I (-(t : ℤ))
  rw [hdiff, Complex.exp_add, hint_e, mul_one]

private lemma addCharQ_neg (q : ℕ) [NeZero q] (x : ZMod q) :
    addCharQ q (-x) = starRingEnd ℂ (addCharQ q x) := by
  have hmul : addCharQ q x * addCharQ q (-x) = 1 := by
    rw [← addCharQ_add, add_neg_cancel, addCharQ_zero]
  have hn : addCharQ q x * starRingEnd ℂ (addCharQ q x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, addCharQ_norm]; simp
  have hne : addCharQ q x ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hn.symm)

private lemma addCharQ_natCast (q n : ℕ) [NeZero q] :
    addCharQ q (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold addCharQ; rw [ZMod.val_natCast]
  have hmod : (n : ℂ) = (q : ℂ) * ((n / q : ℕ) : ℂ) + ((n % q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod n q).symm
  have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((n % q : ℕ) : ℂ) / (q : ℂ) +
      (((n / q : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have h1 : (((n / q : ℕ) : ℤ) : ℂ) = ((n / q : ℕ) : ℂ) := Int.cast_natCast _
    rw [h1, hmod]; field_simp [hqC]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma sum_addCharQ (q : ℕ) [NeZero q] (x : ZMod q) :
    ∑ u : ZMod q, addCharQ q (u * x) = if x = 0 then (q : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp [addCharQ_zero, ZMod.card]
  · have hne1 : addCharQ q x ≠ 1 := by
      intro h1
      have hv_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv =>
        hx ((ZMod.val_eq_zero x).mp hv)
      have hv_lt : x.val < q := x.val_lt
      unfold addCharQ at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have heq : (x.val : ℂ) = (m : ℂ) * (q : ℂ) := by
        apply mul_left_cancel₀ hpi
        have := congrArg (· * (q : ℂ)) hm
        simp only [div_mul_cancel₀ _ hq] at this
        linear_combination this
      have heqZ : (x.val : ℤ) = m * (q : ℤ) := by exact_mod_cast heq
      have h1' : 0 < m := by nlinarith
      have h2' : m < 1 := by nlinarith
      omega
    have hshift : (addCharQ q x - 1) * ∑ u : ZMod q, addCharQ q (u * x) = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hsum_eq : ∑ u : ZMod q, addCharQ q x * addCharQ q (u * x) =
          ∑ u : ZMod q, addCharQ q (u * x) := by
        calc ∑ u : ZMod q, addCharQ q x * addCharQ q (u * x)
            = ∑ u : ZMod q, addCharQ q ((u + 1) * x) :=
              Finset.sum_congr rfl fun u _ => by
                rw [← addCharQ_add, add_mul, one_mul, add_comm]
          _ = ∑ u : ZMod q, addCharQ q (u * x) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) fun u => addCharQ q (u * x)
      rw [hsum_eq, sub_self]
    exact (mul_eq_zero.mp hshift).resolve_left (sub_ne_zero.mpr hne1)

/-- The Kloosterman sum `K(a, b; q) = sum_{x in F_q, x != 0} e_q(a * x + b * x^{-1})`. -/
private noncomputable def kloostermanQ (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0, addCharQ q (a * x + b * x⁻¹)

private lemma kloostermanQ_dilate {q : ℕ} [Fact q.Prime] (a b c : ZMod q) (hc : c ≠ 0) :
    kloostermanQ q (a * c) (b * c⁻¹) = kloostermanQ q a b := by
  unfold kloostermanQ
  set U := (Finset.univ : Finset (ZMod q)).erase 0
  refine Finset.sum_bij (fun x _ => c * x) (fun x hx => ?_)
    (fun x₁ _ x₂ _ h => mul_left_cancel₀ hc h) (fun y hy => ?_) (fun x _ => ?_)
  · exact Finset.mem_erase.mpr ⟨mul_ne_zero hc (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
  · refine ⟨c⁻¹ * y, Finset.mem_erase.mpr
      ⟨mul_ne_zero (inv_ne_zero hc) (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · congr 1
    rw [mul_inv, show a * c * x = a * (c * x) by ring,
      show b * c⁻¹ * x⁻¹ = b * (c⁻¹ * x⁻¹) by ring, mul_comm c⁻¹ x⁻¹]

/-- Mordell's exact counting lemma over `F_q` (`q >= 3` prime): the system `x1 + x2 = x3 + x4` and
`x1^{-1} + x2^{-1} = x3^{-1} + x4^{-1}` has exactly `3 * (q - 1) * (q - 2)` solutions in
`(F_q^\times)^4`. -/
private lemma mordell_quartet_card {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) :
    (let U := (Finset.univ : Finset (ZMod q)).erase 0
     ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
       t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹).card =
      3 * (q - 1) * (q - 2) := by
  have hq_pr : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
  set U := (Finset.univ : Finset (ZMod q)).erase 0
  have hU_card : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hiff : ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ x₃ ∈ U, ∀ x₄ ∈ U,
      (x₁ + x₂ = x₃ + x₄ ∧ x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹) ↔
        (x₁ + x₂ = 0 ∧ x₃ + x₄ = 0) ∨
        (x₁ + x₂ ≠ 0 ∧ ((x₃ = x₁ ∧ x₄ = x₂) ∨ (x₃ = x₂ ∧ x₄ = x₁))) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄
    have n1 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
    have n2 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
    have n3 : x₃ ≠ 0 := (Finset.mem_erase.mp hx₃).1
    have n4 : x₄ ≠ 0 := (Finset.mem_erase.mp hx₄).1
    refine ⟨fun ⟨hs, hi⟩ => ?_, fun h => ?_⟩
    · by_cases hs0 : x₁ + x₂ = 0
      · exact Or.inl ⟨hs0, hs.symm.trans hs0⟩
      · refine Or.inr ⟨hs0, ?_⟩
        have h12 : x₁⁻¹ + x₂⁻¹ = (x₁ + x₂) * (x₁ * x₂)⁻¹ := by field_simp; ring
        have h34 : x₃⁻¹ + x₄⁻¹ = (x₁ + x₂) * (x₃ * x₄)⁻¹ := by rw [hs]; field_simp; ring
        rw [h12, h34] at hi
        have hprod : x₁ * x₂ = x₃ * x₄ := inv_injective (mul_left_cancel₀ hs0 hi)
        have hfac : (x₃ - x₁) * (x₃ - x₂) = 0 := by
          have hx4 : x₄ = x₁ + x₂ - x₃ := eq_sub_of_add_eq' hs.symm
          rw [hx4] at hprod; linear_combination hprod
        rcases mul_eq_zero.mp hfac with e1 | e2
        · have ex : x₃ = x₁ := sub_eq_zero.mp e1
          exact Or.inl ⟨ex, add_left_cancel (ex ▸ hs.symm)⟩
        · have ex : x₃ = x₂ := sub_eq_zero.mp e2
          exact Or.inr ⟨ex, add_left_cancel (by rw [ex, add_comm x₁ x₂] at hs; exact hs.symm)⟩
    · rcases h with ⟨h1, h2⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have e1 : x₂ = -x₁ := eq_neg_of_add_eq_zero_right h1
        have e2 : x₄ = -x₃ := eq_neg_of_add_eq_zero_right h2
        subst e1 e2; exact ⟨by ring, by simp [inv_neg]⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨add_comm _ _, add_comm _ _⟩
  set S := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
    t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹
  set S₀ := (U ×ˢ U).filter fun p => p.1 + p.2 = 0
  set S₁ := (U ×ˢ U).filter fun p => p.1 + p.2 ≠ 0
  have hS₀_card : S₀.card = q - 1 := by
    refine (Finset.card_bij (fun x _ => (x, -x)) (fun x hx => ?_)
      (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun ⟨x, y⟩ hxy => ?_)).symm.trans hU_card
    · have nx := (Finset.mem_erase.mp hx).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hx, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr nx, Finset.mem_univ _⟩⟩, add_neg_cancel x⟩
    · simp only [S₀, Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨x, hxy.1.1, Prod.ext rfl (eq_neg_of_add_eq_zero_right hxy.2).symm⟩
  have hS_split : S.card = ∑ p ∈ U ×ˢ U,
      ((U ×ˢ U).filter fun r => p.1 + p.2 = r.1 + r.2 ∧ p.1⁻¹ + p.2⁻¹ = r.1⁻¹ + r.2⁻¹).card := by
    simp only [S, Finset.card_filter, Finset.sum_product]
  have hfib : ∀ p ∈ U ×ˢ U,
      ((U ×ˢ U).filter fun r => p.1 + p.2 = r.1 + r.2 ∧ p.1⁻¹ + p.2⁻¹ = r.1⁻¹ + r.2⁻¹).card =
        if p.1 + p.2 = 0 then q - 1 else if p.1 = p.2 then 1 else 2 := by
    rintro ⟨x₁, x₂⟩ hp
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hp
    by_cases hs0 : x₁ + x₂ = 0
    · rw [if_pos hs0, ← hS₀_card]; congr 1; ext ⟨x₃, x₄⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_product]
      refine and_congr_right fun ⟨hx₃, hx₄⟩ => ?_
      rw [hiff x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄]
      simp [hs0]
    · rw [if_neg hs0]
      have hset : ((U ×ˢ U).filter fun r =>
            x₁ + x₂ = r.1 + r.2 ∧ x₁⁻¹ + x₂⁻¹ = r.1⁻¹ + r.2⁻¹) =
          ({(x₁, x₂), (x₂, x₁)} : Finset (ZMod q × ZMod q)) := by
        ext ⟨x₃, x₄⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hx₃, hx₄⟩, h⟩ => ?_, fun h => ?_⟩
        · rcases (hiff x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄).mp h with ⟨c, _⟩ | ⟨_, c⟩
          · exact absurd c hs0
          · exact c
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨hx₁, hx₂⟩, rfl, rfl⟩
          · exact ⟨⟨hx₂, hx₁⟩, add_comm _ _, add_comm _ _⟩
      rw [hset]
      split_ifs with heq
      · dsimp only at heq; subst heq; simp
      · rw [Finset.card_pair fun h => heq (Prod.mk.inj h).1]
  rw [hS_split, Finset.sum_congr rfl hfib]
  have hpart : ∑ p ∈ U ×ˢ U, (if p.1 + p.2 = 0 then q - 1 else if p.1 = p.2 then 1 else 2) =
      ∑ p ∈ S₀, (q - 1) + ∑ p ∈ S₁, (if p.1 = p.2 then 1 else 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (U ×ˢ U) (fun p => p.1 + p.2 = 0)]
    congr 1
    · exact Finset.sum_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2
    · exact Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_filter.mp hp).2
  rw [hpart, Finset.sum_const, hS₀_card, smul_eq_mul]
  have hS₁_card : S₁.card = (q - 1) * (q - 1) - (q - 1) := by
    have htot : S₀.card + S₁.card = (U ×ˢ U).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_product, hU_card, hS₀_card] at htot; omega
  set D := S₁.filter fun p => p.1 = p.2
  have hD_card : D.card = q - 1 := by
    refine (Finset.card_bij (fun x _ => (x, x)) (fun x hx => ?_)
      (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun ⟨x, y⟩ hxy => ?_)).symm.trans hU_card
    · have nx := (Finset.mem_erase.mp hx).1
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, ?_⟩, rfl⟩
      rw [← two_mul]; exact mul_ne_zero h2ne nx
    · simp only [D, S₁, Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨x, hxy.1.1.1, Prod.ext rfl hxy.2⟩
  have hS₁_sum : ∑ p ∈ S₁, (if p.1 = p.2 then (1 : ℕ) else 2) =
      D.card + 2 * (S₁.card - D.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun p => p.1 = p.2)]
    have h1 : ∑ p ∈ D, (if p.1 = p.2 then (1 : ℕ) else 2) = D.card := by
      rw [Finset.sum_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ p ∈ S₁.filter (fun p => ¬ p.1 = p.2), (if p.1 = p.2 then (1 : ℕ) else 2) =
        2 * (S₁.card - D.card) := by
      have hc : D.card + (S₁.filter fun p => ¬ p.1 = p.2).card = S₁.card :=
        Finset.card_filter_add_card_filter_not _
      rw [Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_filter.mp hp).2,
        Finset.sum_const, smul_eq_mul, mul_comm, show (S₁.filter fun p => ¬ p.1 = p.2).card =
          S₁.card - D.card by omega]
    rw [h1, h2]
  rw [hS₁_sum, hD_card, hS₁_card]
  zify [show q - 1 ≤ (q - 1) * (q - 1) from Nat.le_mul_self (q - 1),
    show q - 1 ≤ (q - 1) * (q - 1) - (q - 1) by
      have : 2 ≤ q - 1 := by omega
      calc q - 1 = (q - 1) * 1 := (mul_one _).symm
        _ ≤ (q - 1) * (q - 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (q - 1) * (q - 1) - (q - 1) := by
          rw [show q - 2 = (q - 1) - 1 by omega, Nat.mul_sub_one],
    show 1 ≤ q by omega, show 2 ≤ q by omega]
  ring

/-- Mordell's exact fourth-moment Kloosterman identity (1932) and resulting `3^{1/4} * q^{3/4}`
uniform pointwise Kloosterman bound for odd primes `q >= 3`. -/
private lemma mordell_kloosterman_fourth_moment {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) :
    (∑ u : ZMod q, ∑ v : ZMod q, ‖kloostermanQ q u v‖ ^ 4 =
      3 * (q : ℝ) ^ 2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ)) ∧
    (∀ a b : ZMod q, a ≠ 0 → b ≠ 0 → ‖kloostermanQ q a b‖ ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) *
      (q : ℝ) ^ ((3 : ℝ) / 4)) := by
  set U := (Finset.univ : Finset (ZMod q)).erase 0
  have hnorm4 : ∀ u v : ZMod q, ((‖kloostermanQ q u v‖ ^ 4 : ℝ) : ℂ) =
      kloostermanQ q u v * kloostermanQ q u v *
      starRingEnd ℂ (kloostermanQ q u v) * starRingEnd ℂ (kloostermanQ q u v) := by
    intro u v
    have h2 : ((‖kloostermanQ q u v‖ ^ 2 : ℝ) : ℂ) =
        kloostermanQ q u v * starRingEnd ℂ (kloostermanQ q u v) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((‖kloostermanQ q u v‖ ^ 4 : ℝ) : ℂ)
        = ((‖kloostermanQ q u v‖ ^ 2 : ℝ) : ℂ) * ((‖kloostermanQ q u v‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
      _ = _ := by rw [h2]; ring
  have h4C : (∑ u : ZMod q, ∑ v : ZMod q, ((‖kloostermanQ q u v‖ ^ 4 : ℝ) : ℂ)) =
      (q : ℂ) ^ 2 * ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun t =>
        t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧
        t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹).card : ℂ) := by
    have hexp : ∀ u v : ZMod q, ((‖kloostermanQ q u v‖ ^ 4 : ℝ) : ℂ) =
        ∑ t ∈ (U ×ˢ U) ×ˢ (U ×ˢ U),
          addCharQ q (u * (t.1.1 + t.1.2 - t.2.1 - t.2.2)) *
          addCharQ q (v * (t.1.1⁻¹ + t.1.2⁻¹ - t.2.1⁻¹ - t.2.2⁻¹)) := by
      intro u v; rw [hnorm4 u v]; unfold kloostermanQ
      simp only [map_sum, ← addCharQ_neg]
      have h2s : ∀ (f g : ZMod q → ℂ), (∑ x ∈ U, f x) * (∑ y ∈ U, g y) =
          ∑ p ∈ U ×ˢ U, f p.1 * g p.2 := fun f g => by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      have h2p : (∑ p ∈ U ×ˢ U, addCharQ q (u * p.1 + v * p.1⁻¹) *
            addCharQ q (u * p.2 + v * p.2⁻¹)) *
          (∑ r ∈ U ×ˢ U, addCharQ q (-(u * r.1 + v * r.1⁻¹)) *
            addCharQ q (-(u * r.2 + v * r.2⁻¹))) =
          ∑ t ∈ (U ×ˢ U) ×ˢ (U ×ˢ U),
            (addCharQ q (u * t.1.1 + v * t.1.1⁻¹) * addCharQ q (u * t.1.2 + v * t.1.2⁻¹)) *
            (addCharQ q (-(u * t.2.1 + v * t.2.1⁻¹)) *
              addCharQ q (-(u * t.2.2 + v * t.2.2⁻¹))) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [mul_assoc (_ * _), h2s, h2s, h2p]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [← addCharQ_add]; congr 1; ring
    simp_rw [hexp]
    rw [Finset.sum_comm (s := Finset.univ)]
    conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ (U ×ˢ U) ×ˢ (U ×ˢ U),
        (∑ u : ZMod q, ∑ v : ZMod q,
          addCharQ q (u * (t.1.1 + t.1.2 - t.2.1 - t.2.2)) *
          addCharQ q (v * (t.1.1⁻¹ + t.1.2⁻¹ - t.2.1⁻¹ - t.2.2⁻¹))) =
        if (t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹)
        then (q : ℂ) ^ 2 else 0 := by
      intro t _
      rw [← Finset.sum_mul_sum, sum_addCharQ, sum_addCharQ]
      have e1 : t.1.1 + t.1.2 - t.2.1 - t.2.2 = 0 ↔ t.1.1 + t.1.2 = t.2.1 + t.2.2 := by
        rw [show t.1.1 + t.1.2 - t.2.1 - t.2.2 = (t.1.1 + t.1.2) - (t.2.1 + t.2.2) by ring,
          sub_eq_zero]
      have e2 : t.1.1⁻¹ + t.1.2⁻¹ - t.2.1⁻¹ - t.2.2⁻¹ = 0 ↔
          t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹ := by
        rw [show t.1.1⁻¹ + t.1.2⁻¹ - t.2.1⁻¹ - t.2.2⁻¹ =
          (t.1.1⁻¹ + t.1.2⁻¹) - (t.2.1⁻¹ + t.2.2⁻¹) by ring, sub_eq_zero]
      by_cases h1 : t.1.1 + t.1.2 = t.2.1 + t.2.2 <;>
        by_cases h2 : t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹ <;>
        simp [e1, e2, h1, h2, sq]
    have hinner' : ∀ t ∈ (U ×ˢ U) ×ˢ U ×ˢ U,
        (∑ v : ZMod q, ∑ u : ZMod q,
          addCharQ q (u * (t.1.1 + t.1.2 - t.2.1 - t.2.2)) *
          addCharQ q (v * (t.1.1⁻¹ + t.1.2⁻¹ - t.2.1⁻¹ - t.2.2⁻¹))) =
        if t.1.1 + t.1.2 = t.2.1 + t.2.2 ∧ t.1.1⁻¹ + t.1.2⁻¹ = t.2.1⁻¹ + t.2.2⁻¹
        then (q : ℂ) ^ 2 else 0 := fun t ht => by
      rw [Finset.sum_comm]; exact hinner t ht
    rw [Finset.sum_congr rfl hinner', Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hid : ∑ u : ZMod q, ∑ v : ZMod q, ‖kloostermanQ q u v‖ ^ 4 =
      3 * (q : ℝ) ^ 2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) := by
    rw [mordell_quartet_card hq3] at h4C
    have hcast : ((∑ u : ZMod q, ∑ v : ZMod q, ‖kloostermanQ q u v‖ ^ 4 : ℝ) : ℂ) =
        ((3 * (q : ℝ) ^ 2 * ((q - 1 : ℕ) : ℝ) * ((q - 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow] at h4C ⊢
      rw [h4C]; push_cast; ring
    exact Complex.ofReal_injective hcast
  refine ⟨hid, fun a b ha hb => ?_⟩
  have hU_card : U.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  let emb (c : ZMod q) : ZMod q × ZMod q := (a * c, b * c⁻¹)
  have hemb_inj : Set.InjOn emb (U : Set (ZMod q)) :=
    fun c₁ _ c₂ _ h => mul_left_cancel₀ ha (Prod.mk.inj h).1
  have hle4 : ((q - 1 : ℕ) : ℝ) * ‖kloostermanQ q a b‖ ^ 4 ≤
      ∑ u : ZMod q, ∑ v : ZMod q, ‖kloostermanQ q u v‖ ^ 4 := by
    let kf (p : ZMod q × ZMod q) : ℝ := ‖kloostermanQ q p.1 p.2‖ ^ 4
    calc ((q - 1 : ℕ) : ℝ) * ‖kloostermanQ q a b‖ ^ 4
        = ∑ c ∈ U, kf (emb c) := by
          have hc_eq : ∀ c ∈ U, kf (emb c) = ‖kloostermanQ q a b‖ ^ 4 := fun c hc => by
            dsimp [kf, emb]; rw [kloostermanQ_dilate a b c (Finset.mem_erase.mp hc).1]
          rw [Finset.sum_congr rfl hc_eq, Finset.sum_const, hU_card, nsmul_eq_mul]
      _ = ∑ p ∈ U.image emb, kf p := (Finset.sum_image hemb_inj).symm
      _ ≤ ∑ p ∈ (Finset.univ : Finset (ZMod q)) ×ˢ Finset.univ, kf p :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p _ => Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩) fun _ _ _ => by dsimp [kf]; positivity
      _ = ∑ u : ZMod q, ∑ v : ZMod q, ‖kloostermanQ q u v‖ ^ 4 :=
          Finset.sum_product _ _ kf
  rw [hid] at hle4
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hq2_le : ((q - 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 2
  have hpow4 : ‖kloostermanQ q a b‖ ^ 4 ≤ 3 * (q : ℝ) ^ 3 := by
    have h1 : ‖kloostermanQ q a b‖ ^ 4 ≤ 3 * (q : ℝ) ^ 2 * ((q - 2 : ℕ) : ℝ) :=
      le_of_mul_le_mul_left (by linarith) hq1_pos
    calc ‖kloostermanQ q a b‖ ^ 4 ≤ 3 * (q : ℝ) ^ 2 * ((q - 2 : ℕ) : ℝ) := h1
      _ ≤ 3 * (q : ℝ) ^ 2 * (q : ℝ) := by gcongr
      _ = 3 * (q : ℝ) ^ 3 := by ring
  have hrhs4 : ((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 3 * (q : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_natCast ((q : ℝ) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hnn : 0 ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  by_contra hgt; push Not at hgt
  have : ((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 < ‖kloostermanQ q a b‖ ^ 4 :=
    pow_lt_pow_left₀ hgt hnn (by norm_num)
  linarith

/-- Jordan's inequality `2 * t <= sin (pi * t)` on `[0, 1 / 2]` for bounding Dirichlet sums. -/
private lemma two_mul_le_sin_pi_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht0)
    (by nlinarith [Real.pi_pos] : Real.pi * t ≤ Real.pi / 2)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc 2 * t = 2 / Real.pi * (Real.pi * t) := by field_simp
    _ ≤ Real.sin (Real.pi * t) := h

/-- `L^1` geometric-series bound on interval exponential sums modulo an odd prime `q >= 3`:
`sum_{h != 0} ‖sum_{n in Icc a b} e_q(h * n)‖ <= q * (log q + 1)`. -/
private lemma sum_norm_interval_addCharQ_le {q : ℕ} [NeZero q] (hq3 : 3 ≤ q) (a b : ℕ) :
    ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
      ‖∑ n ∈ Finset.Icc a b, addCharQ q (h * (n : ZMod q))‖ ≤
        (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hsingle : ∀ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
      ‖∑ n ∈ Finset.Icc a b, addCharQ q (h * (n : ZMod q))‖ ≤
        (q : ℝ) / (2 * (min h.val (q - h.val) : ℝ)) := by
    intro h hh
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hv0 : 1 ≤ h.val := Nat.one_le_iff_ne_zero.mpr fun e => hne ((ZMod.val_eq_zero h).mp e)
    have hvq : h.val < q := h.val_lt
    by_cases hab : a ≤ b
    · set m : ℕ := b - a + 1
      have hgeom : ∑ n ∈ Finset.Icc a b, addCharQ q (h * (n : ZMod q)) =
          addCharQ q (h * (a : ZMod q)) * ∑ j ∈ Finset.range m, (addCharQ q h) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - a) (fun n hn => ?_)
          (fun n₁ hn₁ n₂ hn₂ e => ?_) (fun j hj => ?_) (fun n hn => ?_)
        · rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Icc] at hn
          have hpow : ∀ k : ℕ, (addCharQ q h) ^ k = addCharQ q (h * (k : ZMod q)) := fun k => by
            induction k with
            | zero => simp [addCharQ_zero]
            | succ k ih =>
              rw [pow_succ, ih, ← addCharQ_add]; congr 1; push_cast; ring
          rw [hpow, ← addCharQ_add]; congr 1
          have : a + (n - a) = n := by omega
          calc h * (n : ZMod q) = h * ((a + (n - a) : ℕ) : ZMod q) := by rw [this]
            _ = h * (a : ZMod q) + h * ((n - a : ℕ) : ZMod q) := by push_cast; ring
      set θ : ℝ := Real.pi * (h.val : ℝ) / (q : ℝ)
      have hdiff_norm : ‖addCharQ q h - 1‖ = 2 * Real.sin θ := by
        have hexp : addCharQ q h - 1 =
            Complex.exp (((θ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) -
             Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by
          unfold addCharQ
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
            show ((θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
            Complex.exp_zero]
          congr 2; dsimp [θ]; push_cast; ring1
        have hsin : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
            2 * Complex.I * (Real.sin θ : ℂ) := by
          rw [Complex.ofReal_sin, Complex.sin]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          have hneg : (((-θ : ℝ) : ℂ) * Complex.I) = -(θ : ℂ) * Complex.I := by
            push_cast; ring1
          rw [hneg]
          calc Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)
              = -(Complex.I * Complex.I) *
                  (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
                rw [hI]; ring1
            _ = 2 * Complex.I * (((Complex.exp (-(θ : ℂ) * Complex.I) -
                  Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I) / 2) := by ring1
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by dsimp [θ]; rw [div_le_iff₀ hq_pos]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvq.le) Real.pi_pos.le)
        rw [hexp, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hsin_nn]
      set r := min h.val (q - h.val)
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hr2 : 2 * r ≤ q := by dsimp [r]; omega
      have hsin_ge : 2 * ((r : ℝ) / (q : ℝ)) ≤ Real.sin θ := by
        have hsin_eq : Real.sin θ = Real.sin (Real.pi * ((r : ℝ) / (q : ℝ))) := by
          dsimp [r, θ]
          by_cases hle : h.val ≤ q - h.val
          · rw [min_eq_left hle, mul_div_assoc]
          · rw [min_eq_right (by omega), Nat.cast_sub hvq.le,
              show Real.pi * (((q : ℝ) - (h.val : ℝ)) / (q : ℝ)) =
                Real.pi - Real.pi * (h.val : ℝ) / (q : ℝ) by field_simp,
              Real.sin_pi_sub]
        rw [hsin_eq]
        refine two_mul_le_sin_pi_mul (by positivity) ?_
        rw [div_le_div_iff₀ hq_pos two_pos]
        have : (2 : ℝ) * r ≤ q := by exact_mod_cast hr2
        linarith
      have hne1 : addCharQ q h ≠ 1 := fun e => by
        have : ‖addCharQ q h - 1‖ = 0 := by rw [e, sub_self, norm_zero]
        have hrpos : 0 < 2 * ((r : ℝ) / (q : ℝ)) := by
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
          positivity
        linarith
      rw [hgeom, norm_mul, addCharQ_norm, one_mul, geom_sum_eq hne1, norm_div, hdiff_norm]
      have hnum : ‖addCharQ q h ^ m - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_pow, addCharQ_norm, one_pow, norm_one]; norm_num)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hden_pos : 0 < 2 * (2 * ((r : ℝ) / (q : ℝ))) := by positivity
      calc ‖addCharQ q h ^ m - 1‖ / (2 * Real.sin θ)
          ≤ 2 / (2 * (2 * ((r : ℝ) / (q : ℝ)))) :=
            div_le_div₀ (by norm_num) hnum hden_pos (by linarith)
        _ = (q : ℝ) / (2 * (r : ℝ)) := by field_simp
        _ = (q : ℝ) / (2 * min (h.val : ℝ) ((q : ℝ) - (h.val : ℝ))) := by
            dsimp [r]; rw [Nat.cast_min, Nat.cast_sub hvq.le]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hemp, Finset.sum_empty, norm_zero]
      have : (0 : ℝ) < min (h.val : ℝ) ((q : ℝ) - (h.val : ℝ)) :=
        lt_min (by exact_mod_cast hv0) (sub_pos.mpr (by exact_mod_cast hvq))
      positivity
  calc ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ‖∑ n ∈ Finset.Icc a b, addCharQ q (h * (n : ZMod q))‖
      ≤ ∑ h ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        (q : ℝ) / (2 * (min h.val (q - h.val) : ℝ)) := Finset.sum_le_sum hsingle
    _ = ((q : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 (q - 1), ((min k (q - k) : ℕ) : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun h _ => h.val) (fun h hh => ?_)
          (fun _ _ _ _ e => ZMod.val_injective q e) (fun k hk => ?_) (fun h _ => ?_)
        · have hv0 : h.val ≠ 0 := fun e => (Finset.mem_erase.mp hh).1 ((ZMod.val_eq_zero h).mp e)
          have hvq := h.val_lt; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hk
          have hklt : k < q := by omega
          refine ⟨(k : ZMod q), Finset.mem_erase.mpr ⟨fun e => ?_, Finset.mem_univ _⟩,
            ZMod.val_natCast_of_lt hklt⟩
          have := congrArg ZMod.val e; rw [ZMod.val_natCast_of_lt hklt, ZMod.val_zero] at this
          omega
        · rw [Nat.cast_min, Nat.cast_sub h.val_lt.le]; ring
    _ ≤ ((q : ℝ) / 2) * (2 * ∑ r ∈ Finset.Icc 1 (q / 2), ((r : ℝ))⁻¹) := by
        gcongr
        rw [two_mul]
        have hsplit : ∑ k ∈ Finset.Icc 1 (q - 1), ((min k (q - k) : ℕ) : ℝ)⁻¹ =
            ∑ k ∈ Finset.Icc 1 (q / 2), ((min k (q - k) : ℕ) : ℝ)⁻¹ +
            ∑ k ∈ Finset.Icc (q / 2 + 1) (q - 1), ((min k (q - k) : ℕ) : ℝ)⁻¹ := by
          rw [← Finset.sum_union]
          · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun k hk => le_of_eq ?_
          rw [Finset.mem_Icc] at hk; rw [min_eq_left (by omega)]
        · have hsub : ∑ k ∈ Finset.Icc (q / 2 + 1) (q - 1), ((min k (q - k) : ℕ) : ℝ)⁻¹ =
              ∑ r ∈ Finset.Icc 1 (q - 1 - q / 2), ((r : ℝ))⁻¹ := by
            refine Finset.sum_bij (fun k _ => q - k) (fun k hk => ?_)
              (fun k₁ hk₁ k₂ hk₂ e => ?_) (fun r hr => ?_) (fun k hk => ?_)
            · rw [Finset.mem_Icc] at hk ⊢; omega
            · rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · rw [Finset.mem_Icc] at hr
              exact ⟨q - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · rw [Finset.mem_Icc] at hk; rw [min_eq_right (by omega)]
          rw [hsub]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
          rw [Finset.mem_Icc] at hr ⊢; omega
    _ = (q : ℝ) * (harmonic (q / 2) : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; ring
    _ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by
        gcongr
        have h1 : (harmonic (q / 2) : ℝ) ≤ 1 + Real.log ((q / 2 : ℕ) : ℝ) :=
          harmonic_le_one_add_log (q / 2)
        have h2 : Real.log ((q / 2 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < q / 2 by omega))
            (by exact_mod_cast Nat.div_le_self q 2)
        linarith

/-- Uniform incomplete hyperbolic point-count estimate from Mordell's Kloosterman bound: for every
odd prime `q >= 3`, all subintervals `Icc a1 b1, Icc a2 b2` of `{1, ..., q - 1}`, and every nonzero
`c in ZMod q`,
`|#{(x, y) in I1 x I2 : x * y = c in ZMod q} - |I1| * |I2| / q| <= 2 * q^{3/4} * (log q + 1)^2`. -/
private lemma hyperbolic_interval_count_approx {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 1 ≤ a₁) (hb₁ : b₁ < q) (_ha₂ : 1 ≤ a₂) (_hb₂ : b₂ < q)
    {c : ZMod q} (hc : c ≠ 0) :
    |((((Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂).filter fun p =>
        (p.1 : ZMod q) * (p.2 : ZMod q) = c).card : ℝ) -
      ((Finset.Icc a₁ b₁).card : ℝ) * ((Finset.Icc a₂ b₂).card : ℝ) / (q : ℝ))| ≤
      2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
  set I₁ := Finset.Icc a₁ b₁
  set I₂ := Finset.Icc a₂ b₂
  set U := (Finset.univ : Finset (ZMod q)).erase 0
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_ne : ∀ x ∈ I₁, (x : ZMod q) ≠ 0 := fun x hx e => by
    rw [Finset.mem_Icc] at hx
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  let hatA (k : ZMod q) : ℂ := ∑ n ∈ I₁, addCharQ q ((-k) * (n : ZMod q))
  let hatB (h : ZMod q) : ℂ := ∑ m ∈ I₂, addCharQ q (h * (m : ZMod q))
  have hindA : ∀ z : ZMod q,
      (if ∃ n ∈ I₁, (n : ZMod q) = z then (1 : ℂ) else 0) =
        ((q : ℂ))⁻¹ * ∑ k : ZMod q, hatA k * addCharQ q (k * z) := by
    intro z; dsimp [hatA]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ n ∈ I₁, (∑ k : ZMod q,
        addCharQ q (-k * (n : ZMod q)) * addCharQ q (k * z)) =
        if (n : ZMod q) = z then (q : ℂ) else 0 := fun n _ => by
      simp_rw [← addCharQ_add, show ∀ k : ZMod q, -k * (n : ZMod q) + k * z =
        k * (z - (n : ZMod q)) by intro k; ring]
      rw [sum_addCharQ]; simp only [sub_eq_zero, eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    by_cases hex : ∃ n ∈ I₁, (n : ZMod q) = z
    · rw [if_pos hex]
      obtain ⟨n₀, hn₀, rfl⟩ := hex
      have hcard1 : (I₁.filter fun n : ℕ => (n : ZMod q) = (n₀ : ZMod q)).card = 1 := by
        rw [show (I₁.filter fun n : ℕ => (n : ZMod q) = (n₀ : ZMod q)) = {n₀} by
          ext n; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hn, e⟩ => ?_, fun e => by subst e; exact ⟨hn₀, rfl⟩⟩
          have := congrArg ZMod.val e
          rw [Finset.mem_Icc] at hn hn₀
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this]
        exact Finset.card_singleton n₀
      rw [hcard1, Nat.cast_one, one_mul, inv_mul_cancel₀ hqC]
    · rw [if_neg hex]
      have hemp : (I₁.filter fun n : ℕ => (n : ZMod q) = z) = ∅ := by
        ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun ⟨hn, e⟩ => hex ⟨n, hn, e⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
  set N : ℕ := ((I₁ ×ˢ I₂).filter fun p => (p.1 : ZMod q) * (p.2 : ZMod q) = c).card
  have hfourier : (N : ℂ) - (I₁.card : ℂ) * (I₂.card : ℂ) / (q : ℂ) =
      -((I₁.card : ℂ) / (q : ℂ) ^ 2) * (∑ h ∈ U, hatB h) +
      ((1 : ℂ) / (q : ℂ) ^ 2) * ∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c) := by
    have hN1 : (N : ℂ) = ((q : ℂ))⁻¹ * ∑ h : ZMod q,
        ∑ x ∈ I₁, ∑ y ∈ I₂, addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹)) := by
      rw [Finset.sum_comm]
      conv_rhs => arg 2; arg 2; ext x; rw [Finset.sum_comm]
      have hxy : ∀ x ∈ I₁, ∀ y ∈ I₂,
          (∑ h : ZMod q, addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
          if (x : ZMod q) * (y : ZMod q) = c then (q : ℂ) else 0 := fun x hx y _ => by
        rw [sum_addCharQ]
        have hnx := hx_ne x hx
        have heqv : (y : ZMod q) - c * (x : ZMod q)⁻¹ = 0 ↔
            (x : ZMod q) * (y : ZMod q) = c := by
          rw [sub_eq_zero]
          exact ⟨fun e => by rw [e, mul_comm c, ← mul_assoc, mul_inv_cancel₀ hnx, one_mul],
            fun e => by rw [← e, mul_comm (x : ZMod q), mul_assoc, mul_inv_cancel₀ hnx, mul_one]⟩
        simp [heqv]
      have hsum : (∑ x ∈ I₁, ∑ y ∈ I₂,
          ∑ h : ZMod q, addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
          (N : ℂ) * (q : ℂ) := by
        rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hxy x hx y hy,
          ← Finset.sum_product', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_comm (N : ℂ), ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
    rw [hN1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    have hh0 : (∑ x ∈ I₁, ∑ y ∈ I₂,
        addCharQ q ((0 : ZMod q) * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
        (I₁.card : ℂ) * (I₂.card : ℂ) := by
      simp [addCharQ_zero]
    rw [hh0, mul_add, show ((q : ℂ))⁻¹ * ((I₁.card : ℂ) * (I₂.card : ℂ)) =
      (I₁.card : ℂ) * (I₂.card : ℂ) / (q : ℂ) by ring, add_sub_cancel_left]
    have hh_ne : ∀ h ∈ U,
        (∑ x ∈ I₁, ∑ y ∈ I₂, addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
        ((q : ℂ))⁻¹ * (-(I₁.card : ℂ) * hatB h +
          ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)) := by
      intro h hh
      have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
      have hfact : (∑ x ∈ I₁, ∑ y ∈ I₂,
            addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
          hatB h * ∑ z ∈ U, (if ∃ n ∈ I₁, (n : ZMod q) = z then (1 : ℂ) else 0) *
            addCharQ q ((-h * c) * z⁻¹) := by
        have h1 : (∑ x ∈ I₁, ∑ y ∈ I₂,
              addCharQ q (h * ((y : ZMod q) - c * (x : ZMod q)⁻¹))) =
            hatB h * ∑ x ∈ I₁, addCharQ q ((-h * c) * (x : ZMod q)⁻¹) := by
          dsimp [hatB]; rw [Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← addCharQ_add]; congr 1; ring
        rw [h1]; congr 1
        simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun x _ => (x : ZMod q)) (fun x hx => ?_)
          (fun x₁ hx₁ x₂ hx₂ e => ?_) (fun z hz => ?_) (fun _ _ => rfl)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx_ne x hx, Finset.mem_univ _⟩,
            ⟨x, hx, rfl⟩⟩
        · have := congrArg ZMod.val e
          rw [Finset.mem_Icc] at hx₁ hx₂
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
        · obtain ⟨_, x, hx, rfl⟩ := Finset.mem_filter.mp hz; exact ⟨x, hx, rfl⟩
      rw [hfact]
      simp_rw [hindA, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (hatB h) ((q : ℂ))⁻¹, mul_assoc]; congr 1
      have hswap : (∑ z ∈ U, ∑ k : ZMod q,
            hatA k * (addCharQ q (k * z) * addCharQ q (-h * c * z⁻¹))) =
          ∑ k : ZMod q, hatA k * kloostermanQ q k (-h * c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]; congr 1; unfold kloostermanQ
        exact Finset.sum_congr rfl fun z _ => by rw [← addCharQ_add]
      have hsum_in : (∑ z ∈ U, (∑ k : ZMod q, hatA k * addCharQ q (k * z)) *
            addCharQ q (-h * (c * z⁻¹))) =
          ∑ z ∈ U, ∑ k : ZMod q, hatA k * (addCharQ q (k * z) * addCharQ q (-h * c * z⁻¹)) :=
        Finset.sum_congr rfl fun z _ => by
          rw [← mul_assoc (-h), Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
      rw [hsum_in, hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), mul_add,
        Finset.mul_sum]
      have hk0A : hatA 0 = (I₁.card : ℂ) := by simp [hatA, addCharQ_zero]
      have hk0K : kloostermanQ q 0 (-h * c) = -1 := by
        unfold kloostermanQ
        have hbij : ∑ x ∈ U, addCharQ q (0 * x + -h * c * x⁻¹) =
            ∑ y ∈ U, addCharQ q (y * (-h * c)) := by
          refine Finset.sum_bij (fun x _ => x⁻¹) (fun x hx => Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩)
            (fun _ _ _ _ e => inv_injective e)
            (fun y hy => ⟨y⁻¹, Finset.mem_erase.mpr
              ⟨inv_ne_zero (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩, inv_inv y⟩)
            (fun x _ => by simp [mul_comm])
        rw [hbij]
        have htot := sum_addCharQ q (-h * c)
        rw [if_neg (mul_ne_zero (neg_ne_zero.mpr hne) hc),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
          zero_mul, addCharQ_zero] at htot
        linear_combination htot
      rw [hk0A, hk0K]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ => by ring)
    rw [Finset.sum_congr rfl hh_ne, ← Finset.mul_sum, ← mul_assoc]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hqC]; congr 1
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm h c]
  have hnorm_eq : |((N : ℝ) - (I₁.card : ℝ) * (I₂.card : ℝ) / (q : ℝ))| =
      ‖(N : ℂ) - (I₁.card : ℂ) * (I₂.card : ℂ) / (q : ℂ)‖ := by
    have : ((N : ℂ) - (I₁.card : ℂ) * (I₂.card : ℂ) / (q : ℂ)) =
        (((N : ℝ) - (I₁.card : ℝ) * (I₂.card : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hsumB : ∑ h ∈ U, ‖hatB h‖ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) :=
    sum_norm_interval_addCharQ_le hq3 a₂ b₂
  have hsumA : ∑ k ∈ U, ‖hatA k‖ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hbij : ∑ k ∈ U, ‖hatA k‖ =
        ∑ k ∈ U, ‖∑ n ∈ I₁, addCharQ q (k * (n : ZMod q))‖ :=
      Finset.sum_bij (fun k _ => -k)
        (fun k hk => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1,
          Finset.mem_univ _⟩)
        (fun _ _ _ _ e => neg_injective e)
        (fun k hk => ⟨-k, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1,
          Finset.mem_univ _⟩, neg_neg k⟩)
        (fun _ _ => rfl)
    rw [hbij]; exact sum_norm_interval_addCharQ_le hq3 a₁ b₁
  have hI₁_le : (I₁.card : ℝ) ≤ (q : ℝ) := by
    have : I₁.card ≤ q := by simp only [I₁, Nat.card_Icc]; omega
    exact_mod_cast this
  have hMK := (mordell_kloosterman_fourth_moment hq3).2
  have hlog_ge1 : 1 ≤ Real.log (q : ℝ) := by
    have : Real.exp 1 ≤ (q : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) this
  have ht1 : ‖-((I₁.card : ℂ) / (q : ℂ) ^ 2) * (∑ h ∈ U, hatB h)‖ ≤
      Real.log (q : ℝ) + 1 := by
    rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    calc (I₁.card : ℝ) / (q : ℝ) ^ 2 * ‖∑ h ∈ U, hatB h‖
        ≤ (q : ℝ) / (q : ℝ) ^ 2 * ((q : ℝ) * (Real.log (q : ℝ) + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right hI₁_le (by positivity))
            ((norm_sum_le _ _).trans hsumB) (norm_nonneg _) (by positivity)
      _ = Real.log (q : ℝ) + 1 := by field_simp
  have ht2 : ‖((1 : ℂ) / (q : ℂ) ^ 2) *
        ∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)‖ ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
    rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
    have hdouble : ‖∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)‖ ≤
        ((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) *
        ((∑ h ∈ U, ‖hatB h‖) * (∑ k ∈ U, ‖hatA k‖)) := by
      calc ‖∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)‖
          ≤ ∑ h ∈ U, ∑ k ∈ U, ‖hatB h‖ * ‖hatA k‖ * ‖kloostermanQ q k (-h * c)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
                rw [norm_mul, norm_mul]))
        _ ≤ ∑ h ∈ U, ∑ k ∈ U, ‖hatB h‖ * ‖hatA k‖ *
              ((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) :=
            Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hMK k (-h * c) (Finset.mem_erase.mp hk).1
                (mul_ne_zero (neg_ne_zero.mpr (Finset.mem_erase.mp hh).1) hc)) (by positivity)
        _ = ((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) *
              ((∑ h ∈ U, ‖hatB h‖) * (∑ k ∈ U, ‖hatA k‖)) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun h _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    calc ((q : ℝ) ^ 2)⁻¹ * ‖∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)‖
        ≤ ((q : ℝ) ^ 2)⁻¹ * (((3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4)) *
            (((q : ℝ) * (Real.log (q : ℝ) + 1)) * ((q : ℝ) * (Real.log (q : ℝ) + 1)))) := by
          refine mul_le_mul_of_nonneg_left (hdouble.trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))) (by positivity)
          exact mul_le_mul hsumB hsumA (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (3 : ℝ) ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
          field_simp
  have h3_le : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 / 2 := by
    have h4 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 ≤ ((3 : ℝ) / 2) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : 4 ≠ 0)]
  have hq34_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) (by norm_num)
  have ht1' : Real.log (q : ℝ) + 1 ≤
      (1 / 2) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
    have hL : 2 ≤ Real.log (q : ℝ) + 1 := by linarith
    have hsq : Real.log (q : ℝ) + 1 ≤ (1 / 2) * (Real.log (q : ℝ) + 1) ^ 2 := by
      nlinarith
    calc Real.log (q : ℝ) + 1 ≤ (1 / 2) * (Real.log (q : ℝ) + 1) ^ 2 := hsq
      _ = (1 / 2) * 1 * (Real.log (q : ℝ) + 1) ^ 2 := by ring
      _ ≤ (1 / 2) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by gcongr
  rw [hnorm_eq, hfourier]
  refine (norm_add_le _ _).trans ?_
  calc ‖-((I₁.card : ℂ) / (q : ℂ) ^ 2) * ∑ h ∈ U, hatB h‖ +
        ‖(1 : ℂ) / (q : ℂ) ^ 2 *
          ∑ h ∈ U, ∑ k ∈ U, hatB h * hatA k * kloostermanQ q k (-h * c)‖
      ≤ (1 / 2) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 +
        (3 / 2) * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 :=
        add_le_add (ht1.trans ht1') (ht2.trans (by gcongr))
    _ = 2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by ring

/-! ## Module 4: Odd-Squarefree Hyperbolic Sieve, CRT Rigidity, and Power-Saving Collapse -/

/-- Elementary odd-reciprocal-square tail: `sum_{p in Icc 3 D, p prime} 1 / p^2 <= 1 / 4`. -/
private lemma sum_odd_prime_inv_sq_le (D : ℕ) :
    ∑ p ∈ (Finset.Icc 3 D).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
  have hodd : ∀ p ∈ (Finset.Icc 3 D).filter Nat.Prime, Odd p := fun p hp => by
    have hf := Finset.mem_filter.mp hp; have h3 := (Finset.mem_Icc.mp hf.1).1; have hpr := hf.2
    exact hpr.odd_of_ne_two (by omega)
  let N : ℕ := D / 2 + 1
  have hsub : ∑ p ∈ (Finset.Icc 3 D).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ m ∈ Finset.Icc 1 N, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    let f (p : ℕ) : ℕ := (p - 1) / 2
    have hmap : ∀ p ∈ (Finset.Icc 3 D).filter Nat.Prime,
        f p ∈ Finset.Icc 1 N ∧ 2 * f p + 1 = p := fun p hp => by
      obtain ⟨k, hk⟩ := hodd p hp
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact ⟨Finset.mem_Icc.mpr ⟨by dsimp [f, N]; omega, by dsimp [f, N]; omega⟩,
        by dsimp [f]; omega⟩
    calc ∑ p ∈ (Finset.Icc 3 D).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹
        = ∑ p ∈ (Finset.Icc 3 D).filter Nat.Prime, (((2 * f p + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun p hp => by rw [(hmap p hp).2]
      _ = ∑ m ∈ ((Finset.Icc 3 D).filter Nat.Prime).image f, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun m : ℕ => (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹)
            fun p₁ hp₁ p₂ hp₂ e => by
              have e1 := (hmap p₁ hp₁).2; have e2 := (hmap p₂ hp₂).2
              calc p₁ = 2 * f p₁ + 1 := e1.symm
                _ = 2 * f p₂ + 1 := by rw [e]
                _ = p₂ := e2).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact (hmap p hp).1)
            (fun _ _ _ => by positivity)
  have htel : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    intro M
    by_cases hM0 : M = 0
    · subst hM0; simp
    · by_cases hM1 : M = 1
      · subst hM1; norm_num
      · by_cases hM2 : M = 2
        · subst hM2; rw [show Finset.Icc 1 2 = {1, 2} by ext k; simp; omega]; norm_num
        · have hM3 : 3 ≤ M := by omega
          have hsp : Finset.Icc 1 M = ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 M := by
            ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_Icc]; omega
          have hdj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 M) := by
            rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          have h12 : ∑ m ∈ ({1, 2} : Finset ℕ), (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 34 / 225 := by
            norm_num
          have htail : ∑ m ∈ Finset.Icc 3 M, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              (1 / 4) * (1 / 3 - 1 / ((M : ℝ) + 1)) := by
            have hterm : ∀ m ∈ Finset.Icc 3 M, (((2 * m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
                (1 / 4) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) := fun m hm => by
              have hm_pos : (0 : ℝ) < (m : ℝ) :=
                by exact_mod_cast (show 0 < m by have := (Finset.mem_Icc.mp hm).1; omega)
              have hsub_eq : (1 / 4 : ℝ) * (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
                  (4 * (m : ℝ) * ((m : ℝ) + 1))⁻¹ := by field_simp; ring
              rw [hsub_eq, inv_le_inv₀ (by positivity) (by positivity)]
              push_cast; nlinarith
            refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
            rw [← Finset.mul_sum]; congr 1
            have hind : ∀ K : ℕ, 3 ≤ K →
                ∑ m ∈ Finset.Icc 3 K, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
                  1 / 3 - 1 / ((K : ℝ) + 1) := by
              intro K hK
              induction K with
              | zero => omega
              | succ K ih =>
                by_cases hK2 : K = 2
                · subst hK2; simp
                · have heq : Finset.Icc 3 (K + 1) = insert (K + 1) (Finset.Icc 3 K) := by
                    ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
                  rw [heq, Finset.sum_insert (by simp), ih (by omega)]; push_cast; ring
            exact hind M hM3
          have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
          rw [h12]; linarith
  exact hsub.trans (htel N)

/-- Reciprocal-square tail above `D >= 2`: `sum_{d in Icc (D + 1) B} 1 / d^2 <= 1 / D`. -/
private lemma sum_inv_sq_tail_le {D : ℕ} (hD : 1 ≤ D) (B : ℕ) :
    ∑ d ∈ Finset.Icc (D + 1) B, ((d : ℝ) ^ 2)⁻¹ ≤ 1 / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hDB : D + 1 ≤ B
  · have hterm : ∀ d ∈ Finset.Icc (D + 1) B,
        ((d : ℝ) ^ 2)⁻¹ ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := fun d hd => by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 2 ≤ d by have := (Finset.mem_Icc.mp hd).1; omega)
      have heq : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = (((d : ℝ) - 1) * (d : ℝ))⁻¹ := by
        have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        field_simp; ring
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      rw [heq, inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
    have htel : ∀ K : ℕ, D + 1 ≤ K →
        ∑ d ∈ Finset.Icc (D + 1) K, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
          1 / (D : ℝ) - 1 / (K : ℝ) := fun K hK => by
      induction K with
      | zero => omega
      | succ K ih =>
        by_cases hKD : K = D
        · subst hKD; simp
        · have heq : Finset.Icc (D + 1) (K + 1) = insert (K + 1) (Finset.Icc (D + 1) K) := by
            ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [heq, Finset.sum_insert (by simp), ih (by omega)]; push_cast; ring
    have hpos : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith [(Finset.sum_le_sum hterm).trans_eq (htel B hDB)]
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; positivity

/-- Count of odd multiples `s * (2 * t + 1)` in `(A, A + K]` paired with `v' in I₂` satisfying
`2 * u * v' = r` in `ZMod q`, estimated via the zero-wrap shift `x = t + (q + 1) / 2`. -/
private lemma odd_multiple_hyperbolic_count {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    {A K s a₂ b₂ : ℕ} (hAK_pos : 1 ≤ A) (hAK_lt : A + K < q) (hs_odd : Odd s) (hs_pos : 1 ≤ s)
    (ha₂ : 1 ≤ a₂) (hb₂ : b₂ < q) {r : ZMod q} (hr : r ≠ 0) :
    let S := ((Finset.Ioc A (A + K) ×ˢ Finset.Icc a₂ b₂).filter fun p =>
      Odd p.1 ∧ s ∣ p.1 ∧ (2 : ZMod q) * (p.1 : ZMod q) * (p.2 : ZMod q) = r)
    |((S.card : ℝ) - ((K : ℝ) / (2 * (s : ℝ))) * ((Finset.Icc a₂ b₂).card : ℝ) / (q : ℝ))| ≤
      ((Finset.Icc a₂ b₂).card : ℝ) / (q : ℝ) +
      2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
  intro S
  have hq_pr : q.Prime := Fact.out
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  set I₂ := Finset.Icc a₂ b₂
  set h : ℕ := (q + 1) / 2
  have h2h : 2 * h = q + 1 := by obtain ⟨m, rfl⟩ := hq_odd; dsimp [h]; omega
  set T : Finset ℕ := (Finset.range q).filter fun t => s * (2 * t + 1) ∈ Finset.Ioc A (A + K)
  have hT_eq_Icc : ∃ t₁ t₂ : ℕ, T = Finset.Icc t₁ t₂ ∧
      |((T.card : ℝ) - (K : ℝ) / (2 * (s : ℝ)))| ≤ 1 := by
    by_cases hne : T.Nonempty
    · let t₁ := T.min' hne
      let t₂ := T.max' hne
      have hTeq : T = Finset.Icc t₁ t₂ := by
        apply Finset.Subset.antisymm
        · exact fun t ht => Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
        · intro t ht
          obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
          have hm1 := Finset.mem_filter.mp (Finset.min'_mem T hne)
          have hm2 := Finset.mem_filter.mp (Finset.max'_mem T hne)
          rw [Finset.mem_Ioc] at hm1 hm2
          have hlo : s * (2 * t₁ + 1) ≤ s * (2 * t + 1) := Nat.mul_le_mul_left s (by omega)
          have hhi : s * (2 * t + 1) ≤ s * (2 * t₂ + 1) := Nat.mul_le_mul_left s (by omega)
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_of_le_of_lt ht2 (Finset.mem_range.mp hm2.1)),
            Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hm1.2.1 hlo, hhi.trans hm2.2.2⟩⟩
      refine ⟨t₁, t₂, hTeq, ?_⟩
      have hcard : T.card = t₂ - t₁ + 1 := by
        rw [hTeq, Nat.card_Icc]
        have : t₁ ≤ t₂ := Finset.min'_le T t₂ (Finset.max'_mem T hne)
        omega
      have hm1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem T hne)).2
      have hm2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.max'_mem T hne)).2
      have ht1_le : t₁ ≤ t₂ := Finset.min'_le T t₂ (Finset.max'_mem T hne)
      have hupper : 2 * s * (t₂ - t₁) < K := by
        have heq : s * (2 * t₂ + 1) = s * (2 * t₁ + 1) + 2 * s * (t₂ - t₁) := by
          zify [ht1_le]; ring
        have h1 : A < s * (2 * t₁ + 1) := hm1.1
        have h2 : s * (2 * t₂ + 1) ≤ A + K := hm2.2
        linarith
      have hlower : K < 2 * s * (t₂ - t₁ + 2) := by
        have hprev : s * (2 * t₁ + 1) ≤ A + 2 * s := by
          by_cases ht10 : t₁ = 0
          · rw [ht10]; linarith
          · have hnot : t₁ - 1 ∉ T := fun hm =>
              absurd (Finset.min'_le T (t₁ - 1) hm) (by omega)
            have hleA : s * (2 * (t₁ - 1) + 1) ≤ A := by
              by_contra hgt; push Not at hgt
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem T hne)).1
              have h2 : s * (2 * (t₁ - 1) + 1) ≤ s * (2 * t₁ + 1) :=
                Nat.mul_le_mul_left s (by omega)
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_Ioc.mpr ⟨hgt, h2.trans hm1.2⟩⟩)
            have heq : s * (2 * t₁ + 1) = s * (2 * (t₁ - 1) + 1) + 2 * s := by
              zify [show 1 ≤ t₁ by omega]; ring
            omega
        have hnext : A + K < s * (2 * (t₂ + 1) + 1) := by
          by_contra hle; push Not at hle
          have hnot : t₂ + 1 ∉ T := fun hm =>
            absurd (Finset.le_max' T (t₂ + 1) hm) (by omega)
          have hltq : t₂ + 1 < q := by
            have : 1 * (2 * (t₂ + 1) + 1) ≤ s * (2 * (t₂ + 1) + 1) :=
              Nat.mul_le_mul_right _ hs_pos
            omega
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltq,
            Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hm2.1 (Nat.mul_le_mul_left s (by omega)), hle⟩⟩)
        have heq : s * (2 * (t₂ + 1) + 1) = s * (2 * t₁ + 1) + 2 * s * (t₂ - t₁ + 1) := by
          zify [ht1_le]; ring
        have heq2 : 2 * s * (t₂ - t₁ + 2) = 2 * s * (t₂ - t₁ + 1) + 2 * s := by ring
        linarith
      have hs_posR : (0 : ℝ) < 2 * (s : ℝ) := by
        have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        positivity
      have huR : ((t₂ - t₁ : ℕ) : ℝ) * (2 * (s : ℝ)) < (K : ℝ) := by
        have : ((2 * s * (t₂ - t₁) : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hupper
        push_cast at this; linarith
      have hlR : (K : ℝ) < (((t₂ - t₁ : ℕ) : ℝ) + 2) * (2 * (s : ℝ)) := by
        have : (K : ℝ) < ((2 * s * (t₂ - t₁ + 2) : ℕ) : ℝ) := by exact_mod_cast hlower
        push_cast at this; linarith
      rw [hcard, Nat.cast_add, Nat.cast_one, abs_le]
      constructor
      · have : (K : ℝ) / (2 * (s : ℝ)) ≤ ((t₂ - t₁ : ℕ) : ℝ) + 2 :=
          (div_le_iff₀ hs_posR).mpr hlR.le
        linarith
      · have : ((t₂ - t₁ : ℕ) : ℝ) ≤ (K : ℝ) / (2 * (s : ℝ)) :=
          (le_div_iff₀ hs_posR).mpr huR.le
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, 0, hne.trans (Finset.Icc_eq_empty_of_lt zero_lt_one).symm, ?_⟩
      rw [hne, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
      have hs_posR : (0 : ℝ) < 2 * (s : ℝ) := by
        have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        positivity
      rw [abs_of_nonneg (by positivity), div_le_one hs_posR]
      have hKle : K ≤ 2 * s := by
        by_contra hgt; push Not at hgt
        -- Pick the least `t` with `A < s * (2 * t + 1)`, so `s * (2 * t + 1) <= A + 2 * s`.
        by_cases h0 : A < s
        · have hm : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_Ioc.mpr ⟨by simpa using h0, by simp; omega⟩⟩
          rw [hne] at hm; exact Finset.notMem_empty 0 hm
        · let t : ℕ := (A - s) / (2 * s) + 1
          have hlo : A < s * (2 * t + 1) := by
            have hlt : A - s < (A - s) / (2 * s) * (2 * s) + 2 * s :=
              Nat.lt_div_mul_add (show 0 < 2 * s by omega)
            have heq : s * (2 * t + 1) = s + ((A - s) / (2 * s) * (2 * s) + 2 * s) := by
              dsimp [t]; ring
            have hsA : s ≤ A := by omega
            omega
          have hhi : s * (2 * t + 1) ≤ A + 2 * s := by
            have hle : (A - s) / (2 * s) * (2 * s) ≤ A - s := Nat.div_mul_le_self (A - s) (2 * s)
            have heq : s * (2 * t + 1) = s + (A - s) / (2 * s) * (2 * s) + 2 * s := by
              dsimp [t]; ring
            have hsA : s ≤ A := by omega
            omega
          have hltq : t < q := by
            have : 1 * (2 * t + 1) ≤ s * (2 * t + 1) := Nat.mul_le_mul_right _ hs_pos
            omega
          have hm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltq,
            Finset.mem_Ioc.mpr ⟨hlo, by omega⟩⟩
          rw [hne] at hm; exact Finset.notMem_empty t hm
      exact_mod_cast hKle
  obtain ⟨t₁, t₂, hTeq, hT_card⟩ := hT_eq_Icc
  -- Check whether `s < q` (note if `s >= q` then `T` is empty since `A + K < q`).
  by_cases hsq : q ≤ s
  · have hT_emp : T = ∅ := by
      ext t; simp only [T, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, hhi⟩
      have : q * 1 ≤ s * (2 * t + 1) := Nat.mul_le_mul hsq (by omega)
      omega
    have hS_emp : S = ∅ := by
      ext ⟨u, v⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨hu1, hu2⟩, _⟩, _, hsd, _⟩
      exact absurd (Nat.le_of_dvd (by omega) hsd) (by omega)
    rw [hT_emp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)] at hT_card
    rw [hS_emp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    have h1 : (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ) ≤ (I₂.card : ℝ) / (q : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) hT_card
    have h2 : (0 : ℝ) ≤ 2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by positivity
    linarith
  · push Not at hsq
    have hs_ne : (s : ZMod q) ≠ 0 := fun e => by
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt hsq, ZMod.val_zero] at this; omega
    have h4_ne : (4 : ZMod q) ≠ 0 := by
      have h2_ne : (2 : ZMod q) ≠ 0 := fun e =>
        absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp e)) (by omega)
      rw [show (4 : ZMod q) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
    set c : ZMod q := r * ((4 : ZMod q) * (s : ZMod q))⁻¹
    have hc_ne : c ≠ 0 := mul_ne_zero hr (inv_ne_zero (mul_ne_zero h4_ne hs_ne))
    have h2_mod : ∀ t : ℕ, (2 : ZMod q) * ((t + h : ℕ) : ZMod q) = ((2 * t + 1 : ℕ) : ZMod q) := by
      intro t; push_cast
      have h2hZ : (2 : ZMod q) * (h : ZMod q) = 1 := by
        calc (2 : ZMod q) * (h : ZMod q) = ((2 * h : ℕ) : ZMod q) := by push_cast; ring
          _ = ((q + 1 : ℕ) : ZMod q) := by rw [h2h]
          _ = 1 := by push_cast; simp
      linear_combination h2hZ
    by_cases hTne : T.Nonempty
    · have ht₂_mem : t₂ ∈ T := by
        have : t₁ ≤ t₂ := by
          by_contra hgt
          rw [hTeq, Finset.Icc_eq_empty_of_lt (by omega)] at hTne
          exact Finset.not_nonempty_empty hTne
        rw [hTeq]; exact Finset.mem_Icc.mpr ⟨this, le_rfl⟩
      have ht₂_hi : 2 * t₂ + 1 < q := by
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht₂_mem).2).2
        have h2 : 1 * (2 * t₂ + 1) ≤ s * (2 * t₂ + 1) := Nat.mul_le_mul_right _ hs_pos
        omega
      have hx_hi : t₂ + h < q := by omega
      have hx_lo : 1 ≤ t₁ + h := by omega
      have hS_card : S.card =
          ((Finset.Icc (t₁ + h) (t₂ + h) ×ˢ I₂).filter fun p =>
            (p.1 : ZMod q) * (p.2 : ZMod q) = c).card := by
        refine Finset.card_bij (fun p _ => ((p.1 / s - 1) / 2 + h, p.2))
          (fun ⟨u, v⟩ huv => ?_) (fun ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ e => ?_)
          (fun ⟨x, v⟩ hxv => ?_)
        · simp only [S, Finset.mem_filter, Finset.mem_product] at huv
          obtain ⟨⟨huI, hvI⟩, hu_odd, ⟨w, rfl⟩, hcong⟩ := huv
          have hw_odd : Odd w := by
            by_contra hne_o
            obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hne_o
            exact (Nat.not_even_iff_odd.mpr hu_odd) ⟨s * k, by ring⟩
          obtain ⟨t, rfl⟩ := hw_odd
          have hdiv_eq : (s * (2 * t + 1) / s - 1) / 2 = t := by
            rw [Nat.mul_div_cancel_left _ (by omega)]; omega
          rw [hdiv_eq]
          have htT : t ∈ T := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by
              have := (Finset.mem_Ioc.mp huI).2
              have : 1 * (2 * t + 1) ≤ s * (2 * t + 1) := Nat.mul_le_mul_right _ hs_pos
              omega), huI⟩
          rw [hTeq, Finset.mem_Icc] at htT
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hvI⟩, ?_⟩
          have hmul4s : (4 : ZMod q) * (s : ZMod q) *
              (((t + h : ℕ) : ZMod q) * (v : ZMod q)) = r := by
            calc (4 : ZMod q) * (s : ZMod q) * (((t + h : ℕ) : ZMod q) * (v : ZMod q))
                = (2 : ZMod q) * (s : ZMod q) *
                    ((2 : ZMod q) * ((t + h : ℕ) : ZMod q)) * (v : ZMod q) := by ring
              _ = (2 : ZMod q) * ((s * (2 * t + 1) : ℕ) : ZMod q) * (v : ZMod q) := by
                  rw [h2_mod]; push_cast; ring
              _ = r := hcong
          dsimp [c]; rw [← hmul4s, mul_comm ((4 : ZMod q) * (s : ZMod q)),
            mul_assoc, mul_inv_cancel₀ (mul_ne_zero h4_ne hs_ne), mul_one]
        · simp only [S, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at h₁ h₂ e
          obtain ⟨w₁, rfl⟩ := h₁.2.2.1; obtain ⟨w₂, rfl⟩ := h₂.2.2.1
          have ho1 : Odd w₁ := of_not_not fun hn => (Nat.not_even_iff_odd.mpr h₁.2.1)
            (let ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn; ⟨s * k, by rw [hk]; ring⟩)
          have ho2 : Odd w₂ := of_not_not fun hn => (Nat.not_even_iff_odd.mpr h₂.2.1)
            (let ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn; ⟨s * k, by rw [hk]; ring⟩)
          obtain ⟨k₁, rfl⟩ := ho1; obtain ⟨k₂, rfl⟩ := ho2
          obtain ⟨ea, eb⟩ := e
          have hs_pos : 0 < s := by omega
          rw [Nat.mul_div_cancel_left _ hs_pos, Nat.mul_div_cancel_left _ hs_pos] at ea
          have e1 : k₁ = k₂ := by omega
          exact Prod.ext (by rw [e1]) eb
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxv
          obtain ⟨⟨⟨hx1, hx2⟩, hvI⟩, hcong⟩ := hxv
          let t : ℕ := x - h
          have htx : t + h = x := by omega
          have htT : t ∈ T := by rw [hTeq]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have huI := (Finset.mem_filter.mp htT).2
          refine ⟨(s * (2 * t + 1), v), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huI, hvI⟩,
              hs_odd.mul ⟨t, rfl⟩, dvd_mul_right s _, ?_⟩
            calc (2 : ZMod q) * ((s * (2 * t + 1) : ℕ) : ZMod q) * (v : ZMod q)
                = (2 : ZMod q) * (s : ZMod q) *
                    ((2 : ZMod q) * ((t + h : ℕ) : ZMod q)) * (v : ZMod q) := by
                  rw [h2_mod]; push_cast; ring
              _ = ((4 : ZMod q) * (s : ZMod q)) * ((x : ZMod q) * (v : ZMod q)) := by
                  rw [htx]; ring
              _ = r := by
                  rw [hcong]; dsimp [c]; rw [mul_comm r, ← mul_assoc,
                    mul_inv_cancel₀ (mul_ne_zero h4_ne hs_ne), one_mul]
          · simp only [Prod.mk.injEq, and_true]
            rw [Nat.mul_div_cancel_left _ (by omega)]; omega
      have happ := hyperbolic_interval_count_approx hq3 hx_lo hx_hi ha₂ hb₂ hc_ne
      have hcard_shift : (Finset.Icc (t₁ + h) (t₂ + h)).card = T.card := by
        rw [hTeq, Nat.card_Icc, Nat.card_Icc]; omega
      rw [← hS_card, hcard_shift] at happ
      have hdiff_main : |((T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ) -
          (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ))| ≤ (I₂.card : ℝ) / (q : ℝ) := by
        rw [show (T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ) -
            (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ) =
          ((T.card : ℝ) - (K : ℝ) / (2 * (s : ℝ))) * ((I₂.card : ℝ) / (q : ℝ)) by ring,
          abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (I₂.card : ℝ) / (q : ℝ) from
            div_nonneg (Nat.cast_nonneg I₂.card) (Nat.cast_nonneg q))]
        exact mul_le_of_le_one_left
          (div_nonneg (Nat.cast_nonneg I₂.card) (Nat.cast_nonneg q)) hT_card
      calc |((S.card : ℝ) - (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ))|
          ≤ |((S.card : ℝ) - (T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ))| +
            |((T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ) -
              (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ))| := by
            rw [show (S.card : ℝ) - (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ) =
              ((S.card : ℝ) - (T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ)) +
              ((T.card : ℝ) * (I₂.card : ℝ) / (q : ℝ) -
                (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ)) by ring]
            exact abs_add_le _ _
        _ ≤ _ := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      have hS_emp : S = ∅ := by
        ext ⟨u, v⟩; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.notMem_empty,
          iff_false]
        rintro ⟨⟨huI, _⟩, hu_odd, ⟨w, rfl⟩, _⟩
        have hw_odd : Odd w := of_not_not fun hn => (Nat.not_even_iff_odd.mpr hu_odd)
          (let ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn; ⟨s * k, by rw [hk]; ring⟩)
        obtain ⟨t, rfl⟩ := hw_odd
        have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := (Finset.mem_Ioc.mp huI).2
          have : 1 * (2 * t + 1) ≤ s * (2 * t + 1) := Nat.mul_le_mul_right _ hs_pos
          omega), huI⟩
        rw [hTne] at htT; exact Finset.notMem_empty t htT
      rw [hTne, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)] at hT_card
      rw [hS_emp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      have h1 : (K : ℝ) / (2 * (s : ℝ)) * (I₂.card : ℝ) / (q : ℝ) ≤ (I₂.card : ℝ) / (q : ℝ) := by
        rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) hT_card
      have h2 : (0 : ℝ) ≤ 2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 := by
        positivity
      linarith

/-- Odd-squarefree hyperbolic existence theorem: there exists `Q₀ >= 7` such that for every prime
`q >= Q₀` and every nonzero residue `r in ZMod q`, there exist `m, u in N` with `m = 2 * u * v'`,
`u` odd squarefree and `< q`, `(m : ZMod q) = r`, `q ^ 2 < m`, `m + 48 < q ^ 2 + 3 * q^{31/16}`,
and `m + 48 < 2 * q * u`. -/
private lemma hyperbolic_witness_range_bounds {q K u v : ℕ}
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hK_hi : (K : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16))
    (hq16 : (100 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 16))
    (hK_lo : (q : ℝ) ^ ((15 : ℝ) / 16) - 1 ≤ (K : ℝ))
    (h100K : 100 * K ≤ q) (hK1000 : 1000 ≤ K)
    (hu_lo : q - 2 * K < u) (hu_hi : u ≤ q - K)
    (h2v_lo : q + 3 * K + 1 ≤ 2 * v) (h2v_hi : 2 * v ≤ q + 1 + 4 * K) :
    q ^ 2 < 2 * u * v ∧
    ((2 * u * v + 48 : ℕ) : ℝ) < (q : ℝ) ^ 2 + 3 * (q : ℝ) ^ ((31 : ℝ) / 16) ∧
    2 * u * v + 48 < 2 * q * u := by
  have hqK2 : q ≤ K ^ 2 := by
    have hKc : (1000 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK1000
    have hq15 : (100 : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16) := by linarith only [hKc, hK_hi]
    have hK9 : (9 / 10 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 16) ≤ (K : ℝ) := by linarith only [hK_lo, hq15]
    have hsq : (81 / 100 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 8) ≤ (K : ℝ) ^ 2 := by
      have h1 := mul_le_mul hK9 hK9 (by positivity) (by positivity)
      have h2 : (q : ℝ) ^ ((15 : ℝ) / 16) * (q : ℝ) ^ ((15 : ℝ) / 16) =
          (q : ℝ) ^ ((15 : ℝ) / 8) := by rw [← Real.rpow_add hq_pos]; norm_num
      nlinarith
    have hq158 : (2 : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 8) := by
      have he : (q : ℝ) ^ ((15 : ℝ) / 8) =
          ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 14 * (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add_one hq_pos.ne']
        norm_num
      have h14 : (2 : ℝ) ≤ ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 14 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq16 14)
      rw [he]; exact mul_le_mul_of_nonneg_right h14 hq_pos.le
    exact_mod_cast (show (q : ℝ) ≤ (K : ℝ) ^ 2 by nlinarith [hq_pos, hq158, hsq])
  have heq : 2 * u * v = u * (2 * v) := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (q - 2 * K + 1) * (q + 3 * K + 1) ≤ u * (2 * v) :=
      Nat.mul_le_mul (by omega) h2v_lo
    have h2 : q ^ 2 < (q - 2 * K + 1) * (q + 3 * K + 1) := by
      zify [show 2 * K ≤ q by omega]; nlinarith
    omega
  · have h1 : 2 * u * v + 48 < q ^ 2 + 3 * K * q := by
      have hm_le : u * (2 * v) ≤ (q - K) * (q + 1 + 4 * K) := Nat.mul_le_mul hu_hi h2v_hi
      have h2 : (q - K) * (q + 1 + 4 * K) + 48 < q ^ 2 + 3 * K * q := by
        zify [show K ≤ q by omega]; nlinarith
      omega
    have hKq : (K : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ ((31 : ℝ) / 16) := by
      calc (K : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16) * (q : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hK_hi hq_pos.le
        _ = (q : ℝ) ^ ((31 : ℝ) / 16) := by rw [← Real.rpow_add hq_pos]; norm_num
    calc ((2 * u * v + 48 : ℕ) : ℝ) < ((q ^ 2 + 3 * K * q : ℕ) : ℝ) := Nat.cast_lt.mpr h1
      _ = (q : ℝ) ^ 2 + 3 * ((K : ℝ) * (q : ℝ)) := by push_cast; ring
      _ ≤ (q : ℝ) ^ 2 + 3 * (q : ℝ) ^ ((31 : ℝ) / 16) := by linarith only [hKq]
  · have hm_le : u * (2 * v) ≤ (q - K) * (q + 1 + 4 * K) := Nat.mul_le_mul hu_hi h2v_hi
    have hlo2 : 2 * q * (q - 2 * K) ≤ 2 * q * u := Nat.mul_le_mul_left _ (by omega)
    have hcmp : (q - K) * (q + 1 + 4 * K) + 48 < 2 * q * (q - 2 * K) := by
      zify [show K ≤ q by omega, show 2 * K ≤ q by omega]; nlinarith
    omega

private lemma exists_odd_squarefree_hyperbolic_witness :
    ∃ Q₀ : ℕ, 7 ≤ Q₀ ∧ ∀ q : ℕ, q.Prime → Q₀ ≤ q → ∀ r : ZMod q, r ≠ 0 →
      ∃ m u : ℕ, 1 ≤ u ∧ u < q ∧ Odd u ∧ Squarefree u ∧ 2 * u ∣ m ∧
        (m : ZMod q) = r ∧ q ^ 2 < m ∧
        ((m + 48 : ℕ) : ℝ) < (q : ℝ) ^ 2 + 3 * (q : ℝ) ^ ((31 : ℝ) / 16) ∧
        m + 48 < 2 * q * u := by
  -- Asymptotic domination: as `t -> +infty`, `q^{13/16} * (log q + 1)^2 = o(q^{7/8})` and
  -- `q^{15/16} = o(q)`.
  have hlim1 : Filter.Tendsto
      (fun q : ℕ => (q : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (q : ℝ) + 1) ^ 2)
      Filter.atTop (nhds 0) := by
    have hlog := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 32))
        Filter.atTop (nhds 0) := hlog.tendsto_div_nhds_zero
    have h2 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / x ^ ((1 : ℝ) / 32))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have h3 : Filter.Tendsto (fun x : ℝ => ((Real.log x + 1) / x ^ ((1 : ℝ) / 32)) ^ 2)
        Filter.atTop (nhds 0) := by
      have hadd := h1.add h2
      simp only [← add_div, zero_add] at hadd
      simpa using hadd.pow 2
    refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    dsimp [Function.comp]
    rw [div_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
    norm_num; ring
  have hlim2 : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ ((1 : ℝ) / 16))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ q : ℕ in Filter.atTop,
      7 ≤ q ∧ (100 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 16) ∧
      (q : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (q : ℝ) + 1) ^ 2 < (1 : ℝ) / 1000 :=
    (Filter.eventually_ge_atTop 7).and
      ((hlim2.eventually_ge_atTop 100).and
        (hlim1.eventually (gt_mem_nhds (by norm_num))))
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Q₀, (hQ₀ Q₀ le_rfl).1, fun q hq hqQ r hr => ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq7, hq16, hqlog⟩ := hQ₀ q hqQ
  have hq3 : 3 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_ge : (10000 : ℝ) ≤ (q : ℝ) := by
    have : (100 : ℝ) ^ 16 ≤ ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 :=
      pow_le_pow_left₀ (by norm_num) hq16 16
    rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
      show ((1 : ℝ) / 16) * (16 : ℕ) = 1 by norm_num, Real.rpow_one] at this
    exact le_trans (by norm_num) this
  let K : ℕ := ⌊(q : ℝ) ^ ((15 : ℝ) / 16)⌋₊
  let D : ℕ := ⌊10 * (q : ℝ) ^ ((1 : ℝ) / 16)⌋₊
  have hK_hi : (K : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16) := Nat.floor_le (by positivity)
  have hK_lo : (q : ℝ) ^ ((15 : ℝ) / 16) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hq_split : (q : ℝ) ^ ((15 : ℝ) / 16) * (q : ℝ) ^ ((1 : ℝ) / 16) = (q : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have h100K : (100 : ℝ) * (K : ℝ) ≤ (q : ℝ) := by
    calc (100 : ℝ) * (K : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 16) * (q : ℝ) ^ ((15 : ℝ) / 16) :=
          mul_le_mul hq16 hK_hi (by positivity) (by positivity)
      _ = (q : ℝ) := by rw [mul_comm, hq_split]
  have h100K_nat : 100 * K ≤ q := by exact_mod_cast h100K
  have hK_ge100 : 1000 ≤ K := by
    have h1 : (100 : ℝ) ^ 15 ≤ (q : ℝ) ^ ((15 : ℝ) / 16) := by
      calc (100 : ℝ) ^ 15 ≤ ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 15 :=
            pow_le_pow_left₀ (by norm_num) hq16 15
        _ = (q : ℝ) ^ ((15 : ℝ) / 16) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    have : (1001 : ℝ) < (K : ℝ) := by linarith [show (1002 : ℝ) < (100 : ℝ) ^ 15 by norm_num]
    exact_mod_cast this.le |> fun h => show 1000 ≤ K by
      have : 1001 ≤ K := by exact_mod_cast this.le
      omega
  have hD_hi : (D : ℝ) ≤ 10 * (q : ℝ) ^ ((1 : ℝ) / 16) := Nat.floor_le (by positivity)
  have hD_lo : 10 * (q : ℝ) ^ ((1 : ℝ) / 16) - 1 < (D : ℝ) := Nat.sub_one_lt_floor _
  have hD_ge : 999 ≤ D := by
    have : (999 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  let A : ℕ := q - 2 * K
  let a₂ : ℕ := (q + 1) / 2 + (3 * K) / 2 + 1
  let b₂ : ℕ := (q + 1) / 2 + 2 * K
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hAK_lt : A + K < q := by dsimp [A]; omega
  have ha₂1 : 1 ≤ a₂ := by dsimp [a₂]; omega
  have hb₂_lt : b₂ < q := by dsimp [b₂]; omega
  set I₁ := Finset.Ioc A (A + K)
  set I₂ := Finset.Icc a₂ b₂
  have hI₂_card : I₂.card = 2 * K - (3 * K) / 2 := by
    simp only [I₂, Nat.card_Icc]; dsimp [a₂, b₂]; omega
  have hI₂_lo : (K : ℝ) / 2 ≤ (I₂.card : ℝ) := by
    have : K ≤ 2 * I₂.card := by omega
    have hR : (K : ℝ) ≤ 2 * (I₂.card : ℝ) := by exact_mod_cast this
    linarith
  have hI₂_hi : (I₂.card : ℝ) ≤ (K : ℝ) / 2 + 1 := by
    have : 2 * I₂.card ≤ K + 2 := by omega
    have hR : 2 * (I₂.card : ℝ) ≤ (K : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hI₂_le_q : (I₂.card : ℝ) ≤ (q : ℝ) := by
    have : I₂.card ≤ q := by omega
    exact_mod_cast this
  let All := (I₁ ×ˢ I₂).filter fun p =>
    Odd p.1 ∧ (2 : ZMod q) * (p.1 : ZMod q) * (p.2 : ZMod q) = r
  let Good := All.filter fun p => Squarefree p.1
  let BadP (ℓ : ℕ) := (I₁ ×ˢ I₂).filter fun p =>
    Odd p.1 ∧ ℓ ^ 2 ∣ p.1 ∧ (2 : ZMod q) * (p.1 : ZMod q) * (p.2 : ZMod q) = r
  -- Every pair in `All \ Good` lies in `BadP ℓ` for some odd prime `3 <= ℓ <= sqrt q`.
  have hcover : All.card ≤ Good.card +
      ∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (BadP ℓ).card +
      ∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), (BadP d).card := by
    have hsd : All.card = Good.card + (All \ Good).card :=
      (add_tsub_cancel_of_le (Finset.card_filter_le _ _)).symm.trans
        (congrArg (Good.card + ·) (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm)
    have hsub : All \ Good ⊆
        ((Finset.Icc 3 D).filter Nat.Prime).biUnion BadP ∪
        (Finset.Icc (D + 1) (Nat.sqrt q)).biUnion BadP := by
      intro ⟨u, v⟩ huv
      have ⟨ha_mem, hg_not⟩ := Finset.mem_sdiff.mp huv
      have hnsq : ¬ Squarefree u := fun hs => hg_not (Finset.mem_filter.mpr ⟨ha_mem, hs⟩)
      simp only [All, Finset.mem_filter, Finset.mem_product] at ha_mem
      obtain ⟨⟨huI, hvI⟩, hu_odd, hcong⟩ := ha_mem
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨ℓ, hℓp, hℓ2⟩ := hnsq
      have hℓ_ne2 : ℓ ≠ 2 := fun e => by
        subst e
        exact (Nat.not_even_iff_odd.mpr hu_odd)
          (let ⟨t, ht⟩ := hℓ2; ⟨2 * t, by rw [ht]; ring⟩)
      have hℓ3 : 3 ≤ ℓ := by have := hℓp.two_le; omega
      have hu_lt : u < q := lt_of_le_of_lt (Finset.mem_Ioc.mp huI).2 hAK_lt
      have hu_pos : 0 < u :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (Finset.mem_Ioc.mp huI).1.le
      have hℓ_sq : ℓ ≤ Nat.sqrt q :=
        Nat.le_sqrt.mpr ((Nat.le_of_dvd hu_pos hℓ2).trans hu_lt.le)
      have hmem : (u, v) ∈ BadP ℓ := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨huI, hvI⟩, hu_odd, by rwa [sq], hcong⟩
      rw [Finset.mem_union]
      by_cases hℓD : ℓ ≤ D
      · exact Or.inl (Finset.mem_biUnion.mpr
          ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ3, hℓD⟩, hℓp⟩, hmem⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr
          ⟨ℓ, Finset.mem_Icc.mpr ⟨by omega, hℓ_sq⟩, hmem⟩)
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    omega
  -- Lower bound on `All.card`.
  set E_K : ℝ := 2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2
  set M₀ : ℝ := (K : ℝ) * (I₂.card : ℝ) / (2 * (q : ℝ))
  have hAll_lo : M₀ - 1 - E_K ≤ (All.card : ℝ) := by
    have h0 := odd_multiple_hyperbolic_count hq3 hA1 hAK_lt odd_one le_rfl ha₂1 hb₂_lt hr
    have hAll_eq : ((I₁ ×ˢ I₂).filter fun p =>
        Odd p.1 ∧ 1 ∣ p.1 ∧ (2 : ZMod q) * (p.1 : ZMod q) * (p.2 : ZMod q) = r) = All := by
      ext p; simp [All]
    rw [hAll_eq, Nat.cast_one, mul_one,
      show (K : ℝ) / 2 * (I₂.card : ℝ) / (q : ℝ) = M₀ by dsimp [M₀]; ring] at h0
    have h1 : (I₂.card : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hI₂_le_q
    linarith [(abs_le.mp h0).1]
  -- Upper bound on small-prime sum `3 <= ℓ <= D`.
  have hSmall_hi : (∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (BadP ℓ).card : ℝ) ≤
      (1 / 4) * M₀ + (D : ℝ) * (1 + E_K) := by
    have hterm : ∀ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime,
        ((BadP ℓ).card : ℝ) ≤ (((ℓ : ℝ) ^ 2)⁻¹) * M₀ + (1 + E_K) := fun ℓ hℓ => by
      have hℓ1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
      have hℓp := (Finset.mem_filter.mp hℓ).2
      have hℓ_odd : Odd (ℓ ^ 2) := (hℓp.odd_of_ne_two (by omega)).pow
      have hℓ_pos : 1 ≤ ℓ ^ 2 := by nlinarith [hℓ1.1]
      have h0 := odd_multiple_hyperbolic_count hq3 hA1 hAK_lt hℓ_odd hℓ_pos ha₂1 hb₂_lt hr
      have h1 : (I₂.card : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hI₂_le_q
      have h2 := (abs_le.mp h0).2
      rw [Nat.cast_pow, show (K : ℝ) / (2 * (ℓ : ℝ) ^ 2) * (I₂.card : ℝ) / (q : ℝ) =
        ((ℓ : ℝ) ^ 2)⁻¹ * M₀ by dsimp [M₀]; ring] at h2
      linarith
    have hcardD : (((Finset.Icc 3 D).filter Nat.Prime).card : ℝ) ≤ (D : ℝ) := by
      have : ((Finset.Icc 3 D).filter Nat.Prime).card ≤ D :=
        (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Icc]; omega)
      exact_mod_cast this
    calc (∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (BadP ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (((ℓ : ℝ) ^ 2)⁻¹ * M₀ + (1 + E_K)) :=
          Finset.sum_le_sum hterm
      _ = (∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, ((ℓ : ℝ) ^ 2)⁻¹) * M₀ +
            (((Finset.Icc 3 D).filter Nat.Prime).card : ℝ) * (1 + E_K) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 4) * M₀ + (D : ℝ) * (1 + E_K) :=
          add_le_add (mul_le_mul_of_nonneg_right (sum_odd_prime_inv_sq_le D) (by positivity))
            (mul_le_mul_of_nonneg_right hcardD (by positivity))
  -- Upper bound on large-`d` tail `D + 1 <= d <= sqrt q` via uniqueness of `v` given `u`.
  have hLarge_hi : (∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), (BadP d).card : ℝ) ≤
      (K : ℝ) / (D : ℝ) + (q : ℝ) ^ ((1 : ℝ) / 2) := by
    have hterm : ∀ d ∈ Finset.Icc (D + 1) (Nat.sqrt q),
        ((BadP d).card : ℝ) ≤ (K : ℝ) / ((d : ℝ) ^ 2) + 1 := fun d hd => by
      have hd1 : 1 ≤ d ^ 2 := by
        have := (Finset.mem_Icc.mp hd).1; exact Nat.one_le_pow 2 d (by omega)
      let Ud := I₁.filter fun u => d ^ 2 ∣ u
      have hinj : (BadP d).card ≤ Ud.card := by
        have hmap : (BadP d).card ≤ (BadP d |>.image Prod.fst).card := by
          refine le_of_eq (Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ e => ?_).symm
          rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
          dsimp only at e; subst e
          have hf1 := Finset.mem_filter.mp h₁
          have huI1 := (Finset.mem_product.mp hf1.1).1
          have hvI1 := (Finset.mem_product.mp hf1.1).2
          have hc1 := hf1.2.2.2
          have hf2 := Finset.mem_filter.mp h₂
          have hvI2 := (Finset.mem_product.mp hf2.1).2
          have hc2 := hf2.2.2.2
          have h2u_ne : (2 : ZMod q) * (u₁ : ZMod q) ≠ 0 := by
            refine mul_ne_zero (fun e => absurd (Nat.le_of_dvd (by norm_num)
              ((ZMod.natCast_eq_zero_iff 2 q).mp e)) (by omega)) (fun e => ?_)
            have huI := Finset.mem_Ioc.mp huI1
            have := congrArg ZMod.val e
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
          have hveq : (v₁ : ZMod q) = (v₂ : ZMod q) :=
            mul_left_cancel₀ h2u_ne (hc1.trans hc2.symm)
          have hv1 := Finset.mem_Icc.mp hvI1; have hv2 := Finset.mem_Icc.mp hvI2
          have := congrArg ZMod.val hveq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          exact Prod.ext rfl this
        refine hmap.trans (Finset.card_le_card fun u hu => ?_)
        obtain ⟨⟨u', v'⟩, h, rfl⟩ := Finset.mem_image.mp hu
        simp only [BadP, Finset.mem_filter, Finset.mem_product] at h
        exact Finset.mem_filter.mpr ⟨h.1.1, h.2.2.1⟩
      have hUd : Ud.card ≤ K / d ^ 2 + 1 := by
        set q₁ := A / d ^ 2 + 1
        set q₂ := (A + K) / d ^ 2
        have hsub : Ud ⊆ (Finset.Icc q₁ q₂).image (fun m => d ^ 2 * m) := fun u hu => by
          obtain ⟨huI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hu
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp huI
          refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
          · have : A / d ^ 2 < m := Nat.div_lt_of_lt_mul h1
            omega
          · exact Nat.le_div_iff_mul_le hd1 |>.mpr (by rwa [mul_comm])
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        rw [Nat.card_Icc]
        have : q₂ ≤ A / d ^ 2 + K / d ^ 2 + 1 := by
          dsimp [q₂]
          have h1 := Nat.div_mul_le_self A (d ^ 2)
          have h2 := Nat.lt_div_mul_add (a := A) hd1
          have h3 := Nat.lt_div_mul_add (a := K) hd1
          have hlt : A + K < d ^ 2 * (A / d ^ 2 + K / d ^ 2 + 2) := by
            have : d ^ 2 * (A / d ^ 2 + K / d ^ 2 + 2) =
              (A / d ^ 2) * d ^ 2 + d ^ 2 + ((K / d ^ 2) * d ^ 2 + d ^ 2) := by ring
            omega
          have hlt2 : (A + K) / d ^ 2 < A / d ^ 2 + K / d ^ 2 + 2 :=
            (Nat.div_lt_iff_lt_mul hd1).mpr (by rwa [mul_comm])
          omega
        have hqq : q₂ ≤ A / d ^ 2 + K / d ^ 2 + 1 := by dsimp [q₂]; omega
        refine (Nat.sub_le_sub_right (Nat.add_le_add_right hqq 1) q₁).trans ?_
        dsimp only [q₁]
        generalize A / d ^ 2 = X; generalize K / d ^ 2 = Y; omega
      have hdiv_le : ((K / d ^ 2 : ℕ) : ℝ) ≤ (K : ℝ) / ((d : ℝ) ^ 2) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hd1
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self K (d ^ 2)
      calc ((BadP d).card : ℝ) ≤ ((K / d ^ 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hinj.trans hUd
        _ = ((K / d ^ 2 : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ (K : ℝ) / ((d : ℝ) ^ 2) + 1 := by linarith
    have hcard_sq : ((Finset.Icc (D + 1) (Nat.sqrt q)).card : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Finset.Icc (D + 1) (Nat.sqrt q)).card ≤ Nat.sqrt q := by
        simp only [Nat.card_Icc]; omega
      have h2 : ((Nat.sqrt q : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le q)
      rw [← Real.sqrt_eq_rpow]
      exact (show ((Finset.Icc (D + 1) (Nat.sqrt q)).card : ℝ) ≤ (Nat.sqrt q : ℝ) by
        exact_mod_cast h1).trans h2
    calc (∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), (BadP d).card : ℝ)
        = ∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), ((BadP d).card : ℝ) := rfl
      _ ≤ ∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), ((K : ℝ) / ((d : ℝ) ^ 2) + 1) :=
          Finset.sum_le_sum hterm
      _ = (K : ℝ) * (∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), ((d : ℝ) ^ 2)⁻¹) +
            ((Finset.Icc (D + 1) (Nat.sqrt q)).card : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (K : ℝ) * (1 / (D : ℝ)) + (q : ℝ) ^ ((1 : ℝ) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (by omega) _) (by positivity))
            hcard_sq
      _ = (K : ℝ) / (D : ℝ) + (q : ℝ) ^ ((1 : ℝ) / 2) := by ring
  -- Combine all three estimates to get `Good.card >= 1`.
  have hGood_pos : 0 < Good.card := by
    have hq78 : (q : ℝ) ^ ((7 : ℝ) / 8) = ((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 / (q : ℝ) := by
      rw [eq_div_iff hq_pos.ne', ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_add_one hq_pos.ne']; norm_num
    have hM₀_lo : (12 : ℝ) / 50 * (q : ℝ) ^ ((7 : ℝ) / 8) ≤ M₀ := by
      have hK_c : (1000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge100
      have hq15 : (100 : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16) := by linarith only [hK_c, hK_hi]
      have hK99 : (99 / 100 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 16) ≤ (K : ℝ) := by
        linarith only [hK_lo, hq15]
      have hI_lo : (99 / 200 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 16) ≤ (I₂.card : ℝ) := by
        linarith only [hI₂_lo, hK99]
      have hnum : (9600 / 20000 : ℝ) * ((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 ≤
          (K : ℝ) * (I₂.card : ℝ) := by
        calc (9600 / 20000 : ℝ) * ((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2
            ≤ (9801 / 20000 : ℝ) * ((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ = ((99 / 100 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 16)) *
              ((99 / 200 : ℝ) * (q : ℝ) ^ ((15 : ℝ) / 16)) := by ring
          _ ≤ (K : ℝ) * (I₂.card : ℝ) :=
              mul_le_mul hK99 hI_lo (mul_nonneg (by norm_num) (by linarith only [hq15]))
                (by linarith only [hK_c])
      rw [hq78, show (12 : ℝ) / 50 * (((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2 / (q : ℝ)) =
        ((9600 / 20000 : ℝ) * ((q : ℝ) ^ ((15 : ℝ) / 16)) ^ 2) / (2 * (q : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hnum (mul_nonneg zero_le_two hq_pos.le)
    have hKD_hi : (K : ℝ) / (D : ℝ) ≤ (11 : ℝ) / 100 * (q : ℝ) ^ ((7 : ℝ) / 8) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      rw [div_le_iff₀ hD_pos]
      have hprod : (q : ℝ) ^ ((7 : ℝ) / 8) * (q : ℝ) ^ ((1 : ℝ) / 16) =
          (q : ℝ) ^ ((15 : ℝ) / 16) := by rw [← Real.rpow_add hq_pos]; norm_num
      have hD95 : (95 / 10 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 16) ≤ (D : ℝ) := by
        linarith only [hD_lo, hq16]
      have hq78_nn : (0 : ℝ) ≤ (11 / 100) * (q : ℝ) ^ ((7 : ℝ) / 8) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)
      calc (K : ℝ) ≤ (q : ℝ) ^ ((15 : ℝ) / 16) := hK_hi
        _ ≤ (1045 / 1000) * (q : ℝ) ^ ((15 : ℝ) / 16) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hq_pos.le _) (by norm_num)
        _ = (11 / 100 * (q : ℝ) ^ ((7 : ℝ) / 8)) *
              ((95 / 10) * (q : ℝ) ^ ((1 : ℝ) / 16)) := by rw [← hprod]; ring
        _ ≤ (11 / 100 * (q : ℝ) ^ ((7 : ℝ) / 8)) * (D : ℝ) :=
            mul_le_mul_of_nonneg_left hD95 hq78_nn
    have hq78_pos' : (0 : ℝ) < (q : ℝ) ^ ((7 : ℝ) / 8) := Real.rpow_pos_of_pos hq_pos _
    have hDEK : (D : ℝ) * E_K ≤ (1 / 50) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
      have hexp : (q : ℝ) ^ ((1 : ℝ) / 16) * (q : ℝ) ^ ((3 : ℝ) / 4) =
          (q : ℝ) ^ ((7 : ℝ) / 8) * (q : ℝ) ^ (-(1 : ℝ) / 16) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; norm_num
      have hEK_nn0 : 0 ≤ 2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq_pos.le _)) (sq_nonneg _)
      calc (D : ℝ) * E_K
          ≤ (10 * (q : ℝ) ^ ((1 : ℝ) / 16)) *
              (2 * (q : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hD_hi hEK_nn0
        _ = 20 * ((q : ℝ) ^ ((1 : ℝ) / 16) * (q : ℝ) ^ ((3 : ℝ) / 4)) *
              (Real.log (q : ℝ) + 1) ^ 2 := by ring
        _ = 20 * (q : ℝ) ^ ((7 : ℝ) / 8) *
              ((q : ℝ) ^ (-(1 : ℝ) / 16) * (Real.log (q : ℝ) + 1) ^ 2) := by rw [hexp]; ring
        _ ≤ 20 * (q : ℝ) ^ ((7 : ℝ) / 8) * (1 / 1000) :=
            mul_le_mul_of_nonneg_left hqlog.le (mul_nonneg (by norm_num) hq78_pos'.le)
        _ = (1 / 50) * (q : ℝ) ^ ((7 : ℝ) / 8) := by ring
    have hrem : (D : ℝ) + E_K + (q : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤
        (1 / 50) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
      have hD_le : (D : ℝ) ≤ (1 / 1000) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
        have h1 : (q : ℝ) ^ ((7 : ℝ) / 8) =
            (q : ℝ) ^ ((1 : ℝ) / 16) * ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 13 := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_add hq_pos]; norm_num
        have h2 : (10000 : ℝ) ≤ ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 13 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq16 13)
        have h3 : (10 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 16) ≤ (1 / 1000) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
          rw [h1, show (1 / 1000 : ℝ) * ((q : ℝ) ^ ((1 : ℝ) / 16) *
            ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 13) = (q : ℝ) ^ ((1 : ℝ) / 16) *
            ((1 / 1000) * ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 13) by ring]
          rw [show (10 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 16) = (q : ℝ) ^ ((1 : ℝ) / 16) * 10 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hq_pos.le _)
        exact le_trans hD_hi h3
      have hEK_nn : 0 ≤ E_K := mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg hq_pos.le _)) (sq_nonneg _)
      have hEK_small : E_K ≤ (1 / 1000) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
        have hD20 : (20 : ℝ) * E_K ≤ (D : ℝ) * E_K :=
          mul_le_mul_of_nonneg_right (by linarith only [hD_lo, hq16]) hEK_nn
        linarith only [hD20, hDEK]
      have hsq_le : (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / 1000) * (q : ℝ) ^ ((7 : ℝ) / 8) := by
        have h1 : (q : ℝ) ^ ((7 : ℝ) / 8) =
            (q : ℝ) ^ ((1 : ℝ) / 2) * ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 6 := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_add hq_pos]; norm_num
        have h2 : (1000 : ℝ) ≤ ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 6 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq16 6)
        rw [h1, show (1 / 1000 : ℝ) * ((q : ℝ) ^ ((1 : ℝ) / 2) *
          ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 6) = (q : ℝ) ^ ((1 : ℝ) / 2) *
          ((1 / 1000) * ((q : ℝ) ^ ((1 : ℝ) / 16)) ^ 6) by ring]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hq_pos.le _) (by linarith)
      have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by linarith only [hq_ge]) (by norm_num)
      linarith only [hD_le, hEK_small, hsq_le, h1_le, hq78_pos']
    have hcovR : (All.card : ℝ) ≤ (Good.card : ℝ) +
        (∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (BadP ℓ).card : ℝ) +
        (∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), (BadP d).card : ℝ) := by exact_mod_cast hcover
    have hbad_lt : (∑ ℓ ∈ (Finset.Icc 3 D).filter Nat.Prime, (BadP ℓ).card : ℝ) +
        (∑ d ∈ Finset.Icc (D + 1) (Nat.sqrt q), (BadP d).card : ℝ) < (All.card : ℝ) := by
      have htot_err : (K : ℝ) / (D : ℝ) + (D : ℝ) * E_K +
          ((D : ℝ) + E_K + (q : ℝ) ^ ((1 : ℝ) / 2) + 1) ≤
          (15 / 100 : ℝ) * (q : ℝ) ^ ((7 : ℝ) / 8) :=
        (add_le_add (add_le_add hKD_hi hDEK) hrem).trans_eq (by ring)
      have hmain34 : (18 / 100 : ℝ) * (q : ℝ) ^ ((7 : ℝ) / 8) ≤ (3 / 4 : ℝ) * M₀ := by
        have := mul_le_mul_of_nonneg_left hM₀_lo (by norm_num : (0 : ℝ) ≤ 3 / 4)
        exact (show (18 / 100 : ℝ) * (q : ℝ) ^ ((7 : ℝ) / 8) =
          (3 / 4 : ℝ) * ((12 : ℝ) / 50 * (q : ℝ) ^ ((7 : ℝ) / 8)) by ring).trans_le this
      have hstrict : (15 / 100 : ℝ) * (q : ℝ) ^ ((7 : ℝ) / 8) < (3 / 4 : ℝ) * M₀ :=
        (mul_lt_mul_of_pos_right (by norm_num : (15 / 100 : ℝ) < 18 / 100) hq78_pos').trans_le
          hmain34
      have hsum_bd := add_le_add hSmall_hi hLarge_hi
      have hgap : (1 / 4) * M₀ + (D : ℝ) * (1 + E_K) +
          ((K : ℝ) / (D : ℝ) + (q : ℝ) ^ ((1 : ℝ) / 2)) < M₀ - 1 - E_K := by
        have hlt := lt_of_le_of_lt htot_err hstrict
        have heq : M₀ - 1 - E_K - ((1 / 4) * M₀ + (D : ℝ) * (1 + E_K) +
            ((K : ℝ) / (D : ℝ) + (q : ℝ) ^ ((1 : ℝ) / 2))) =
          (3 / 4 : ℝ) * M₀ - ((K : ℝ) / (D : ℝ) + (D : ℝ) * E_K +
            ((D : ℝ) + E_K + (q : ℝ) ^ ((1 : ℝ) / 2) + 1)) := by ring
        exact sub_pos.mp (heq.symm ▸ sub_pos.mpr hlt)
      exact lt_of_le_of_lt hsum_bd (lt_of_lt_of_le hgap hAll_lo)
    refine Nat.cast_pos (α := ℝ).mp ?_
    exact lt_of_lt_of_le (sub_pos.mpr hbad_lt) (sub_le_iff_le_add.mpr (by
      rwa [add_assoc] at hcovR))
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hGood_pos
  obtain ⟨huvA, hu_sqf⟩ := Finset.mem_filter.mp huv
  obtain ⟨huvP, hu_odd, hcong⟩ := Finset.mem_filter.mp huvA
  obtain ⟨huI, hvI⟩ := Finset.mem_product.mp huvP
  obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ioc.mp huI
  obtain ⟨hv_lo, hv_hi⟩ := Finset.mem_Icc.mp hvI
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h2v_lo : q + 3 * K + 1 ≤ 2 * v := by
    obtain ⟨t, rfl⟩ := hq_odd; dsimp [a₂] at hv_lo; omega
  have h2v_hi : 2 * v ≤ q + 1 + 4 * K := by
    obtain ⟨t, rfl⟩ := hq_odd; dsimp [b₂] at hv_hi; omega
  have hrb := hyperbolic_witness_range_bounds hq_pos hK_hi hq16 hK_lo.le h100K_nat hK_ge100
    (by dsimp [A] at hu_lo; omega) (by dsimp [A] at hu_hi; omega) h2v_lo h2v_hi
  have hcong' : ((2 * u * v : ℕ) : ZMod q) = r := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; exact hcong
  exact ⟨2 * u * v, u, by omega, by omega, hu_odd, hu_sqf, ⟨v, rfl⟩, hcong',
    hrb.1, hrb.2.1, hrb.2.2⟩

/-- Quantitative asymptotic Chinese-remainder rigidity of `constrainedResidues x`: for every
sufficiently large `x` and every `a in C(x)`, there exists a unique eternal shift `k in E` such
that `a = -k` modulo `P(floor(sqrt x - 2 * x^{15/32}))`. -/
private lemma quantitative_crt_rigidity :
    ∃ X₀ : ℕ, 49 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x → ∀ a ∈ constrainedResidues x,
      ∃! k : ℕ, k ∈ eternalShifts ∧
        (primorial ⌊Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)⌋₊ : ℤ) ∣
          (a : ℤ) + (k : ℤ) := by
  obtain ⟨Q₀, hQ₀7, hwit⟩ := exists_odd_squarefree_hyperbolic_witness
  -- Choose `X₀ >= primorial Q₀` so that `sqrt x - 2 * x^{15/32} >= Q₀` and `x^{1/32} >= 10`.
  have hlim : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 32))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop ((Q₀ : ℝ) + 10))
  let X₀ : ℕ := max (primorial Q₀) (max X₁ 100)
  have hX₀_49 : 49 ≤ X₀ := le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨X₀, hX₀_49, fun x hx a ha => ?_⟩
  have hxP : primorial Q₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx32 : (Q₀ : ℝ) + 10 ≤ (x : ℝ) ^ ((1 : ℝ) / 32) :=
    hX₁ x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 49) (hX₀_49.trans hx))
  obtain ⟨k, ⟨hk, hbase⟩, huniq⟩ := base_primorial_collapse hQ₀7 hxP ha
  set Y : ℕ := ⌊Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)⌋₊
  have hsqrt_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ ((15 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
  have hQY : Q₀ ≤ Y := by
    refine Nat.le_floor ?_
    have h15_ge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((15 : ℝ) / 32) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
    rw [hsqrt_eq]
    have h8 : ((Q₀ : ℝ) + 8) * (x : ℝ) ^ ((15 : ℝ) / 32) ≤
        (x : ℝ) ^ ((15 : ℝ) / 32) * ((x : ℝ) ^ ((1 : ℝ) / 32) - 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hQ1 : (Q₀ : ℝ) ≤ ((Q₀ : ℝ) + 8) * (x : ℝ) ^ ((15 : ℝ) / 32) := by
      calc (Q₀ : ℝ) ≤ ((Q₀ : ℝ) + 8) * 1 := by linarith
        _ ≤ ((Q₀ : ℝ) + 8) * (x : ℝ) ^ ((15 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_left h15_ge1 (by positivity)
    linarith
  have hY_hi : (Y : ℝ) ≤ Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32) :=
    Nat.floor_le (by
      rw [hsqrt_eq]; nlinarith [Real.rpow_pos_of_pos hx_pos ((15 : ℝ) / 32),
        show (0 : ℝ) ≤ (Q₀ : ℝ) by positivity])
  -- Strong-induction propagation from `Q₀` to `Y`.
  have hprop : ∀ y : ℕ, Q₀ ≤ y → y ≤ Y → (primorial y : ℤ) ∣ (a : ℤ) + (k : ℤ) := by
    intro y hyQ hyY
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hyQ
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
      set q := Q₀ + t + 1
      have hprev : (primorial (Q₀ + t) : ℤ) ∣ (a : ℤ) + (k : ℤ) :=
        ih (Nat.le_add_right Q₀ t) (by omega)
      rw [show Q₀ + (t + 1) = (Q₀ + t) + 1 by omega, primorial_succ]
      split_ifs with hqp
      · change ((q * primorial (Q₀ + t) : ℕ) : ℤ) ∣ (a : ℤ) + (k : ℤ)
        have hcopZ : IsCoprime (q : ℤ) (primorial (Q₀ + t) : ℤ) :=
          (coprime_prime_primorial hqp (Nat.lt_succ_self (Q₀ + t))).isCoprime
        suffices hqd : (q : ℤ) ∣ (a : ℤ) + (k : ℤ) by
          rw [Nat.cast_mul]; exact hcopZ.mul_dvd hqd hprev
        by_contra hqnd
        let r : ZMod q := -(((a : ℤ) + (k : ℤ)) : ZMod q)
        have hr_ne : r ≠ 0 := fun e => hqnd
          ((ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) + (k : ℤ)) q).mp
            (by simpa using neg_eq_zero.mp e))
        obtain ⟨m, u, hu1, huq, hu_odd, hu_sqf, h2um, hmr, hm_lo, hm_hi, hm_big⟩ :=
          hwit q hqp (by dsimp [q]; omega) r hr_ne
        have hq_le_Y : (q : ℝ) ≤ Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32) :=
          (show (q : ℝ) ≤ (Y : ℝ) by exact_mod_cast hyY).trans hY_hi
        have hq_lt_sq : (q : ℝ) < Real.sqrt (x : ℝ) := by
          linarith [Real.rpow_pos_of_pos hx_pos ((15 : ℝ) / 32)]
        have hq31 : (q : ℝ) ^ ((31 : ℝ) / 16) ≤ (x : ℝ) ^ ((31 : ℝ) / 32) := by
          calc (q : ℝ) ^ ((31 : ℝ) / 16) ≤ (Real.sqrt (x : ℝ)) ^ ((31 : ℝ) / 16) :=
                Real.rpow_le_rpow (by positivity) hq_lt_sq.le (by norm_num)
            _ = (x : ℝ) ^ ((31 : ℝ) / 32) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
        have hmk_le_x : m + k ≤ x := by
          have hk48 : k ≤ 48 := eternalShifts_le hk
          have hltR : ((m + 48 : ℕ) : ℝ) < (x : ℝ) := by
            have hsqY : (q : ℝ) ^ 2 ≤ (Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hq_le_Y 2
            have hexp : (Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 =
                (x : ℝ) - 4 * (x : ℝ) ^ ((31 : ℝ) / 32) + 4 * (x : ℝ) ^ ((15 : ℝ) / 16) := by
              have h1 : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
              have h2 : Real.sqrt (x : ℝ) * (x : ℝ) ^ ((15 : ℝ) / 32) =
                  (x : ℝ) ^ ((31 : ℝ) / 32) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
              have h3 : ((x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 = (x : ℝ) ^ ((15 : ℝ) / 16) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
              linear_combination h1 - 4 * h2 + 4 * h3
            have hdom : 4 * (x : ℝ) ^ ((15 : ℝ) / 16) < (x : ℝ) ^ ((31 : ℝ) / 32) := by
              have h4 : (x : ℝ) ^ ((31 : ℝ) / 32) =
                  (x : ℝ) ^ ((15 : ℝ) / 16) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              rw [h4]; nlinarith [Real.rpow_pos_of_pos hx_pos ((15 : ℝ) / 16),
                show (0 : ℝ) ≤ (Q₀ : ℝ) by positivity]
            linarith
          have : m + 48 ≤ x := (by exact_mod_cast hltR.le)
          omega
        have h2u_sqf : Squarefree (2 * u) :=
          (Nat.squarefree_mul (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hu_odd))).mpr
            ⟨Nat.prime_two.squarefree, hu_sqf⟩
        have h2u_P : 2 * u ∣ primorial (q - 1) := by
          refine dvd_primorial_of_squarefree (by omega) h2u_sqf fun p hp hpd => ?_
          rcases hp.dvd_mul.mp hpd with h2 | hu'
          · have := Nat.le_of_dvd (by norm_num) h2; dsimp [q]; omega
          · have := Nat.le_of_dvd hu1 hu'; omega
        have hqd_sum : (q : ℤ) ∣ (m : ℤ) + ((a : ℤ) + (k : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [hmr]; dsimp [r]; push_cast; ring
        have hk48 : k ≤ 48 := eternalShifts_le hk
        exact elim_residue_by_witness hqp ha (by simpa [q] using hprev)
          (le_trans hm_lo.le (Nat.le_add_right m k)) hmk_le_x hqd_sum h2um h2u_P
          (by have hmb : m + 48 < q * (2 * u) := by
                rwa [show q * (2 * u) = 2 * q * u by ring]
              exact lt_of_le_of_lt (Nat.add_le_add_left hk48 m) hmb)
      · exact hprev
  refine ⟨k, ⟨hk, hprop Y hQY le_rfl⟩, fun k' ⟨hk', hd'⟩ => huniq k' ⟨hk',
    dvd_trans (Int.natCast_dvd_natCast.mpr (primorial_dvd_primorial hQY)) hd'⟩⟩

/-- Lipschitz bound on `piRmc` and `primeCounting`. -/
private lemma piRmc_sub_le {X x : ℕ} (h : X ≤ x) (a : ℕ) :
    0 ≤ piRmc x a - piRmc X a ∧ piRmc x a - piRmc X a ≤ ((x - X : ℕ) : ℝ) := by
  unfold piRmc
  have hsub : (Finset.Icc 1 X).filter (fun n => Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1) ⊆
      (Finset.Icc 1 x).filter (fun n => Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1) :=
    fun n hn => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans h⟩, (Finset.mem_filter.mp hn).2⟩
  have hdiff : ((Finset.Icc 1 x).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1) \
      ((Finset.Icc 1 X).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1) ⊆ Finset.Icc (X + 1) x := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨by by_contra hle; exact hn.2 ⟨⟨hn.1.1.1, by omega⟩, hn.1.2⟩, hn.1.1.2⟩
  have hge : ((Finset.Icc 1 X).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card ≤
      ((Finset.Icc 1 x).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card := Finset.card_le_card hsub
  have hle : ((Finset.Icc 1 x).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card -
      ((Finset.Icc 1 X).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card ≤ x - X := by
    rw [← Finset.card_sdiff_of_subset hsub]
    exact (Finset.card_le_card hdiff).trans (by simp only [Nat.card_Icc]; omega)
  constructor
  · have hR : (((Finset.Icc 1 X).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ) ≤
      (((Finset.Icc 1 x).filter fun n =>
        Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ) := by exact_mod_cast hge
    linarith
  · have hR : ((((Finset.Icc 1 x).filter fun n =>
          Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card -
        ((Finset.Icc 1 X).filter fun n =>
          Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℕ) : ℝ) ≤
        ((x - X : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub hge] at hR; linarith

private lemma primeCounting_sub_le {X x : ℕ} (h : X ≤ x) :
    0 ≤ (Nat.primeCounting x : ℝ) - (Nat.primeCounting X : ℝ) ∧
    (Nat.primeCounting x : ℝ) - (Nat.primeCounting X : ℝ) ≤ ((x - X : ℕ) : ℝ) := by
  by_cases hX1 : 1 ≤ X
  · rw [← piRmc_zero x (hX1.trans h), ← piRmc_zero X hX1]; exact piRmc_sub_le h 0
  · have : X = 0 := by omega
    subst this
    have hp0 : Nat.primeCounting 0 = 0 := by rw [primeCounting_eq_card_Icc]; simp
    have hpx : Nat.primeCounting x ≤ x := by
      rw [primeCounting_eq_card_Icc]
      exact (Finset.card_filter_le _ _).trans (by simp)
    rw [hp0, Nat.sub_zero, Nat.cast_zero, sub_zero]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hpx⟩

/-- Uniform power-saving trajectory and expectation collapse: eventually in `x`, every surviving
residue `a in C(x)` satisfies `|piRmc x a - pi(x)| <= 5 * x^{31/32}`, and therefore
`|expectedPiRmc x - pi(x)| <= 5 * x^{31/32}`. -/
private lemma uniform_power_saving_collapse :
    ∃ X₀ : ℕ, 49 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x →
      (∀ a ∈ constrainedResidues x,
        |piRmc x a - (Nat.primeCounting x : ℝ)| ≤ 5 * (x : ℝ) ^ ((31 : ℝ) / 32)) ∧
      |expectedPiRmc x - (Nat.primeCounting x : ℝ)| ≤ 5 * (x : ℝ) ^ ((31 : ℝ) / 32) := by
  obtain ⟨X₁, hX₁, hrig⟩ := quantitative_crt_rigidity
  have hlim : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ ((15 : ℝ) / 32))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim2 : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 32))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((hlim.eventually_ge_atTop 200).and (hlim2.eventually_ge_atTop 20))
  refine ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have ⟨hx15, hx1_32⟩ := hX₂ x (le_trans (le_max_right _ _) hx)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 49) (hX₁.trans hx1))
  have hpoint : ∀ a ∈ constrainedResidues x,
      |piRmc x a - (Nat.primeCounting x : ℝ)| ≤ 5 * (x : ℝ) ^ ((31 : ℝ) / 32) := by
    intro a ha
    obtain ⟨k, ⟨hk, hdiv⟩, _⟩ := hrig x hx1 a ha
    set Y : ℕ := ⌊Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)⌋₊
    set X : ℕ := Y ^ 2
    have hsq_split : Real.sqrt (x : ℝ) =
        (x : ℝ) ^ ((15 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    have hY_lo : Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32) - 1 < (Y : ℝ) :=
      Nat.sub_one_lt_floor _
    have hY_hi : (Y : ℝ) ≤ Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32) :=
      Nat.floor_le (by rw [hsq_split]; nlinarith)
    have hY_ge : 100 ≤ Y := by
      have : (101 : ℝ) < (Y : ℝ) := by rw [hsq_split] at hY_lo; nlinarith
      have : 101 ≤ Y := by exact_mod_cast this.le
      omega
    have hX55 : 55 ≤ X := by dsimp [X]; nlinarith
    have hXx : X ≤ x := by
      have h1 : (Y : ℝ) ^ 2 ≤ (Real.sqrt (x : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg Y)
          (by have := Real.rpow_nonneg hx_pos.le ((15 : ℝ) / 32); linarith) 2
      rw [Real.sq_sqrt hx_pos.le] at h1
      exact_mod_cast h1
    have hgap : ((x - X : ℕ) : ℝ) ≤ (9 / 2) * (x : ℝ) ^ ((31 : ℝ) / 32) := by
      rw [Nat.cast_sub hXx]
      have hY_lo' : Real.sqrt (x : ℝ) - (9 / 4) * (x : ℝ) ^ ((15 : ℝ) / 32) ≤ (Y : ℝ) := by
        linarith
      have hnn : 0 ≤ Real.sqrt (x : ℝ) - (9 / 4) * (x : ℝ) ^ ((15 : ℝ) / 32) := by
        rw [hsq_split]; nlinarith
      have hsq : (Real.sqrt (x : ℝ) - (9 / 4) * (x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 ≤ (X : ℝ) := by
        dsimp [X]; push_cast; exact pow_le_pow_left₀ hnn hY_lo' 2
      have hexp : (Real.sqrt (x : ℝ) - (9 / 4) * (x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 =
          (x : ℝ) - (9 / 2) * (x : ℝ) ^ ((31 : ℝ) / 32) +
          (81 / 16) * ((x : ℝ) ^ ((15 : ℝ) / 32)) ^ 2 := by
        have h1 : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
        have h2 : Real.sqrt (x : ℝ) * (x : ℝ) ^ ((15 : ℝ) / 32) = (x : ℝ) ^ ((31 : ℝ) / 32) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
        linear_combination h1 - (9 / 2) * h2
      linarith [sq_nonneg ((x : ℝ) ^ ((15 : ℝ) / 32))]
    have hid := piRmc_eq_primeCounting_add_shiftBias hk hX55 (by dsimp [X]; rw [Nat.sqrt_eq']) hdiv
    have hL1 := piRmc_sub_le hXx a
    have hL2 := primeCounting_sub_le (show X - k ≤ x by omega)
    have hgap2 : ((x - (X - k) : ℕ) : ℝ) ≤ ((x - X : ℕ) : ℝ) + 48 := by
      have hk48 : k ≤ 48 := eternalShifts_le hk
      have : x - (X - k) ≤ (x - X) + 48 := by omega
      exact_mod_cast this
    have hbias : |(shiftBias k : ℝ)| ≤ 55 := by exact_mod_cast shiftBias_abs_le hk
    have h31_ge : (4000 : ℝ) ≤ (x : ℝ) ^ ((31 : ℝ) / 32) := by
      have : (x : ℝ) ^ ((31 : ℝ) / 32) =
          (x : ℝ) ^ ((15 : ℝ) / 32) * (x : ℝ) ^ ((15 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      rw [this]; nlinarith
    rw [abs_le] at hbias ⊢
    constructor <;> linarith [hL1.1, hL1.2, hL2.1, hL2.2]
  refine ⟨hpoint, ?_⟩
  unfold expectedPiRmc
  have hne := constrainedResidues_nonempty x
  have hc_pos : (0 : ℝ) < ((constrainedResidues x).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hne
  have hrewrite : (∑ a ∈ constrainedResidues x, piRmc x a) / ((constrainedResidues x).card : ℝ) -
      (Nat.primeCounting x : ℝ) =
      (∑ a ∈ constrainedResidues x, (piRmc x a - (Nat.primeCounting x : ℝ))) /
        ((constrainedResidues x).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
  calc |∑ a ∈ constrainedResidues x, (piRmc x a - (Nat.primeCounting x : ℝ))|
      ≤ ∑ a ∈ constrainedResidues x, |piRmc x a - (Nat.primeCounting x : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ constrainedResidues x, 5 * (x : ℝ) ^ ((31 : ℝ) / 32) :=
        Finset.sum_le_sum hpoint
    _ = 5 * (x : ℝ) ^ ((31 : ℝ) / 32) * ((constrainedResidues x).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Module 5: Analytic Prime Number Theorem via Rectangular Newman-Zagier Contour -/

/-- Analytic extension of `g(z) = -zeta'(z + 1) / ((z + 1) * zeta(z + 1)) - 1 / z`
to an open neighborhood of the closed right half-plane `{z : C | 0 <= z.re}`. -/
private lemma exists_analytic_laplace_psi :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      (∀ z ∈ U, DifferentiableAt ℂ g z) ∧
      (∀ z : ℂ, 0 < z.re →
        g z = ∫ u in Set.Ioi (0 : ℝ),
          (((Chebyshev.psi (Real.exp u) * Real.exp (-u) - 1 : ℝ) : ℂ) *
            Complex.exp (-z * (u : ℂ)))) := by
  -- Define the removable-singularity normalization `H(z) = if z = 0 then 1 else z * zeta(z + 1)`.
  let H : ℂ → ℂ := fun z => if z = 0 then 1 else z * riemannZeta (z + 1)
  have hH_cont0 : ContinuousAt H 0 := by
    rw [ContinuousAt, show H 0 = 1 from if_pos rfl]
    have hres : Filter.Tendsto (fun z : ℂ => z * riemannZeta (z + 1))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
      have hmap : Filter.Tendsto (fun z : ℂ => z + 1) (nhdsWithin 0 {(0 : ℂ)}ᶜ)
          (nhdsWithin 1 {(1 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have h : Filter.Tendsto (fun z : ℂ => z + 1) (nhds 0) (nhds ((0 : ℂ) + 1)) :=
                (continuous_id.add continuous_const).tendsto (0 : ℂ)
              rw [zero_add] at h
              exact h.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_singleton_iff] at hz ⊢
        exact fun e => hz (by linear_combination e)
      simpa only [Function.comp_def, add_sub_cancel_right] using
        riemannZeta_residue_one.comp hmap
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    rw [Metric.tendsto_nhdsWithin_nhds] at hres
    obtain ⟨δ, hδ, hball⟩ := hres ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
    dsimp [H]; split_ifs with h0
    · simpa [dist_self] using hε
    · exact hball (Set.mem_compl_singleton_iff.mpr h0) hz
  have hH_diff : Differentiable ℂ H := fun z => by
    by_cases hz : z = 0
    · subst hz
      refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (E := ℂ) (c := 0) Filter.univ_mem).mp ⟨fun w hw => ?_, hH_cont0⟩).differentiableAt
        Filter.univ_mem
      have hne : w ≠ 0 := Set.mem_sdiff_singleton.mp hw |>.2
      have hne1 : w + 1 ≠ 1 := fun e => hne (by linear_combination e)
      have hd : DifferentiableAt ℂ (fun u => u * riemannZeta (u + 1)) w :=
        differentiableAt_id.mul
          ((differentiableAt_riemannZeta hne1).comp w (differentiableAt_id.add
            (differentiableAt_const 1)))
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu; exact if_neg hu)).differentiableWithinAt
    · have hne1 : z + 1 ≠ 1 := fun e => hz (by linear_combination e)
      exact (differentiableAt_id.mul ((differentiableAt_riemannZeta hne1).comp z
        (differentiableAt_id.add (differentiableAt_const 1)))).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hz] with u hu; exact if_neg hu)
  have hH_ne : ∀ z : ℂ, 0 ≤ z.re → H z ≠ 0 := fun z hz => by
    dsimp [H]; split_ifs with h0
    · exact one_ne_zero
    · refine mul_ne_zero h0 (riemannZeta_ne_zero_of_one_le_re ?_)
      simp only [Complex.add_re, Complex.one_re]; linarith
  -- In terms of `H`, for `z != 0`: `-zeta'(z + 1) / zeta(z + 1) = 1 / z - H'(z) / H(z)`, so
  -- `-zeta'(z + 1) / ((z + 1) * zeta(z + 1)) - 1 / z = -1 / (z + 1) - H'(z) / ((z + 1) * H(z))`!
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ H z ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (continuous_id.add continuous_const)).inter
      (isOpen_ne.preimage hH_diff.continuous)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := fun z (hz : 0 ≤ z.re) =>
    ⟨fun e => by have := congrArg Complex.re e; simp at this; linarith, hH_ne z hz⟩
  let g : ℂ → ℂ := fun z => -(z + 1)⁻¹ - deriv H z / ((z + 1) * H z)
  have hg_diff : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z ⟨hz1, hHz⟩ => by
    have hdH' : DifferentiableAt ℂ (deriv H) z :=
      ((Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Filter.Eventually.of_forall hH_diff)).deriv).differentiableAt
    have hid1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
      differentiableAt_id.add (differentiableAt_const (1 : ℂ))
    exact (hid1.inv hz1).neg.sub (hdH'.div (hid1.mul (hH_diff z)) (mul_ne_zero hz1 hHz))
  refine ⟨g, U, hU_open, hU_sub, hg_diff, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun e => by subst e; simp at hz
  have hz1_re : 1 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz1_ne1 : z + 1 ≠ 1 := fun e => hz0 (by linear_combination e)
  have hz1_ne0 : z + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e; simp at this; linarith
  have hzeta_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hz1_re.le
  have hderivH : deriv H z = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    have heq : H =ᶠ[nhds z] fun u => u * riemannZeta (u + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with u hu; exact if_neg hu
    have hd1 : HasDerivAt (fun u : ℂ => u) 1 z := hasDerivAt_id z
    have hd2 : HasDerivAt (fun u : ℂ => riemannZeta (u + 1)) (deriv riemannZeta (z + 1)) z :=
      (((differentiableAt_riemannZeta hz1_ne1).hasDerivAt).comp z
        ((hasDerivAt_id z).add_const 1)).congr_deriv (mul_one _)
    simpa using (heq.hasDerivAt_iff.mpr (hd1.mul hd2)).deriv
  have hg_zeta : g z = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) /
      (z + 1) - z⁻¹ := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1_re]
    dsimp [g]; rw [hderivH, show H z = z * riemannZeta (z + 1) from if_neg hz0]
    field_simp [hz0, hz1_ne0, hzeta_ne]; ring
  -- Convert `L(Lambda, z + 1) / (z + 1)` to `int_0^infty psi(e^u) e^{-(z+1) u} du` via `SumCoeff`.
  have hbigO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k)
      =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsum : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega)
        fun _ _ => rfl
    rw [hsum, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hLS := LSeries_eq_mul_integral_of_nonneg
    (fun n => ArithmeticFunction.vonMangoldt n) zero_le_one hz1_re hbigO
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_eq : ∀ t : ℝ, 1 < t →
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi t := fun t _ => by
    rw [Chebyshev.psi]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega)
      fun _ _ => rfl
  have hL_int : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1) =
      ∫ u in Set.Ioi (0 : ℝ),
        ((Chebyshev.psi (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ)) := by
    have h1 : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1) =
        ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(z + 1) - 1) := by
      rw [hLS, mul_div_cancel_left₀ _ hz1_ne0]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← Complex.ofReal_sum, hpsi_eq t ht, show -(z + 1 + 1) = -(z + 1) - 1 by ring]
    rw [h1]
    have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨u, hu, he⟩ => he ▸ Real.one_lt_exp_iff.mpr hu,
        fun ht => ⟨Real.log t, Real.log_pos ht, Real.exp_log (by linarith)⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, Complex.ofReal_exp]
    have hcpow : (Complex.exp (u : ℂ)) ^ (-(z + 1) - 1) =
        Complex.exp ((-(z + 1) - 1) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), ← Complex.ofReal_exp,
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]
    rw [hcpow, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp_eq : Complex.exp (u : ℂ) *
        ((Chebyshev.psi (Real.exp u) : ℂ) * Complex.exp ((-(z + 1) - 1) * (u : ℂ))) =
        (Chebyshev.psi (Real.exp u) : ℂ) *
          (Complex.exp (u : ℂ) * Complex.exp ((-(z + 1) - 1) * (u : ℂ))) := by ring
    rw [hexp_eq, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hint2 : MeasureTheory.IntegrableOn
      (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) := by
    have hc2 : Continuous (fun u : ℝ => Complex.exp (-z * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    refine MeasureTheory.Integrable.mono' (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) 0)
      hc2.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
    rw [Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
  have hinv_int : (z⁻¹ : ℂ) = ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) := by
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun u : ℝ => -z⁻¹ * Complex.exp (-z * (u : ℂ)))
      (f' := fun u : ℝ => Complex.exp (-z * (u : ℂ)))
      (fun u _ => by
        have hd : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
        have hce := (Complex.hasDerivAt_exp (-z * (u : ℂ))).comp u hd
        exact (hce.const_mul (-z⁻¹)).congr_deriv (by field_simp [hz0]))
      hint2
      (by
        have hnorm : Filter.Tendsto (fun u : ℝ => ‖-z⁻¹ * Complex.exp (-z * (u : ℂ))‖)
            Filter.atTop (nhds 0) := by
          have hn : (fun u : ℝ => ‖-z⁻¹ * Complex.exp (-z * (u : ℂ))‖) =
              fun u : ℝ => ‖z‖⁻¹ * Real.exp (-z.re * u) := by
            ext u; rw [norm_mul, norm_neg, norm_inv, Complex.norm_exp]; congr 2
            simp [Complex.mul_re]
          rw [hn, show (0 : ℝ) = ‖z‖⁻¹ * 0 by ring]
          exact ((Real.tendsto_exp_atBot).comp
            (Filter.Tendsto.const_mul_atTop_of_neg (show -z.re < 0 by linarith)
              Filter.tendsto_id)).const_mul _
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
    rw [hftc]; simp
  have hint1 : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((Chebyshev.psi (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) := by
    have hm0 : Measurable (fun u : ℝ =>
        ((Chebyshev.psi (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) :=
      (Complex.continuous_ofReal.measurable.comp
        ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).mul
          (Real.continuous_exp.comp continuous_neg).measurable)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ => ((Chebyshev.psi (Real.exp u) * Real.exp (-u) : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ))) (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      hm0.aestronglyMeasurable
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) 0).const_mul (Real.log 4 + 4))
      hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
      (Chebyshev.psi_nonneg _) (Real.exp_pos _).le), Complex.norm_exp,
      show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc Chebyshev.psi (Real.exp u) * Real.exp (-u)
        ≤ ((Real.log 4 + 4) * Real.exp u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
            (Real.exp_pos _).le
      _ = Real.log 4 + 4 := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hg_zeta, hL_int, hinv_int, ← MeasureTheory.integral_sub hint1 hint2]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  push_cast; ring

/-- Residue extraction along a rectangle `[-d, A] x [-R, R]` enclosing `0`: if `F` is holomorphic
on the closed rectangle, then `F 0 = (2 * pi * i)^{-1}` times the boundary integral of
`F(z) * (1 / z + z / R^2)`. -/
private lemma rect_newman_cauchy {F : ℂ → ℂ} {d A R : ℝ} (hd : 0 < d) (hA : 0 < A) (hR : 0 < R)
    (hF : ∀ z ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R, DifferentiableAt ℂ F z) :
    (2 * (Real.pi : ℂ) * Complex.I) * F 0 =
      (∫ x in (-d)..A, F ((x : ℂ) - (R : ℂ) * Complex.I) *
          (((x : ℂ) - (R : ℂ) * Complex.I)⁻¹ +
            ((x : ℂ) - (R : ℂ) * Complex.I) / (R : ℂ) ^ 2)) -
      (∫ x in (-d)..A, F ((x : ℂ) + (R : ℂ) * Complex.I) *
          (((x : ℂ) + (R : ℂ) * Complex.I)⁻¹ +
            ((x : ℂ) + (R : ℂ) * Complex.I) / (R : ℂ) ^ 2)) +
      Complex.I * (∫ y in (-R)..R, F ((A : ℂ) + (y : ℂ) * Complex.I) *
          (((A : ℂ) + (y : ℂ) * Complex.I)⁻¹ +
            ((A : ℂ) + (y : ℂ) * Complex.I) / (R : ℂ) ^ 2)) -
      Complex.I * (∫ y in (-R)..R, F ((-d : ℂ) + (y : ℂ) * Complex.I) *
          (((-d : ℂ) + (y : ℂ) * Complex.I)⁻¹ +
            ((-d : ℂ) + (y : ℂ) * Complex.I) / (R : ℂ) ^ 2)) := by
  -- Decompose `F(z) * (1 / z + z / R^2) = ((F(z) - F(0)) / z + F(z) * z / R^2) + F(0) / z`.
  let Q : ℂ → ℂ := fun z => dslope F 0 z + F z * z / (R : ℂ) ^ 2
  have hQ_diff : DifferentiableOn ℂ Q (Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R) := by
    intro z hz
    have hFz : DifferentiableAt ℂ F z := hF z hz
    have hds : DifferentiableAt ℂ (dslope F 0) z := by
      by_cases hz0 : z = 0
      · subst hz0
        have hmem : Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R ∈ nhds (0 : ℂ) := by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          have h1 : Set.Ioo (-d) A ×ℂ Set.Ioo (-R) R ∈ nhds (0 : ℂ) :=
            (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
              ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
          exact Filter.mem_of_superset h1 fun w ⟨hw1, hw2⟩ =>
            ⟨Set.Ioo_subset_Icc_self hw1, Set.Ioo_subset_Icc_self hw2⟩
        have hF_ev : ∀ᶠ w in nhds (0 : ℂ), DifferentiableAt ℂ F w := by
          filter_upwards [hmem] with w hw; exact hF w hw
        have ha : AnalyticAt ℂ F 0 :=
          Complex.analyticAt_iff_eventually_differentiableAt.mpr hF_ev
        have hnh : {w : ℂ | AnalyticAt ℂ F w} ∈ nhds (0 : ℂ) :=
          (isOpen_analyticAt ℂ F).mem_nhds ha
        have hdOn : DifferentiableOn ℂ F {w : ℂ | AnalyticAt ℂ F w} :=
          fun w (hw : AnalyticAt ℂ F w) => hw.differentiableAt.differentiableWithinAt
        exact ((Complex.differentiableOn_dslope hnh).mpr hdOn).differentiableAt hnh
      · have hq0 : DifferentiableAt ℂ (fun w : ℂ => (F w - F 0) / w) z :=
          (hFz.sub (differentiableAt_const (F 0))).div differentiableAt_id hz0
        refine hq0.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [dslope_of_ne F hw, slope_def_field]
    exact (hds.add ((hFz.mul differentiableAt_id).div_const _)).differentiableWithinAt
  have hQ_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Q
    ((-d : ℂ) + (-R : ℂ) * Complex.I) ((A : ℂ) + (R : ℂ) * Complex.I)
    (by simpa using hQ_diff)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.neg_im, Complex.mul_im, zero_add] at hQ_zero
  -- Also evaluate the Cauchy integral of `z⁻¹` along the boundary of `[-d, A] x [-R, R]` via
  -- `Complex.log` on the slit plane (split into top/right/bottom and left).
  have hinv_rect :
      (∫ x in (-d)..A, ((x : ℂ) - (R : ℂ) * Complex.I)⁻¹) -
      (∫ x in (-d)..A, ((x : ℂ) + (R : ℂ) * Complex.I)⁻¹) +
      Complex.I * (∫ y in (-R)..R, ((A : ℂ) + (y : ℂ) * Complex.I)⁻¹) -
      Complex.I * (∫ y in (-R)..R, ((-d : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        2 * (Real.pi : ℂ) * Complex.I := by
    have hbot : ∫ x in (-d)..A, ((x : ℂ) - (R : ℂ) * Complex.I)⁻¹ =
        Complex.log ((A : ℂ) - (R : ℂ) * Complex.I) -
        Complex.log (-(d : ℂ) - (R : ℂ) * Complex.I) := by
      have hi : IntervalIntegrable (fun x : ℝ => ((x : ℂ) - (R : ℂ) * Complex.I)⁻¹)
          MeasureTheory.volume (-d) A :=
        (ContinuousOn.inv₀ (by fun_prop) fun x _ e => by
          have := congrArg Complex.im e; simp at this; linarith).intervalIntegrable
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Complex.log ((x : ℂ) - (R : ℂ) * Complex.I))
        (f' := fun x : ℝ => ((x : ℂ) - (R : ℂ) * Complex.I)⁻¹)
        (fun x _ => by
          have hslit : (x : ℂ) - (R : ℂ) * Complex.I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
          have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ) - (R : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((R : ℂ) * Complex.I)
          exact ((Complex.hasDerivAt_log hslit).comp x hd1).congr_deriv (mul_one _))
        hi).trans ?_
      rw [Complex.ofReal_neg]
    have htop : ∫ x in (-d)..A, ((x : ℂ) + (R : ℂ) * Complex.I)⁻¹ =
        Complex.log ((A : ℂ) + (R : ℂ) * Complex.I) -
        Complex.log (-(d : ℂ) + (R : ℂ) * Complex.I) := by
      have hi : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℂ) * Complex.I)⁻¹)
          MeasureTheory.volume (-d) A :=
        (ContinuousOn.inv₀ (by fun_prop) fun x _ e => by
          have := congrArg Complex.im e; simp at this; linarith).intervalIntegrable
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Complex.log ((x : ℂ) + (R : ℂ) * Complex.I))
        (f' := fun x : ℝ => ((x : ℂ) + (R : ℂ) * Complex.I)⁻¹)
        (fun x _ => by
          have hslit : (x : ℂ) + (R : ℂ) * Complex.I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
          have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (R : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((R : ℂ) * Complex.I)
          exact ((Complex.hasDerivAt_log hslit).comp x hd1).congr_deriv (mul_one _))
        hi).trans ?_
      rw [Complex.ofReal_neg]
    have hright : Complex.I * (∫ y in (-R)..R, ((A : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        Complex.log ((A : ℂ) + (R : ℂ) * Complex.I) -
        Complex.log ((A : ℂ) - (R : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      have hi : IntervalIntegrable
          (fun y : ℝ => Complex.I * ((A : ℂ) + (y : ℂ) * Complex.I)⁻¹)
          MeasureTheory.volume (-R) R :=
        ((ContinuousOn.inv₀ (by fun_prop) fun y _ e => by
          have := congrArg Complex.re e; simp at this; linarith).const_mul _).intervalIntegrable
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Complex.log ((A : ℂ) + (y : ℂ) * Complex.I))
        (f' := fun y : ℝ => Complex.I * ((A : ℂ) + (y : ℂ) * Complex.I)⁻¹)
        (fun y _ => by
          have hslit : (A : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
          have hd1 : HasDerivAt (fun t : ℝ => (A : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
              (A : ℂ)
          exact ((Complex.hasDerivAt_log hslit).comp y hd1).congr_deriv (mul_comm _ _))
        hi).trans ?_
      rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    have hleft : Complex.I * (∫ y in (-R)..R, (-(d : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        Complex.log ((d : ℂ) - (R : ℂ) * Complex.I) -
        Complex.log ((d : ℂ) + (R : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      have hi : IntervalIntegrable
          (fun y : ℝ => Complex.I * (-(d : ℂ) + (y : ℂ) * Complex.I)⁻¹)
          MeasureTheory.volume (-R) R :=
        ((ContinuousOn.inv₀ (by fun_prop) fun y _ e => by
          have := congrArg Complex.re e; simp at this; linarith).const_mul _).intervalIntegrable
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Complex.log ((d : ℂ) - (y : ℂ) * Complex.I))
        (f' := fun y : ℝ => Complex.I * (-(d : ℂ) + (y : ℂ) * Complex.I)⁻¹)
        (fun y _ => by
          have hslit : (d : ℂ) - (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
          have hd1 : HasDerivAt (fun t : ℝ => (d : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_sub _
          refine ((Complex.hasDerivAt_log hslit).comp y hd1).congr_deriv ?_
          have hne : (-(d : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun e => by
            have := congrArg Complex.re e; simp at this; linarith
          have hne2 : ((d : ℂ) - (y : ℂ) * Complex.I) ≠ 0 := fun e =>
            hne (by linear_combination -e)
          field_simp [hne, hne2]; ring)
        hi).trans ?_
      rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
    rw [hbot, htop, hright, hleft]
    -- Apply the branch jump `log(-w) = log w +- pi * I` for `w.im != 0`.
    have hlog_neg_pos : ∀ w : ℂ, 0 < w.im →
        Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
      intro w hw
      have harg : (-w).arg = w.arg - Real.pi := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw
      simp only [Complex.log, norm_neg, harg, Complex.ofReal_sub]; ring
    have hlog_neg_neg : ∀ w : ℂ, w.im < 0 →
        Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
      intro w hw
      have harg : (-w).arg = w.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg hw
      simp only [Complex.log, norm_neg, harg, Complex.ofReal_add]; ring
    have e1 : Complex.log (-(d : ℂ) + (R : ℂ) * Complex.I) =
        Complex.log ((d : ℂ) - (R : ℂ) * Complex.I) + Real.pi * Complex.I := by
      rw [show -(d : ℂ) + (R : ℂ) * Complex.I = -((d : ℂ) - (R : ℂ) * Complex.I) by ring]
      exact hlog_neg_neg _ (by simp; linarith)
    have e2 : Complex.log (-(d : ℂ) - (R : ℂ) * Complex.I) =
        Complex.log ((d : ℂ) + (R : ℂ) * Complex.I) - Real.pi * Complex.I := by
      rw [show -(d : ℂ) - (R : ℂ) * Complex.I = -((d : ℂ) + (R : ℂ) * Complex.I) by ring]
      exact hlog_neg_pos _ (by simp; linarith)
    rw [e1, e2]; ring
  -- Combine `hQ_zero` and `F 0 * hinv_rect`.
  have hdecomp : ∀ z : ℂ, z ≠ 0 →
      F z * (z⁻¹ + z / (R : ℂ) ^ 2) = Q z + F 0 * z⁻¹ := fun z hz => by
    dsimp [Q]; rw [dslope_of_ne F hz, slope_def_field]; field_simp [hz]; ring
  have hcontF : ContinuousOn F (Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R) :=
    fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hcontQ : ContinuousOn Q (Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R) := hQ_diff.continuousOn
  have hmem_h : ∀ x ∈ Set.uIcc (-d) A, ∀ s : ℝ, s ∈ Set.uIcc (-R) R →
      (x : ℂ) + (s : ℂ) * Complex.I ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R :=
    fun _ hx _ hs => ⟨by simpa using hx, by simpa using hs⟩
  have hmem_v : ∀ s : ℝ, s ∈ Set.uIcc (-d) A → ∀ y ∈ Set.uIcc (-R) R,
      (s : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R :=
    fun _ hs _ hy => ⟨by simpa using hs, by simpa using hy⟩
  have hsplit_edge : ∀ (a b : ℝ) (γ : ℝ → ℂ), Continuous γ →
      (∀ t ∈ Set.uIcc a b, γ t ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R) →
      (∀ t ∈ Set.uIcc a b, γ t ≠ 0) →
      (∫ t in a..b, F (γ t) * ((γ t)⁻¹ + γ t / (R : ℂ) ^ 2)) =
        (∫ t in a..b, Q (γ t)) + F 0 * (∫ t in a..b, (γ t)⁻¹) := by
    intro a b γ hγ hmem hne
    have hi1 : IntervalIntegrable (fun t => Q (γ t)) MeasureTheory.volume a b :=
      (hcontQ.comp hγ.continuousOn hmem).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => F 0 * (γ t)⁻¹) MeasureTheory.volume a b :=
      ((ContinuousOn.inv₀ hγ.continuousOn hne).const_mul (F 0)).intervalIntegrable
    have hmul : F 0 * (∫ t in a..b, (γ t)⁻¹) = ∫ t in a..b, F 0 * (γ t)⁻¹ :=
      (intervalIntegral.integral_const_mul (F 0) _).symm
    rw [hmul, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t ht => hdecomp (γ t) (hne t ht)
  have hs1 := hsplit_edge (-d) A (fun x : ℝ => (x : ℂ) - (R : ℂ) * Complex.I) (by fun_prop)
    (fun x hx => by
      simpa [sub_eq_add_neg] using hmem_h x hx (-R)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩))
    (fun x _ e => by have := congrArg Complex.im e; simp at this; linarith)
  have hs2 := hsplit_edge (-d) A (fun x : ℝ => (x : ℂ) + (R : ℂ) * Complex.I) (by fun_prop)
    (fun x hx => hmem_h x hx R (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩))
    (fun x _ e => by have := congrArg Complex.im e; simp at this; linarith)
  have hs3 := hsplit_edge (-R) R (fun y : ℝ => (A : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    (fun y hy => hmem_v A (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩) y hy)
    (fun y _ e => by have := congrArg Complex.re e; simp at this; linarith)
  have hs4 := hsplit_edge (-R) R (fun y : ℝ => ((-d : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    (fun y hy => hmem_v (-d)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩) y hy)
    (fun y _ e => by have := congrArg Complex.re e; simp at this; linarith)
  simp only [Complex.ofReal_neg] at hs4
  have hQ_zero' :
      (∫ x in (-d)..A, Q ((x : ℂ) - (R : ℂ) * Complex.I)) -
      (∫ x in (-d)..A, Q ((x : ℂ) + (R : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, Q ((A : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, Q (-(d : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa [sub_eq_add_neg, smul_eq_mul] using hQ_zero
  linear_combination -hQ_zero' - F 0 * hinv_rect - hs1 + hs2 - Complex.I * hs3 + Complex.I * hs4

/-- Newman's Tauberian theorem (rectangular contour version): if `f : R -> R` is measurable,
`|f u| <= M` for all `u >= 0`, and its Laplace transform `int_0^infty f(u) e^{-z u} du` (`Re z > 0`)
extends to a function `g` complex-differentiable at every `z` with `0 <= z.re`, then
`int_0^T f(u) du -> g 0` as `T -> +infty`. -/
private lemma finite_laplace_differentiable {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf_meas : Measurable f) (hf_bdd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))) := by
  intro z₀
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => (f u : ℂ) * Complex.exp (-z * (u : ℂ)))
    (F' := fun z u => (-(u : ℂ) * (f u : ℂ)) * Complex.exp (-z * (u : ℂ)))
    (bound := fun _ : ℝ => T * M * Real.exp ((‖z₀‖ + 1) * T))
    (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Filter.Eventually.of_forall fun _ =>
      ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · have hconst : IntervalIntegrable (fun _ : ℝ => M * Real.exp (‖z₀‖ * T))
        MeasureTheory.volume 0 T := intervalIntegrable_const
    refine hconst.mono_fun'
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          Complex.continuous_ofReal)).measurable).aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hT] at hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    refine mul_le_mul (hf_bdd u hu.1.le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM.le
    calc (-z₀ * (u : ℂ)).re ≤ ‖-z₀ * (u : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z₀‖ * u := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)
  · exact ((((continuous_neg.comp Complex.continuous_ofReal).measurable).mul
      (Complex.continuous_ofReal.measurable.comp hf_meas)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ fun u hu z hz => ?_
    rw [Set.uIoc_of_le hT] at hu
    have hzb : ‖z‖ ≤ ‖z₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z₀]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    refine mul_le_mul (mul_le_mul hu.2 (hf_bdd u hu.1.le) (abs_nonneg _) hT)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (mul_nonneg hT hM.le)
    calc (-z * (u : ℂ)).re ≤ ‖-z * (u : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ * u := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hzb hu.2 hu.1.le (by positivity)
  · exact intervalIntegrable_const
  · refine MeasureTheory.ae_of_all _ fun u _ z _ => ?_
    have hd : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ)
    exact (((Complex.hasDerivAt_exp _).comp z hd).const_mul (f u : ℂ)).congr_deriv (by ring)

private lemma newman_contour_rpow_bound {M R : ℝ} (hM : 0 < M) (hR8 : 8 ≤ R) :
    let A := R ^ ((2 : ℝ) / 3)
    4 * (4 * M * A / R ^ 2) + 2 * (2 * R * (M / A) * (1 / A + (A + R) / R ^ 2)) ≤
      12 * M * R ^ (-(1 : ℝ) / 3) := by
  intro A
  have hR_pos : 0 < R := by linarith
  set s : ℝ := R ^ ((1 : ℝ) / 3)
  have hs2 : 2 ≤ s := by
    calc (2 : ℝ) = ((2 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ s := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hs_pos : 0 < s := by linarith
  have hA_s : A = s ^ 2 := by
    dsimp [A, s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
  have hR_s : R = s ^ 3 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
  have hRm : R ^ (-(1 : ℝ) / 3) = s⁻¹ := by
    dsimp [s]; rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hR_pos.le]
  rw [hRm, hA_s, hR_s]
  have hrat : 4 * (4 * M * s ^ 2 / (s ^ 3) ^ 2) +
      2 * (2 * s ^ 3 * (M / s ^ 2) * (1 / s ^ 2 + (s ^ 2 + s ^ 3) / (s ^ 3) ^ 2)) =
      M * s⁻¹ * (4 + 4 / s + 4 / s ^ 2 + 16 / s ^ 3) := by field_simp; ring
  rw [hrat, show 12 * M * s⁻¹ = M * s⁻¹ * 12 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM.le (inv_nonneg.mpr hs_pos.le))
  have d1 : 4 / s ≤ 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
  have d2 : 4 / s ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hs_pos)).mpr (by nlinarith)
  have d3 : 16 / s ^ 3 ≤ 2 := (div_le_iff₀ (pow_pos hs_pos 3)).mpr (by nlinarith [sq_nonneg s])
  linarith

private lemma newman_tauberian {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hf_meas : Measurable f)
    (hf_bdd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M) {g : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (-z * (u : ℂ))) :
    Filter.Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (f u : ℂ)) Filter.atTop (nhds (g 0)) := by
  let gT (T : ℝ) (z : ℂ) : ℂ := ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))
  have hgT0 : ∀ T : ℝ, gT T 0 = ∫ u in (0 : ℝ)..T, (f u : ℂ) := fun T => by simp [gT]
  -- `gT T` is entire for every `T >= 0`.
  have hgT_diff : ∀ T : ℝ, 0 ≤ T → Differentiable ℂ (gT T) := fun T hT =>
    finite_laplace_differentiable hM hf_meas hf_bdd hT
  -- Standard tail bounds on `Re z > 0` and `Re z < 0`.
  have htail_pos : ∀ T : ℝ, 0 ≤ T → ∀ z : ℂ, 0 < z.re →
      ‖(g z - gT T z) * Complex.exp (z * (T : ℂ))‖ ≤ M / z.re := by
    intro T hT z hz
    have hdiff : g z - gT T z = ∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
      rw [hg_lap z hz]; dsimp [gT]
      have hint : MeasureTheory.IntegrableOn
          (fun u : ℝ => (f u : ℂ) * Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) := by
        refine MeasureTheory.Integrable.mono'
          (MeasureTheory.Integrable.const_mul
            (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) 0) M)
          (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              Complex.continuous_ofReal)).measurable).aestronglyMeasurable) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
        exact mul_le_mul_of_nonneg_right (hf_bdd u hu.le) (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hT]
      have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
      rw [hu, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hT)),
        add_sub_cancel_left]
    rw [hdiff, norm_mul, Complex.norm_exp,
      show (z * (T : ℂ)).re = z.re * T by simp [Complex.mul_re]]
    have hle : ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ ≤
        M * (Real.exp (-z.re * T) / z.re) := by
      calc ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
          ≤ ∫ u in Set.Ioi T, M * Real.exp (-z.re * u) := by
            refine MeasureTheory.norm_integral_le_of_norm_le
              (MeasureTheory.Integrable.const_mul
                (integrableOn_exp_mul_Ioi (show -z.re < 0 by linarith) T) M) ?_
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
              show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
            exact mul_le_mul_of_nonneg_right (hf_bdd u (hT.trans hu.le)) (Real.exp_pos _).le
        _ = M * ∫ u in Set.Ioi T, Real.exp (-z.re * u) := MeasureTheory.integral_const_mul _ _
        _ = M * (Real.exp (-z.re * T) / z.re) := by
            rw [integral_exp_mul_Ioi (show -z.re < 0 by linarith)]; ring
    calc ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ * Real.exp (z.re * T)
        ≤ M * (Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = M / z.re := by
          have hexp0 : Real.exp (-z.re * T) * Real.exp (z.re * T) = 1 := by
            rw [← Real.exp_add, show -z.re * T + z.re * T = 0 by ring, Real.exp_zero]
          calc M * (Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T)
              = M * (Real.exp (-z.re * T) * Real.exp (z.re * T)) / z.re := by ring
            _ = M / z.re := by rw [hexp0, mul_one]
  have htail_neg : ∀ T : ℝ, 0 ≤ T → ∀ z : ℂ, z.re < 0 →
      ‖gT T z * Complex.exp (z * (T : ℂ))‖ ≤ M / (-z.re) := by
    intro T hT z hz
    rw [norm_mul, Complex.norm_exp, show (z * (T : ℂ)).re = z.re * T by simp [Complex.mul_re]]
    have hle : ‖gT T z‖ ≤ M * (Real.exp (-z.re * T) / (-z.re)) := by
      dsimp [gT]
      calc ‖∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
          ≤ ∫ u in (0 : ℝ)..T, M * Real.exp (-z.re * u) :=
            intervalIntegral.norm_integral_le_of_norm_le hT (by
              filter_upwards with u hu
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
                show (-z * (u : ℂ)).re = -z.re * u by simp [Complex.mul_re]]
              exact mul_le_mul_of_nonneg_right (hf_bdd u hu.1.le) (Real.exp_pos _).le)
              ((Continuous.intervalIntegrable (by fun_prop) 0 T))
        _ = M * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
            rw [intervalIntegral.integral_const_mul]
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun u : ℝ => Real.exp (-z.re * u) / (-z.re))
              (fun u _ => by
                have := ((Real.hasDerivAt_exp (-z.re * u)).comp u
                  ((hasDerivAt_id u).const_mul (-z.re))).div_const (-z.re)
                have hnz : -z.re ≠ 0 := by linarith
                have heq : Real.exp (-z.re * u) * (-z.re * 1) / (-z.re) =
                    Real.exp (-z.re * u) := by rw [mul_one, mul_div_cancel_right₀ _ hnz]
                rwa [heq] at this)
              ((Continuous.intervalIntegrable (by fun_prop) 0 T))
            rw [hftc, mul_zero, Real.exp_zero, ← sub_div]
        _ ≤ M * (Real.exp (-z.re * T) / (-z.re)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) hM.le
    calc ‖gT T z‖ * Real.exp (z.re * T)
        ≤ M * (Real.exp (-z.re * T) / (-z.re)) * Real.exp (z.re * T) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = M / (-z.re) := by
          have hexp0 : Real.exp (-z.re * T) * Real.exp (z.re * T) = 1 := by
            rw [← Real.exp_add, show -z.re * T + z.re * T = 0 by ring, Real.exp_zero]
          calc M * (Real.exp (-z.re * T) / (-z.re)) * Real.exp (z.re * T)
              = M * (Real.exp (-z.re * T) * Real.exp (z.re * T)) / (-z.re) := by ring
            _ = M / (-z.re) := by rw [hexp0, mul_one]
  -- Kernel bound on horizontal edges `y = ±R`, `|x| <= R`: `‖1/z + z/R^2‖ <= 4 * |x| / R^2`.
  have hkern_h : ∀ R x s : ℝ, 0 < R → |x| ≤ R → |s| = R →
      ‖((x : ℂ) + (s : ℂ) * Complex.I)⁻¹ + ((x : ℂ) + (s : ℂ) * Complex.I) / (R : ℂ) ^ 2‖ ≤
        4 * |x| / R ^ 2 := by
    intro R x s hR hx hs
    have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs s, hs]
    set z : ℂ := (x : ℂ) + (s : ℂ) * Complex.I
    have hnz2 : ‖z‖ ^ 2 = x ^ 2 + R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp [z]
      simp [Complex.normSq_apply, sq, ← hs2]
    have hnz_ge : R ≤ ‖z‖ := by
      have : R ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg x]
      exact (sq_le_sq₀ hR.le (norm_nonneg z)).mp this
    have hz_ne : z ≠ 0 := fun e => by rw [e, norm_zero] at hnz_ge; linarith
    have hid : z⁻¹ + z / (R : ℂ) ^ 2 =
        (x : ℂ) * ((2 * (R : ℂ) ^ 2 + (x : ℂ) ^ 2) + (x : ℂ) * (s : ℂ) * Complex.I) /
          ((R : ℂ) ^ 2 * ((x : ℂ) ^ 2 + (R : ℂ) ^ 2)) := by
      have hprod : z * ((x : ℂ) - (s : ℂ) * Complex.I) = (x : ℂ) ^ 2 + (R : ℂ) ^ 2 := by
        dsimp [z]
        have hs2C : (s : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hs2
        calc ((x : ℂ) + (s : ℂ) * Complex.I) * ((x : ℂ) - (s : ℂ) * Complex.I)
            = (x : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = (x : ℂ) ^ 2 + (R : ℂ) ^ 2 := by rw [Complex.I_sq, hs2C]; ring
      have hden_ne : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        have : ((x ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        simpa using this
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hzinv : z⁻¹ = ((x : ℂ) - (s : ℂ) * Complex.I) / ((x : ℂ) ^ 2 + (R : ℂ) ^ 2) := by
        refine inv_eq_of_mul_eq_one_right ?_; rw [mul_div_assoc', hprod, div_self hden_ne]
      rw [hzinv]; dsimp [z]; field_simp [hden_ne, hR_ne]; ring
    rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hden : ‖(x : ℂ) ^ 2 + (R : ℂ) ^ 2‖ = x ^ 2 + R ^ 2 := by
      have : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 = ((x ^ 2 + R ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hden]
    have hx2 : x ^ 2 ≤ R ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hnum : ‖(2 * (R : ℂ) ^ 2 + (x : ℂ) ^ 2) + (x : ℂ) * (s : ℂ) * Complex.I‖ ≤ 4 * R ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      have n1 : ‖2 * (R : ℂ) ^ 2 + (x : ℂ) ^ 2‖ ≤ 3 * R ^ 2 := by
        have : 2 * (R : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((2 * R ^ 2 + x ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
      have n2 : ‖(x : ℂ) * (s : ℂ) * Complex.I‖ ≤ R ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, hs]
        nlinarith [abs_nonneg x]
      linarith
    calc |x| * ‖2 * (R : ℂ) ^ 2 + (x : ℂ) ^ 2 + (x : ℂ) * (s : ℂ) * Complex.I‖ /
          (R ^ 2 * (x ^ 2 + R ^ 2))
        ≤ |x| * (4 * R ^ 2) / (R ^ 2 * R ^ 2) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hnum (abs_nonneg x)) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (by positivity)
      _ = 4 * |x| / R ^ 2 := by field_simp
  -- Now prove `‖g 0 - gT T 0‖ < ε` eventually as `T -> +infty`.
  simp_rw [← hgT0]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  -- Choose `R >= 8` large enough that with `A = R^{2/3}`, `16 * M / (2 * pi * R^{1/3}) < ε / 4`.
  obtain ⟨R, hR8, hR_small⟩ : ∃ R : ℝ, 8 ≤ R ∧
      12 * M * R ^ (-(1 : ℝ) / 3) < ε / 2 := by
    have ht : Filter.Tendsto (fun R : ℝ => 12 * M * R ^ (-(1 : ℝ) / 3))
        Filter.atTop (nhds 0) := by
      simpa [neg_div] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul (12 * M)
    exact Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 8).and (ht.eventually (gt_mem_nhds (by linarith))))
      |> fun ⟨R, hR⟩ => ⟨R, (hR R le_rfl).1, (hR R le_rfl).2⟩
  have hR_pos : 0 < R := by linarith
  let A : ℝ := R ^ ((2 : ℝ) / 3)
  have hA_pos : 0 < A := by positivity
  have hA_ge1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hA_le_R : A ≤ R := by
    calc R ^ ((2 : ℝ) / 3) ≤ R ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = R := Real.rpow_one R
  -- Compactness of `{0} x [-R, R]` inside `U` gives a uniform left protrusion `d in (0, A]`.
  obtain ⟨d, hd_pos, hd_leA, hd_diff, Bg, hBg_pos, hd_bdd, hd_top_small⟩ :
      ∃ d : ℝ, 0 < d ∧ d ≤ A ∧
        (∀ z ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R, DifferentiableAt ℂ g z) ∧
        ∃ Bg : ℝ, 0 < Bg ∧
          (∀ z ∈ Set.uIcc (-d) 0 ×ℂ Set.uIcc (-R) R, ‖g z‖ ≤ Bg) ∧
          8 * Bg * d ^ 2 / R ^ 2 < ε / 4 := by
    let Kseg : Set ℂ := (fun y : ℝ => (y : ℂ) * Complex.I) '' Set.Icc (-R) R
    have hK_comp : IsCompact Kseg :=
      isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
    have hK_sub : Kseg ⊆ U := by
      rintro _ ⟨y, _, rfl⟩; exact hU_sub (by simp)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
    let d₀ : ℝ := min (δ / 2) A
    have hd₀_pos : 0 < d₀ := lt_min (half_pos hδ_pos) hA_pos
    have hrect_U : ∀ d' : ℝ, 0 < d' → d' ≤ d₀ →
        Set.uIcc (-d') A ×ℂ Set.uIcc (-R) R ⊆ U := by
      intro d' hd' hd'le z hz
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
      by_cases hre : 0 ≤ z.re
      · exact hU_sub hre
      · refine hδ_sub (Metric.mem_thickening_iff.mpr
          ⟨(z.im : ℂ) * Complex.I, ⟨z.im, hz.2, rfl⟩, ?_⟩)
        have hdiff : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        have : d₀ ≤ δ / 2 := min_le_left _ _
        linarith [hz.1.1]
    let Kleft : Set ℂ := Set.Icc (-d₀) 0 ×ℂ Set.Icc (-R) R
    have hKl_comp : IsCompact Kleft := isCompact_Icc.reProdIm isCompact_Icc
    have hKl_cont : ContinuousOn (fun z => ‖g z‖) Kleft := fun z hz => by
      have hzU : z ∈ U := hrect_U d₀ hd₀_pos le_rfl (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        exact ⟨⟨hz.1.1, hz.1.2.trans hA_pos.le⟩, hz.2⟩)
      exact (hg_diff z hzU).continuousAt.norm.continuousWithinAt
    obtain ⟨z_max, hz_max, hmax⟩ := hKl_comp.exists_isMaxOn
      ⟨0, ⟨by simp; linarith, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩ hKl_cont
    let Bg : ℝ := ‖g z_max‖ + 1
    have hBg_pos : 0 < Bg := by dsimp [Bg]; positivity
    let d : ℝ := min d₀ (Real.sqrt (ε * R ^ 2 / (64 * Bg)))
    have hd_pos : 0 < d := lt_min hd₀_pos (Real.sqrt_pos.mpr (by positivity))
    have hd_led₀ : d ≤ d₀ := min_le_left _ _
    have hd_sq : d ^ 2 ≤ ε * R ^ 2 / (64 * Bg) := by
      calc d ^ 2 ≤ (Real.sqrt (ε * R ^ 2 / (64 * Bg))) ^ 2 :=
            pow_le_pow_left₀ hd_pos.le (min_le_right _ _) 2
        _ = ε * R ^ 2 / (64 * Bg) := Real.sq_sqrt (by positivity)
    refine ⟨d, hd_pos, hd_led₀.trans (min_le_right _ _),
      fun z hz => hg_diff z (hrect_U d hd_pos hd_led₀ hz), Bg, hBg_pos,
      fun z hz => ?_, ?_⟩
    · rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
      have hzK : z ∈ Kleft := ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
      have : ‖g z‖ ≤ ‖g z_max‖ := hmax hzK
      dsimp [Bg]; linarith
    · calc 8 * Bg * d ^ 2 / R ^ 2
          ≤ 8 * Bg * (ε * R ^ 2 / (64 * Bg)) / R ^ 2 := by gcongr
        _ = ε / 8 := by field_simp; ring
        _ < ε / 4 := by linarith
  -- Choose `T₀ >= 0` so that the left edge `Re z = -d` contribution is `< ε / 4`.
  let C_left : ℝ := 2 * R * Bg * (1 / d + (d + R) / R ^ 2)
  have hC_left_pos : 0 < C_left := by dsimp [C_left]; positivity
  obtain ⟨T₀, hT₀_nn, hT₀_small⟩ : ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → C_left * Real.exp (-d * T) < ε / 4 := by
    have ht : Filter.Tendsto (fun T : ℝ => C_left * Real.exp (-d * T))
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = C_left * 0 by ring]
      exact (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)).const_mul _
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)))
    exact ⟨max T₀ 0, le_max_right _ _, fun T hT => hT₀ T ((le_max_left _ _).trans hT)⟩
  refine ⟨T₀, fun T hT => ?_⟩
  have hT_nn : 0 ≤ T := hT₀_nn.trans hT
  let K_R (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2
  let E_T (z : ℂ) : ℂ := Complex.exp (z * (T : ℂ))
  -- Apply `rect_newman_cauchy` to `F_1(z) = (g z - gT T z) * E_T z` on `[-d, A] x [-R, R]`,
  -- and Cauchy's theorem on `[-A, -d] x [-R, R]` to `gT T z * E_T z * K_R z` (holomorphic since
  -- `0 ∉ [-A, -d]`) to shift the `gT T` left boundary from `-d` to `-A`!
  have hC1 := rect_newman_cauchy (F := fun z => (g z - gT T z) * E_T z) hd_pos hA_pos hR_pos
    (fun z hz => ((hd_diff z hz).sub (hgT_diff T hT_nn z)).mul
      ((differentiableAt_id.mul_const _).cexp))
  simp only [zero_mul, Complex.exp_zero, mul_one, E_T] at hC1
  have hC2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun z => gT T z * Complex.exp (z * (T : ℂ)) * K_R z)
    ((-A : ℂ) + (-R : ℂ) * Complex.I) ((-d : ℂ) + (R : ℂ) * Complex.I)
    (fun z hz => by
      have hzne : z ≠ 0 := fun e => by
        have hx0 : z.re ∈ Set.uIcc ((-A : ℂ) + (-R : ℂ) * Complex.I).re
            ((-d : ℂ) + (R : ℂ) * Complex.I).re := hz.1
        rw [e, Complex.zero_re, show ((-A : ℂ) + (-R : ℂ) * Complex.I).re = -A by simp,
          show ((-d : ℂ) + (R : ℂ) * Complex.I).re = -d by simp,
          Set.uIcc_of_le (by linarith)] at hx0
        linarith [hx0.2]
      have h1 : DifferentiableAt ℂ (fun w : ℂ => gT T w * Complex.exp (w * (T : ℂ))) z :=
        (hgT_diff T hT_nn z).mul ((differentiableAt_id.mul_const (T : ℂ)).cexp)
      have h2 : DifferentiableAt ℂ K_R z :=
        (differentiableAt_id.inv hzne).add (differentiableAt_id.div_const ((R : ℂ) ^ 2))
      exact (h1.mul h2).differentiableWithinAt)
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.neg_im, Complex.mul_im] at hC2
  -- Bound the horizontal edge integrals on `(0, A]` (`g - gT`), `[-A, 0)` (`gT`), `[-d, 0]` (`g`),
  -- and the vertical edges `Re = A` (`g - gT`), `Re = -A` (`gT`), `Re = -d` (`g`).
  have hhoriz_pos : ∀ s : ℝ, |s| = R →
      ‖∫ x in (0 : ℝ)..A, (g ((x : ℂ) + (s : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (s : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 4 * M * A / R ^ 2 := by
    intro s hs
    calc _ ≤ (4 * M / R ^ 2) * |A - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le hA_pos.le] at hx
            rw [norm_mul]
            have h1 := htail_pos T hT_nn ((x : ℂ) + (s : ℂ) * Complex.I) (by simpa using hx.1)
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
            have h2 := hkern_h R x s hR_pos (by rw [abs_of_pos hx.1]; linarith [hx.2]) hs
            have hx_pos : 0 < x := hx.1
            calc _ ≤ (M / x) * (4 * |x| / R ^ 2) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = 4 * M / R ^ 2 := by rw [abs_of_pos hx.1]; have := hx.1.ne'; field_simp
      _ = 4 * M * A / R ^ 2 := by rw [sub_zero, abs_of_pos hA_pos]; ring
  have hhoriz_neg_gT : ∀ s : ℝ, |s| = R →
      ‖∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 4 * M * A / R ^ 2 := by
    intro s hs
    have hae0 : ∀ᵐ x : ℝ, x ≠ 0 :=
      MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume ({(0 : ℝ)}ᶜ)ᶜ = 0)
    calc _ ≤ (4 * M / R ^ 2) * |0 - (-A)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const_ae (by
            filter_upwards [hae0] with x hx0 hx
            rw [Set.uIoc_of_le (by linarith)] at hx
            have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
            rw [norm_mul]
            have h1 := htail_neg T hT_nn ((x : ℂ) + (s : ℂ) * Complex.I) (by simpa using hx_neg)
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
            have h2 := hkern_h R x s hR_pos (by rw [abs_of_neg hx_neg]; linarith [hx.1]) hs
            have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
            calc _ ≤ (M / (-x)) * (4 * |x| / R ^ 2) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = 4 * M / R ^ 2 := by
                  rw [abs_of_neg hx_neg]; have : -x ≠ 0 := by linarith
                  field_simp)
      _ = 4 * M * A / R ^ 2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos hA_pos]; ring
  have hhoriz_neg_g : ∀ s : ℝ, |s| = R →
      ‖∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 4 * Bg * d ^ 2 / R ^ 2 := by
    intro s hs
    have hs_mem : s ∈ Set.uIcc (-R) R := by
      rw [Set.uIcc_of_le (by linarith)]; exact abs_le.mp hs.le
    calc _ ≤ (4 * Bg * d / R ^ 2) * |0 - (-d)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            rw [norm_mul, norm_mul, Complex.norm_exp,
              show (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)).re = x * T by
                simp [Complex.mul_re]]
            have hg_b : ‖g ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ Bg :=
              hd_bdd _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simpa using ⟨hx.1.le, hx.2⟩,
                by rw [Set.uIcc_of_le (by linarith)]; simpa using abs_le.mp hs.le⟩
            have he_b : Real.exp (x * T) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx.2 hT_nn)
            have habs_x : |x| ≤ d := by rw [abs_of_nonpos hx.2]; linarith [hx.1]
            have hk_b : ‖K_R ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ 4 * d / R ^ 2 :=
              (hkern_h R x s hR_pos (habs_x.trans (hd_leA.trans hA_le_R)) hs).trans (by gcongr)
            calc _ ≤ (Bg * 1) * (4 * d / R ^ 2) :=
                  mul_le_mul (mul_le_mul hg_b he_b (by positivity) hBg_pos.le)
                    hk_b (norm_nonneg _) (by positivity)
              _ = 4 * Bg * d / R ^ 2 := by ring
      _ = 4 * Bg * d ^ 2 / R ^ 2 := by rw [sub_neg_eq_add, zero_add, abs_of_pos hd_pos]; ring
  have hkern_v : ∀ x y : ℝ, 0 < |x| → |y| ≤ R →
      ‖K_R ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 1 / |x| + (|x| + R) / R ^ 2 := by
    intro x y hx hy
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_inv, one_div]
      refine inv_anti₀ hx ?_
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; linarith
  have hvert_pos :
      ‖∫ y in (-R)..R, (g ((A : ℂ) + (y : ℂ) * Complex.I) -
          gT T ((A : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((A : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        2 * R * (M / A) * (1 / A + (A + R) / R ^ 2) := by
    calc _ ≤ ((M / A) * (1 / A + (A + R) / R ^ 2)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            rw [norm_mul]
            have h1 := htail_pos T hT_nn ((A : ℂ) + (y : ℂ) * Complex.I) (by simpa using hA_pos)
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at h1
            have h2 := hkern_v A y (by rw [abs_of_pos hA_pos]; exact hA_pos)
              (abs_le.mpr ⟨hy.1.le, hy.2⟩)
            rw [abs_of_pos hA_pos] at h2
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 * R * (M / A) * (1 / A + (A + R) / R ^ 2) := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]; ring
  have hvert_neg_gT :
      ‖∫ y in (-R)..R, gT T ((-A : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-A : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        2 * R * (M / A) * (1 / A + (A + R) / R ^ 2) := by
    calc _ ≤ ((M / A) * (1 / A + (A + R) / R ^ 2)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            rw [norm_mul]
            have h1 := htail_neg T hT_nn ((-A : ℂ) + (y : ℂ) * Complex.I) (by simp; linarith)
            simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
              add_zero, neg_neg] at h1
            have h2 := hkern_v (-A) y (by rw [abs_neg, abs_of_pos hA_pos]; exact hA_pos)
              (abs_le.mpr ⟨hy.1.le, hy.2⟩)
            rw [abs_neg, abs_of_pos hA_pos, Complex.ofReal_neg] at h2
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 * R * (M / A) * (1 / A + (A + R) / R ^ 2) := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]; ring
  have hvert_neg_g :
      ‖∫ y in (-R)..R, g ((-d : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-d : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_left * Real.exp (-d * T) := by
    calc _ ≤ (Bg * Real.exp (-d * T) * (1 / d + (d + R) / R ^ 2)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            rw [norm_mul, norm_mul, Complex.norm_exp,
              show (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)).re = -d * T by
                simp [Complex.mul_re]]
            have hg_b : ‖g ((-d : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Bg :=
              hd_bdd _ ⟨by rw [Set.uIcc_of_le (by linarith)]; simp [hd_pos.le],
                by rw [Set.uIcc_of_le (by linarith)]; simpa using ⟨hy.1.le, hy.2⟩⟩
            have hk_b := hkern_v (-d) y (by rw [abs_neg, abs_of_pos hd_pos]; exact hd_pos)
              (abs_le.mpr ⟨hy.1.le, hy.2⟩)
            rw [abs_neg, abs_of_pos hd_pos, Complex.ofReal_neg] at hk_b
            exact mul_le_mul (mul_le_mul_of_nonneg_right hg_b (Real.exp_pos _).le)
              hk_b (norm_nonneg _) (by positivity)
      _ = C_left * Real.exp (-d * T) := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]; dsimp [C_left]; ring
  -- Assemble the algebraic split of `hC1 + hC2`.
  have hsplit_h : ∀ s : ℝ, |s| = R →
      (∫ x in (-d)..A, (g ((x : ℂ) + (s : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (s : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) -
      (∫ x in (-A)..(-d), gT T ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) =
      (∫ x in (0 : ℝ)..A, (g ((x : ℂ) + (s : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (s : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) +
      (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) -
      (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) := by
    intro s hs
    have hK_cont : ContinuousOn (fun x : ℝ => K_R ((x : ℂ) + (s : ℂ) * Complex.I)) Set.univ := by
      refine ContinuousOn.add (ContinuousOn.inv₀ (by fun_prop) fun x _ e => ?_)
        (ContinuousOn.div_const (by fun_prop) _)
      have him : s = 0 := by simpa using congrArg Complex.im e
      rw [him, abs_zero] at hs; linarith
    have hg_cont : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (s : ℂ) * Complex.I))
        (Set.uIcc (-d) A) := fun x hx => by
      have hmem_z : (x : ℂ) + (s : ℂ) * Complex.I ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R :=
        ⟨by simpa using hx, by
          rw [Set.uIcc_of_le (by linarith)]
          simpa using (abs_le.mp hs.le : -R ≤ s ∧ s ≤ R)⟩
      have hc1 : ContinuousAt g ((x : ℂ) + (s : ℂ) * Complex.I) := (hd_diff _ hmem_z).continuousAt
      exact ContinuousAt.comp_continuousWithinAt (f := fun x : ℝ => (x : ℂ) + (s : ℂ) * Complex.I)
        hc1 (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
    have hgT_cont : Continuous (fun x : ℝ => gT T ((x : ℂ) + (s : ℂ) * Complex.I)) :=
      (hgT_diff T hT_nn).continuous.comp (by fun_prop)
    have hE_cont : Continuous (fun x : ℝ =>
        Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ))) := by fun_prop
    have hi_fg : ∀ a b : ℝ, Set.uIcc a b ⊆ Set.uIcc (-d) A →
        IntervalIntegrable (fun x : ℝ => (g ((x : ℂ) + (s : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (s : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) MeasureTheory.volume a b := fun a b hsub =>
      ((((hg_cont.mono hsub).sub hgT_cont.continuousOn).mul hE_cont.continuousOn).mul
        (hK_cont.mono (Set.subset_univ _))).intervalIntegrable
    have hi_g : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (s : ℂ) * Complex.I) *
        Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
        K_R ((x : ℂ) + (s : ℂ) * Complex.I)) MeasureTheory.volume (-d) 0 :=
      (((hg_cont.mono (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
        exact fun x hx => ⟨hx.1, hx.2.trans hA_pos.le⟩)).mul hE_cont.continuousOn).mul
        (hK_cont.mono (Set.subset_univ _))).intervalIntegrable
    have hi_gT : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ =>
        gT T ((x : ℂ) + (s : ℂ) * Complex.I) *
        Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
        K_R ((x : ℂ) + (s : ℂ) * Complex.I)) MeasureTheory.volume a b := fun a b =>
      ((hgT_cont.continuousOn.mul hE_cont.continuousOn).mul
        (hK_cont.mono (Set.subset_univ _))).intervalIntegrable
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_fg (-d) 0 (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
                        exact fun x hx => ⟨hx.1, hx.2.trans hA_pos.le⟩))
      (hi_fg 0 A (by rw [Set.uIcc_of_le hA_pos.le, Set.uIcc_of_le (by linarith)]
                     exact fun x hx => ⟨by linarith [hx.1], hx.2⟩))).symm
    have h2 : (∫ x in (-d)..(0 : ℝ), (g ((x : ℂ) + (s : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (s : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) =
        (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) -
        (∫ x in (-d)..(0 : ℝ), gT T ((x : ℂ) + (s : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (s : ℂ) * Complex.I)) := by
      simp_rw [sub_mul]
      exact intervalIntegral.integral_sub hi_g (hi_gT (-d) 0)
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hi_gT (-A) (-d)) (hi_gT (-d) 0)).symm
    linear_combination h1 + h2 + h3
  have hsplit_v :
      (∫ y in (-R)..R, (g ((-d : ℂ) + (y : ℂ) * Complex.I) -
          gT T ((-d : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ y in (-R)..R, gT T ((-d : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y in (-R)..R, g ((-d : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) := by
    have hK_c : ContinuousOn (fun y : ℝ => K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) Set.univ :=
      ContinuousOn.add (ContinuousOn.inv₀ (by fun_prop) fun y _ e => by
        have := congrArg Complex.re e; simp at this; linarith)
        (ContinuousOn.div_const (by fun_prop) _)
    have hg_cv : ContinuousOn (fun y : ℝ => g ((-d : ℂ) + (y : ℂ) * Complex.I))
        (Set.uIcc (-R) R) := fun y hy => by
      have hm : (-d : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc (-d) A ×ℂ Set.uIcc (-R) R :=
        ⟨by rw [Set.uIcc_of_le (by linarith)]; refine ⟨by simp, by simp; linarith⟩,
         by simpa using hy⟩
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun y : ℝ => (-d : ℂ) + (y : ℂ) * Complex.I) (hd_diff _ hm).continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
    have hE_cv : ContinuousOn (fun y : ℝ =>
        Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ))) (Set.uIcc (-R) R) :=
      (by fun_prop : Continuous _).continuousOn
    have hi_g : IntervalIntegrable (fun y : ℝ => g ((-d : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
        K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) MeasureTheory.volume (-R) R :=
      ((hg_cv.mul hE_cv).mul (hK_c.mono (Set.subset_univ _))).intervalIntegrable
    have hi_gT : IntervalIntegrable (fun y : ℝ => gT T ((-d : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
        K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) MeasureTheory.volume (-R) R :=
      ((((hgT_diff T hT_nn).continuous.comp (by fun_prop)).continuousOn.mul (by fun_prop)).mul
        (hK_c.mono (Set.subset_univ _))).intervalIntegrable
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hi_g hi_gT, sub_add_cancel]
  -- Combine `hC1 - hC2` and apply triangle inequality!
  have hcomb : (2 * (Real.pi : ℂ) * Complex.I) * (g 0 - gT T 0) =
      ((∫ x in (0 : ℝ)..A, (g ((x : ℂ) + (-R : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (-R : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (-R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (-R : ℂ) * Complex.I)) +
       (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (-R : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (-R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (-R : ℂ) * Complex.I)) -
       (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) + (-R : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (-R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (-R : ℂ) * Complex.I))) -
      ((∫ x in (0 : ℝ)..A, (g ((x : ℂ) + (R : ℂ) * Complex.I) -
          gT T ((x : ℂ) + (R : ℂ) * Complex.I)) *
          Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (R : ℂ) * Complex.I)) +
       (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (R : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
       (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) + (R : ℂ) * Complex.I) *
          Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((x : ℂ) + (R : ℂ) * Complex.I))) +
      Complex.I * (∫ y in (-R)..R, (g ((A : ℂ) + (y : ℂ) * Complex.I) -
          gT T ((A : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (((A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((A : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-R)..R, g ((-d : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-d : ℂ) + (y : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-R)..R, gT T ((-A : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (((-A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
          K_R ((-A : ℂ) + (y : ℂ) * Complex.I)) := by
    have hb := hsplit_h (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have ht := hsplit_h R (abs_of_pos hR_pos)
    have hv := hsplit_v
    have hC2' :
        (∫ x in (-A)..(-d), gT T ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x in (-A)..(-d), gT T ((x : ℂ) + (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, gT T (-(d : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((-(d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
            K_R (-(d : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, gT T (-(A : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((-(A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
            K_R (-(A : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      simpa [sub_eq_add_neg] using hC2
    have hb' :
        (∫ x in (-d)..A, (g ((x : ℂ) - (R : ℂ) * Complex.I) -
            gT T ((x : ℂ) - (R : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x in (-A)..(-d), gT T ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) =
        (∫ x in (0 : ℝ)..A, (g ((x : ℂ) - (R : ℂ) * Complex.I) -
            gT T ((x : ℂ) - (R : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) +
        (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hb
    have hcomb0 : (2 * (Real.pi : ℂ) * Complex.I) * (g 0 - gT T 0) =
        ((∫ x in (0 : ℝ)..A, (g ((x : ℂ) - (R : ℂ) * Complex.I) -
            gT T ((x : ℂ) - (R : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) +
         (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I)) -
         (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) - (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) - (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) - (R : ℂ) * Complex.I))) -
        ((∫ x in (0 : ℝ)..A, (g ((x : ℂ) + (R : ℂ) * Complex.I) -
            gT T ((x : ℂ) + (R : ℂ) * Complex.I)) *
            Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I)) +
         (∫ x in (-d)..(0 : ℝ), g ((x : ℂ) + (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
         (∫ x in (-A)..(0 : ℝ), gT T ((x : ℂ) + (R : ℂ) * Complex.I) *
            Complex.exp (((x : ℂ) + (R : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y in (-R)..R, (g ((A : ℂ) + (y : ℂ) * Complex.I) -
            gT T ((A : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.exp (((A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
            K_R ((A : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-R)..R, g (-(d : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((-(d : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
            K_R (-(d : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-R)..R, gT T (-(A : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((-(A : ℂ) + (y : ℂ) * Complex.I) * (T : ℂ)) *
            K_R (-(A : ℂ) + (y : ℂ) * Complex.I)) := by
      dsimp only [K_R] at hC2' hb' ht hv ⊢
      linear_combination hC1 + hC2' + hb' - ht - Complex.I * hv
    simpa only [Complex.ofReal_neg, sub_eq_add_neg, neg_mul] using hcomb0
  have hnorm_tot : (2 * Real.pi) * ‖g 0 - gT T 0‖ ≤
      4 * (4 * M * A / R ^ 2) + 2 * (4 * Bg * d ^ 2 / R ^ 2) +
      2 * (2 * R * (M / A) * (1 / A + (A + R) / R ^ 2)) + C_left * Real.exp (-d * T) := by
    have hlhs : ‖(2 * (Real.pi : ℂ) * Complex.I) * (g 0 - gT T 0)‖ =
        (2 * Real.pi) * ‖g 0 - gT T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [← hlhs, hcomb]
    have b1 := hhoriz_pos (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have b2 := hhoriz_neg_g (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have b3 := hhoriz_neg_gT (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    simp only [Complex.ofReal_neg] at b1 b2 b3
    have t1 := hhoriz_pos R (abs_of_pos hR_pos)
    have t2 := hhoriz_neg_g R (abs_of_pos hR_pos)
    have t3 := hhoriz_neg_gT R (abs_of_pos hR_pos)
    have n3 : ∀ u v w : ℂ, ‖u + v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := fun u v w =>
      (norm_sub_le _ _).trans (add_le_add (norm_add_le u v) le_rfl)
    have nI : ∀ u : ℂ, ‖Complex.I * u‖ = ‖u‖ := fun u => by rw [norm_mul, Complex.norm_I, one_mul]
    have h5 : ∀ p1 p2 p3 p4 p5 : ℂ,
        ‖p1 - p2 + p3 - p4 + p5‖ ≤ ‖p1‖ + ‖p2‖ + ‖p3‖ + ‖p4‖ + ‖p5‖ := fun p1 p2 p3 p4 p5 => by
      have s1 := norm_add_le (p1 - p2 + p3 - p4) p5
      have s2 := norm_sub_le (p1 - p2 + p3) p4
      have s3 := norm_add_le (p1 - p2) p3
      have s4 := norm_sub_le p1 p2
      linarith
    refine (h5 _ _ _ _ _).trans ?_
    simp only [nI]
    have hsum5 := add_le_add (add_le_add (add_le_add (add_le_add
      ((n3 _ _ _).trans (add_le_add (add_le_add b1 b2) b3))
      ((n3 _ _ _).trans (add_le_add (add_le_add t1 t2) t3)))
      hvert_pos) hvert_neg_g) hvert_neg_gT
    exact hsum5.trans_eq (by ring)
  -- Simplify the `R`-terms using `A = R^{2/3}` and `R >= 8`:
  -- Rewrite all `A`- and `R`-dependent error terms in `s = R^{1/3} >= 2`.
  have hR_main : 4 * (4 * M * A / R ^ 2) + 2 * (2 * R * (M / A) * (1 / A + (A + R) / R ^ 2)) ≤
      12 * M * R ^ (-(1 : ℝ) / 3) := newman_contour_rpow_bound hM hR8
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have htot_lt : (2 * Real.pi) * ‖g 0 - gT T 0‖ < ε := by
    have hd_eq : 2 * (4 * Bg * d ^ 2 / R ^ 2) = 8 * Bg * d ^ 2 / R ^ 2 := by ring
    linarith [hnorm_tot, hR_main, hR_small, hd_top_small, hd_eq, hT₀_small T hT]
  rw [dist_comm, dist_eq_norm]
  have : 1 * ‖g 0 - gT T 0‖ ≤ (2 * Real.pi) * ‖g 0 - gT T 0‖ :=
    mul_le_mul_of_nonneg_right h2pi_ge1 (norm_nonneg _)
  linarith

/-- The Prime Number Theorem for Chebyshev's `psi`, `theta`, and `Nat.primeCounting`. -/
private lemma analytic_prime_number_theorem :
    Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) / ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds 1) := by
  -- Step 1: `int_0^T (psi(e^u) e^{-u} - 1) du` converges by `newman_tauberian`.
  let f : ℝ → ℝ := fun u => Chebyshev.psi (Real.exp u) * Real.exp (-u) - 1
  have hf_meas : Measurable f :=
    ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).mul
      (Real.continuous_exp.comp continuous_neg).measurable).sub measurable_const
  let M : ℝ := Real.log 4 + 5
  have hM : 0 < M := by dsimp [M]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hf_bdd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ M := fun u _ => by
    dsimp [f, M]; rw [abs_le]
    have hnn : 0 ≤ Chebyshev.psi (Real.exp u) * Real.exp (-u) :=
      mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le
    have hhi : Chebyshev.psi (Real.exp u) * Real.exp (-u) ≤ Real.log 4 + 4 := by
      calc Chebyshev.psi (Real.exp u) * Real.exp (-u)
          ≤ ((Real.log 4 + 4) * Real.exp u) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
              (Real.exp_pos _).le
        _ = Real.log 4 + 4 := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  obtain ⟨g, U, hU_open, hU_sub, hg_diff, hg_lap⟩ := exists_analytic_laplace_psi
  have hconvC := newman_tauberian hM hf_meas hf_bdd hU_open hU_sub hg_diff hg_lap
  have hconv : Filter.Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, f u)
      Filter.atTop (nhds (g 0).re) := by
    have hre := (Complex.continuous_re.tendsto (g 0)).comp hconvC
    refine hre.congr fun T => ?_
    dsimp [Function.comp]
    have := intervalIntegral.integral_ofReal (a := 0) (b := T) (μ := MeasureTheory.volume) (f := f)
    rw [this, Complex.ofReal_re]
  -- Step 2: Deduce `psi(e^T) e^{-T} -> 1` by monotonicity of `psi` on `[T - delta, T + delta]`.
  have hpsi_exp : Filter.Tendsto (fun T : ℝ => Chebyshev.psi (Real.exp T) * Real.exp (-T))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (ε / 4) (1 / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_ε : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith
    have hint_f : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := fun a b => by
      refine (MeasureTheory.IntegrableOn.intervalIntegrable ?_)
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne))
        hf_meas.aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_eq_abs]; dsimp [f, M]; rw [abs_le]
      have hnn : 0 ≤ Chebyshev.psi (Real.exp u) * Real.exp (-u) :=
        mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le
      have hhi : Chebyshev.psi (Real.exp u) * Real.exp (-u) ≤ Real.log 4 + 4 := by
        calc Chebyshev.psi (Real.exp u) * Real.exp (-u)
            ≤ ((Real.log 4 + 4) * Real.exp u) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
                (Real.exp_pos _).le
          _ = Real.log 4 + 4 := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
      constructor <;> linarith
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hconv (δ ^ 2 / 4) (by positivity)
    refine ⟨max T₁ 0 + δ, fun T hT => ?_⟩
    have hT_ge : T₁ ≤ T - δ := by linarith [le_max_left T₁ 0]
    have hT_ge' : T₁ ≤ T := by linarith
    have hT_ge'' : T₁ ≤ T + δ := by linarith
    -- Upper bound: `psi(e^T) e^{-T} < 1 + ε` by integrating over `[T, T + δ]`.
    have hup : Chebyshev.psi (Real.exp T) * Real.exp (-T) < 1 + ε := by
      have hslice : ∫ u in T..(T + δ), f u < δ ^ 2 / 2 := by
        have hadj := (intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 T) (hint_f T (T + δ))).symm
        have d1 := hT₁ T hT_ge'; have d2 := hT₁ (T + δ) hT_ge''
        rw [Real.dist_eq, abs_lt] at d1 d2; linarith
      have hmono_int : (Chebyshev.psi (Real.exp T) * Real.exp (-T)) * (1 - Real.exp (-δ)) - δ ≤
          ∫ u in T..(T + δ), f u := by
        have hle : ∫ u in T..(T + δ),
            (Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1) ≤ ∫ u in T..(T + δ), f u :=
          intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) _ _) (hint_f T (T + δ))
            fun u hu => sub_le_sub_right (mul_le_mul_of_nonneg_right
              (Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.1)) (Real.exp_pos _).le) 1
        have heval : ∫ u in T..(T + δ), (Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1) =
            (Chebyshev.psi (Real.exp T) * Real.exp (-T)) * (1 - Real.exp (-δ)) - δ := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T) (b := T + δ)
            (f := fun u : ℝ => (-Chebyshev.psi (Real.exp T)) * Real.exp (-u) - u)
            (f' := fun u : ℝ => Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1)
            (fun u _ => by
              have hd := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).const_mul
                (-Chebyshev.psi (Real.exp T))).sub (hasDerivAt_id u)
              exact hd.congr_deriv (by ring))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [hftc, show -(T + δ) = -T + -δ by ring, Real.exp_add]; ring
        linarith
      -- `1 - exp(-δ) >= δ - δ^2 / 2 >= (1/2) * δ` since `exp(-δ) <= 1 - δ + δ^2 / 2` (or simpler:
      -- `1 - exp(-δ) = exp(-δ) * (exp δ - 1) >= exp(-1/4) * δ >= δ / 2`!).
      have hexp_lo : δ / 2 ≤ 1 - Real.exp (-δ) := by
        have h1 : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
        have h2 : (1 : ℝ) / 2 ≤ Real.exp (-δ) := by
          have hle : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
          have he_lt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
              rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have he2 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
            have hmul : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
              calc (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                _ ≤ 2 * Real.exp (-(1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right he_lt (Real.exp_pos _).le
            linarith
          linarith
        have h3 : 1 - Real.exp (-δ) = Real.exp (-δ) * (Real.exp δ - 1) := by
          rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [h3]; nlinarith
      -- Also `δ <= (1 + 2 * δ) * (1 - exp(-δ))` since `(1 + 2 * δ) * (1 - exp(-δ)) >= δ`!
      have hprod_lo : δ ≤ (1 + 2 * δ) * (1 - Real.exp (-δ)) := by
        -- `exp δ >= 1 + δ`, so `exp(-δ) = (exp δ)^{-1} <= 1 / (1 + δ)`, hence
        -- `1 - exp(-δ) >= δ / (1 + δ)`, and `(1 + 2 * δ) * δ / (1 + δ) >= δ`!
        have h1 : Real.exp (-δ) ≤ 1 / (1 + δ) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp δ])
        have h2 : δ / (1 + δ) ≤ 1 - Real.exp (-δ) := by
          have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
          linarith
        calc δ ≤ (1 + 2 * δ) * (δ / (1 + δ)) := by
              rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
          _ ≤ (1 + 2 * δ) * (1 - Real.exp (-δ)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      set q := Chebyshev.psi (Real.exp T) * Real.exp (-T)
      have : (q - (1 + 2 * δ)) * (1 - Real.exp (-δ)) < δ ^ 2 / 2 := by nlinarith
      have : q - (1 + 2 * δ) < δ := by
        by_contra hge; push Not at hge
        have : δ * (δ / 2) ≤ (q - (1 + 2 * δ)) * (1 - Real.exp (-δ)) :=
          mul_le_mul hge hexp_lo (by linarith) (by linarith)
        nlinarith
      linarith
    -- Lower bound: `1 - ε < psi(e^T) e^{-T}` by integrating over `[T - δ, T]`.
    have hlo : 1 - ε < Chebyshev.psi (Real.exp T) * Real.exp (-T) := by
      have hslice : -(δ ^ 2 / 2) < ∫ u in (T - δ)..T, f u := by
        have hadj := (intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 (T - δ)) (hint_f (T - δ) T)).symm
        have d1 := hT₁ (T - δ) hT_ge; have d2 := hT₁ T hT_ge'
        rw [Real.dist_eq, abs_lt] at d1 d2; linarith
      have hmono_int : ∫ u in (T - δ)..T, f u ≤
          (Chebyshev.psi (Real.exp T) * Real.exp (-T)) * (Real.exp δ - 1) - δ := by
        have hle : ∫ u in (T - δ)..T, f u ≤
            ∫ u in (T - δ)..T, (Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1) :=
          intervalIntegral.integral_mono_on (by linarith) (hint_f (T - δ) T)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            fun u hu => sub_le_sub_right (mul_le_mul_of_nonneg_right
              (Chebyshev.psi_mono (Real.exp_le_exp.mpr hu.2)) (Real.exp_pos _).le) 1
        have heval : ∫ u in (T - δ)..T, (Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1) =
            (Chebyshev.psi (Real.exp T) * Real.exp (-T)) * (Real.exp δ - 1) - δ := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T - δ) (b := T)
            (f := fun u : ℝ => (-Chebyshev.psi (Real.exp T)) * Real.exp (-u) - u)
            (f' := fun u : ℝ => Chebyshev.psi (Real.exp T) * Real.exp (-u) - 1)
            (fun u _ => by
              have hd := (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).const_mul
                (-Chebyshev.psi (Real.exp T))).sub (hasDerivAt_id u)
              exact hd.congr_deriv (by ring))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          rw [hftc, show -(T - δ) = -T + δ by ring, Real.exp_add]; ring
        linarith
      -- For `0 < δ <= 1/4`, `1 - δ <= exp(-δ)` yields `exp δ - 1 <= δ / (1 - δ)`.
      have hexp_ge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
      have hexp_le : Real.exp δ - 1 ≤ δ / (1 - δ) := by
        have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have h2 : Real.exp δ ≤ 1 / (1 - δ) := by
          rw [← inv_inv (Real.exp δ), ← Real.exp_neg, one_div]
          exact inv_anti₀ (by linarith) h1
        have h1d : (1 : ℝ) - δ ≠ 0 := by linarith
        have : 1 / (1 - δ) - 1 = δ / (1 - δ) := by field_simp [h1d]; ring
        linarith
      set q := Chebyshev.psi (Real.exp T) * Real.exp (-T)
      have hq_nn : 0 ≤ q := mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le
      have h1 : δ - δ ^ 2 / 2 < q * (δ / (1 - δ)) := by
        linarith [mul_le_mul_of_nonneg_left hexp_le hq_nn]
      have h2 : (1 - δ) * (δ - δ ^ 2 / 2) < q * δ := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 1 - δ by linarith)).mp
          (show δ - δ ^ 2 / 2 < (q * δ) / (1 - δ) by rwa [mul_div_assoc])
        linarith
      have h3 : 1 - 2 * δ < q := by
        by_contra hle; push Not at hle
        have : q * δ ≤ (1 - 2 * δ) * δ := mul_le_mul_of_nonneg_right hle hδ.le
        nlinarith
      linarith
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  -- Step 3: Compose with `log` to obtain `psi x / x -> 1`, `theta x / x -> 1`, and PNT.
  have hpsi : Filter.Tendsto (fun x : ℝ => Chebyshev.psi x / x) Filter.atTop (nhds 1) := by
    refine (hpsi_exp.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    dsimp [Function.comp]; rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
  have htheta : Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
    have hdiff : Filter.Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x)
        Filter.atTop (nhds 0) := by
      obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
      refine squeeze_zero_norm' ?_
        (by simpa [mul_zero, neg_div] using
          (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).const_mul |C|)
      filter_upwards [Filter.eventually_ge_atTop 1] with x hx
      have hnn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      rw [Real.norm_of_nonneg (div_nonneg hnn (by linarith))]
      calc (Chebyshev.psi x - Chebyshev.theta x) / x
          ≤ (|C| * Real.sqrt x) / x := div_le_div_of_nonneg_right
            ((hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg x)))
            (by linarith)
        _ = |C| * x ^ (-(2 : ℝ)⁻¹) := by
            rw [mul_div_assoc, Real.sqrt_eq_rpow, div_eq_mul_inv,
              ← Real.rpow_neg_one x, ← Real.rpow_add (by linarith)]
            exact congrArg (fun e : ℝ => |C| * x ^ e) (by norm_num)
    simpa [sub_div] using hpsi.sub hdiff
  have hpi_real : Filter.Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) Filter.atTop (nhds 1) := by
    obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
    have hrem : Filter.Tendsto
        (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) /
          (x / Real.log x)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
      filter_upwards [hC, Filter.eventually_ge_atTop 3] with x hx hx3
      have hlog : 0 < Real.log x := Real.log_pos (by linarith)
      have hxpos : 0 < x := by linarith
      rw [norm_div, Real.norm_of_nonneg (div_nonneg hxpos.le hlog.le)]
      rw [Real.norm_of_nonneg (div_nonneg hxpos.le (sq_nonneg _))] at hx
      calc ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ / (x / Real.log x)
          ≤ (C * (x / Real.log x ^ 2)) / (x / Real.log x) :=
            div_le_div_of_nonneg_right hx (by positivity)
        _ = C / Real.log x := by field_simp
    have hmain : Filter.Tendsto (fun x : ℝ => (Chebyshev.theta x / Real.log x) / (x / Real.log x))
        Filter.atTop (nhds 1) := by
      refine htheta.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 3] with x hx3
      have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp
    have h10 := hmain.add hrem; rw [add_zero] at h10
    exact h10.congr' (by filter_upwards [Filter.eventually_ge_atTop 3] with x _; ring)
  refine ⟨hpsi, htheta, ?_⟩
  refine (hpi_real.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  simp [Function.comp]

/-! ## Module 6: Unconstrained Expectation, Mertens' Third Theorem, and Sharp x = 1234 Collapse -/

/-- Exact evaluation of the unconstrained expectation `expectedPiRm x` as the Mertens sieve sum
`(sum_{n = 1}^x prod_{p <= sqrt n} (1 - 1 / p)) - 1`. -/
private lemma expectedPiRm_eq_mertens_sum (x : ℕ) :
    expectedPiRm x =
      (∑ n ∈ Finset.Icc 1 x,
        ∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ))) - 1 := by
  set M := primorial (Nat.sqrt x)
  have hMpos : 0 < M := primorial_pos _
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  unfold expectedPiRm piRmc
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    sub_div, div_self hMR]
  congr 1
  have hswap : (∑ a ∈ Finset.range M,
        (((Finset.Icc 1 x).filter fun n =>
          Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ)) =
      ∑ n ∈ Finset.Icc 1 x,
        (((Finset.range M).filter fun a =>
          Nat.gcd (n + a) (primorial (Nat.sqrt n)) = 1).card : ℝ) := by
    norm_cast
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  set d := primorial (Nat.sqrt n)
  have hd_pos : 0 < d := primorial_pos _
  have hd_dvd : d ∣ M := primorial_dvd_primorial (Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hn).2)
  obtain ⟨q, hMq⟩ := hd_dvd
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hMq; omega
  -- Shift by `n` modulo `d` and replicate `q = M / d` times: count equals `q * Nat.totient d`.
  have hcount : ((Finset.range M).filter fun a => Nat.gcd (n + a) d = 1).card =
      q * Nat.totient d := by
    have h1 : ((Finset.range (d * q)).filter fun a => Nat.gcd (n + a) d = 1).card =
        q * ((Finset.range d).filter fun r => Nat.gcd (n + r) d = 1).card := by
      have hbij : ((Finset.range (d * q)).filter fun a => Nat.gcd (n + a) d = 1).card =
          (Finset.range q ×ˢ ((Finset.range d).filter fun r => Nat.gcd (n + r) d = 1)).card := by
        refine Finset.card_bij (fun a _ => (a / d, a % d)) (fun a ha => ?_)
          (fun a₁ _ a₂ _ e => ?_) (fun ⟨j, r⟩ hjr => ?_)
        · obtain ⟨haM, hg⟩ := Finset.mem_filter.mp ha
          rw [Finset.mem_range] at haM
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
            ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by rwa [mul_comm])),
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hd_pos), ?_⟩⟩
          have : n + a = (n + a % d) + (a / d) * d := by
            have := (Nat.div_add_mod a d).symm; linarith
          rwa [this, Nat.gcd_add_mul_right_left] at hg
        · obtain ⟨e1, e2⟩ := Prod.mk.inj e
          rw [← Nat.div_add_mod a₁ d, ← Nat.div_add_mod a₂ d, e1, e2]
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hjr
          obtain ⟨hj, hr, hg⟩ := hjr
          refine ⟨j * d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩, ?_⟩
          · rwa [show n + (j * d + r) = (n + r) + j * d by ring, Nat.gcd_add_mul_right_left]
          · simp only [Prod.mk.injEq]
            rw [mul_comm j d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hr, add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            exact ⟨rfl, rfl⟩
      rw [hbij, Finset.card_product, Finset.card_range]
    have h2 : ((Finset.range d).filter fun r => Nat.gcd (n + r) d = 1).card = Nat.totient d := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun r _ => (n + r) % d) (fun r hr => ?_)
        (fun r₁ hr₁ r₂ hr₂ e => ?_) (fun b hb => ?_)
      · obtain ⟨_, hg⟩ := Finset.mem_filter.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩
        rw [Nat.Coprime, Nat.gcd_rec, Nat.mod_mod, ← Nat.gcd_rec, Nat.gcd_comm]; exact hg
      · have h1' := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2' := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hm : r₁ ≡ r₂ [MOD d] := Nat.ModEq.add_left_cancel' n e
        exact (Nat.mod_eq_of_lt h1') ▸ (Nat.mod_eq_of_lt h2') ▸ hm
      · obtain ⟨hbd, hcop⟩ := Finset.mem_filter.mp hb
        rw [Finset.mem_range] at hbd
        let r : ℕ := (b + d - n % d) % d
        have hmod : (n + r) % d = b := by
          have hnm : n % d < d := Nat.mod_lt n hd_pos
          have : n + (b + d - n % d) ≡ b [MOD d] := by
            change (n + (b + d - n % d)) % d = b % d
            have heq : n + (b + d - n % d) = b + d * (n / d + 1) := by
              have hda := Nat.div_add_mod n d
              rw [mul_add, mul_one]; omega
            rw [heq, Nat.add_mul_mod_self_left]
          calc (n + r) % d = (n + (b + d - n % d)) % d := by
                dsimp [r]; exact Nat.ModEq.add_left n (Nat.mod_mod _ d)
            _ = b % d := this
            _ = b := Nat.mod_eq_of_lt hbd
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd_pos), ?_⟩, hmod⟩
        have hg1 : Nat.gcd d (n + r) = 1 := by rw [Nat.gcd_rec, hmod]; exact hcop.symm
        rwa [Nat.gcd_comm] at hg1
    rw [hMq, h1, h2]
  have htot_ratio : (Nat.totient d : ℝ) / (d : ℝ) =
      ∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have hind : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (Nat.totient (S.prod id) : ℝ) / ((S.prod id : ℕ) : ℝ) =
          ∏ p ∈ S, (1 - 1 / (p : ℝ)) := fun S hS => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hpnot ih =>
        have hp : p.Prime := hS p (Finset.mem_insert_self p S)
        have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime p (S.prod id) := by
          refine hp.coprime_iff_not_dvd.mpr fun hd => hpnot ?_
          obtain ⟨r, hr, hpr⟩ := Prime.exists_mem_finset_dvd hp.prime hd
          have heq := (Nat.prime_dvd_prime_iff_eq hp (hS' r hr)).mp hpr
          rwa [heq]
        rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot]
        change (Nat.totient (p * S.prod id) : ℝ) / ((p * S.prod id : ℕ) : ℝ) = _
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
          mul_div_mul_comm, ih hS']
        congr 1
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, sub_div, div_self hpR]
    exact hind _ fun _ hp => (Finset.mem_filter.mp hp).2
  change ((_ : ℕ) : ℝ) / (M : ℝ) = _
  rw [hcount, hMq, Nat.cast_mul, Nat.cast_mul, mul_comm (d : ℝ) (q : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq_pos.ne'), htot_ratio]

/-- Frullani-Euler integral identity for the Euler-Mascheroni constant:
`int_0^1 (1 - exp(-u)) / u du - int_1^infty exp(-u) / u du = gamma`, proved from
`Real.hasDerivAt_Gamma_one` via integration by parts. -/
private lemma euler_mascheroni_exp_integral :
    (∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u) -
    (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u) = Real.eulerMascheroniConstant := by
  -- Use `tendsto_harmonic_sub_log` via `int_0^1 (1 - (1 - t)^n) / t dt = harmonic n`!
  have hharm : ∀ n : ℕ, 1 ≤ n →
      ∫ u in (0 : ℝ)..(n : ℝ), (1 - (1 - u / (n : ℝ)) ^ n) / u = (harmonic n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hgeom : ∀ u : ℝ, u ≠ 0 →
        (1 - (1 - u / (n : ℝ)) ^ n) / u =
          ((n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 - u / (n : ℝ)) ^ k := fun u hu => by
      have h1 := geom_sum_eq (x := 1 - u / (n : ℝ))
        (fun e => div_ne_zero hu hn_pos.ne' (by linarith)) n
      have h2 : (1 - u / (n : ℝ)) - 1 = -(u / (n : ℝ)) := by ring
      rw [h2] at h1
      have h3 : 1 - (1 - u / (n : ℝ)) ^ n =
          (u / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - u / (n : ℝ)) ^ k := by
        have hne : -(u / (n : ℝ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu hn_pos.ne')
        have h4 := (div_eq_iff hne).mp h1.symm
        linear_combination -h4
      rw [h3]; field_simp
    have hcongr : ∫ u in (0 : ℝ)..(n : ℝ), (1 - (1 - u / (n : ℝ)) ^ n) / u =
        ∫ u in (0 : ℝ)..(n : ℝ), ((n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 - u / (n : ℝ)) ^ k := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae0 : ∀ᵐ u : ℝ, u ∈ ({(0 : ℝ)}ᶜ : Set ℝ) :=
        MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume ({(0 : ℝ)}ᶜ)ᶜ = 0)
      filter_upwards [hae0] with u hu _
      exact hgeom u hu
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ =>
        Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterm : ∀ k ∈ Finset.range n,
        ∫ u in (0 : ℝ)..(n : ℝ), (1 - u / (n : ℝ)) ^ k = (n : ℝ) / ((k : ℝ) + 1) := fun k _ => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (n : ℝ))
        (f := fun u : ℝ => -(n : ℝ) * (1 - u / (n : ℝ)) ^ (k + 1) / ((k : ℝ) + 1))
        (f' := fun u : ℝ => (1 - u / (n : ℝ)) ^ k)
        (fun u _ => by
          have hd1 : HasDerivAt (fun t : ℝ => 1 - t / (n : ℝ)) (-((n : ℝ))⁻¹) u := by
            simpa [one_div] using ((hasDerivAt_id u).div_const (n : ℝ)).const_sub 1
          have hd2 := (hd1.pow (k + 1)).const_mul (-(n : ℝ)) |>.div_const ((k : ℝ) + 1)
          refine hd2.congr_deriv ?_
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hnn : (n : ℝ) ≠ 0 := hn_pos.ne'
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          field_simp [hk1, hnn])
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hftc, div_self hn_pos.ne', sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero,
        zero_div, zero_div, sub_zero, one_pow]; ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn_pos.ne', harmonic]
    push_cast; rfl
  -- Subtract `log n = int_1^n (1 / u) du` and take `n -> infty` by Dominated Convergence!
  have hdiff_n : ∀ n : ℕ, 2 ≤ n →
      (harmonic n : ℝ) - Real.log (n : ℝ) =
        (∫ u in Set.Ioc (0 : ℝ) 1, (1 - (1 - u / (n : ℝ)) ^ n) / u) -
        (∫ u in Set.Ioi (1 : ℝ), Set.indicator (Set.Ioc 1 (n : ℝ))
          (fun u => (1 - u / (n : ℝ)) ^ n / u) u) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hint_g : ∀ a b : ℝ, IntervalIntegrable
        (fun u : ℝ => (1 - (1 - u / (n : ℝ)) ^ n) / u) MeasureTheory.volume a b := fun a b => by
      have hc_p : Continuous (fun u : ℝ =>
          ((n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, (1 - u / (n : ℝ)) ^ k) := by fun_prop
      refine (hc_p.intervalIntegrable a b).congr_ae ?_
      have hae0 : ∀ᵐ u : ℝ, u ∈ ({(0 : ℝ)}ᶜ : Set ℝ) :=
        MeasureTheory.ae_iff.mpr (by simp : MeasureTheory.volume ({(0 : ℝ)}ᶜ)ᶜ = 0)
      filter_upwards [MeasureTheory.ae_restrict_of_ae hae0]
        with u hu
      have h1 := geom_sum_eq (x := 1 - u / (n : ℝ))
        (fun e => div_ne_zero (Set.mem_compl_singleton_iff.mp hu) hn_pos.ne' (by linarith)) n
      have hne : -(u / (n : ℝ)) ≠ 0 :=
        neg_ne_zero.mpr (div_ne_zero (Set.mem_compl_singleton_iff.mp hu) hn_pos.ne')
      have h3 : 1 - (1 - u / (n : ℝ)) ^ n =
          (u / (n : ℝ)) * ∑ k ∈ Finset.range n, (1 - u / (n : ℝ)) ^ k := by
        rw [show (1 - u / (n : ℝ)) - 1 = -(u / (n : ℝ)) by ring] at h1
        have h4 := (div_eq_iff hne).mp h1.symm
        linear_combination -h4
      have hu0 : u ≠ 0 := Set.mem_compl_singleton_iff.mp hu
      rw [h3]; field_simp
    rw [← hharm n (by omega),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_g 0 1) (hint_g 1 n),
      intervalIntegral.integral_of_le zero_le_one]
    have hlog : Real.log (n : ℝ) = ∫ u in (1 : ℝ)..(n : ℝ), u⁻¹ := by
      rw [integral_inv_of_pos zero_lt_one hn_pos, div_one]
    have h2 : (∫ u in (1 : ℝ)..(n : ℝ), (1 - (1 - u / (n : ℝ)) ^ n) / u) - Real.log (n : ℝ) =
        -(∫ u in Set.Ioc 1 (n : ℝ), (1 - u / (n : ℝ)) ^ n / u) := by
      have hi_inv : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume 1 (n : ℝ) :=
        (ContinuousOn.inv₀ continuousOn_id fun u hu => by
          rw [Set.uIcc_of_le hn1] at hu
          exact (lt_of_lt_of_le zero_lt_one hu.1).ne').intervalIntegrable
      rw [hlog, ← intervalIntegral.integral_sub (hint_g 1 n) hi_inv,
        intervalIntegral.integral_of_le hn1, ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : u ≠ 0 := by linarith [hu.1]
      field_simp; ring
    have hind_eq : ∫ u in Set.Ioi (1 : ℝ), Set.indicator (Set.Ioc 1 (n : ℝ))
        (fun u => (1 - u / (n : ℝ)) ^ n / u) u =
        ∫ u in Set.Ioc 1 (n : ℝ), (1 - u / (n : ℝ)) ^ n / u := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        Set.Ioc_inter_Ioi, sup_eq_left.mpr le_rfl]
    rw [hind_eq]; linarith
  -- Pass to the limit `n -> infty` in both integrals by Dominated Convergence.
  have hpow_lim : ∀ u : ℝ, Filter.Tendsto (fun n : ℕ => (1 - u / (n : ℝ)) ^ n)
      Filter.atTop (nhds (Real.exp (-u))) := fun u => by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hd : HasDerivAt (fun t : ℝ => Real.log (1 - u * t)) (-u) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - u * t) (-u) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul u).const_sub 1
        have hc := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - u * 0 ≠ 0)).comp 0 h1
        exact hc.congr_deriv (by simp)
      have hinv0 : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
          (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
              exact inv_ne_zero hx.ne')
      have hsl := hd.tendsto_slope_zero.comp hinv0
      have hlog : Filter.Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - u / (n : ℝ)))
          Filter.atTop (nhds (-u)) := by
        refine (hsl.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [Function.comp, smul_eq_mul, div_eq_mul_inv]
      refine ((Real.continuous_exp.tendsto (-u)).comp hlog).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop ⌊|u|⌋₊] with n hn
      dsimp [Function.comp]
      have hgt : |u| < (n : ℝ) := (Nat.lt_floor_add_one |u|).trans_le (by exact_mod_cast hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (abs_nonneg u) hgt
      have hpos : 0 < 1 - u / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]; exact (le_abs_self u).trans_lt hgt
      rw [Real.exp_nat_mul, Real.exp_log hpos]
  have hpow_le : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) →
      0 ≤ (1 - u / (n : ℝ)) ^ n ∧ (1 - u / (n : ℝ)) ^ n ≤ Real.exp (-u) := by
    intro n hn u hu0 hun
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hbase : 0 ≤ 1 - u / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; exact hun
    refine ⟨pow_nonneg hbase n, ?_⟩
    calc (1 - u / (n : ℝ)) ^ n ≤ (Real.exp (-(u / (n : ℝ)))) ^ n :=
          pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (-(u / (n : ℝ)))]) n
      _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hlim1 : Filter.Tendsto
      (fun n : ℕ => ∫ u in Set.Ioc (0 : ℝ) 1, (1 - (1 - u / (n : ℝ)) ^ n) / u)
      Filter.atTop (nhds (∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Filter.eventually_atTop.mpr ⟨1, fun n _ => by
        have hc : ContinuousOn (fun u : ℝ => (1 - (1 - u / (n : ℝ)) ^ n) / u) (Set.Ioc 0 1) :=
          ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => hu.1.ne'
        exact hc.aestronglyMeasurable measurableSet_Ioc⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hbase : 0 ≤ 1 - u / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (hu.2.trans hn1))
        -- Bernoulli's inequality: `(1 - u / n)^n >= 1 - u`, so `0 <= (1 - (1 - u/n)^n) / u <= 1`!
        have hbern : 1 - u ≤ (1 - u / (n : ℝ)) ^ n := by
          have hge_m2 : (-2 : ℝ) ≤ -(u / (n : ℝ)) := by linarith [hbase]
          have hbi := one_add_mul_le_pow hge_m2 n
          have heq1 : 1 + (n : ℝ) * -(u / (n : ℝ)) = 1 - u := by field_simp; ring
          have heq2 : 1 + -(u / (n : ℝ)) = 1 - u / (n : ℝ) := by ring
          rwa [heq1, heq2] at hbi
        have hhi1 : (1 - u / (n : ℝ)) ^ n ≤ 1 :=
          pow_le_one₀ hbase (sub_le_self 1 (div_nonneg hu.1.le hn_pos.le))
        rw [Real.norm_of_nonneg (div_nonneg (by linarith) hu.1.le), div_le_one hu.1]
        linarith⟩)
      (by simp)
      (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          exact ((tendsto_const_nhds.sub (hpow_lim u)).div_const u))
  have hlim2 : Filter.Tendsto
      (fun n : ℕ => ∫ u in Set.Ioi (1 : ℝ), Set.indicator (Set.Ioc 1 (n : ℝ))
        (fun u => (1 - u / (n : ℝ)) ^ n / u) u)
      Filter.atTop (nhds (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => Real.exp (-u))
      (Filter.eventually_atTop.mpr ⟨2, fun n _ => by
        have hc : ContinuousOn (fun u : ℝ => (1 - u / (n : ℝ)) ^ n / u) (Set.Ioi 1) :=
          ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => by linarith [hu.out]
        exact (hc.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioc⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun n hn => by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        by_cases hm : u ∈ Set.Ioc 1 (n : ℝ)
        · rw [Set.indicator_of_mem hm]
          have hb := hpow_le n (by omega) u (by linarith [hm.1]) hm.2
          rw [Real.norm_of_nonneg (div_nonneg hb.1 (by linarith [hm.1]))]
          exact (div_le_self (Real.exp_pos _).le (by linarith [hm.1])).trans'
            (div_le_div_of_nonneg_right hb.2 (by linarith [hm.1]))
        · rw [Set.indicator_of_notMem hm, norm_zero]; exact (Real.exp_pos _).le⟩)
      (by
        have hi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-1 * u)) (Set.Ioi 1) :=
          integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1
        exact hi.congr_fun (fun u _ => by dsimp only; rw [neg_one_mul]) measurableSet_Ioi)
      (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
          refine ((hpow_lim u).div_const u).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (⌊u⌋₊ + 1)] with n hn
          have hun : u ≤ (n : ℝ) := (Nat.lt_floor_add_one u).le.trans (by exact_mod_cast hn)
          exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu, hun⟩) _).symm)
  have hsub := (hlim1.sub hlim2).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn; exact (hdiff_n n hn).symm)
  exact tendsto_nhds_unique hsub Real.tendsto_harmonic_sub_log

/-- Abel summation converting `theta t ~ t` into the prime-sum limits needed for Mertens' third
theorem: with `s(x) = 1 + 1 / log x`,
`(sum_{p <= x} (1 - p^{-1/log x}) / p) - (sum_{p > x} p^{-s(x)}) -> gamma`. -/
private lemma mertens_third_theorem_aux :
    Filter.Tendsto
      (fun x : ℝ => Real.log x *
        ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have htheta := analytic_prime_number_theorem.2.1
  -- Exact identity for `s > 1`:
  -- `sum_p (-log(1 - p^{-s})) = log((riemannZeta s).re)` and `(s - 1) * (riemannZeta s).re -> 1`.
  have hzeta_log : Filter.Tendsto
      (fun L : ℝ => Real.log ((riemannZeta ((1 + L⁻¹ : ℝ) : ℂ)).re) - Real.log L)
      Filter.atTop (nhds 0) := by
    have hmap : Filter.Tendsto (fun L : ℝ => ((1 + L⁻¹ : ℝ) : ℂ)) Filter.atTop
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Filter.Tendsto (fun L : ℝ => 1 + L⁻¹) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
        exact Complex.ofReal_one ▸ (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
      · filter_upwards [Filter.eventually_gt_atTop 0] with L hL
        simp only [Set.mem_compl_singleton_iff]
        intro e; have := congrArg Complex.re e; simp at this; linarith [inv_pos.mpr hL]
    have hprodC := riemannZeta_residue_one.comp hmap
    have hprod : Filter.Tendsto (fun L : ℝ => L⁻¹ * (riemannZeta ((1 + L⁻¹ : ℝ) : ℂ)).re)
        Filter.atTop (nhds 1) := by
      refine ((Complex.continuous_re.tendsto 1).comp hprodC).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with L _
      dsimp [Function.comp]
      have : (((1 + L⁻¹ : ℝ) : ℂ) - 1) = ((L⁻¹ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hprod)
    rw [Real.log_one] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    dsimp [Function.comp]
    have hz_pos : 0 < (riemannZeta ((1 + L⁻¹ : ℝ) : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (by linarith [inv_pos.mpr hL])
    rw [Real.log_mul (inv_ne_zero hL.ne') hz_pos.ne', Real.log_inv]; ring
  -- Split `log zeta(s)` into `sum_p p^{-s}` plus the convergent prime-power remainder `R(s)`.
  let rTerm (s : ℝ) (p : ℕ) : ℝ :=
    if p.Prime then -Real.log (1 - (p : ℝ) ^ (-s)) - (p : ℝ) ^ (-s) else 0
  have hrTerm_bound : ∀ s : ℝ, 1 ≤ s → ∀ p : ℕ,
      0 ≤ rTerm s p ∧ rTerm s p ≤ ((p : ℝ) ^ 2)⁻¹ := by
    intro s hs p; dsimp [rTerm]; split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      set u : ℝ := (p : ℝ) ^ (-s)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by linarith) _
      have hu_le_inv : u ≤ (p : ℝ)⁻¹ := by
        calc (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      have hu_half : u ≤ 1 / 2 := hu_le_inv.trans (by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
      have hnn : 0 ≤ -Real.log (1 - u) - u := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
        linarith
      -- For `0 < u <= 1/2`: `-log(1 - u) - u <= u^2` because `log(1 - u) >= -u - u^2`, i.e.
      have hhi : -Real.log (1 - u) - u ≤ u ^ 2 := by
        have h1 : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
          simpa [Finset.sum_range_succ, Nat.factorial] using
            Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u + u ^ 2) 3
        have h2 : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
          have hpos_f : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by
            have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_pos, hu_half]
            have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith [hu_pos, hu_half, hu2]
            linarith
          have he : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) =
              1 + u ^ 2 * (1 - u - u ^ 2 - u ^ 3) / 2 := by ring
          rw [he]; nlinarith [sq_nonneg u, hpos_f]
        have h3 : Real.exp (-u - u ^ 2) ≤ 1 - u := by
          rw [show -u - u ^ 2 = -(u + u ^ 2) by ring, Real.exp_neg]
          exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
            (h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith)))
        have := Real.log_le_log (Real.exp_pos _) h3
        rw [Real.log_exp] at this; linarith
      refine ⟨hnn, hhi.trans ?_⟩
      calc u ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le_inv 2
        _ = ((p : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
    · exact ⟨le_rfl, by positivity⟩
  have hsum_inv_sq : Summable (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹) := by
    simp [Real.summable_nat_pow_inv.mpr one_lt_two]
  have hsum_r : ∀ s : ℝ, 1 ≤ s → Summable (rTerm s) := fun s hs =>
    Summable.of_nonneg_of_le (fun p => (hrTerm_bound s hs p).1)
      (fun p => (hrTerm_bound s hs p).2) hsum_inv_sq
  have hsum_ps : ∀ s : ℝ, 1 < s → Summable (fun p : ℕ => if p.Prime then (p : ℝ) ^ (-s) else 0) :=
    fun s hs => Summable.of_nonneg_of_le
      (fun p => by
        split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg p) _
        · exact le_rfl)
      (fun p => by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
      ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)))
  have hlog_zeta_split : ∀ s : ℝ, 1 < s →
      Real.log ((riemannZeta (s : ℂ)).re) =
        (∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-s) else 0) + ∑' p : ℕ, rTerm s p := by
    intro s hs
    have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
    have hsum_log :
        Summable (fun p : ℕ => if p.Prime then -Real.log (1 - (p : ℝ) ^ (-s)) else 0) := by
      refine ((hsum_ps s hs).add (hsum_r s hs.le)).congr fun p => ?_
      by_cases hp : p.Prime
      · simp only [rTerm, if_pos hp]; ring1
      · simp only [rTerm, if_neg hp]; ring1
    have hexpR : Real.exp (∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-s)) else 0) =
        (riemannZeta (s : ℂ)).re := by
      have hC : ((∑' p : ℕ, if p.Prime then -Real.log (1 - (p : ℝ) ^ (-s)) else 0 : ℝ) : ℂ) =
          ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) := by
        rw [Complex.ofReal_tsum]
        have hind_eq :
            (fun p : ℕ => ((if p.Prime then -Real.log (1 - (p : ℝ) ^ (-s)) else 0 : ℝ) : ℂ)) =
            Set.indicator {p : ℕ | p.Prime}
              (fun p : ℕ => ((-Real.log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ)) := by
          let gC : ℕ → ℂ := fun q => ((-Real.log (1 - (q : ℝ) ^ (-s)) : ℝ) : ℂ)
          ext p; by_cases hp : p.Prime
          · rw [if_pos hp]
            exact (Set.indicator_of_mem (s := {q : ℕ | q.Prime}) hp gC).symm
          · rw [if_neg hp, Complex.ofReal_zero]
            exact (Set.indicator_of_notMem (s := {q : ℕ | q.Prime}) hp gC).symm
        rw [hind_eq, ← tsum_subtype (s := {p : ℕ | p.Prime})
          (f := fun p : ℕ => ((-Real.log (1 - (p : ℝ) ^ (-s)) : ℝ) : ℂ))]
        refine tsum_congr fun ⟨p, hp⟩ => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hlt1 : (p : ℝ) ^ (-s) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        have hcp : (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow (Nat.cast_nonneg p)]
        rw [hcp, show (1 : ℂ) - (((p : ℝ) ^ (-s) : ℝ) : ℂ) =
          (((1 - (p : ℝ) ^ (-s) : ℝ) : ℂ)) by push_cast; ring,
          ← Complex.ofReal_log (by linarith), Complex.ofReal_neg]
      have h1 := congrArg Complex.re hep
      rw [← hC, ← Complex.ofReal_exp, Complex.ofReal_re] at h1
      exact h1
    rw [← hexpR, Real.log_exp, ← (hsum_ps s hs).tsum_add (hsum_r s hs.le)]
    refine tsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp only [rTerm, if_pos hp]; ring1
    · simp only [rTerm, if_neg hp]; ring1
  have hr_cont : Filter.Tendsto (fun L : ℝ => ∑' p : ℕ, rTerm (1 + L⁻¹) p)
      Filter.atTop (nhds (∑' p : ℕ, rTerm 1 p)) := by
    have hpt : ∀ p : ℕ, Filter.Tendsto (fun L : ℝ => rTerm (1 + L⁻¹) p)
        Filter.atTop (nhds (rTerm 1 p)) := fun p => by
      dsimp [rTerm]; split_ifs with hp
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hexp_t : Filter.Tendsto (fun L : ℝ => -(1 + L⁻¹))
            Filter.atTop (nhds (-1 : ℝ)) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).neg
        have hu : Filter.Tendsto (fun L : ℝ => (p : ℝ) ^ (-(1 + L⁻¹)))
            Filter.atTop (nhds ((p : ℝ) ^ (-1 : ℝ))) :=
          (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hp_pos.ne')).tendsto.comp
            hexp_t
        have hlt1 : (1 : ℝ) - (p : ℝ) ^ (-1 : ℝ) ≠ 0 := by
          rw [Real.rpow_neg_one]
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ hp_pos (by norm_num)]; linarith
          linarith
        exact (((Real.continuousAt_log hlt1).tendsto.comp
          (tendsto_const_nhds.sub hu)).neg).sub hu
      · exact tendsto_const_nhds
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have htail_lim := hsum_inv_sq.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp htail_lim (ε / 3) (by linarith))
    have htail_bd : (∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) -
        ∑ p ∈ Finset.range N, ((p : ℝ) ^ 2)⁻¹ < ε / 3 := by
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
        (hsum_inv_sq.sum_le_tsum (Finset.range N) fun _ _ => by positivity)), neg_sub] at hd
      exact hd
    have hfin : Filter.Tendsto (fun L : ℝ => ∑ p ∈ Finset.range N, rTerm (1 + L⁻¹) p)
        Filter.atTop (nhds (∑ p ∈ Finset.range N, rTerm 1 p)) :=
      tendsto_finsetSum _ fun p _ => hpt p
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp hfin (ε / 3) (by linarith)] with L hL hfd
    have hs1 : 1 ≤ 1 + L⁻¹ := by linarith [inv_pos.mpr hL]
    have ht_le : ∀ s : ℝ, 1 ≤ s →
        |(∑' p : ℕ, rTerm s p) - ∑ p ∈ Finset.range N, rTerm s p| ≤
          (∑' p : ℕ, ((p : ℝ) ^ 2)⁻¹) - ∑ p ∈ Finset.range N, ((p : ℝ) ^ 2)⁻¹ := by
      intro s hs
      rw [← (hsum_r s hs).sum_add_tsum_nat_add N, add_sub_cancel_left,
        ← hsum_inv_sq.sum_add_tsum_nat_add N, add_sub_cancel_left,
        abs_of_nonneg (tsum_nonneg fun k => (hrTerm_bound s hs (k + N)).1)]
      exact ((hsum_r s hs).comp_injective (add_left_injective N)).tsum_le_tsum
        (fun k => (hrTerm_bound s hs (k + N)).2)
        (hsum_inv_sq.comp_injective (add_left_injective N))
    rw [Real.dist_eq] at hfd ⊢
    have b1 := ht_le (1 + L⁻¹) hs1
    have b2 := ht_le 1 le_rfl
    have htri : |(∑' p : ℕ, rTerm (1 + L⁻¹) p) - ∑' p : ℕ, rTerm 1 p| ≤
        |(∑' p : ℕ, rTerm (1 + L⁻¹) p) - ∑ p ∈ Finset.range N, rTerm (1 + L⁻¹) p| +
        |(∑ p ∈ Finset.range N, rTerm (1 + L⁻¹) p) - ∑ p ∈ Finset.range N, rTerm 1 p| +
        |(∑' p : ℕ, rTerm 1 p) - ∑ p ∈ Finset.range N, rTerm 1 p| := by
      have e : (∑' p : ℕ, rTerm (1 + L⁻¹) p) - ∑' p : ℕ, rTerm 1 p =
          ((∑' p : ℕ, rTerm (1 + L⁻¹) p) - ∑ p ∈ Finset.range N, rTerm (1 + L⁻¹) p) +
          ((∑ p ∈ Finset.range N, rTerm (1 + L⁻¹) p) - ∑ p ∈ Finset.range N, rTerm 1 p) -
          ((∑' p : ℕ, rTerm 1 p) - ∑ p ∈ Finset.range N, rTerm 1 p) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hr_tail : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Finset.Icc 1 ⌊x⌋₊, rTerm 1 p) - ∑' p : ℕ, rTerm 1 p)
      Filter.atTop (nhds 0) := by
    have hpart : Filter.Tendsto (fun N : ℕ => ∑ p ∈ Finset.range N, rTerm 1 p)
        Filter.atTop (nhds (∑' p : ℕ, rTerm 1 p)) :=
      (hsum_r 1 le_rfl).hasSum.tendsto_sum_nat
    have hcomp : Filter.Tendsto (fun x : ℝ => ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, rTerm 1 p)
        Filter.atTop (nhds (∑' p : ℕ, rTerm 1 p)) := by
      refine (hpart.comp ((Filter.tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with x _
      dsimp [Function.comp]
      have h0 : rTerm 1 0 = 0 := by simp [rTerm, Nat.not_prime_zero]
      rw [Finset.range_eq_Ico, show Finset.Ico 0 (⌊x⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊x⌋₊) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), h0, zero_add]
    simpa only [sub_self] using hcomp.sub (tendsto_const_nhds (x := ∑' p : ℕ, rTerm 1 p))
  -- Clean self-contained Abel summation with explicit `1 / L` remainder!
  have hprime_diff : Filter.Tendsto
      (fun x : ℝ =>
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (1 - (p : ℝ) ^ (-(Real.log x)⁻¹)) / (p : ℝ)) -
        (∑' p : ℕ, if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + (Real.log x)⁻¹)) else 0))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    let k₁ (L u : ℝ) : ℝ := (1 - Real.exp (-u)) / u +
      (1 - Real.exp (-u) - u * Real.exp (-u)) / (L * u ^ 2)
    let k₂ (L u : ℝ) : ℝ := Real.exp (-u) / u + (1 + u) * Real.exp (-u) / (L * u ^ 2)
    have hk₁_nn : ∀ L u : ℝ, 0 < L → 0 < u → 0 ≤ k₁ L u ∧
        k₁ L u ≤ 1 + 1 / L := fun L u hL hu => by
      have h1 : 0 ≤ 1 - Real.exp (-u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have h2 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have h3 : 0 ≤ 1 - Real.exp (-u) - u * Real.exp (-u) := by
        have : (1 + u) * Real.exp (-u) ≤ 1 := by
          calc (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      have h4 : 1 - Real.exp (-u) - u * Real.exp (-u) ≤ u ^ 2 := by
        -- From `1 - u <= exp(-u)` we get `(1 - u) * (1 + u) = 1 - u^2 <= exp(-u) * (1 + u)`.
        by_cases hu1 : u ≤ 1
        · have : (1 - u) * (1 + u) ≤ Real.exp (-u) * (1 + u) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)]) (by linarith)
          linarith [show (1 - u) * (1 + u) = 1 - u ^ 2 by ring]
        · have : 0 ≤ Real.exp (-u) * (1 + u) := by positivity
          nlinarith
      dsimp [k₁]
      refine ⟨add_nonneg (div_nonneg h1 hu.le) (div_nonneg h3 (by positivity)),
        add_le_add ((div_le_one hu).mpr h2) ?_⟩
      rw [div_le_div_iff₀ (by positivity) hL]; nlinarith
    have hk₂_nn : ∀ L u : ℝ, 1 ≤ L → 1 ≤ u → 0 ≤ k₂ L u ∧
        k₂ L u ≤ 3 * Real.exp (-u) := fun L u hL hu => by
      dsimp [k₂]
      refine ⟨by positivity, ?_⟩
      have t1 : Real.exp (-u) / u ≤ Real.exp (-u) := div_le_self (Real.exp_pos _).le hu
      have t2 : (1 + u) * Real.exp (-u) / (L * u ^ 2) ≤ 2 * Real.exp (-u) := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 + u ≤ 2 * (L * u ^ 2) := by nlinarith
        exact (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans_eq (by ring)
      linarith
    -- Exact identity for all `x >= 3` via Fubini / Tonelli on `Ioc 0 1` and `Ioi 1`!
    have hident1 : ∀ x : ℝ, 3 ≤ x →
        let L := Real.log x
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-L⁻¹)) / (p : ℝ) =
          (Chebyshev.theta x / x) * ((1 - Real.exp (-1)) / L) +
          ∫ u in Set.Ioc (0 : ℝ) 1,
            (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₁ L u := by
      intro x hx3 L
      have hL : 0 < L := Real.log_pos (by linarith)
      have hx_pos : 0 < x := by linarith
      have hexpL : Real.exp L = x := Real.exp_log hx_pos
      set P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
      have hterm : ∀ p ∈ P, (1 - (p : ℝ) ^ (-L⁻¹)) / (p : ℝ) =
          Real.log (p : ℝ) * ((1 - Real.exp (-1)) / (x * L)) +
          ∫ u in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Icc (Real.log (p : ℝ) / L) 1)
              (fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u) u := by
        intro p hp
        have hpr := (Finset.mem_filter.mp hp).2
        have hpx : (p : ℝ) ≤ x :=
          (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        set up : ℝ := Real.log (p : ℝ) / L
        have hup_pos : 0 < up := div_pos (Real.log_pos (by linarith)) hL
        have hup_le1 : up ≤ 1 := (div_le_one hL).mpr (Real.log_le_log (by linarith) hpx)
        let H₁ (u : ℝ) : ℝ := Real.exp (-L * u) * (1 - Real.exp (-u)) / (L * u)
        have hderiv : ∀ u ∈ Set.uIcc up 1, HasDerivAt H₁ (-(Real.exp (-L * u) * k₁ L u)) u := by
          intro u hu; rw [Set.uIcc_of_le hup_le1] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hup_pos hu.1
          have d1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (-L * Real.exp (-L * u)) u :=
            ((Real.hasDerivAt_exp (-L * u)).comp u
              (((hasDerivAt_id u).const_mul (-L)).congr_deriv (mul_one _))).congr_deriv
              (mul_comm _ _)
          have d2 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u :=
            (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).const_sub 1).congr_deriv
              (by ring)
          have d3 : HasDerivAt (fun t : ℝ => L * t) L u :=
            ((hasDerivAt_id u).const_mul L).congr_deriv (mul_one _)
          refine ((d1.mul d2).div d3 (mul_ne_zero hL.ne' hu_pos.ne')).congr_deriv ?_
          dsimp [k₁]; have := hL.ne'; have := hu_pos.ne'
          field_simp; ring
        have hint : IntervalIntegrable (fun u => -(Real.exp (-L * u) * k₁ L u))
            MeasureTheory.volume up 1 :=
          (ContinuousOn.neg (ContinuousOn.mul (by fun_prop) (ContinuousOn.add
            (ContinuousOn.div (by fun_prop) continuousOn_id fun u (hu : u ∈ Set.uIcc up 1) => by
              rw [Set.uIcc_of_le hup_le1] at hu; exact (lt_of_lt_of_le hup_pos hu.1).ne')
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun u (hu : u ∈ Set.uIcc up 1) => by
              rw [Set.uIcc_of_le hup_le1] at hu
              exact mul_ne_zero hL.ne' (pow_ne_zero 2
                (lt_of_lt_of_le hup_pos hu.1).ne'))))).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hup_le1] at hftc
        have hind_eq : ∫ u in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Icc up 1)
            (fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u) u =
            Real.log (p : ℝ) * ∫ u in Set.Ioc up 1, Real.exp (-L * u) * k₁ L u := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc,
            MeasureTheory.Measure.restrict_restrict measurableSet_Icc,
            show Set.Icc up 1 ∩ Set.Ioc 0 1 = Set.Icc up 1 from
              Set.inter_eq_left.mpr fun u hu => ⟨lt_of_lt_of_le hup_pos hu.1, hu.2⟩,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
          simp_rw [mul_assoc]
          exact MeasureTheory.integral_const_mul _ _
        have hHup : Real.log (p : ℝ) * H₁ up = (1 - (p : ℝ) ^ (-L⁻¹)) / (p : ℝ) := by
          dsimp [H₁, up]
          have h1 : L * (Real.log (p : ℝ) / L) = Real.log (p : ℝ) := mul_div_cancel₀ _ hL.ne'
          have h2 : -L * (Real.log (p : ℝ) / L) = -Real.log (p : ℝ) := by linarith
          have h3 : Real.exp (-Real.log (p : ℝ)) = ((p : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith)]
          have h4 : Real.exp (-(Real.log (p : ℝ) / L)) = (p : ℝ) ^ (-L⁻¹) := by
            rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
          have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
          rw [h1, h2, h3, h4]; field_simp
        have hH1 : H₁ 1 = (1 - Real.exp (-1)) / (x * L) := by
          dsimp [H₁]; rw [mul_one, mul_one, Real.exp_neg, hexpL]; field_simp
        rw [hind_eq, ← hHup, ← hH1]
        have : H₁ up = H₁ 1 + ∫ u in Set.Ioc up 1, Real.exp (-L * u) * k₁ L u := by linarith
        rw [this, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hth_x : ∑ p ∈ P, Real.log (p : ℝ) = Chebyshev.theta x := by
        rw [Chebyshev.theta]; congr 1
      rw [hth_x, show Chebyshev.theta x * ((1 - Real.exp (-1)) / (x * L)) =
        Chebyshev.theta x / x * ((1 - Real.exp (-1)) / L) by ring]
      congr 1
      rw [← MeasureTheory.integral_finsetSum P fun p hp => by
        have hc1 : ContinuousOn (fun u : ℝ => Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u)
            (Set.Ioc 0 1) :=
          ContinuousOn.mul (by fun_prop) (ContinuousOn.add
            (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => hu.1.ne')
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
              mul_ne_zero hL.ne' (pow_ne_zero 2 hu.1.ne')))
        refine MeasureTheory.Integrable.mono'
          (MeasureTheory.integrable_const (|Real.log (p : ℝ)| * (1 + 1 / L)))
          ((hc1.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Icc) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        by_cases hm : u ∈ Set.Icc (Real.log (p : ℝ) / L) 1
        · rw [Set.indicator_of_mem hm, norm_mul, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (hk₁_nn L u hL hu.1).1]
          have he1 : Real.exp (-L * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hu.1, hL])
          calc |Real.log (p : ℝ)| * Real.exp (-L * u) * k₁ L u
              ≤ |Real.log (p : ℝ)| * 1 * (1 + 1 / L) :=
                mul_le_mul (mul_le_mul_of_nonneg_left he1 (abs_nonneg _))
                  (hk₁_nn L u hL hu.1).2 (hk₁_nn L u hL hu.1).1
                  (mul_nonneg (abs_nonneg _) zero_le_one)
            _ = |Real.log (p : ℝ)| * (1 + 1 / L) := by ring
        · rw [Set.indicator_of_notMem hm, norm_zero]; positivity]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hth_u : ∑ p ∈ P, Set.indicator (Set.Icc (Real.log (p : ℝ) / L) 1)
          (fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u) u =
          (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₁ L u := by
        have hiff : ∀ p ∈ P, u ∈ Set.Icc (Real.log (p : ℝ) / L) 1 ↔
            p ≤ ⌊Real.exp (L * u)⌋₊ := fun p hp => by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          rw [Set.mem_Icc, and_iff_left hu.2, div_le_iff₀ hL, mul_comm u L,
            Nat.le_floor_iff (Real.exp_pos _).le, ← Real.log_le_iff_le_exp hp_pos]
        calc ∑ p ∈ P, Set.indicator (Set.Icc (Real.log (p : ℝ) / L) 1)
                (fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u) u
            = ∑ p ∈ P, if p ≤ ⌊Real.exp (L * u)⌋₊ then
                Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u else 0 :=
              Finset.sum_congr rfl fun p hp => by
                by_cases h : p ≤ ⌊Real.exp (L * u)⌋₊
                · rw [if_pos h]; exact Set.indicator_of_mem ((hiff p hp).mpr h) _
                · rw [if_neg h]; exact Set.indicator_of_notMem (fun hm => h ((hiff p hp).mp hm)) _
          _ = ∑ p ∈ P.filter (fun p => p ≤ ⌊Real.exp (L * u)⌋₊),
                Real.log (p : ℝ) * Real.exp (-L * u) * k₁ L u := (Finset.sum_filter _ _).symm
          _ = (∑ p ∈ (Finset.Ioc 0 ⌊Real.exp (L * u)⌋₊).filter Nat.Prime, Real.log (p : ℝ)) *
                Real.exp (-L * u) * k₁ L u := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext p
              simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              have hle : ⌊Real.exp (L * u)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono
                (hexpL ▸ Real.exp_le_exp.mpr (by nlinarith [hu.2, hL]))
              exact ⟨fun ⟨⟨⟨h1, _⟩, hp⟩, h2⟩ => ⟨⟨by omega, h2⟩, hp⟩,
                fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨⟨by omega, h2.trans hle⟩, hp⟩, h2⟩⟩
          _ = _ := by rw [← Chebyshev.theta, mul_assoc]
      exact hth_u
    have hident2 : ∀ x : ℝ, 3 ≤ x →
        let L := Real.log x
        (∑' p : ℕ, if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) =
          -(Chebyshev.theta x / x) * (Real.exp (-1) / L) +
          ∫ u in Set.Ioi (1 : ℝ),
            (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u := by
      intro x hx3 L
      have hL1 : 1 ≤ L := by
        have : Real.exp 1 ≤ x := Real.exp_one_lt_d9.le.trans (by linarith)
        exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) this
      have hL : 0 < L := by linarith
      have hx_pos : 0 < x := by linarith
      have hexpL : Real.exp L = x := Real.exp_log hx_pos
      let H₂ (u : ℝ) : ℝ := Real.exp (-L * u) * Real.exp (-u) / (L * u)
      have hftc2 : ∀ a : ℝ, 1 ≤ a →
          H₂ a = ∫ u in Set.Ioi a, Real.exp (-L * u) * k₂ L u := fun a ha => by
        have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
          (f := fun u => -H₂ u) (f' := fun u => Real.exp (-L * u) * k₂ L u)
          (fun u hu => by
            have hu1 : 1 ≤ u := ha.trans hu.out
            have d1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (-L * Real.exp (-L * u)) u :=
              ((Real.hasDerivAt_exp (-L * u)).comp u
                (((hasDerivAt_id u).const_mul (-L)).congr_deriv (mul_one _))).congr_deriv
                (mul_comm _ _)
            have d2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u :=
              ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv (by ring)
            have d3 : HasDerivAt (fun t : ℝ => L * t) L u :=
              ((hasDerivAt_id u).const_mul L).congr_deriv (mul_one _)
            refine (((d1.mul d2).div d3 (by positivity)).neg).congr_deriv ?_
            dsimp [k₂]; have := hL.ne'; have : u ≠ 0 := by linarith
            field_simp; ring)
          (MeasureTheory.Integrable.mono'
            ((integrableOn_exp_mul_Ioi (show -(L + 1) < 0 by linarith) a).const_mul 3)
            (by
              have hc2 : ContinuousOn (fun u : ℝ => Real.exp (-L * u) * k₂ L u) (Set.Ioi a) :=
                ContinuousOn.mul (by fun_prop) (ContinuousOn.add
                  (ContinuousOn.div (by fun_prop) continuousOn_id
                    fun u hu => by linarith [hu.out, ha])
                  (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
                    mul_ne_zero hL.ne' (pow_ne_zero 2 (by linarith [hu.out, ha]))))
              exact hc2.aestronglyMeasurable measurableSet_Ioi)
            (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
                have hu1 : 1 ≤ u := ha.trans hu.out.le
                rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hk₂_nn L u hL1 hu1).1)]
                calc Real.exp (-L * u) * k₂ L u
                    ≤ Real.exp (-L * u) * (3 * Real.exp (-u)) :=
                      mul_le_mul_of_nonneg_left (hk₂_nn L u hL1 hu1).2 (Real.exp_pos _).le
                  _ = 3 * Real.exp (-(L + 1) * u) := by
                      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring))
          (by
            refine squeeze_zero_norm' ?_
              (Real.tendsto_exp_atBot.comp
                (Filter.Tendsto.const_mul_atTop_of_neg (show -L < 0 by linarith) Filter.tendsto_id))
            filter_upwards [Filter.eventually_ge_atTop 1] with u hu
            dsimp [H₂]; rw [abs_neg, abs_of_nonneg (by positivity)]
            have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : 1 ≤ L * u := one_le_mul_of_one_le_of_one_le hL1 hu
            exact (div_le_self (by positivity) h2).trans
              (mul_le_of_le_one_right (by positivity) h1))
        rw [h, zero_sub, neg_neg]
      -- Apply Tonelli (`lintegral_tsum`) to all primes `p`:
      -- Sum over all primes `p` via dominated convergence on `Ioi 1`.
      let g_p (p : ℕ) (u : ℝ) : ℝ :=
        if p.Prime then
          Set.indicator (Set.Ici (max 1 (Real.log (p : ℝ) / L)))
            (fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₂ L u) u
        else 0
      have hgp_nn : ∀ p u, 0 ≤ g_p p u := fun p u => by
        dsimp [g_p]; split_ifs with hp
        · by_cases hm : u ∈ Set.Ici (max 1 (Real.log (p : ℝ) / L))
          · rw [Set.indicator_of_mem hm]
            exact mul_nonneg (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
              (Real.exp_pos _).le) (hk₂_nn L u hL1 ((le_max_left _ _).trans hm)).1
          · rw [Set.indicator_of_notMem hm]
        · exact le_rfl
      have hgp_int : ∀ p : ℕ, ∫ u in Set.Ioi (1 : ℝ), g_p p u =
          if p.Prime then
            if p ≤ ⌊x⌋₊ then Real.log (p : ℝ) * (Real.exp (-1) / (x * L))
            else (p : ℝ) ^ (-(1 + L⁻¹))
          else 0 := fun p => by
        by_cases hp : p.Prime
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          set a := max (1 : ℝ) (Real.log (p : ℝ) / L)
          have ha1 : 1 ≤ a := le_max_left _ _
          have hint_eq : ∫ u in Set.Ioi (1 : ℝ), g_p p u = Real.log (p : ℝ) * H₂ a := by
            rw [hftc2 a ha1]
            simp only [g_p, if_pos hp]
            rw [MeasureTheory.integral_indicator measurableSet_Ici,
              MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
            have hset : Set.Ici a ∩ Set.Ioi 1 = if a = 1 then Set.Ioi 1 else Set.Ici a := by
              split_ifs with he
              · rw [he]; ext u; simp [lt_iff_le_and_ne, eq_comm]
              · have hgt : 1 < a := lt_of_le_of_ne ha1 (Ne.symm he)
                exact Set.inter_eq_left.mpr fun u hu => lt_of_lt_of_le hgt hu
            rw [hset]; simp_rw [mul_assoc]
            split_ifs with he
            · rw [he, MeasureTheory.integral_const_mul]
            · rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
          rw [hint_eq, if_pos hp]
          split_ifs with hle
          · have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hle
            have ha_eq : a = 1 := max_eq_left
              ((div_le_one hL).mpr (Real.log_le_log (by linarith) hpx))
            rw [ha_eq]; dsimp [H₂]; rw [mul_one, mul_one, Real.exp_neg, hexpL]; field_simp
          · have hpx : x < (p : ℝ) := lt_of_not_ge fun h => hle ((Nat.le_floor_iff hx_pos.le).mpr h)
            have ha_eq : a = Real.log (p : ℝ) / L := max_eq_right
              ((one_le_div hL).mpr (Real.log_le_log hx_pos hpx.le))
            rw [ha_eq]; dsimp [H₂]
            have h1 : L * (Real.log (p : ℝ) / L) = Real.log (p : ℝ) := mul_div_cancel₀ _ hL.ne'
            have h2 : -L * (Real.log (p : ℝ) / L) = -Real.log (p : ℝ) := by linarith
            have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
            have h3 : -(Real.log (p : ℝ) / L) = -L⁻¹ * Real.log (p : ℝ) := by ring
            have h4 : Real.exp (-Real.log (p : ℝ)) * Real.exp (-L⁻¹ * Real.log (p : ℝ)) =
                (p : ℝ) ^ (-(1 + L⁻¹)) := by
              rw [← Real.exp_add, Real.rpow_def_of_pos (by linarith)]; congr 1; ring
            rw [h1, h2, h3, h4, mul_div_cancel₀ _ hlp]
        · simp [g_p, hp]
      have htsum_pt : ∀ u : ℝ, 1 < u →
          HasSum (fun p : ℕ => g_p p u)
            ((Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u) := by
        intro u hu
        let S := (Finset.Ioc 0 ⌊Real.exp (L * u)⌋₊).filter Nat.Prime
        have hfinS : HasSum (fun p : ℕ => g_p p u) (∑ p ∈ S, g_p p u) :=
          hasSum_sum_of_ne_finset_zero fun p hpS => by
            dsimp [g_p]; split_ifs with hp
            · exact Set.indicator_of_notMem
                (f := fun u => Real.log (p : ℝ) * Real.exp (-L * u) * k₂ L u) fun hm => hpS <| by
                have hle : Real.log (p : ℝ) / L ≤ u := (le_max_right _ _).trans hm
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
                have hpe : (p : ℝ) ≤ Real.exp (L * u) :=
                  (Real.log_le_iff_le_exp hp_pos).mp
                    (by rw [mul_comm]; exact (div_le_iff₀ hL).mp hle)
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_Ioc.mpr ⟨hp.pos, Nat.le_floor hpe⟩, hp⟩
            · rfl
        have hsumS : ∑ p ∈ S, g_p p u =
            (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u := by
          rw [Chebyshev.theta, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hpe : (p : ℝ) ≤ Real.exp (L * u) :=
            (Nat.le_floor_iff (Real.exp_pos _).le).mp
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hle : Real.log (p : ℝ) / L ≤ u :=
            (div_le_iff₀ hL).mpr (by rw [mul_comm]; exact (Real.log_le_iff_le_exp hp_pos).mpr hpe)
          have hmu : u ∈ Set.Ici (max 1 (Real.log (p : ℝ) / L)) := max_le hu.le hle
          dsimp [g_p]; rw [if_pos hpr, Set.indicator_of_mem hmu]
        exact hsumS ▸ hfinS
      have hint_tot : MeasureTheory.IntegrableOn
          (fun u => (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u)
          (Set.Ioi 1) := by
        have hck : ContinuousOn (k₂ L) (Set.Ioi 1) :=
          ContinuousOn.add
            (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => by linarith [hu.out])
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
              mul_ne_zero hL.ne' (pow_ne_zero 2 (by linarith [hu.out])))
        refine MeasureTheory.Integrable.mono'
          ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1).const_mul
            (3 * Real.log 4))
          ((((Chebyshev.theta_mono.measurable.comp (by fun_prop)).mul
            (by fun_prop)).aestronglyMeasurable).mul
            (hck.aestronglyMeasurable measurableSet_Ioi)) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        have hth : Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u) ≤ Real.log 4 := by
          calc _ ≤ (Real.log 4 * Real.exp (L * u)) * Real.exp (-L * u) :=
                mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le)
                  (Real.exp_pos _).le
            _ = Real.log 4 := by
                rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Chebyshev.theta_nonneg _)
          (Real.exp_pos _).le) (hk₂_nn L u hL1 hu.out.le).1)]
        calc _ ≤ Real.log 4 * (3 * Real.exp (-u)) :=
              mul_le_mul hth (hk₂_nn L u hL1 hu.out.le).2 (hk₂_nn L u hL1 hu.out.le).1
                (Real.log_nonneg (by norm_num))
          _ = 3 * Real.log 4 * Real.exp (-1 * u) := by rw [neg_one_mul]; ring
      have hsum_int : HasSum (fun p : ℕ => ∫ u in Set.Ioi (1 : ℝ), g_p p u)
          (∫ u in Set.Ioi (1 : ℝ),
            (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u) := by
        have hmeas : ∀ p : ℕ, MeasureTheory.AEStronglyMeasurable (g_p p)
            (MeasureTheory.volume.restrict (Set.Ioi 1)) := fun p => by
          dsimp [g_p]; split_ifs
          · have hcg : ContinuousOn
                (fun u : ℝ => Real.log (p : ℝ) * Real.exp (-L * u) * k₂ L u) (Set.Ioi 1) :=
              ContinuousOn.mul (by fun_prop) (ContinuousOn.add
                (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => by linarith [hu.out])
                (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
                  mul_ne_zero hL.ne' (pow_ne_zero 2 (by linarith [hu.out]))))
            exact (hcg.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ici
          · exact MeasureTheory.aestronglyMeasurable_zero
        have hpart_le : ∀ s : Finset ℕ, ∀ u : ℝ, 1 < u →
            ∑ p ∈ s, g_p p u ≤
              (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u :=
          fun s u hu => sum_le_hasSum s (fun p _ => hgp_nn p u) (htsum_pt u hu)
        have hlim_s : Filter.Tendsto
            (fun N : ℕ => ∫ u in Set.Ioi (1 : ℝ), ∑ p ∈ Finset.range N, g_p p u)
            Filter.atTop
            (nhds (∫ u in Set.Ioi (1 : ℝ),
              (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u)) :=
          MeasureTheory.tendsto_integral_of_dominated_convergence
            (fun u => (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u)
            (fun N => Finset.aestronglyMeasurable_fun_sum _ fun p _ => hmeas p)
            hint_tot
            (fun N => by
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => hgp_nn p u)]
              exact hpart_le _ u hu)
            (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
                exact (htsum_pt u hu).tendsto_sum_nat)
        have hgp_i : ∀ p : ℕ, MeasureTheory.IntegrableOn (g_p p) (Set.Ioi 1) := fun p =>
          MeasureTheory.Integrable.mono' hint_tot (hmeas p) (by
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_of_nonneg (hgp_nn p u)]
            simpa using hpart_le {p} u hu)
        have hlim_s' : Filter.Tendsto
            (fun N : ℕ => ∑ p ∈ Finset.range N, ∫ u in Set.Ioi (1 : ℝ), g_p p u)
            Filter.atTop
            (nhds (∫ u in Set.Ioi (1 : ℝ),
              (Chebyshev.theta (Real.exp (L * u)) * Real.exp (-L * u)) * k₂ L u)) :=
          hlim_s.congr fun N => MeasureTheory.integral_finsetSum _ fun p _ => hgp_i p
        exact summable_of_sum_range_le (fun p => MeasureTheory.setIntegral_nonneg
            measurableSet_Ioi fun u _ => hgp_nn p u)
          (fun N => by
            rw [← MeasureTheory.integral_finsetSum _ fun p _ => hgp_i p]
            exact MeasureTheory.setIntegral_mono_on
              (Finset.induction_on (Finset.range N) (by simp) fun p s hp hs => by
                have hadd : MeasureTheory.IntegrableOn
                    (fun u => g_p p u + ∑ i ∈ s, g_p i u) (Set.Ioi 1) := (hgp_i p).add hs
                exact hadd.congr_fun
                  (fun u _ => (Finset.sum_insert (f := fun i => g_p i u) hp).symm)
                  measurableSet_Ioi)
              hint_tot measurableSet_Ioi
              fun u hu => hpart_le _ u hu) |>.hasSum |> fun hs =>
          (tendsto_nhds_unique hs.tendsto_sum_nat hlim_s') ▸ hs
      have hts := hsum_int.tsum_eq
      simp_rw [hgp_int] at hts
      have hfin : Summable (fun p : ℕ =>
          if p.Prime ∧ p ≤ ⌊x⌋₊ then Real.log (p : ℝ) * (Real.exp (-1) / (x * L)) else 0) :=
        summable_of_ne_finset_zero (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) fun p hp =>
          if_neg fun ⟨hpr, hle⟩ => hp (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)
      have htail_s : Summable (fun p : ℕ =>
          if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) :=
        (hsum_ps (1 + L⁻¹) (by linarith [inv_pos.mpr hL])).of_nonneg_of_le
          (fun p => by
            split_ifs
            · exact Real.rpow_nonneg (Nat.cast_nonneg p) _
            · exact le_rfl)
          (fun p => by
            by_cases h : p.Prime ∧ ⌊x⌋₊ < p
            · rw [if_pos h, if_pos h.1]
            · rw [if_neg h]; by_cases hp : p.Prime
              · rw [if_pos hp]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _
              · rw [if_neg hp])
      have hsplit : (∑' p : ℕ, if p.Prime then
            if p ≤ ⌊x⌋₊ then Real.log (p : ℝ) * (Real.exp (-1) / (x * L))
            else (p : ℝ) ^ (-(1 + L⁻¹)) else 0) =
          (Chebyshev.theta x / x) * (Real.exp (-1) / L) +
          ∑' p : ℕ, if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0 := by
        have hadd := (hfin.tsum_add htail_s).symm
        have heq_f : (∑' p : ℕ,
            ((if p.Prime ∧ p ≤ ⌊x⌋₊ then Real.log (p : ℝ) * (Real.exp (-1) / (x * L)) else 0) +
             (if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0))) =
            ∑' p : ℕ, if p.Prime then
              if p ≤ ⌊x⌋₊ then Real.log (p : ℝ) * (Real.exp (-1) / (x * L))
              else (p : ℝ) ^ (-(1 + L⁻¹)) else 0 := by
          refine tsum_congr fun p => ?_
          by_cases hp : p.Prime <;> by_cases hle : p ≤ ⌊x⌋₊
          · simp [hp, hle, show ¬ ⌊x⌋₊ < p by omega]
          · simp [hp, hle, show ⌊x⌋₊ < p by omega]
          · simp [hp]
          · simp [hp]
        rw [← heq_f, ← hadd]; congr 1
        rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) fun p hp =>
            if_neg fun ⟨hpr, hle⟩ => hp (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩),
          Finset.sum_congr rfl fun p hp => if_pos ⟨(Finset.mem_filter.mp hp).2,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩,
          ← Finset.sum_mul, Chebyshev.theta]
        have : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
          ext q; simp [Nat.pos_iff_ne_zero, Nat.one_le_iff_ne_zero]
        rw [this]; ring
      linarith
    -- Pass to the limit `x -> infty` in `hident1` and `hident2` via dominated convergence.
    have hI1 : Filter.Tendsto
        (fun x : ℝ => ∫ u in Set.Ioc (0 : ℝ) 1,
          (Chebyshev.theta (Real.exp (Real.log x * u)) * Real.exp (-Real.log x * u)) *
            k₁ (Real.log x) u)
        Filter.atTop (nhds (∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-u)) / u)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * Real.log 4)
        (Filter.eventually_atTop.mpr ⟨3, fun x hx => by
          have hL : 0 < Real.log x := Real.log_pos (by linarith)
          have hck1 : ContinuousOn (k₁ (Real.log x)) (Set.Ioc 0 1) :=
            ContinuousOn.add
              (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => hu.1.ne')
              (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
                mul_ne_zero hL.ne' (pow_ne_zero 2 hu.1.ne'))
          have hm1 : Measurable (fun u : ℝ => Chebyshev.theta (Real.exp (Real.log x * u)) *
              Real.exp (-Real.log x * u)) :=
            (Chebyshev.theta_mono.measurable.comp (by fun_prop)).mul (by fun_prop)
          exact hm1.aestronglyMeasurable.mul (hck1.aestronglyMeasurable measurableSet_Ioc)⟩)
        (Filter.eventually_atTop.mpr ⟨3, fun x hx => by
          have hL1 : 1 ≤ Real.log x := (Real.log_exp 1) ▸
            Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          have hk := hk₁_nn (Real.log x) u (by linarith) hu.1
          have hth : Chebyshev.theta (Real.exp (Real.log x * u)) *
              Real.exp (-Real.log x * u) ≤ Real.log 4 := by
            calc _ ≤ (Real.log 4 * Real.exp (Real.log x * u)) * Real.exp (-Real.log x * u) :=
                  mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le)
                    (Real.exp_pos _).le
              _ = Real.log 4 := by
                  rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
          have h1L : 1 + 1 / Real.log x ≤ 2 := by
            have : 1 / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr hL1
            linarith
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Chebyshev.theta_nonneg _)
            (Real.exp_pos _).le) hk.1)]
          calc _ ≤ Real.log 4 * 2 := mul_le_mul hth (hk.2.trans h1L) hk.1
                (Real.log_nonneg (by norm_num))
            _ = 2 * Real.log 4 := by ring⟩)
        (MeasureTheory.integrable_const (2 * Real.log 4))
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
            have ht1 : Filter.Tendsto
                (fun x : ℝ => Chebyshev.theta (Real.exp (Real.log x * u)) *
                  Real.exp (-Real.log x * u)) Filter.atTop (nhds 1) := by
              refine (htheta.comp (Real.tendsto_exp_atTop.comp
                (Filter.Tendsto.atTop_mul_const hu.1 Real.tendsto_log_atTop))).congr fun x => ?_
              dsimp [Function.comp]; rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
            have ht2 : Filter.Tendsto (fun x : ℝ => k₁ (Real.log x) u) Filter.atTop
                (nhds ((1 - Real.exp (-u)) / u)) := by
              dsimp [k₁]
              have h0 := (tendsto_const_nhds
                (x := 1 - Real.exp (-u) - u * Real.exp (-u))).div_atTop
                (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hu.1) Real.tendsto_log_atTop)
              simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
                (tendsto_const_nhds (x := (1 - Real.exp (-u)) / u)).add h0
            simpa using ht1.mul ht2)
    have hI2 : Filter.Tendsto
        (fun x : ℝ => ∫ u in Set.Ioi (1 : ℝ),
          (Chebyshev.theta (Real.exp (Real.log x * u)) * Real.exp (-Real.log x * u)) *
            k₂ (Real.log x) u)
        Filter.atTop (nhds (∫ u in Set.Ioi (1 : ℝ), Real.exp (-u) / u)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun u => 3 * Real.log 4 * Real.exp (-1 * u))
        (Filter.eventually_atTop.mpr ⟨3, fun x hx => by
          have hL : 0 < Real.log x := Real.log_pos (by linarith)
          have hck : ContinuousOn (k₂ (Real.log x)) (Set.Ioi 1) :=
            ContinuousOn.add
              (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu => by linarith [hu.out])
              (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu =>
                mul_ne_zero hL.ne' (pow_ne_zero 2 (by linarith [hu.out])))
          have hm2 : Measurable (fun u : ℝ => Chebyshev.theta (Real.exp (Real.log x * u)) *
              Real.exp (-Real.log x * u)) :=
            (Chebyshev.theta_mono.measurable.comp (by fun_prop)).mul (by fun_prop)
          exact hm2.aestronglyMeasurable.mul (hck.aestronglyMeasurable measurableSet_Ioi)⟩)
        (Filter.eventually_atTop.mpr ⟨3, fun x hx => by
          have hL1 : 1 ≤ Real.log x := (Real.log_exp 1) ▸
            Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
          have hk := hk₂_nn (Real.log x) u hL1 hu.out.le
          have hth : Chebyshev.theta (Real.exp (Real.log x * u)) *
              Real.exp (-Real.log x * u) ≤ Real.log 4 := by
            calc _ ≤ (Real.log 4 * Real.exp (Real.log x * u)) * Real.exp (-Real.log x * u) :=
                  mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Real.exp_pos _).le)
                    (Real.exp_pos _).le
              _ = Real.log 4 := by
                  rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Chebyshev.theta_nonneg _)
            (Real.exp_pos _).le) hk.1)]
          calc _ ≤ Real.log 4 * (3 * Real.exp (-u)) :=
                mul_le_mul hth hk.2 hk.1 (Real.log_nonneg (by norm_num))
            _ = 3 * Real.log 4 * Real.exp (-1 * u) := by rw [neg_one_mul]; ring⟩)
        ((integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1).const_mul (3 * Real.log 4))
        (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
            have hu_pos : 0 < u := lt_trans zero_lt_one hu
            have ht1 : Filter.Tendsto
                (fun x : ℝ => Chebyshev.theta (Real.exp (Real.log x * u)) *
                  Real.exp (-Real.log x * u)) Filter.atTop (nhds 1) := by
              refine (htheta.comp (Real.tendsto_exp_atTop.comp
                (Filter.Tendsto.atTop_mul_const hu_pos Real.tendsto_log_atTop))).congr fun x => ?_
              dsimp [Function.comp]; rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
            have ht2 : Filter.Tendsto (fun x : ℝ => k₂ (Real.log x) u) Filter.atTop
                (nhds (Real.exp (-u) / u)) := by
              dsimp [k₂]
              have h0 := (tendsto_const_nhds
                (x := (1 + u) * Real.exp (-u))).div_atTop
                (Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hu_pos) Real.tendsto_log_atTop)
              simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
                (tendsto_const_nhds (x := Real.exp (-u) / u)).add h0
            simpa using ht1.mul ht2)
    have hb1 : Filter.Tendsto
        (fun x : ℝ => (Chebyshev.theta x / x) * ((1 - Real.exp (-1)) / Real.log x))
        Filter.atTop (nhds 0) := by
      simpa using htheta.mul
        ((tendsto_const_nhds (x := 1 - Real.exp (-1))).div_atTop Real.tendsto_log_atTop)
    have hb2 : Filter.Tendsto
        (fun x : ℝ => -(Chebyshev.theta x / x) * (Real.exp (-1) / Real.log x))
        Filter.atTop (nhds 0) := by
      simpa using htheta.neg.mul
        ((tendsto_const_nhds (x := Real.exp (-1))).div_atTop Real.tendsto_log_atTop)
    rw [← euler_mascheroni_exp_integral]
    have hcomb := (hb1.add hI1).sub (hb2.add hI2)
    simp only [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with x hx
    rw [hident1 x hx, hident2 x hx]
  -- Assemble `-sum_{p <= x} log(1 - 1/p) - log(log x) -> gamma` and exponentiate!
  have hlog_mertens : Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        -Real.log (1 - 1 / (p : ℝ))) - Real.log (Real.log x))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hz := hzeta_log.comp Real.tendsto_log_atTop
    have hrc := (hr_cont.comp Real.tendsto_log_atTop).sub
      (tendsto_const_nhds (x := ∑' p : ℕ, rTerm 1 p))
    have htot := ((hprime_diff.add hz).add hr_tail).sub hrc
    simp only [add_zero, sub_self, sub_zero] at htot
    refine htot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with x hx
    dsimp [Function.comp]
    set L := Real.log x
    have hL : 0 < L := Real.log_pos (by linarith)
    have hs1 : 1 < 1 + L⁻¹ := by linarith [inv_pos.mpr hL]
    rw [hlog_zeta_split (1 + L⁻¹) hs1]
    -- Split `tsum p^{-(1 + L⁻¹)}` into `p <= floor x` and `p > floor x`!
    have hfin_s : Summable (fun p : ℕ =>
        if p.Prime ∧ p ≤ ⌊x⌋₊ then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) :=
      summable_of_ne_finset_zero (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) fun p hp =>
        if_neg fun ⟨hpr, hle⟩ => hp (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)
    have htail_s : Summable (fun p : ℕ =>
        if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) :=
      (hsum_ps (1 + L⁻¹) hs1).of_nonneg_of_le
        (fun p => by
          by_cases h : p.Prime ∧ ⌊x⌋₊ < p
          · rw [if_pos h]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _
          · rw [if_neg h])
        (fun p => by
          by_cases h : p.Prime ∧ ⌊x⌋₊ < p
          · rw [if_pos h, if_pos h.1]
          · rw [if_neg h]; by_cases hp : p.Prime
            · rw [if_pos hp]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _
            · rw [if_neg hp])
    have hps_split : (∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) =
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-L⁻¹) / (p : ℝ)) +
        (∑' p : ℕ, if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) := by
      rw [show (∑' p : ℕ, if p.Prime then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) =
          ∑' p : ℕ, ((if p.Prime ∧ p ≤ ⌊x⌋₊ then (p : ℝ) ^ (-(1 + L⁻¹)) else 0) +
            (if p.Prime ∧ ⌊x⌋₊ < p then (p : ℝ) ^ (-(1 + L⁻¹)) else 0)) from
          tsum_congr fun p => by
            by_cases hp : p.Prime <;> by_cases hle : p ≤ ⌊x⌋₊
            · simp [hp, hle, show ¬ ⌊x⌋₊ < p by omega]
            · simp [hp, hle, show ⌊x⌋₊ < p by omega]
            · simp [hp]
            · simp [hp],
        hfin_s.tsum_add htail_s]
      congr 1
      rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) fun p hp =>
        if_neg fun ⟨hpr, hle⟩ => hp (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      rw [if_pos ⟨hpr, hle⟩, show -(1 + L⁻¹) = -L⁻¹ + (-1 : ℝ) by ring,
        Real.rpow_add hp_pos, Real.rpow_neg_one, div_eq_mul_inv]
    have hr1_eq : ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, rTerm 1 p =
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by
        dsimp [rTerm]; split_ifs <;> simp [Real.rpow_neg_one, one_div]
    have hsum_alg : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (1 - (p : ℝ) ^ (-L⁻¹)) / (p : ℝ)) +
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-L⁻¹) / (p : ℝ)) +
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) =
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, -Real.log (1 - 1 / (p : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hps_split, hr1_eq]; linarith
  refine ((Real.continuous_exp.tendsto _).comp hlog_mertens.neg).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with x hx
  dsimp [Function.comp]
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hL]
  congr 1
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [neg_neg, Real.exp_log hpos]

/-- Pointwise Euler-product limit, unit-interval bound, and strict inequality `1 < 2 * exp(-gamma)`
for the unconstrained Eratosthenes summand `W(n) = prod_{p <= sqrt n} (1 - 1 / p)`. -/
private lemma expectedPiRm_weight_aux :
    1 < 2 * Real.exp (-Real.eulerMascheroniConstant) ∧
    Filter.Tendsto
      (fun n : ℕ => Real.log (n : ℝ) *
        ∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      Filter.atTop (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) ∧
    ∀ n : ℕ,
      0 ≤ (∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ∧
      (∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ 1 := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have he3 : Real.exp (2 / 3 : ℝ) < 2 := by
      have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 3]
    have hinv : (1 : ℝ) / 2 < Real.exp (-2 / 3 : ℝ) := by
      rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring, Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos _) he3
    have hlt : Real.exp (-2 / 3 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  · have hm := mertens_third_theorem_aux.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine (hm.const_mul 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    dsimp [Function.comp]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hfl : ⌊Real.sqrt (n : ℝ)⌋₊ = Nat.sqrt n := by
      apply le_antisymm
      · have h1 : (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) ^ 2 ≤ (n : ℝ) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
            (Real.sq_sqrt hn_pos.le)
        rw [sq] at h1; exact Nat.le_sqrt.mpr (by exact_mod_cast h1)
      · refine Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le).mpr ?_)
        rw [sq]; exact_mod_cast Nat.sqrt_le n
    rw [Real.log_sqrt hn_pos.le, hfl]; ring
  · refine Finset.prod_induction _ (fun u : ℝ => 0 ≤ u ∧ u ≤ 1)
      (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul_of_nonneg_right ha.2 hb.1).trans ((one_mul _).trans_le hb.2)⟩)
      ⟨zero_le_one, le_rfl⟩ fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hhalf : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact ⟨by linarith, sub_le_self 1 (by positivity)⟩

/-- Exact unconstrained random-model asymptotic `expectedPiRm x ~ 2 * exp(-gamma) * x / log x`,
together with strict separation `1 < 2 * exp(-gamma)`. -/
private lemma expectedPiRm_asymptotic_aux :
    Filter.Tendsto
      (fun x : ℕ => expectedPiRm x / ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) ∧
    1 < 2 * Real.exp (-Real.eulerMascheroniConstant) := by
  let c : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant)
  let W (n : ℕ) : ℝ := ∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ))
  obtain ⟨hc_gt1, hW_lim, hW_bdd⟩ := expectedPiRm_weight_aux
  change 1 < c at hc_gt1
  change Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) * W n) Filter.atTop (nhds c) at hW_lim
  change ∀ n : ℕ, 0 ≤ W n ∧ W n ≤ 1 at hW_bdd
  refine ⟨?_, hc_gt1⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc_pos : 0 < c := by linarith
  let η : ℝ := min (ε / 4) 1
  have hη : 0 < η := lt_min (by linarith) one_pos
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hW_lim η hη
  -- For `x` large, split `Icc 1 x` at `m = floor(x / (log x)^2)`!
  have htail_zero : Filter.Tendsto
      (fun x : ℕ => ((N₀ : ℝ) + 2) * Real.log (x : ℝ) / (x : ℝ) +
        (1 + (c + 1) * 2 * Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ))
      Filter.atTop (nhds 0) := by
    have t1 : Filter.Tendsto (fun x : ℕ => ((N₀ : ℝ) + 2) * Real.log (x : ℝ) / (x : ℝ))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => Real.log t / t) Filter.atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      simpa [mul_div_assoc] using (h0.comp tendsto_natCast_atTop_atTop).const_mul ((N₀ : ℝ) + 2)
    have t2 : Filter.Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have t3 : Filter.Tendsto
        (fun x : ℕ => ((c + 1) * 2) * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => Real.log t / t) Filter.atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      simpa using (h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
    simpa [add_div, mul_div_assoc] using t1.add (t2.add t3)
  have hmid_grow : Filter.Tendsto
      (fun x : ℕ => (x : ℝ) / (Real.log (x : ℝ)) ^ 2) Filter.atTop Filter.atTop := by
    have h0 : Filter.Tendsto (fun t : ℝ => (Real.log t / t ^ ((1 : ℝ) / 2)) ^ 2)
        Filter.atTop (nhds 0) := by
      have hz : Filter.Tendsto (fun t : ℝ => Real.log t / t ^ ((1 : ℝ) / 2))
          Filter.atTop (nhds 0) :=
        Asymptotics.IsLittleO.tendsto_div_nhds_zero
          (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num))
      simpa using hz.pow 2
    have h1 : Filter.Tendsto (fun t : ℝ => ((Real.log t / t ^ ((1 : ℝ) / 2)) ^ 2)⁻¹)
        Filter.atTop Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
        (by filter_upwards [Filter.eventually_ge_atTop 3] with t ht
            exact sq_pos_of_pos (div_pos (Real.log_pos (by linarith)) (by positivity))))
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with x hx
    dsimp [Function.comp]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    rw [div_pow, inv_div, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max (N₀ + 10) 20)).and
      ((hmid_grow.eventually_ge_atTop ((N₀ : ℝ) + 10)).and
        (htail_zero.eventually (gt_mem_nhds (show 0 < ε / 8 by linarith)))))
  refine ⟨X₀, fun x hx => ?_⟩
  obtain ⟨hx_ge, hmid_ge, htail_lt⟩ := hX₀ x hx
  have hx20 : 20 ≤ x := (le_max_right _ _).trans hx_ge
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  set L := Real.log (x : ℝ)
  have hL2 : 2 ≤ L := by
    have : Real.exp 2 ≤ (x : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.log_exp 2) ▸ Real.log_le_log (Real.exp_pos 2) this
  have hL_pos : 0 < L := by linarith
  let m : ℕ := ⌊(x : ℝ) / L ^ 2⌋₊
  have hm_geN : max N₀ 3 ≤ m := by
    refine Nat.le_floor ?_
    rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
  have hm_lt_x : m < x := by
    have h1 : (m : ℝ) ≤ (x : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) / L ^ 2 < (x : ℝ) := div_lt_self hx_pos (by nlinarith)
    exact_mod_cast h1.trans_lt h2
  have hm_lo : (x : ℝ) / L ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((x : ℝ) / L ^ 2)
    push_cast; linarith
  have hlog_m : L - 2 * Real.log L ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hm_lo
    rw [Real.log_div hx_pos.ne' (by positivity), Real.log_pow] at h1
    simpa [L] using h1
  have hlog_m_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m + 1 by have := le_max_right N₀ 3; omega))
  -- Split `sum_{n in Icc 1 x} W n = sum_{n in Icc 1 m} W n + sum_{n in Icc (m + 1) x} W n`.
  have hsplit : ∑ n ∈ Finset.Icc 1 x, W n =
      (∑ n ∈ Finset.Icc 1 m, W n) + ∑ n ∈ Finset.Icc (m + 1) x, W n := by
    rw [← Finset.sum_union]
    · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hhead : 0 ≤ ∑ n ∈ Finset.Icc 1 m, W n ∧
      ∑ n ∈ Finset.Icc 1 m, W n ≤ (x : ℝ) / L ^ 2 := by
    refine ⟨Finset.sum_nonneg fun n _ => (hW_bdd n).1, ?_⟩
    calc ∑ n ∈ Finset.Icc 1 m, W n ≤ ∑ _n ∈ Finset.Icc 1 m, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => (hW_bdd n).2
      _ = (m : ℝ) := by simp
      _ ≤ (x : ℝ) / L ^ 2 := Nat.floor_le (by positivity)
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hL_half : L / 4 ≤ L - 2 * Real.log L := by
    have hlog3 : Real.log 3 < 11 / 10 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have : (3 : ℝ) < Real.exp 1 * Real.exp (1 / 10) := by
        have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (221 / 200 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
          have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
          norm_num at hs; exact hs
        calc (3 : ℝ) < (2718 / 1000) * (221 / 200) := by norm_num
          _ ≤ Real.exp 1 * Real.exp (1 / 10) :=
                mul_le_mul h1.le h2 (by norm_num) (Real.exp_pos 1).le
      rwa [← Real.exp_add, show (1 : ℝ) + 1 / 10 = 11 / 10 by norm_num] at this
    have hL29 : (29 / 10 : ℝ) ≤ L := by
      have : Real.exp (29 / 10) ≤ (20 : ℝ) := by
        have he10 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
          linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
        have heq : Real.exp (29 / 10) * Real.exp (1 / 10) = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]; norm_num
        have h3 : (Real.exp 1) ^ 3 < 20.1 :=
          (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
            (by norm_num)
        nlinarith [Real.exp_pos (29 / 10)]
      exact (Real.log_exp (29 / 10)) ▸ Real.log_le_log (Real.exp_pos _)
        (this.trans (by exact_mod_cast hx20))
    have h1 := Real.log_le_sub_one_of_pos (show 0 < L / 3 by linarith)
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1; linarith
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hη_leε : η ≤ ε / 4 := min_le_left _ _
  -- Combine the head `[1, m]` and main block `[m + 1, x]` using `htail_lt` (`< ε / 8`).
  have hup_ratio : expectedPiRm x / ((x : ℝ) / L) < c + ε := by
    rw [expectedPiRm_eq_mertens_sum]
    have hsum_hi : ∑ n ∈ Finset.Icc (m + 1) x, W n ≤
        (x : ℝ) * ((c + η) / Real.log ((m + 1 : ℕ) : ℝ)) := by
      calc ∑ n ∈ Finset.Icc (m + 1) x, W n
          ≤ ∑ _n ∈ Finset.Icc (m + 1) x, (c + η) / Real.log ((m + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun n hn => by
              obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
              have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 3) (hm_geN.trans (by omega))
              have hd := (abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ n hnN)).2
              have hln : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
                Real.log_le_log (by positivity) (by exact_mod_cast h1)
              have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog_m_pos hln
              exact ((le_div_iff₀ hln_pos).mpr (by linarith)).trans
                (div_le_div_of_nonneg_left (by positivity) hlog_m_pos hln)
        _ = ((Finset.Icc (m + 1) x).card : ℝ) * ((c + η) / Real.log ((m + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (x : ℝ) * ((c + η) / Real.log ((m + 1 : ℕ) : ℝ)) := by
            gcongr; exact_mod_cast (show (Finset.Icc (m + 1) x).card ≤ x by
              simp only [Nat.card_Icc]; omega)
    have h1 : (∑ n ∈ Finset.Icc 1 x, W n - 1) / ((x : ℝ) / L) ≤
        1 / L + (c + η) * (L / (L - 2 * Real.log L)) := by
      have h2 : ∑ n ∈ Finset.Icc 1 x, W n - 1 ≤
          (x : ℝ) / L ^ 2 + (x : ℝ) * ((c + η) / (L - 2 * Real.log L)) := by
        rw [hsplit]
        have : (c + η) / Real.log ((m + 1 : ℕ) : ℝ) ≤ (c + η) / (L - 2 * Real.log L) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_m
        linarith [hhead.2, mul_le_mul_of_nonneg_left this hx_pos.le]
      calc _ ≤ ((x : ℝ) / L ^ 2 + (x : ℝ) * ((c + η) / (L - 2 * Real.log L))) / ((x : ℝ) / L) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = 1 / L + (c + η) * (L / (L - 2 * Real.log L)) := by field_simp
    have hrem : (c + η) * (L / (L - 2 * Real.log L)) - (c + η) ≤
        4 * ((c + 1) * 2 * Real.log L / L) := by
      have heq : (c + η) * (L / (L - 2 * Real.log L)) - (c + η) =
          (c + η) * (2 * Real.log L) / (L - 2 * Real.log L) := by
        have : L - 2 * Real.log L ≠ 0 := by linarith
        field_simp; ring
      rw [heq]
      calc (c + η) * (2 * Real.log L) / (L - 2 * Real.log L)
          ≤ (c + 1) * (2 * Real.log L) / (L / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by linarith) hL_half
        _ = 4 * ((c + 1) * 2 * Real.log L / L) := by field_simp
    have hnn1 : 0 ≤ ((N₀ : ℝ) + 2) * L / (x : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 / L := by positivity
    have h4 : 1 / L + 4 * ((c + 1) * 2 * Real.log L / L) ≤
        4 * (((N₀ : ℝ) + 2) * L / (x : ℝ) + (1 + (c + 1) * 2 * Real.log L) / L) := by
      rw [add_div]; linarith
    linarith [htail_lt]
  have hlo_ratio : c - ε < expectedPiRm x / ((x : ℝ) / L) := by
    rw [expectedPiRm_eq_mertens_sum]
    have hsum_lo : ((x - m : ℕ) : ℝ) * ((c - η) / L) ≤ ∑ n ∈ Finset.Icc (m + 1) x, W n := by
      calc ((x - m : ℕ) : ℝ) * ((c - η) / L)
          = ∑ _n ∈ Finset.Icc (m + 1) x, (c - η) / L := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; congr 2; omega
        _ ≤ ∑ n ∈ Finset.Icc (m + 1) x, W n := Finset.sum_le_sum fun n hn => by
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
            have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 3) (hm_geN.trans (by omega))
            have hd := (abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ n hnN)).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hln : Real.log (n : ℝ) ≤ L :=
              Real.log_le_log hn_pos (Nat.cast_le.mpr h2)
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog_m_pos
              (Real.log_le_log hm1_pos (Nat.cast_le.mpr h1))
            have hcn_nn : 0 ≤ c - η := by linarith [hc_gt1, hη_le1]
            calc (c - η) / L ≤ (c - η) / Real.log (n : ℝ) :=
                  div_le_div_of_nonneg_left hcn_nn hln_pos hln
              _ ≤ W n := (div_le_iff₀ hln_pos).mpr (by linarith)
    have hxm : (x : ℝ) - (x : ℝ) / L ^ 2 ≤ ((x - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_lt_x.le]; linarith [Nat.floor_le (show 0 ≤ (x : ℝ) / L ^ 2 by positivity)]
    have hcn_nn : 0 ≤ c - η := by linarith [hc_gt1, hη_le1]
    have htot_lo : ((x : ℝ) - (x : ℝ) / L ^ 2) * ((c - η) / L) - 1 ≤
        ∑ n ∈ Finset.Icc 1 x, W n - 1 := by
      rw [hsplit]; linarith [hhead.1, hsum_lo,
        mul_le_mul_of_nonneg_right hxm (div_nonneg hcn_nn hL_pos.le)]
    have hdiv : (c - η) - (c - η) / L ^ 2 - L / (x : ℝ) ≤
        (∑ n ∈ Finset.Icc 1 x, W n - 1) / ((x : ℝ) / L) := by
      calc (c - η) - (c - η) / L ^ 2 - L / (x : ℝ)
          = (((x : ℝ) - (x : ℝ) / L ^ 2) * ((c - η) / L) - 1) / ((x : ℝ) / L) := by
            field_simp
        _ ≤ _ := div_le_div_of_nonneg_right htot_lo (by positivity)
    have h1 : (c - η) / L ^ 2 ≤ (c + 1) * 2 * Real.log L / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hlogL_ge : 1 / 2 ≤ Real.log L := by
        have : Real.exp (1 / 2) ≤ 2 := by
          have h2 : (Real.exp (1 / 2)) ^ 2 < 4 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          by_contra hgt; push Not at hgt
          linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hgt.le 2]
        exact (Real.log_exp (1 / 2)) ▸ Real.log_le_log (Real.exp_pos _) (this.trans hL2)
      have h2L : (c - η) * L ≤ (c + 1) * (2 * Real.log L) * L ^ 2 := by
        have : 1 ≤ 2 * Real.log L := by linarith
        have : (c - η) * 1 ≤ (c + 1) * (2 * Real.log L) :=
          mul_le_mul (by linarith) this zero_le_one (by positivity)
        have : L ≤ L ^ 2 := by nlinarith
        nlinarith
      linarith
    have h2 : L / (x : ℝ) ≤ ((N₀ : ℝ) + 2) * L / (x : ℝ) := by
      rw [show L / (x : ℝ) = 1 * L / (x : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N₀]) hL_pos.le)
        hx_pos.le
    have hnn3 : 0 ≤ 1 / L := by positivity
    have h3 : (c - η) / L ^ 2 + L / (x : ℝ) ≤
        ((N₀ : ℝ) + 2) * L / (x : ℝ) + (1 + (c + 1) * 2 * Real.log L) / L := by
      rw [add_div]; linarith
    linarith [htail_lt]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ## Public Theorems -/

/-- Exact classification of the `44` eternal integer shifts `E = [0, 24] union [30, 48]`. -/
theorem eternal_integer_shifts_classification :
    eternalShifts.card = 44 ∧
    (∀ a : ℤ, IsEternalIntegerShift a ↔ ∃ k ∈ eternalShifts, a = -(k : ℤ)) :=
  ⟨card_eternalShifts, isEternalIntegerShift_iff_aux⟩

/-- Universal primorial base collapse: for every `Q₀ >= 7`, every `x >= primorial Q₀`, and every
`a in constrainedResidues x`, there is a unique `k in eternalShifts` with
`primorial Q₀ | a + k`. -/
theorem constrainedResidues_base_collapse {Q₀ x a : ℕ} (hQ : 7 ≤ Q₀) (hx : primorial Q₀ ≤ x)
    (ha : a ∈ constrainedResidues x) :
    ∃! k : ℕ, k ∈ eternalShifts ∧ (primorial Q₀ : ℤ) ∣ (a : ℤ) + (k : ℤ) :=
  base_primorial_collapse hQ hx ha

/-- Exact finite-boundary prime-counting formula for residues congruent to an eternal shift `-k`
modulo `primorial y` with `floor(sqrt X) <= y`, and vanishing bias at `k = 0`. -/
theorem piRmc_eternal_shift_formula :
    shiftBias 0 = 0 ∧
    ∀ {X y a k : ℕ}, k ∈ eternalShifts → 55 ≤ X → Nat.sqrt X ≤ y →
      (primorial y : ℤ) ∣ (a : ℤ) + (k : ℤ) →
      piRmc X a = (Nat.primeCounting (X - k) : ℝ) + (shiftBias k : ℝ) :=
  ⟨shiftBias_zero, fun hk hX hy hd => piRmc_eq_primeCounting_add_shiftBias hk hX hy hd⟩

/-- Cardinality floor and unbounded prime-square spikes of `constrainedResidues x`:
`|C(x)| >= 44` for every `x >= 49`, while `|C(p^2)| >= 44 * (p - 1) + 1` for every prime `p >= 11`,
so `|C(x)|` is unbounded above. -/
theorem constrainedResidues_floor_and_prime_square_spikes :
    (∀ x : ℕ, 49 ≤ x → 44 ≤ (constrainedResidues x).card) ∧
    (∀ p : ℕ, p.Prime → 11 ≤ p → 44 * (p - 1) + 1 ≤ (constrainedResidues (p ^ 2)).card) ∧
    ¬ BddAbove (Set.range fun x : ℕ => (constrainedResidues x).card) := by
  refine ⟨fun _ => card_constrainedResidues_ge_44,
    fun _ => card_constrainedResidues_prime_sq_ge, fun ⟨B, hB⟩ => ?_⟩
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (max 11 (B + 2))
  have hp7 : 11 ≤ p := (le_max_left _ _).trans hgt
  have hpB : B + 2 ≤ p := (le_max_right _ _).trans hgt
  have h1 := card_constrainedResidues_prime_sq_ge hp hp7
  have h2 : (constrainedResidues (p ^ 2)).card ≤ B := hB ⟨p ^ 2, rfl⟩
  omega

/-- Quantitative asymptotic Chinese-remainder rigidity of the constrained residue space `C(x)`:
for all sufficiently large `x`, every `a in C(x)` coincides modulo
`primorial(floor(sqrt x - 2 * x^{15/32}))` with `-k` for a unique eternal shift `k in E`; in
particular `|C(x)| = 44` whenever no prime lies in `(sqrt x - 2 * x^{15/32}, sqrt x]`. -/
theorem constrainedResidues_asymptotic_crt_rigidity :
    ∃ X₀ : ℕ, 49 ≤ X₀ ∧ ∀ x : ℕ, X₀ ≤ x →
      (∀ a ∈ constrainedResidues x, ∃! k : ℕ, k ∈ eternalShifts ∧
        (primorial ⌊Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)⌋₊ : ℤ) ∣
          (a : ℤ) + (k : ℤ)) ∧
      ((∀ p : ℕ, p.Prime → p ≤ Nat.sqrt x →
          (p : ℝ) ≤ Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)) →
        (constrainedResidues x).card = 44) := by
  obtain ⟨X₀, hX₀, hrig⟩ := quantitative_crt_rigidity
  refine ⟨X₀, hX₀, fun x hx => ⟨hrig x hx, fun hgap => ?_⟩⟩
  refine card_constrainedResidues_eq_44_of_collapse (hX₀.trans hx) fun a ha => ?_
  obtain ⟨k, ⟨hk, hdiv⟩, _⟩ := hrig x hx a ha
  have hpeq : primorial (Nat.sqrt x) =
      primorial ⌊Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)⌋₊ := by
    unfold primorial; congr 1; ext p
    simp only [mem_primes_le]
    refine ⟨fun ⟨hp, hpr⟩ => ⟨Nat.le_floor (hgap p hpr hp), hpr⟩, fun ⟨hp, hpr⟩ => ⟨?_, hpr⟩⟩
    by_cases hnn : 0 ≤ Real.sqrt (x : ℝ) - 2 * (x : ℝ) ^ ((15 : ℝ) / 32)
    · have hxp : 0 ≤ (x : ℝ) ^ ((15 : ℝ) / 32) := by positivity
      have h1 : (p : ℝ) ≤ Real.sqrt (x : ℝ) :=
        ((Nat.le_floor_iff hnn).mp hp).trans (by linarith)
      have hsq : (p : ℝ) ^ 2 ≤ (x : ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mp h1
      rw [sq] at hsq; exact Nat.le_sqrt.mpr (by exact_mod_cast hsq)
    · rw [Nat.floor_of_nonpos (by linarith)] at hp; exact absurd hpr.pos (by omega)
  exact ⟨k, hk, hpeq ▸ hdiv⟩

/-- Uniform power-saving collapse of both individual trajectories `piRmc x a` and their conditional
expectation `expectedPiRmc x` to the true prime-counting function `Nat.primeCounting x`. -/
theorem piRmc_uniform_power_saving_collapse :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (∀ a ∈ constrainedResidues x,
        |piRmc x a - (Nat.primeCounting x : ℝ)| ≤ 5 * (x : ℝ) ^ ((31 : ℝ) / 32)) ∧
      |expectedPiRmc x - (Nat.primeCounting x : ℝ)| ≤ 5 * (x : ℝ) ^ ((31 : ℝ) / 32) := by
  obtain ⟨X₀, _, h⟩ := uniform_power_saving_collapse
  exact ⟨X₀, h⟩

/-- Main theorem (resolving MathOverflow question 233199): the expected value of the constrained
Eratosthenes random model of primes satisfies `E[pi_{rm_c}(x)] ~ x / log x` as `x -> infty`. -/
theorem mathoverflow_233199 :
    Filter.Tendsto
      (fun x : ℕ => expectedPiRmc x / ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds 1) := by
  have hpnt := analytic_prime_number_theorem.2.2
  obtain ⟨X₀, hcol⟩ := piRmc_uniform_power_saving_collapse
  have herr : Filter.Tendsto
      (fun x : ℕ => (expectedPiRmc x - (Nat.primeCounting x : ℝ)) /
        ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun x : ℕ => 5 * (Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 32)))
        Filter.atTop (nhds 0) := by
      have hz : Filter.Tendsto (fun t : ℝ => Real.log t / t ^ ((1 : ℝ) / 32))
          Filter.atTop (nhds 0) :=
        Asymptotics.IsLittleO.tendsto_div_nhds_zero
          (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 32 by norm_num))
      simpa using (hz.comp tendsto_natCast_atTop_atTop).const_mul 5
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop (max X₀ 3)] with x hx
    have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
    have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hL_pos : 0 < Real.log (x : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |expectedPiRmc x - (Nat.primeCounting x : ℝ)| / ((x : ℝ) / Real.log (x : ℝ))
        ≤ (5 * (x : ℝ) ^ ((31 : ℝ) / 32)) / ((x : ℝ) / Real.log (x : ℝ)) :=
          div_le_div_of_nonneg_right (hcol x hxX).2 (by positivity)
      _ = 5 * (Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 32)) := by
          have hsp : (x : ℝ) = (x : ℝ) ^ ((31 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          conv_lhs => arg 2; arg 1; rw [hsp]
          have hne1 : (x : ℝ) ^ ((31 : ℝ) / 32) ≠ 0 := by positivity
          have hne2 : (x : ℝ) ^ ((1 : ℝ) / 32) ≠ 0 := by positivity
          field_simp
  have hsum := hpnt.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with x _
  rw [← add_div]; ring1

/-- Resolution of the uniform pointwise trajectory conjecture of `user45947`: the worst-case
relative discrepancy `max_{a in C(x)} |piRmc x a / (x / log x) - 1|` converges to `0` as
`x -> infty`. -/
theorem piRmc_uniform_trajectory_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ∀ a ∈ constrainedResidues x,
        |piRmc x a / ((x : ℝ) / Real.log (x : ℝ)) - 1| < ε := by
  intro ε hε
  have hpnt := analytic_prime_number_theorem.2.2
  obtain ⟨X₀, hcol⟩ := piRmc_uniform_power_saving_collapse
  have hdom : Filter.Tendsto
      (fun x : ℕ => 5 * (Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 32)))
      Filter.atTop (nhds 0) := by
    have hz : Filter.Tendsto (fun t : ℝ => Real.log t / t ^ ((1 : ℝ) / 32))
        Filter.atTop (nhds 0) :=
      Asymptotics.IsLittleO.tendsto_div_nhds_zero
        (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 32 by norm_num))
    simpa using (hz.comp tendsto_natCast_atTop_atTop).const_mul 5
  filter_upwards [Filter.eventually_ge_atTop (max X₀ 3),
    (Metric.tendsto_nhds.mp hpnt (ε / 2) (half_pos hε)),
    hdom.eventually (gt_mem_nhds (half_pos hε))] with x hx hp hd a ha
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_pos : 0 < Real.log (x : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  rw [Real.dist_eq] at hp
  have h1 : |(piRmc x a - (Nat.primeCounting x : ℝ)) / ((x : ℝ) / Real.log (x : ℝ))| ≤
      5 * (Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 32)) := by
    rw [abs_div, abs_of_pos (div_pos hx_pos hL_pos)]
    calc |piRmc x a - (Nat.primeCounting x : ℝ)| / ((x : ℝ) / Real.log (x : ℝ))
        ≤ (5 * (x : ℝ) ^ ((31 : ℝ) / 32)) / ((x : ℝ) / Real.log (x : ℝ)) :=
          div_le_div_of_nonneg_right ((hcol x hxX).1 a ha) (by positivity)
      _ = 5 * (Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 32)) := by
          have hsp : (x : ℝ) = (x : ℝ) ^ ((31 : ℝ) / 32) * (x : ℝ) ^ ((1 : ℝ) / 32) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          conv_lhs => arg 2; arg 1; rw [hsp]
          field_simp
  have htri : |piRmc x a / ((x : ℝ) / Real.log (x : ℝ)) - 1| ≤
      |(piRmc x a - (Nat.primeCounting x : ℝ)) / ((x : ℝ) / Real.log (x : ℝ))| +
      |(Nat.primeCounting x : ℝ) / ((x : ℝ) / Real.log (x : ℝ)) - 1| := by
    rw [show piRmc x a / ((x : ℝ) / Real.log (x : ℝ)) - 1 =
      (piRmc x a - (Nat.primeCounting x : ℝ)) / ((x : ℝ) / Real.log (x : ℝ)) +
      ((Nat.primeCounting x : ℝ) / ((x : ℝ) / Real.log (x : ℝ)) - 1) by ring]
    exact abs_add_le _ _
  linarith

/-- Unconstrained Eratosthenes random-model asymptotic and strict Mertens separation:
`E[pi_{rm}(x)] ~ 2 * exp(-gamma) * x / log x` with `2 * exp(-gamma) > 1`, so
`E[pi_{rm_c}(x)] / E[pi_{rm}(x)] -> exp(gamma) / 2 < 1`. -/
theorem unconstrained_asymptotic_and_strict_separation :
    (∀ x : ℕ, expectedPiRm x =
      (∑ n ∈ Finset.Icc 1 x,
        ∏ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime, (1 - 1 / (p : ℝ))) - 1) ∧
    Filter.Tendsto
      (fun x : ℕ => expectedPiRm x / ((x : ℝ) / Real.log (x : ℝ)))
      Filter.atTop (nhds (2 * Real.exp (-Real.eulerMascheroniConstant))) ∧
    1 < 2 * Real.exp (-Real.eulerMascheroniConstant) ∧
    Filter.Tendsto (fun x : ℕ => expectedPiRmc x / expectedPiRm x)
      Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant / 2)) := by
  obtain ⟨hu, hgt⟩ := expectedPiRm_asymptotic_aux
  refine ⟨expectedPiRm_eq_mertens_sum, hu, hgt, ?_⟩
  have hne : 2 * Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := by linarith
  have hdiv := mathoverflow_233199.div hu hne
  have hval : 1 / (2 * Real.exp (-Real.eulerMascheroniConstant)) =
      Real.exp Real.eulerMascheroniConstant / 2 := by
    rw [Real.exp_neg]; field_simp
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with x hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_pos : 0 < Real.log (x : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hscale : (x : ℝ) / Real.log (x : ℝ) ≠ 0 := div_ne_zero hx_pos.ne' hL_pos.ne'
  change (expectedPiRmc x / ((x : ℝ) / Real.log (x : ℝ))) /
      (expectedPiRm x / ((x : ℝ) / Real.log (x : ℝ))) = expectedPiRmc x / expectedPiRm x
  exact div_div_div_cancel_right₀ hscale _ _

end Mathoverflow233199

theorem OMA.solution : type_of% @OMA.S_mo_233199.main :=
  Mathoverflow233199.mathoverflow_233199
