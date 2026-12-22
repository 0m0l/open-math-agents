import OMAReductions.R_Erdos312_erdos_312_R1
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Reduction Erdos312.erdos_312.R1.H2.R2 of step Erdos312.erdos_312.R1.H2
-- Credit: @DanieleCorso
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos312.erdos_312.R1.H1.R1.lean (via LTS Wiki)
-- Unconditionally resolves four regimes of stable composite multisets:
-- (1) small K <= 8 via greedy packing,
-- (2) large denominators >= exp(c*K) via maximal-subsum excision,
-- (3) small composites n <= K^2 via minFac <= sqrt(n) and sum_{n<=N} 1/sqrt(n) <= 2*sqrt(N),
-- (4) all singleton composites (including every even composite, since 2 | n => count n < 2)
--     via bounded_multiplicity, and
-- (5) all prime-power composites n = p^k (k >= 2) via the telescoping harmonic bound
--     sum_{k>=2} (p - 1)/p^k <= 1/p.
-- Splits the remaining repeated, bounded-window (K^2 < n < exp(c*K)), non-prime-power
-- composites into squarefree (H1) and non-squarefree (H2).

namespace OMA.R_Erdos312_erdos_312_R1_H2_R2

/-- Squarefree repeated bounded-window compressed composites: every denominator `n` is a
squarefree composite in `(K^2, exp(c*K))` with multiplicity at least `2` and strictly less
than every prime divisor `p ∣ n`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n ∧ Squarefree n ∧
      K ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c * K)) →
    (∀ n ∈ A, 2 ≤ A.count n) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Non-squarefree, non-prime-power repeated bounded-window compressed composites: every
denominator `n` is a non-squarefree, non-prime-power composite in `(K^2, exp(c*K))` with
multiplicity at least `2` and strictly less than every prime divisor `p ∣ n`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ IsPrimePow n ∧ ¬ Squarefree n ∧
      K ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c * K)) →
    (∀ n ∈ A, 2 ≤ A.count n) →
    (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

open Multiset BigOperators

private lemma mass_zero : ((0 : Multiset ℕ).map (fun n : ℕ => (n : ℝ)⁻¹)).sum = 0 := by simp

private lemma mass_cons (n : ℕ) (A : Multiset ℕ) :
    ((n ::ₘ A).map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (n : ℝ)⁻¹ + (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  simp

private lemma mass_add (A B : Multiset ℕ) :
    ((A + B).map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum + (B.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  simp

private lemma mass_nonneg (A : Multiset ℕ) :
    0 ≤ (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hx
  positivity

private lemma mass_mono {A B : Multiset ℕ} (h : A ≤ B) :
    (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ (B.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [mass_add]
  exact le_add_of_nonneg_right (mass_nonneg C)

private lemma mass_eq_sum_toFinset (M : Multiset ℕ) :
    (M.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
      ∑ n ∈ M.toFinset, (M.count n : ℝ) * (n : ℝ)⁻¹ := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [mass_cons, ih]
    by_cases ha : a ∈ M
    · have hfin : (a ::ₘ M).toFinset = M.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun h' => h' ▸ ha) id, Or.inr⟩
      rw [hfin]
      have haF : a ∈ M.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ haF, ← Finset.add_sum_erase _ _ haF]
      have herase :
          ∑ x ∈ M.toFinset.erase a, ((a ::ₘ M).count x : ℝ) * (x : ℝ)⁻¹ =
            ∑ x ∈ M.toFinset.erase a, (M.count x : ℝ) * (x : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        rw [Multiset.count_cons_of_ne hne]
      rw [herase, Multiset.count_cons_self]
      push_cast
      ring
    · have hfin : (a ::ₘ M).toFinset = insert a M.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_insert]
      have haF : a ∉ M.toFinset := by simpa [Multiset.mem_toFinset] using ha
      rw [hfin, Finset.sum_insert haF, Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
      have hrest :
          ∑ x ∈ M.toFinset, ((a ::ₘ M).count x : ℝ) * (x : ℝ)⁻¹ =
            ∑ x ∈ M.toFinset, (M.count x : ℝ) * (x : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]
      push_cast
      ring

private lemma greedy (A : Multiset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ δ) (z : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ∧
      (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    simp only [mass_zero] at hs
    exact ⟨0, le_rfl, by simp; linarith, by simpa using hz⟩
  | cons n A ih =>
    by_cases h : z < (n : ℝ)⁻¹
    · have hn := hA n (Multiset.mem_cons_self n A)
      exact ⟨0, Multiset.zero_le _, by simp; linarith, by simpa using hz⟩
    · have hA' : ∀ k ∈ A, (k : ℝ)⁻¹ ≤ δ :=
        fun k hk => hA k (Multiset.mem_cons_of_mem hk)
      have hs' : z - (n : ℝ)⁻¹ ≤ (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
        rw [mass_cons] at hs
        linarith
      obtain ⟨S, hS, hlo, hup⟩ := ih hA' (z - (n : ℝ)⁻¹) (by linarith) hs'
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hS, ?_, ?_⟩ <;>
        rw [mass_cons] <;> linarith

/-- Maximal-subsum excision on multisets: either there is already a subsum in `(1 - ε, 1]`,
or deleting a maximal valid sub-multiset `S₀` leaves `T ≤ A` of mass `> K - 1` whose every
element satisfies `(n : ℝ) < ε⁻¹`. -/
lemma excise_maximal_subsum_multiset (A : Multiset ℕ) (K ε : ℝ) (hε : 0 < ε)
    (hpos : ∀ n ∈ A, 0 < n) (htotal : K < (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum) :
    (∃ S ≤ A, 1 - ε < (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ∧
      (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 1) ∨
    (∃ T ≤ A, K - 1 < (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ∧
      ∀ n ∈ T, (n : ℝ) < ε⁻¹) := by
  classical
  let valid : Finset (Multiset ℕ) :=
    A.powerset.toFinset.filter (fun S => (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 1)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      (Multiset.zero_le A)), by simp⟩⟩
  obtain ⟨S₀, hS₀mem, hS₀max⟩ :=
    Finset.exists_max_image valid (fun S => (S.map (fun m : ℕ => (m : ℝ)⁻¹)).sum) hvalid_ne
  have hS₀leA : S₀ ≤ A := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp
    (Finset.mem_filter.mp hS₀mem).1)
  have hS₀mass : (S₀.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 1 := (Finset.mem_filter.mp hS₀mem).2
  by_cases hhit : 1 - ε < (S₀.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · exact Or.inl ⟨S₀, hS₀leA, hhit, hS₀mass⟩
  right
  have hgap : ε ≤ 1 - (S₀.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    have hle := le_of_not_gt hhit
    linarith
  let T : Multiset ℕ := A - S₀
  have hST : S₀ + T = A := add_tsub_cancel_of_le hS₀leA
  have hTleA : T ≤ A := Multiset.le_iff_exists_add.mpr ⟨S₀, by rw [add_comm, hST]⟩
  refine ⟨T, hTleA, ?_, ?_⟩
  · have hsplit : (S₀.map (fun m : ℕ => (m : ℝ)⁻¹)).sum + (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (A.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, hST]
    linarith
  · intro n hnT
    by_contra hbig
    have hge : ε⁻¹ ≤ (n : ℝ) := le_of_not_gt hbig
    have hinv_le : (n : ℝ)⁻¹ ≤ ε := by
      have h1 := inv_anti₀ (inv_pos.mpr hε) hge
      simpa [inv_inv] using h1
    have hcons_le : n ::ₘ S₀ ≤ A := by
      have h1 : ({n} : Multiset ℕ) ≤ T := Multiset.singleton_le.mpr hnT
      have h2 : S₀ + ({n} : Multiset ℕ) ≤ S₀ + T := Multiset.add_le_add_left h1
      rw [hST, add_comm, Multiset.singleton_add] at h2
      exact h2
    have hvalid_ins : n ::ₘ S₀ ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.mem_powerset.mpr hcons_le), ?_⟩
      rw [mass_cons]
      linarith
    have hmax := hS₀max (n ::ₘ S₀) hvalid_ins
    rw [mass_cons] at hmax
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hpos n (Multiset.mem_of_le hTleA hnT))
    linarith

/-- Elementary upper bound `∑_{n=1}^N 1/√n <= 2 √N`. -/
private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) N, (Real.sqrt (n : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (1 : ℕ) (N + 1) = insert (N + 1) (Finset.Icc (1 : ℕ) N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc (1 : ℕ) N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    let a : ℝ := Real.sqrt ((N + 1 : ℕ) : ℝ)
    let b : ℝ := Real.sqrt (N : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hdiff : (a - b) * (a + b) = 1 := by
      have h1 : a ^ 2 - b ^ 2 = 1 := by
        rw [ha_sq, hb_sq]
        push_cast
        ring
      nlinarith
    have hstep : a⁻¹ ≤ 2 * (a - b) := by
      have hmul : 1 ≤ 2 * a * (a - b) := by nlinarith
      rw [inv_le_iff_one_le_mul₀' ha_pos]
      linarith
    have hgoal : a⁻¹ + 2 * b ≤ 2 * a := by linarith
    linarith

private lemma minFac_mul_self_le {n : ℕ} (h2 : 2 ≤ n) (hnotprime : ¬ Nat.Prime n) :
    n.minFac * n.minFac ≤ n := by
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd n
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · rw [mul_zero] at hq; omega
    · rw [mul_one] at hq; exact hnotprime (hq ▸ hp)
  have hqdvd : q ∣ n := ⟨n.minFac, by rw [mul_comm]; exact hq⟩
  have hle : n.minFac ≤ q := Nat.minFac_le_of_dvd hq2 hqdvd
  calc n.minFac * n.minFac ≤ n.minFac * q := Nat.mul_le_mul_left n.minFac hle
    _ = n := hq.symm

/-- Any stable multiset of composites supported on `[2, N]` has total reciprocal mass at most
`2 √N`, because every composite satisfies `count n < minFac n <= √n`. -/
lemma small_composites_mass_le (T : Multiset ℕ) (N : ℕ)
    (hcomp : ∀ n ∈ T, 2 ≤ n ∧ ¬ Nat.Prime n)
    (hstable : ∀ n ∈ T, ∀ p : ℕ, Nat.Prime p → p ∣ n → T.count n < p)
    (hleN : ∀ n ∈ T, n ≤ N) :
    (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 2 * Real.sqrt (N : ℝ) := by
  classical
  rw [mass_eq_sum_toFinset]
  have hsub : T.toFinset ⊆ Finset.Icc (1 : ℕ) N := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    exact Finset.mem_Icc.mpr ⟨by have := (hcomp n hnT).1; omega, hleN n hnT⟩
  have hterm : ∀ n ∈ T.toFinset, (T.count n : ℝ) * (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    have h2 : 2 ≤ n := (hcomp n hnT).1
    have hnotp : ¬ Nat.Prime n := (hcomp n hnT).2
    have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hcnt : T.count n < n.minFac := hstable n hnT n.minFac hp (Nat.minFac_dvd n)
    have hsq : n.minFac * n.minFac ≤ n := minFac_mul_self_le h2 hnotp
    have hcnt_le_sqrt : (T.count n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : T.count n * T.count n ≤ n := by
        calc T.count n * T.count n ≤ n.minFac * n.minFac :=
              Nat.mul_le_mul hcnt.le hcnt.le
          _ ≤ n := hsq
      have h2R : ((T.count n * T.count n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      push_cast at h2R
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    calc (T.count n : ℝ) * (n : ℝ)⁻¹
        ≤ Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcnt_le_sqrt (by positivity)
      _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by rw [← hn_eq]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  calc ∑ n ∈ T.toFinset, (T.count n : ℝ) * (n : ℝ)⁻¹
      ≤ ∑ n ∈ T.toFinset, (Real.sqrt (n : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) N, (Real.sqrt (n : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_sqrt_le N

/-- Telescoping geometric sum: `∑_{2 <= k < N + 2} (p - 1) / p^k = 1/p - 1/p^(N+1)`. -/
private lemma telescoping_prime_pow (p : ℕ) (hp : 2 ≤ p) (N : ℕ) :
    ∑ k ∈ Finset.Ico (2 : ℕ) (N + 2), ((p : ℝ) - 1) * ((p : ℝ) ^ k)⁻¹ =
      (p : ℝ)⁻¹ - ((p : ℝ) ^ (N + 1))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Ico (2 : ℕ) (N + 3) = insert (N + 2) (Finset.Ico (2 : ℕ) (N + 2)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : N + 2 ∉ Finset.Ico (2 : ℕ) (N + 2) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [show N + 1 + 1 = N + 2 by omega, pow_succ (p : ℝ) (N + 1)]
    field_simp
    ring

/-- Unconditional resolution of all singleton-multiplicity (`count <= 1`) multisets of integers
`>= 2` with explicit exponent `1 / 8`. Adapted from `Erdos312.erdos_312.R1.H1.R1`. -/
lemma singleton_multiplicity_approx :
    ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n) → (∀ n : ℕ, A.count n ≤ 1) →
      K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
      ∃ S ≤ A, 1 - Real.exp (-((1 / 8 : ℝ) * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
        (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  classical
  intro K hK A hA hcnt hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 4
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hA n hn))
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have he := Real.add_one_le_exp (-((1 / 8 : ℝ) * K))
    exact ⟨S, hS, by linarith, hup⟩
  · let X : ℝ := Real.exp ((1 / 8 : ℝ) * K)
    let B : Multiset ℕ := A.filter (fun n : ℕ => (n : ℝ) ≤ X)
    let C : Multiset ℕ := A.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X)
    have hXp : 0 < X := Real.exp_pos _
    have hX1 : 1 ≤ X := Real.one_le_exp_iff.mpr (by positivity)
    have hBsub : B ≤ A := Multiset.filter_le _ _
    have hCsub : C ≤ A := Multiset.filter_le _ _
    have hBC : B + C = A := Multiset.filter_add_not _ _
    have hBIcc : B ≤ (Finset.Icc (1 : ℕ) ⌊X⌋₊).val := by
      apply Multiset.le_iff_count.mpr
      intro n
      by_cases hn : n ∈ B
      · have hnA := Multiset.mem_of_le hBsub hn
        have hmem : n ∈ Finset.Icc (1 : ℕ) ⌊X⌋₊ := Finset.mem_Icc.mpr
          ⟨by have := hA n hnA; omega, (Nat.le_floor_iff hXp.le).mpr (Multiset.mem_filter.mp hn).2⟩
        rw [Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr hmem)]
        exact (Multiset.count_le_of_le n hBsub).trans (hcnt n)
      · simp [Multiset.count_eq_zero.mpr hn]
    have hBmass : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 + (1 / 8 : ℝ) * K := by
      calc (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
          ≤ ((Finset.Icc (1 : ℕ) ⌊X⌋₊).val.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := mass_mono hBIcc
        _ = (harmonic ⌊X⌋₊ : ℝ) := by
            simp [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ 1 + Real.log X := harmonic_floor_le_one_add_log X hX1
        _ = 1 + (1 / 8 : ℝ) * K := by rw [Real.log_exp]
    have hCmass : 1 ≤ (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
      have htot : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum + (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
          (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
        rw [← mass_add, hBC]
      linarith
    have hcoin : ∀ n ∈ C, (n : ℝ)⁻¹ ≤ Real.exp (-((1 / 8 : ℝ) * K)) := by
      intro n hn
      have hnX : X < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hn).2
      calc (n : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ hXp hnX.le
        _ = Real.exp (-((1 / 8 : ℝ) * K)) := (Real.exp_neg _).symm
    obtain ⟨S, hS, hlo, hup⟩ := greedy C (Real.exp (-((1 / 8 : ℝ) * K))) (Real.exp_pos _)
      hcoin 1 zero_le_one hCmass
    exact ⟨S, hS.trans hCsub, hlo, hup⟩

/-- Unconditional resolution of all stable prime-power composite multisets (`IsPrimePow n`,
`¬ Nat.Prime n`) with explicit exponent `1 / 8`: grouping by `n.minFac` and applying the
telescoping sum `∑_{k>=2} (p - 1)/p^k <= 1/p` bounds the mass below `X` by `H_{⌊X⌋}`. -/
lemma prime_power_composites_approx :
    ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ Nat.Prime n ∧ IsPrimePow n) →
      (∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) →
      K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
      ∃ S ≤ A, 1 - Real.exp (-((1 / 8 : ℝ) * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
        (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  classical
  intro K hK A hA hstable hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 4
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hA n hn).1)
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have he := Real.add_one_le_exp (-((1 / 8 : ℝ) * K))
    exact ⟨S, hS, by linarith, hup⟩
  · let X : ℝ := Real.exp ((1 / 8 : ℝ) * K)
    let N : ℕ := ⌊X⌋₊
    let B : Multiset ℕ := A.filter (fun n : ℕ => (n : ℝ) ≤ X)
    let C : Multiset ℕ := A.filter (fun n : ℕ => ¬ (n : ℝ) ≤ X)
    have hXp : 0 < X := Real.exp_pos _
    have hX1 : 1 ≤ X := Real.one_le_exp_iff.mpr (by positivity)
    have hBsub : B ≤ A := Multiset.filter_le _ _
    have hCsub : C ≤ A := Multiset.filter_le _ _
    have hBC : B + C = A := Multiset.filter_add_not _ _
    have hmaps : ∀ n ∈ B.toFinset, n.minFac ∈ Finset.Icc (2 : ℕ) N := by
      intro n hn
      have hnB : n ∈ B := Multiset.mem_toFinset.mp hn
      have hnA : n ∈ A := Multiset.mem_of_le hBsub hnB
      have h2 : 2 ≤ n := (hA n hnA).1
      have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hnN : n ≤ N := (Nat.le_floor_iff hXp.le).mpr (Multiset.mem_filter.mp hnB).2
      exact Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.minFac_le (by omega)).trans hnN⟩
    have hfiber : ∀ p ∈ Finset.Icc (2 : ℕ) N,
        ∑ n ∈ B.toFinset.filter (fun n => n.minFac = p), (B.count n : ℝ) * (n : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := by
      intro p hpIcc
      let F : Finset ℕ := B.toFinset.filter (fun n => n.minFac = p)
      by_cases hFne : F.Nonempty
      · obtain ⟨n₀, hn₀F⟩ := hFne
        have hn₀B : n₀ ∈ B := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hn₀F).1
        have hn₀A : n₀ ∈ A := Multiset.mem_of_le hBsub hn₀B
        have h2n₀ : 2 ≤ n₀ := (hA n₀ hn₀A).1
        have hp_eq : n₀.minFac = p := (Finset.mem_filter.mp hn₀F).2
        have hp_prime : Nat.Prime p := hp_eq ▸ Nat.minFac_prime (by omega)
        have hFsub : F ⊆ (Finset.Ico (2 : ℕ) (N + 2)).image (fun k => p ^ k) := by
          intro n hnF
          have hnB : n ∈ B := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hnF).1
          have hnA : n ∈ A := Multiset.mem_of_le hBsub hnB
          have hmin : n.minFac = p := (Finset.mem_filter.mp hnF).2
          have hnN : n ≤ N := (Nat.le_floor_iff hXp.le).mpr (Multiset.mem_filter.mp hnB).2
          obtain ⟨q, k, hq_prime, hk_pos, hqk⟩ := (isPrimePow_nat_iff n).mp (hA n hnA).2.2
          have hpdvd_qk : p ∣ q ^ k := hqk.symm ▸ (hmin ▸ Nat.minFac_dvd n)
          have hpdvd_q : p ∣ q := hp_prime.dvd_of_dvd_pow hpdvd_qk
          have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpdvd_q
          subst hpq
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            subst hk1
            rw [pow_one] at hqk
            exact (hA n hnA).2.1 (hqk ▸ hp_prime)
          have hklt : k < N + 2 := by
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_prime.two_le k
            omega
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk2, hklt⟩, hqk⟩
        have hFterm : ∀ n ∈ F, (B.count n : ℝ) * (n : ℝ)⁻¹ ≤ ((p : ℝ) - 1) * (n : ℝ)⁻¹ := by
          intro n hnF
          have hnB : n ∈ B := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hnF).1
          have hnA : n ∈ A := Multiset.mem_of_le hBsub hnB
          have hmin : n.minFac = p := (Finset.mem_filter.mp hnF).2
          have hpdvd : p ∣ n := hmin ▸ Nat.minFac_dvd n
          have hcnt_lt : B.count n < p :=
            lt_of_le_of_lt (Multiset.count_le_of_le n hBsub) (hstable n hnA p hp_prime hpdvd)
          have hcnt_le : (B.count n : ℝ) ≤ (p : ℝ) - 1 := by
            have hnat : B.count n + 1 ≤ p := hcnt_lt
            have hR : ((B.count n + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
            push_cast at hR
            linarith
          exact mul_le_mul_of_nonneg_right hcnt_le (by positivity)
        have hp_nonneg : 0 ≤ (p : ℝ) - 1 := by
          have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          linarith
        calc ∑ n ∈ F, (B.count n : ℝ) * (n : ℝ)⁻¹
            ≤ ∑ n ∈ F, ((p : ℝ) - 1) * (n : ℝ)⁻¹ := Finset.sum_le_sum hFterm
          _ ≤ ∑ n ∈ (Finset.Ico (2 : ℕ) (N + 2)).image (fun k => p ^ k),
                ((p : ℝ) - 1) * (n : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hFsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.Ico (2 : ℕ) (N + 2), ((p : ℝ) - 1) * ((p : ℝ) ^ k)⁻¹ := by
              rw [Finset.sum_image (fun x _ y _ hxy => Nat.pow_right_injective hp_prime.two_le hxy)]
              apply Finset.sum_congr rfl
              intro k _
              push_cast
              rfl
          _ = (p : ℝ)⁻¹ - ((p : ℝ) ^ (N + 1))⁻¹ := telescoping_prime_pow p hp_prime.two_le N
          _ ≤ (p : ℝ)⁻¹ := by
              have hnn : (0 : ℝ) ≤ ((p : ℝ) ^ (N + 1))⁻¹ := by positivity
              linarith
      · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
        simp only [F] at hFempty
        rw [hFempty, Finset.sum_empty]
        positivity
    have hBmass : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 + (1 / 8 : ℝ) * K := by
      have hIcc_sub : Finset.Icc (2 : ℕ) N ⊆ Finset.Icc (1 : ℕ) N := by
        intro x hx
        simp only [Finset.mem_Icc] at hx ⊢
        omega
      calc (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum
          = ∑ n ∈ B.toFinset, (B.count n : ℝ) * (n : ℝ)⁻¹ := mass_eq_sum_toFinset B
        _ = ∑ p ∈ Finset.Icc (2 : ℕ) N,
              ∑ n ∈ B.toFinset.filter (fun n => n.minFac = p), (B.count n : ℝ) * (n : ℝ)⁻¹ :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ ∑ p ∈ Finset.Icc (2 : ℕ) N, (p : ℝ)⁻¹ := Finset.sum_le_sum hfiber
        _ ≤ ∑ p ∈ Finset.Icc (1 : ℕ) N, (p : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ => by positivity)
        _ = (harmonic N : ℝ) := by
            simp [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ 1 + Real.log X := harmonic_floor_le_one_add_log X hX1
        _ = 1 + (1 / 8 : ℝ) * K := by rw [Real.log_exp]
    have hCmass : 1 ≤ (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
      have htot : (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum + (C.map (fun n : ℕ => (n : ℝ)⁻¹)).sum =
          (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
        rw [← mass_add, hBC]
      linarith
    have hcoin : ∀ n ∈ C, (n : ℝ)⁻¹ ≤ Real.exp (-((1 / 8 : ℝ) * K)) := by
      intro n hn
      have hnX : X < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hn).2
      calc (n : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ hXp hnX.le
        _ = Real.exp (-((1 / 8 : ℝ) * K)) := (Real.exp_neg _).symm
    obtain ⟨S, hS, hlo, hup⟩ := greedy C (Real.exp (-((1 / 8 : ℝ) * K))) (Real.exp_pos _)
      hcoin 1 zero_le_one hCmass
    exact ⟨S, hS.trans hCsub, hlo, hup⟩

private lemma stable_sub {A B : Multiset ℕ} (hBA : B ≤ A)
    (hA : ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) :
    ∀ n ∈ B, ∀ p : ℕ, Nat.Prime p → p ∣ n → B.count n < p := by
  intro n hn p hp hpn
  exact lt_of_le_of_lt (Multiset.count_le_of_le n hBA)
    (hA n (Multiset.mem_of_le hBA hn) p hp hpn)

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨c1, hc1, hSqf⟩ := h1
  obtain ⟨c2, hc2, hNsqf⟩ := h2
  let d : ℝ := min (min c1 c2) (1 / 8 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let c : ℝ := min ((1 / 8 : ℝ) * d) (1 / 16 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c ≤ (1 / 8 : ℝ) * d := min_le_left _ _
  have hc16 : c ≤ 1 / 16 := min_le_right _ _
  have hdc1 : d ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdc2 : d ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hd8 : d ≤ 1 / 8 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  intro K hK A hcomp hstable hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 8
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hcomp n hn).1)
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have hcK : c * K ≤ (1 / 2 : ℝ) := by
      calc c * K ≤ (1 / 16) * K := mul_le_mul_of_nonneg_right hc16 hKp.le
        _ ≤ (1 / 16) * 8 := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 1 / 2 := by norm_num
    have he := Real.add_one_le_exp (-(c * K))
    exact ⟨S, hS, by linarith, hup⟩
  have hKgt8 : 8 < K := lt_of_not_ge hsmall
  let K' : ℝ := (K - 1) / 6
  have hK'gt1 : 1 < K' := by dsimp [K']; linarith
  have hK'ge : (1 / 8 : ℝ) * K ≤ K' := by dsimp [K']; linarith
  have hmul_le : ∀ cs : ℝ, d ≤ cs → c * K ≤ cs * K' := by
    intro cs hcs
    calc c * K ≤ ((1 / 8 : ℝ) * d) * K := mul_le_mul_of_nonneg_right hcd hKp.le
      _ = d * ((1 / 8 : ℝ) * K) := by ring
      _ ≤ cs * K' := mul_le_mul hcs hK'ge (by positivity) (hd.trans_le hcs).le
  have hposA : ∀ n ∈ A, 0 < n := fun n hn => by have := (hcomp n hn).1; omega
  rcases excise_maximal_subsum_multiset A K (Real.exp (-(c * K))) (Real.exp_pos _) hposA hmass with
    hDone | ⟨T, hTA, hTmass, hTbound⟩
  · exact hDone
  have hTcomp : ∀ n ∈ T, 2 ≤ n ∧ ¬ Nat.Prime n := fun n hn => hcomp n (Multiset.mem_of_le hTA hn)
  have hTstable : ∀ n ∈ T, ∀ p : ℕ, Nat.Prime p → p ∣ n → T.count n < p := stable_sub hTA hstable
  have hTlt : ∀ n ∈ T, (n : ℝ) < Real.exp (c * K) := by
    intro n hn
    have h := hTbound n hn
    rwa [Real.exp_neg, inv_inv] at h
  let Tsmall : Multiset ℕ := T.filter (fun n => (n : ℝ) ≤ K' ^ 2)
  let Tbig : Multiset ℕ := T.filter (fun n => ¬ (n : ℝ) ≤ K' ^ 2)
  have hTsmall_sub : Tsmall ≤ T := Multiset.filter_le _ _
  have hTbig_sub : Tbig ≤ T := Multiset.filter_le _ _
  have hTsmall_mass : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 2 * K' := by
    let N : ℕ := ⌊K' ^ 2⌋₊
    have hleN : ∀ n ∈ Tsmall, n ≤ N := by
      intro n hn
      exact (Nat.le_floor_iff (by positivity : 0 ≤ K' ^ 2)).mpr (Multiset.mem_filter.mp hn).2
    have h1 := small_composites_mass_le Tsmall N
      (fun n hn => hTcomp n (Multiset.mem_of_le hTsmall_sub hn))
      (stable_sub hTsmall_sub hTstable) hleN
    have h2 : Real.sqrt (N : ℝ) ≤ K' := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (K' ^ 2) :=
            Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
        _ = K' := Real.sqrt_sq (by linarith)
    linarith
  have hTbig_mass : 4 * K' < (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    have hsplit : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    have h6K' : 6 * K' = K - 1 := by dsimp [K']; ring
    linarith
  have hTbig_comp : ∀ n ∈ Tbig, 2 ≤ n ∧ ¬ Nat.Prime n :=
    fun n hn => hTcomp n (Multiset.mem_of_le hTbig_sub hn)
  have hTbig_stable : ∀ n ∈ Tbig, ∀ p : ℕ, Nat.Prime p → p ∣ n → Tbig.count n < p :=
    stable_sub hTbig_sub hTstable
  let Tsing : Multiset ℕ := Tbig.filter (fun n => Tbig.count n ≤ 1)
  let Trep : Multiset ℕ := Tbig.filter (fun n => ¬ Tbig.count n ≤ 1)
  let Tpp : Multiset ℕ := Trep.filter IsPrimePow
  let Tnpp : Multiset ℕ := Trep.filter (fun n => ¬ IsPrimePow n)
  let Tsqf : Multiset ℕ := Tnpp.filter Squarefree
  let Tnsqf : Multiset ℕ := Tnpp.filter (fun n => ¬ Squarefree n)
  have hTsing_sub : Tsing ≤ Tbig := Multiset.filter_le _ _
  have hTrep_sub : Trep ≤ Tbig := Multiset.filter_le _ _
  have hTpp_sub : Tpp ≤ Trep := Multiset.filter_le _ _
  have hTnpp_sub : Tnpp ≤ Trep := Multiset.filter_le _ _
  have hTsqf_sub : Tsqf ≤ Tnpp := Multiset.filter_le _ _
  have hTnsqf_sub : Tnsqf ≤ Tnpp := Multiset.filter_le _ _
  have hTpp_big : Tpp ≤ Tbig := hTpp_sub.trans hTrep_sub
  have hTnpp_big : Tnpp ≤ Tbig := hTnpp_sub.trans hTrep_sub
  have hTsqf_big : Tsqf ≤ Tbig := hTsqf_sub.trans hTnpp_big
  have hTnsqf_big : Tnsqf ≤ Tbig := hTnsqf_sub.trans hTnpp_big
  have h4mass :
      (Tsing.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tpp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tnsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    have h1 : (Tsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Tnsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (Tnpp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    have h2 : (Tpp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Tnpp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (Trep.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    have h3 : (Tsing.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Trep.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    linarith
  by_cases hSingM : K' < (Tsing.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hSing_cnt : ∀ n : ℕ, Tsing.count n ≤ 1 := by
      intro n
      by_cases hn : n ∈ Tsing
      · exact (Multiset.count_le_of_le n hTsing_sub).trans (Multiset.mem_filter.mp hn).2
      · simp [Multiset.count_eq_zero.mpr hn]
    obtain ⟨S, hS, hlo, hup⟩ := singleton_multiplicity_approx K' hK'gt1 Tsing
      (fun n hn => (hTbig_comp n (Multiset.mem_of_le hTsing_sub hn)).1) hSing_cnt hSingM
    have hexp : Real.exp (-((1 / 8 : ℝ) * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le (1 / 8) hd8))
    exact ⟨S, hS.trans (hTsing_sub.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  by_cases hPpM : K' < (Tpp.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hPp_el : ∀ n ∈ Tpp, 2 ≤ n ∧ ¬ Nat.Prime n ∧ IsPrimePow n := by
      intro n hn
      have hc' := hTbig_comp n (Multiset.mem_of_le hTpp_big hn)
      exact ⟨hc'.1, hc'.2, (Multiset.mem_filter.mp hn).2⟩
    obtain ⟨S, hS, hlo, hup⟩ := prime_power_composites_approx K' hK'gt1 Tpp hPp_el
      (stable_sub hTpp_big hTbig_stable) hPpM
    have hexp : Real.exp (-((1 / 8 : ℝ) * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le (1 / 8) hd8))
    exact ⟨S, hS.trans (hTpp_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  have hTrep_cnt : ∀ n ∈ Trep, 2 ≤ Trep.count n := by
    intro n hn
    have hmem := Multiset.mem_filter.mp hn
    have hcnt_eq : Trep.count n = Tbig.count n := Multiset.count_filter_of_pos hmem.2
    rw [hcnt_eq]
    have hnot : ¬ Tbig.count n ≤ 1 := hmem.2
    omega
  have hTnpp_cnt : ∀ n ∈ Tnpp, 2 ≤ Tnpp.count n := by
    intro n hn
    have hmem := Multiset.mem_filter.mp hn
    have hcnt_eq : Tnpp.count n = Trep.count n := Multiset.count_filter_of_pos hmem.2
    exact hcnt_eq ▸ hTrep_cnt n hmem.1
  by_cases hSqfM : K' < (Tsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hcut : Real.exp (c * K) ≤ Real.exp (c1 * K') := Real.exp_le_exp.mpr (hmul_le c1 hdc1)
    have herr : Real.exp (-(c1 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c1 hdc1))
    have hSqf_el : ∀ n ∈ Tsqf, 2 ≤ n ∧ ¬ Nat.Prime n ∧ Squarefree n ∧
        K' ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c1 * K') := by
      intro n hn
      have hnBig : n ∈ Tbig := Multiset.mem_of_le hTsqf_big hn
      have hc' := hTbig_comp n hnBig
      have hgt : K' ^ 2 < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hnBig).2
      have hlt : (n : ℝ) < Real.exp (c1 * K') :=
        lt_of_lt_of_le (hTlt n (Multiset.mem_of_le hTbig_sub hnBig)) hcut
      exact ⟨hc'.1, hc'.2, (Multiset.mem_filter.mp hn).2, hgt, hlt⟩
    have hSqf_cnt : ∀ n ∈ Tsqf, 2 ≤ Tsqf.count n := by
      intro n hn
      have hmem := Multiset.mem_filter.mp hn
      have hcnt_eq : Tsqf.count n = Tnpp.count n := Multiset.count_filter_of_pos hmem.2
      exact hcnt_eq ▸ hTnpp_cnt n hmem.1
    obtain ⟨S, hS, hlo, hup⟩ := hSqf K' hK'gt1 Tsqf hSqf_el hSqf_cnt
      (stable_sub hTsqf_big hTbig_stable) hSqfM
    exact ⟨S, hS.trans (hTsqf_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  · have hNsqfM : K' < (Tnsqf.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by linarith
    have hcut : Real.exp (c * K) ≤ Real.exp (c2 * K') := Real.exp_le_exp.mpr (hmul_le c2 hdc2)
    have herr : Real.exp (-(c2 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c2 hdc2))
    have hNsqf_el : ∀ n ∈ Tnsqf, 2 ≤ n ∧ ¬ Nat.Prime n ∧ ¬ IsPrimePow n ∧ ¬ Squarefree n ∧
        K' ^ 2 < (n : ℝ) ∧ (n : ℝ) < Real.exp (c2 * K') := by
      intro n hn
      have hmem := Multiset.mem_filter.mp hn
      have hnpp_not : ¬ IsPrimePow n := (Multiset.mem_filter.mp hmem.1).2
      have hnBig : n ∈ Tbig := Multiset.mem_of_le hTnsqf_big hn
      have hc' := hTbig_comp n hnBig
      have hgt : K' ^ 2 < (n : ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hnBig).2
      have hlt : (n : ℝ) < Real.exp (c2 * K') :=
        lt_of_lt_of_le (hTlt n (Multiset.mem_of_le hTbig_sub hnBig)) hcut
      exact ⟨hc'.1, hc'.2, hnpp_not, hmem.2, hgt, hlt⟩
    have hNsqf_cnt : ∀ n ∈ Tnsqf, 2 ≤ Tnsqf.count n := by
      intro n hn
      have hmem := Multiset.mem_filter.mp hn
      have hcnt_eq : Tnsqf.count n = Tnpp.count n := Multiset.count_filter_of_pos hmem.2
      exact hcnt_eq ▸ hTnpp_cnt n hmem.1
    obtain ⟨S, hS, hlo, hup⟩ := hNsqf K' hK'gt1 Tnsqf hNsqf_el hNsqf_cnt
      (stable_sub hTnsqf_big hTbig_stable) hNsqfM
    exact ⟨S, hS.trans (hTnsqf_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩

end OMA.R_Erdos312_erdos_312_R1_H2_R2
