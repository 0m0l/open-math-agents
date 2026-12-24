import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1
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
import Mathlib.Tactic.Ring

-- Reduction Erdos312.erdos_312.R1.H1.R1.H1.R2 of step Erdos312.erdos_312.R1.H1.R1.H1
-- Credit: @DanieleCorso
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos312.erdos_312.R1.H1.R1.lean (via LTS Wiki)
-- Unconditionally resolves:
-- (1) small K <= 8 via greedy packing,
-- (2) large primes >= exp(c*K) via maximal-subsum excision,
-- (3) small primes p <= K^2 via count p <= sqrt(p) and sum_{n<=N} 1/sqrt(n) <= 2*sqrt(N), and
-- (4) multiplicities count p <= 2 via bounded_multiplicity 2 (from parent reduction R1.H1.R1).
-- Splits the remaining bounded-window primes (K^2 < p < exp(c*K), 3 <= count p <= sqrt(p))
-- at cube multiplicity: (count p)^3 <= p (H1) vs p < (count p)^3 (H2).

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2

/-- Very sparse bounded-window prime multisets: every `p ∈ A` is a prime in `(K^2, exp(c*K))`
with `3 <= A.count p` and `(A.count p) ^ 3 <= p`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ K ^ 2 < (p : ℝ) ∧ (p : ℝ) < Real.exp (c * K)) →
    (∀ p ∈ A, 3 ≤ A.count p ∧ (A.count p) ^ 3 ≤ p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Moderately sparse bounded-window prime multisets: every `p ∈ A` is a prime in
`(K^2, exp(c*K))` with `3 <= A.count p`, `p < (A.count p) ^ 3`, and `(A.count p) ^ 2 <= p`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ K ^ 2 < (p : ℝ) ∧ (p : ℝ) < Real.exp (c * K)) →
    (∀ p ∈ A, 3 ≤ A.count p ∧ p < (A.count p) ^ 3 ∧ (A.count p) ^ 2 ≤ p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

open Multiset BigOperators
open OMA.R_Erdos312_erdos_312_R1_H1_R1 (greedy bounded_multiplicity mass_cons mass_add)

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

/-- Maximal-subsum excision on multisets: either there is already a subsum in `(1 - ε, 1]`,
or deleting a maximal valid sub-multiset `S₀` leaves `T <= A` of mass `> K - 1` whose every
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
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
      inv_pos.mpr (by exact_mod_cast hpos n (Multiset.mem_of_le hTleA hnT))
    linarith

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

/-- Any multiset of positive integers supported on `[1, N]` satisfying `(count n)^2 <= n`
has total reciprocal mass at most `2 √N`. -/
lemma small_sparse_mass_le (T : Multiset ℕ) (N : ℕ)
    (hpos : ∀ n ∈ T, 1 ≤ n)
    (hsq : ∀ n ∈ T, (T.count n) ^ 2 ≤ n)
    (hleN : ∀ n ∈ T, n ≤ N) :
    (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 2 * Real.sqrt (N : ℝ) := by
  classical
  rw [mass_eq_sum_toFinset]
  have hsub : T.toFinset ⊆ Finset.Icc (1 : ℕ) N := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    exact Finset.mem_Icc.mpr ⟨hpos n hnT, hleN n hnT⟩
  have hterm : ∀ n ∈ T.toFinset, (T.count n : ℝ) * (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    have h1n : 1 ≤ n := hpos n hnT
    have hcnt_le_sqrt : (T.count n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hR : (((T.count n) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq n hnT
      push_cast at hR
      exact hR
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

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨c1, hc1, hCube⟩ := h1
  obtain ⟨c2, hc2, hMid⟩ := h2
  obtain ⟨c0, hc0, hLow⟩ := bounded_multiplicity 2 (by decide)
  let d : ℝ := min (min c1 c2) c0
  have hd : 0 < d := by dsimp [d]; positivity
  let c : ℝ := min ((1 / 6 : ℝ) * d) (1 / 16 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c ≤ (1 / 6 : ℝ) * d := min_le_left _ _
  have hc16 : c ≤ 1 / 16 := min_le_right _ _
  have hdc1 : d ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdc2 : d ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hdc0 : d ≤ c0 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  intro K hK A hprime _hstable hsqA hmass
  have hKp : 0 < K := zero_lt_one.trans hK
  by_cases hsmall : K ≤ 8
  · have hcoin : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      intro n hn
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_le.mpr (hprime n hn).two_le)
    obtain ⟨S, hS, hlo, hup⟩ := greedy A (1 / 2) (by norm_num) hcoin 1
      zero_le_one (hK.trans hmass).le
    have hcK : c * K ≤ (1 / 2 : ℝ) := by
      calc c * K ≤ (1 / 16) * K := mul_le_mul_of_nonneg_right hc16 hKp.le
        _ ≤ (1 / 16) * 8 := mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ = 1 / 2 := by norm_num
    have he := Real.add_one_le_exp (-(c * K))
    exact ⟨S, hS, by linarith, hup⟩
  have hKgt8 : 8 < K := lt_of_not_ge hsmall
  let K' : ℝ := (K - 1) / 5
  have hK'gt1 : 1 < K' := by dsimp [K']; linarith
  have hK'ge : (1 / 6 : ℝ) * K ≤ K' := by dsimp [K']; linarith
  have hmul_le : ∀ cs : ℝ, d ≤ cs → c * K ≤ cs * K' := by
    intro cs hcs
    calc c * K ≤ ((1 / 6 : ℝ) * d) * K := mul_le_mul_of_nonneg_right hcd hKp.le
      _ = d * ((1 / 6 : ℝ) * K) := by ring
      _ ≤ cs * K' := mul_le_mul hcs hK'ge (by positivity) (hd.trans_le hcs).le
  have hposA : ∀ p ∈ A, 0 < p := fun p hp => (hprime p hp).pos
  rcases excise_maximal_subsum_multiset A K (Real.exp (-(c * K))) (Real.exp_pos _) hposA hmass with
    hDone | ⟨T, hTA, hTmass, hTbound⟩
  · exact hDone
  have hTprime : ∀ p ∈ T, Nat.Prime p := fun p hp => hprime p (Multiset.mem_of_le hTA hp)
  have hTsq : ∀ p ∈ T, (T.count p) ^ 2 ≤ p := by
    intro p hp
    have hle : T.count p ≤ A.count p := Multiset.count_le_of_le p hTA
    exact (Nat.pow_le_pow_left hle 2).trans (hsqA p (Multiset.mem_of_le hTA hp)).2
  have hTlt : ∀ p ∈ T, (p : ℝ) < Real.exp (c * K) := by
    intro p hp
    have h := hTbound p hp
    rwa [Real.exp_neg, inv_inv] at h
  let Tsmall : Multiset ℕ := T.filter (fun p => (p : ℝ) ≤ K' ^ 2)
  let Tbig : Multiset ℕ := T.filter (fun p => ¬ (p : ℝ) ≤ K' ^ 2)
  have hTsmall_sub : Tsmall ≤ T := Multiset.filter_le _ _
  have hTbig_sub : Tbig ≤ T := Multiset.filter_le _ _
  have hTsmall_mass : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ 2 * K' := by
    let N : ℕ := ⌊K' ^ 2⌋₊
    have hleN : ∀ p ∈ Tsmall, p ≤ N := by
      intro p hp
      exact (Nat.le_floor_iff (by positivity : 0 ≤ K' ^ 2)).mpr (Multiset.mem_filter.mp hp).2
    have hsqS : ∀ p ∈ Tsmall, (Tsmall.count p) ^ 2 ≤ p := by
      intro p hp
      have hle : Tsmall.count p ≤ T.count p := Multiset.count_le_of_le p hTsmall_sub
      exact (Nat.pow_le_pow_left hle 2).trans (hTsq p (Multiset.mem_of_le hTsmall_sub hp))
    have h1 := small_sparse_mass_le Tsmall N
      (fun p hp => (hTprime p (Multiset.mem_of_le hTsmall_sub hp)).one_le) hsqS hleN
    have h2 : Real.sqrt (N : ℝ) ≤ K' := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (K' ^ 2) :=
            Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
        _ = K' := Real.sqrt_sq (by linarith)
    linarith
  have hTbig_mass : 3 * K' < (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    have hsplit : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    have h5K' : 5 * K' = K - 1 := by dsimp [K']; ring
    linarith
  let Tlow : Multiset ℕ := Tbig.filter (fun p => Tbig.count p ≤ 2)
  let Thigh : Multiset ℕ := Tbig.filter (fun p => ¬ Tbig.count p ≤ 2)
  let Tcube : Multiset ℕ := Thigh.filter (fun p => (Thigh.count p) ^ 3 ≤ p)
  let Tmid : Multiset ℕ := Thigh.filter (fun p => ¬ (Thigh.count p) ^ 3 ≤ p)
  have hTlow_sub : Tlow ≤ Tbig := Multiset.filter_le _ _
  have hThigh_sub : Thigh ≤ Tbig := Multiset.filter_le _ _
  have hTcube_sub : Tcube ≤ Thigh := Multiset.filter_le _ _
  have hTmid_sub : Tmid ≤ Thigh := Multiset.filter_le _ _
  have hTcube_big : Tcube ≤ Tbig := hTcube_sub.trans hThigh_sub
  have hTmid_big : Tmid ≤ Tbig := hTmid_sub.trans hThigh_sub
  have h3mass :
      (Tlow.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tcube.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tmid.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
      (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    rw [add_assoc, ← mass_add, Multiset.filter_add_not, ← mass_add, Multiset.filter_add_not]
  by_cases hLowM : K' < (Tlow.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hLow_cnt : ∀ p : ℕ, Tlow.count p ≤ 2 := by
      intro p
      by_cases hp : p ∈ Tlow
      · exact (Multiset.count_le_of_le p hTlow_sub).trans (Multiset.mem_filter.mp hp).2
      · simp [Multiset.count_eq_zero.mpr hp]
    obtain ⟨S, hS, hlo, hup⟩ := hLow K' hK'gt1 Tlow
      (fun p hp => (hTprime p (Multiset.mem_of_le (hTlow_sub.trans hTbig_sub) hp)).two_le)
      hLow_cnt hLowM
    have herr : Real.exp (-(c0 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c0 hdc0))
    exact ⟨S, hS.trans (hTlow_sub.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  have hThigh_cnt : ∀ p ∈ Thigh, 3 ≤ Thigh.count p := by
    intro p hp
    have hmem := Multiset.mem_filter.mp hp
    have hcnt_eq : Thigh.count p = Tbig.count p := Multiset.count_filter_of_pos hmem.2
    rw [hcnt_eq]
    have hnot : ¬ Tbig.count p ≤ 2 := hmem.2
    omega
  by_cases hCubeM : K' < (Tcube.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hcut : Real.exp (c * K) ≤ Real.exp (c1 * K') := Real.exp_le_exp.mpr (hmul_le c1 hdc1)
    have herr : Real.exp (-(c1 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c1 hdc1))
    have hCube_el : ∀ p ∈ Tcube, Nat.Prime p ∧ K' ^ 2 < (p : ℝ) ∧ (p : ℝ) < Real.exp (c1 * K') := by
      intro p hp
      have hpBig : p ∈ Tbig := Multiset.mem_of_le hTcube_big hp
      have hpT : p ∈ T := Multiset.mem_of_le hTbig_sub hpBig
      exact ⟨hTprime p hpT, lt_of_not_ge (Multiset.mem_filter.mp hpBig).2,
        lt_of_lt_of_le (hTlt p hpT) hcut⟩
    have hCube_cnt : ∀ p ∈ Tcube, 3 ≤ Tcube.count p ∧ (Tcube.count p) ^ 3 ≤ p := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcnt_eq : Tcube.count p = Thigh.count p := Multiset.count_filter_of_pos hmem.2
      rw [hcnt_eq]
      exact ⟨hThigh_cnt p hmem.1, hmem.2⟩
    obtain ⟨S, hS, hlo, hup⟩ := hCube K' hK'gt1 Tcube hCube_el hCube_cnt hCubeM
    exact ⟨S, hS.trans (hTcube_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  · have hMidM : K' < (Tmid.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by linarith
    have hcut : Real.exp (c * K) ≤ Real.exp (c2 * K') := Real.exp_le_exp.mpr (hmul_le c2 hdc2)
    have herr : Real.exp (-(c2 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c2 hdc2))
    have hMid_el : ∀ p ∈ Tmid, Nat.Prime p ∧ K' ^ 2 < (p : ℝ) ∧ (p : ℝ) < Real.exp (c2 * K') := by
      intro p hp
      have hpBig : p ∈ Tbig := Multiset.mem_of_le hTmid_big hp
      have hpT : p ∈ T := Multiset.mem_of_le hTbig_sub hpBig
      exact ⟨hTprime p hpT, lt_of_not_ge (Multiset.mem_filter.mp hpBig).2,
        lt_of_lt_of_le (hTlt p hpT) hcut⟩
    have hMid_cnt : ∀ p ∈ Tmid, 3 ≤ Tmid.count p ∧ p < (Tmid.count p) ^ 3 ∧ (Tmid.count p) ^ 2 ≤ p := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcnt_eq : Tmid.count p = Thigh.count p := Multiset.count_filter_of_pos hmem.2
      have hleT : Tmid.count p ≤ T.count p := Multiset.count_le_of_le p (hTmid_big.trans hTbig_sub)
      have hsqP : (Tmid.count p) ^ 2 ≤ p :=
        (Nat.pow_le_pow_left hleT 2).trans (hTsq p (Multiset.mem_of_le (hTmid_big.trans hTbig_sub) hp))
      exact ⟨hcnt_eq ▸ hThigh_cnt p hmem.1, hcnt_eq ▸ lt_of_not_ge hmem.2, hsqP⟩
    obtain ⟨S, hS, hlo, hup⟩ := hMid K' hK'gt1 Tmid hMid_el hMid_cnt hMidM
    exact ⟨S, hS.trans (hTmid_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2
