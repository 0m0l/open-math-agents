import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1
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

-- Reduction Erdos312.erdos_312.R1.H1.R1.H2.R2 of step Erdos312.erdos_312.R1.H1.R1.H2
-- Credit: @DanieleCorso
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos312.erdos_312.R1.H1.R1.lean (via LTS Wiki)
-- Unconditionally resolves:
-- (1) small K <= 8 via greedy packing,
-- (2) large primes >= exp(c*K) via maximal-subsum excision,
-- (3) small primes p <= K via the stability bound count p / p < 1 summed over [1, floor(K)], and
-- (4) multiplicities count p <= 2 via bounded_multiplicity 2 (from parent reduction R1.H1.R1).
-- Splits the remaining bounded-window primes (K < p < exp(c*K), 3 <= count p < p) at the
-- midpoint multiplicity: 2 * count p <= p (H1) vs p < 2 * count p < 2 * p (H2).

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R2

/-- Lower-half multiplicity bounded-window prime multisets: every `p ∈ A` is a prime in
`(K, exp(c*K))` with `3 <= A.count p` and `2 * A.count p <= p`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ K < (p : ℝ) ∧ (p : ℝ) < Real.exp (c * K)) →
    (∀ p ∈ A, 3 ≤ A.count p ∧ 2 * A.count p ≤ p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Upper-half multiplicity bounded-window prime multisets: every `p ∈ A` is a prime in
`(K, exp(c*K))` with `3 <= A.count p`, `p < 2 * A.count p`, and `A.count p < p`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ), 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ K < (p : ℝ) ∧ (p : ℝ) < Real.exp (c * K)) →
    (∀ p ∈ A, 3 ≤ A.count p ∧ p < 2 * A.count p ∧ A.count p < p) →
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

/-- Any multiset of positive integers in `[1, N]` satisfying `count n <= n` has total
reciprocal mass at most `N`. -/
lemma small_unit_mass_le (T : Multiset ℕ) (N : ℕ)
    (hpos : ∀ n ∈ T, 1 ≤ n)
    (hle_self : ∀ n ∈ T, T.count n ≤ n)
    (hleN : ∀ n ∈ T, n ≤ N) :
    (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ (N : ℝ) := by
  classical
  rw [mass_eq_sum_toFinset]
  have hsub : T.toFinset ⊆ Finset.Icc (1 : ℕ) N := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    exact Finset.mem_Icc.mpr ⟨hpos n hnT, hleN n hnT⟩
  have hterm : ∀ n ∈ T.toFinset, (T.count n : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by
    intro n hn
    have hnT : n ∈ T := Multiset.mem_toFinset.mp hn
    have h1n : 1 ≤ n := hpos n hnT
    have hcn : (T.count n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_self n hnT
    calc (T.count n : ℝ) * (n : ℝ)⁻¹
        ≤ (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc ∑ n ∈ T.toFinset, (T.count n : ℝ) * (n : ℝ)⁻¹
      ≤ ∑ _n ∈ T.toFinset, (1 : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1_H1_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨c1, hc1, hLo⟩ := h1
  obtain ⟨c2, hc2, hHi⟩ := h2
  obtain ⟨c0, hc0, hLow⟩ := bounded_multiplicity 2 (by decide)
  let d : ℝ := min (min c1 c2) c0
  have hd : 0 < d := by dsimp [d]; positivity
  let c : ℝ := min ((1 / 5 : ℝ) * d) (1 / 16 : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c ≤ (1 / 5 : ℝ) * d := min_le_left _ _
  have hc16 : c ≤ 1 / 16 := min_le_right _ _
  have hdc1 : d ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hdc2 : d ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hdc0 : d ≤ c0 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  intro K hK A hprime hstable _hdense hmass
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
  let K' : ℝ := (K - 1) / 4
  have hK'gt1 : 1 < K' := by dsimp [K']; linarith
  have hK'ge : (1 / 5 : ℝ) * K ≤ K' := by dsimp [K']; linarith
  have hmul_le : ∀ cs : ℝ, d ≤ cs → c * K ≤ cs * K' := by
    intro cs hcs
    calc c * K ≤ ((1 / 5 : ℝ) * d) * K := mul_le_mul_of_nonneg_right hcd hKp.le
      _ = d * ((1 / 5 : ℝ) * K) := by ring
      _ ≤ cs * K' := mul_le_mul hcs hK'ge (by positivity) (hd.trans_le hcs).le
  have hposA : ∀ p ∈ A, 0 < p := fun p hp => (hprime p hp).pos
  rcases excise_maximal_subsum_multiset A K (Real.exp (-(c * K))) (Real.exp_pos _) hposA hmass with
    hDone | ⟨T, hTA, hTmass, hTbound⟩
  · exact hDone
  have hTprime : ∀ p ∈ T, Nat.Prime p := fun p hp => hprime p (Multiset.mem_of_le hTA hp)
  have hTcnt_lt : ∀ p ∈ T, T.count p < p := by
    intro p hp
    have hpA : p ∈ A := Multiset.mem_of_le hTA hp
    exact lt_of_le_of_lt (Multiset.count_le_of_le p hTA) (hstable p hpA p (hprime p hpA) dvd_rfl)
  have hTlt : ∀ p ∈ T, (p : ℝ) < Real.exp (c * K) := by
    intro p hp
    have h := hTbound p hp
    rwa [Real.exp_neg, inv_inv] at h
  let Tsmall : Multiset ℕ := T.filter (fun p => (p : ℝ) ≤ K')
  let Tbig : Multiset ℕ := T.filter (fun p => ¬ (p : ℝ) ≤ K')
  have hTsmall_sub : Tsmall ≤ T := Multiset.filter_le _ _
  have hTbig_sub : Tbig ≤ T := Multiset.filter_le _ _
  have hTsmall_mass : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum ≤ K' := by
    let N : ℕ := ⌊K'⌋₊
    have hleN : ∀ p ∈ Tsmall, p ≤ N := by
      intro p hp
      exact (Nat.le_floor_iff (by linarith : 0 ≤ K')).mpr (Multiset.mem_filter.mp hp).2
    have hle_self : ∀ p ∈ Tsmall, Tsmall.count p ≤ p := by
      intro p hp
      exact (Multiset.count_le_of_le p hTsmall_sub).trans
        (hTcnt_lt p (Multiset.mem_of_le hTsmall_sub hp)).le
    have h1 := small_unit_mass_le Tsmall N
      (fun p hp => (hTprime p (Multiset.mem_of_le hTsmall_sub hp)).one_le) hle_self hleN
    have h2 : (N : ℝ) ≤ K' := Nat.floor_le (by linarith)
    linarith
  have hTbig_mass : 3 * K' < (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
    have hsplit : (Tsmall.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
        (Tbig.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
        (T.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by
      rw [← mass_add, Multiset.filter_add_not]
    have h4K' : 4 * K' = K - 1 := by dsimp [K']; ring
    linarith
  let Tlow : Multiset ℕ := Tbig.filter (fun p => Tbig.count p ≤ 2)
  let Thigh : Multiset ℕ := Tbig.filter (fun p => ¬ Tbig.count p ≤ 2)
  let Tlo : Multiset ℕ := Thigh.filter (fun p => 2 * Thigh.count p ≤ p)
  let Thi : Multiset ℕ := Thigh.filter (fun p => ¬ 2 * Thigh.count p ≤ p)
  have hTlow_sub : Tlow ≤ Tbig := Multiset.filter_le _ _
  have hThigh_sub : Thigh ≤ Tbig := Multiset.filter_le _ _
  have hTlo_sub : Tlo ≤ Thigh := Multiset.filter_le _ _
  have hThi_sub : Thi ≤ Thigh := Multiset.filter_le _ _
  have hTlo_big : Tlo ≤ Tbig := hTlo_sub.trans hThigh_sub
  have hThi_big : Thi ≤ Tbig := hThi_sub.trans hThigh_sub
  have h3mass :
      (Tlow.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Tlo.map (fun m : ℕ => (m : ℝ)⁻¹)).sum +
      (Thi.map (fun m : ℕ => (m : ℝ)⁻¹)).sum =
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
  by_cases hLoM : K' < (Tlo.map (fun m : ℕ => (m : ℝ)⁻¹)).sum
  · have hcut : Real.exp (c * K) ≤ Real.exp (c1 * K') := Real.exp_le_exp.mpr (hmul_le c1 hdc1)
    have herr : Real.exp (-(c1 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c1 hdc1))
    have hLo_el : ∀ p ∈ Tlo, Nat.Prime p ∧ K' < (p : ℝ) ∧ (p : ℝ) < Real.exp (c1 * K') := by
      intro p hp
      have hpBig : p ∈ Tbig := Multiset.mem_of_le hTlo_big hp
      have hpT : p ∈ T := Multiset.mem_of_le hTbig_sub hpBig
      exact ⟨hTprime p hpT, lt_of_not_ge (Multiset.mem_filter.mp hpBig).2,
        lt_of_lt_of_le (hTlt p hpT) hcut⟩
    have hLo_cnt : ∀ p ∈ Tlo, 3 ≤ Tlo.count p ∧ 2 * Tlo.count p ≤ p := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcnt_eq : Tlo.count p = Thigh.count p := Multiset.count_filter_of_pos hmem.2
      rw [hcnt_eq]
      exact ⟨hThigh_cnt p hmem.1, hmem.2⟩
    obtain ⟨S, hS, hlo, hup⟩ := hLo K' hK'gt1 Tlo hLo_el hLo_cnt hLoM
    exact ⟨S, hS.trans (hTlo_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩
  · have hHiM : K' < (Thi.map (fun m : ℕ => (m : ℝ)⁻¹)).sum := by linarith
    have hcut : Real.exp (c * K) ≤ Real.exp (c2 * K') := Real.exp_le_exp.mpr (hmul_le c2 hdc2)
    have herr : Real.exp (-(c2 * K')) ≤ Real.exp (-(c * K)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hmul_le c2 hdc2))
    have hHi_el : ∀ p ∈ Thi, Nat.Prime p ∧ K' < (p : ℝ) ∧ (p : ℝ) < Real.exp (c2 * K') := by
      intro p hp
      have hpBig : p ∈ Tbig := Multiset.mem_of_le hThi_big hp
      have hpT : p ∈ T := Multiset.mem_of_le hTbig_sub hpBig
      exact ⟨hTprime p hpT, lt_of_not_ge (Multiset.mem_filter.mp hpBig).2,
        lt_of_lt_of_le (hTlt p hpT) hcut⟩
    have hHi_cnt : ∀ p ∈ Thi, 3 ≤ Thi.count p ∧ p < 2 * Thi.count p ∧ Thi.count p < p := by
      intro p hp
      have hmem := Multiset.mem_filter.mp hp
      have hcnt_eq : Thi.count p = Thigh.count p := Multiset.count_filter_of_pos hmem.2
      have hltP : Thi.count p < p :=
        lt_of_le_of_lt (Multiset.count_le_of_le p (hThi_big.trans hTbig_sub))
          (hTcnt_lt p (Multiset.mem_of_le (hThi_big.trans hTbig_sub) hp))
      exact ⟨hcnt_eq ▸ hThigh_cnt p hmem.1, hcnt_eq ▸ lt_of_not_ge hmem.2, hltP⟩
    obtain ⟨S, hS, hlo, hup⟩ := hHi K' hK'gt1 Thi hHi_el hHi_cnt hHiM
    exact ⟨S, hS.trans (hThi_big.trans (hTbig_sub.trans hTA)), by linarith, hup⟩

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R2
