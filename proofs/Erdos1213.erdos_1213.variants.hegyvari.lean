import FormalConjectures.ErdosProblems.«1213»

-- Problem: Erdős Problem 1213 — hegyvari (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1213.lean (declaration Erdos1213.erdos_1213.variants.hegyvari)
-- Credit: @robertpop99, proof written by Claude Opus 5.5 (first solve: @NoahPuckett-IO)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `P n = A 0 + ⋯ + A (n - 1)`, so the interval `[u, u + L)` has sum `P (u + L) - P u`.
Take `M = ⌈e^(K+2)⌉` and `Y = M (a + K M)`, and assume `A (s - 1) > 2Y`.

For a fixed length `L ≤ M` the window sums `j ↦ P (j + L) - P j` grow by at most `K L` per
step, start at most `Y` and end above `2Y`, so at least `Y / (K L) - 1` of them lie in
`(Y, 2Y]`. Over all `L ≤ M` that is more than `(Y / K) log (M + 1) - M ≥ Y + 2Y / K - M > Y`
windows, while `(Y, 2Y]` has only `Y` values. So two different windows have the same sum.
-/

namespace OMA.E1213

open Finset

/-- A sequence with steps at most `D` that starts at most `Y` and ends above `2Y`
spends at least `Y / D - 1` steps in `(Y, 2Y]`. -/
lemma cross (w : ℕ → ℕ) (m D Y : ℕ) (hstep : ∀ j < m, w (j + 1) ≤ w j + D) (h0 : w 0 ≤ Y)
    (hm : 2 * Y < w m) :
    ∃ k n, n ≤ m ∧ Y < D * (n - k) ∧ ∀ j ∈ Ioo k n, Y < w j ∧ w j ≤ 2 * Y := by
  classical
  have hgrow : ∀ t i, i + t ≤ m → w (i + t) ≤ w i + D * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro i hi
      have := ih i (by omega)
      have := hstep (i + t) (by omega)
      rw [← add_assoc, Nat.mul_succ]
      omega
  have h2 : ∃ j, 2 * Y < w j ∧ j ≤ m := ⟨m, hm, le_rfl⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, (2 * Y < w n ∧ n ≤ m) ∧ ∀ j < n, ¬(2 * Y < w j ∧ j ≤ m) :=
    ⟨_, Nat.find_spec h2, fun _ => Nat.find_min h2⟩
  obtain ⟨k, hk, hkn, hgt⟩ : ∃ k, w k ≤ Y ∧ k ≤ n ∧ ∀ j, k < j → j ≤ n → ¬w j ≤ Y :=
    ⟨_, Nat.findGreatest_spec (P := (w · ≤ Y)) (Nat.zero_le n) h0, Nat.findGreatest_le n,
      fun _ => Nat.findGreatest_is_greatest⟩
  have := hgrow (n - k) k (by omega)
  rw [Nat.add_sub_of_le hkn] at this
  refine ⟨k, n, hn.2, by omega, fun j hj => ?_⟩
  rw [mem_Ioo] at hj
  have := hmin j hj.2
  have := hgt j hj.1 hj.2.le
  omega

/-- Prefix sums. -/
def P (A : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, A i

lemma P_succ (A : ℕ → ℕ) (n : ℕ) : P A (n + 1) = P A n + A n := by
  simp [P, sum_range_succ]

lemma P_mono (A : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : P A m ≤ P A n :=
  sum_le_sum_of_subset (range_subset_range.2 h)

lemma sum_Ico_eq (A : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) : ∑ i ∈ Ico u v, A i = P A v - P A u := by
  have := sum_range_add_sum_Ico A h
  unfold P
  omega

end OMA.E1213

open Finset OMA.E1213 in
theorem OMA.solution : type_of% @Erdos1213.erdos_1213.variants.hegyvari := by
  refine ⟨1000, by norm_num, ?_⟩
  intro a K ha hK s A hs hA0 _ hgap hbig
  by_contra hno
  have hstepA : ∀ t i, i + t < s → A (i + t) ≤ A i + K * t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro i hi
      have := ih i (by omega)
      have := hgap (i + t) (by omega)
      rw [← add_assoc, Nat.mul_succ]
      omega
  have hAle : ∀ i < s, A i ≤ a + K * i := fun i hi => by
    simpa [hA0] using hstepA i 0 (by omega)
  -- the parameters
  set M : ℕ := ⌈Real.exp ((K : ℝ) + 2)⌉₊
  set Y : ℕ := M * (a + K * M) with hYdef
  have hM1 : 1 ≤ M := Nat.ceil_pos.2 (Real.exp_pos _)
  have hKM : a + K * M ≤ Y := Nat.le_mul_of_pos_left _ hM1
  -- the size condition: 2Y < A (s - 1)
  have hYbig : 2 * Y < A (s - 1) := by
    have h1 : (M : ℝ) < Real.exp (K + 2) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 := Real.add_one_le_exp ((K : ℝ) + 2)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have h3 : Real.exp (K + 2) ^ 3 ≤ Real.exp (1000 * K) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h4 : (M : ℝ) * (a + K * M) ≤ 2 * Real.exp (K + 2) * (a + Real.exp (K + 2) * (2 * Real.exp (K + 2))) := by
      gcongr <;> linarith
    have : ((2 * Y : ℕ) : ℝ) < A (s - 1) := by
      rw [hYdef]
      push_cast
      linarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by norm_num) :
          Real.exp (K + 2) ≤ Real.exp (K + 2) ^ 3) (by positivity : (0 : ℝ) ≤ a),
        mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (by positivity : (0 : ℝ) ≤ Real.exp (K + 2) ^ 3),
        mul_pos (by positivity : (0 : ℝ) < a) (Real.exp_pos (1000 * (K : ℝ)))]
    exact_mod_cast this
  -- s is large
  have hsM : M + 1 < s := by
    have := hAle (s - 1) (by omega)
    have := Nat.lt_of_mul_lt_mul_left (show K * M < K * (s - 1) by omega)
    omega
  -- no two intervals with equal sums
  have hinj : ∀ u L u' L', 1 ≤ L → u + L ≤ s → 1 ≤ L' → u' + L' ≤ s →
      P A (u + L) - P A u = P A (u' + L') - P A u' → u = u' ∧ L = L' := by
    intro u L u' L' hL hu hL' hu' heq
    by_contra hne
    apply hno
    refine ⟨u, u + L, u', u' + L', by omega, hu, by omega, hu', ?_, ?_⟩
    · simp only [ne_eq, Prod.mk.injEq]
      omega
    · rwa [sum_Ico_eq A (by omega), sum_Ico_eq A (by omega)]
  -- count windows with sums in (Y, 2Y]
  let F : ℕ × ℕ → ℕ := fun q => P A (q.2 + q.1) - P A q.2
  let T : Finset (ℕ × ℕ) := ((Icc 1 M) ×ˢ (range s)).filter
    (fun q => q.2 + q.1 ≤ s ∧ Y < F q ∧ F q ≤ 2 * Y)
  let TL : ℕ → Finset ℕ := fun L => (range s).filter
    (fun u => u + L ≤ s ∧ Y < F (L, u) ∧ F (L, u) ≤ 2 * Y)
  have hcardT : T.card ≤ Y := by
    have hmaps : Set.MapsTo F T (Ioc Y (2 * Y)) := by
      intro q hq
      simp only [T, coe_filter, Set.mem_setOf_eq] at hq
      rw [coe_Ioc, Set.mem_Ioc]
      exact ⟨hq.2.2.1, hq.2.2.2⟩
    have hinjF : Set.InjOn F T := by
      intro q hq q' hq' h
      simp only [T, coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc] at hq hq'
      have := hinj q.2 q.1 q'.2 q'.1 hq.1.1.1 hq.2.1 hq'.1.1.1 hq'.2.1 h
      exact Prod.ext this.2 this.1
    have := card_le_card_of_injOn F hmaps hinjF
    rwa [Nat.card_Ioc, show 2 * Y - Y = Y by omega] at this
  have hsumT : T.card = ∑ L ∈ Icc 1 M, (TL L).card := by
    simp only [T, TL, card_filter, sum_product]
  -- each length contributes
  have hper : ∀ L ∈ Icc 1 M, Y < K * L * ((TL L).card + 1) := by
    intro L hL
    rw [mem_Icc] at hL
    let w : ℕ → ℕ := fun j => P A (j + L) - P A j
    have hwstep : ∀ j < s - L, w (j + 1) ≤ w j + K * L := by
      intro j hj
      have := P_succ A j
      have := P_succ A (j + L)
      have := P_mono A (show j ≤ j + L by omega)
      have := hstepA L j (by omega)
      simp only [w, add_right_comm j 1 L]
      omega
    have hw0 : w 0 ≤ Y := by
      simp only [w, zero_add, P, sum_range_zero, Nat.sub_zero]
      calc _ ≤ ∑ _i ∈ range L, (a + K * M) := sum_le_sum fun i hi => by
            have := hAle i (by simp at hi; omega)
            have := Nat.mul_le_mul_left K (show i ≤ M by simp at hi; omega)
            omega
        _ ≤ Y := by simpa using Nat.mul_le_mul_right _ hL.2
    have hwm : 2 * Y < w (s - L) := by
      have := P_succ A (s - 1)
      have := P_mono A (show s - L ≤ s - 1 by omega)
      simp only [w, Nat.sub_add_cancel (show L ≤ s by omega), Nat.sub_add_cancel (show 1 ≤ s by omega)] at *
      omega
    obtain ⟨k, n, hn, hY, hrange⟩ := cross w (s - L) (K * L) Y hwstep hw0 hwm
    have hsub : Ioo k n ⊆ TL L := fun j hj => by
      have := hrange j hj
      rw [mem_Ioo] at hj
      simp only [TL, mem_filter, mem_range, F]
      exact ⟨by omega, by omega, this⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioo] at hc
    exact hY.trans_le (Nat.mul_le_mul_left _ (by omega))
  -- sum over lengths in the reals
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hreal : ∀ L ∈ Icc 1 M, (Y : ℝ) * (L : ℝ)⁻¹ < K * (((TL L).card : ℝ) + 1) := by
    intro L hL
    rw [mul_inv_lt_iff₀ (Nat.cast_pos.2 (mem_Icc.1 hL).1)]
    have h : (Y : ℝ) < K * L * (((TL L).card : ℝ) + 1) := by exact_mod_cast hper L hL
    nlinarith
  have hsum := sum_lt_sum_of_nonempty ⟨1, by simp [hM1]⟩ hreal
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at hsum
  have hH : (∑ L ∈ Icc 1 M, ((L : ℝ))⁻¹) = (harmonic M : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  have hlog : (K : ℝ) + 2 ≤ harmonic M := by
    have h1 := log_add_one_le_harmonic M
    have h2 : Real.exp ((K : ℝ) + 2) ≤ M := Nat.le_ceil _
    have h3 : (K : ℝ) + 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp ((K : ℝ) + 2)]
      apply Real.log_le_log (Real.exp_pos _)
      push_cast
      linarith
    linarith
  have hcount : (∑ L ∈ Icc 1 M, ((TL L).card : ℝ)) ≤ Y := by
    rw [hsumT] at hcardT
    exact_mod_cast hcardT
  rw [hH] at hsum
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel] at hsum
  have hYge : (K : ℝ) * M ≤ Y := by exact_mod_cast (show K * M ≤ Y by omega)
  have e1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg Y)
  have e2 := mul_le_mul_of_nonneg_left hcount hK0.le
  rw [nsmul_eq_mul, mul_one] at hsum
  nlinarith [e1, e2, hsum, hYge]
