import OMAStatements.S_mo_143115
import Mathlib

/-!
The statement is false. Given `c, c' > 0`, take `N = m * m` with `m` a large integer and `d = 1`.
On `Ω = Bool` let the only possible edge be `{0, 1}`, present with probability `q = 2 c' / N`
(outcome `true`) and absent otherwise. Then `H_1 = 1` on `true` and `0` on `false`, so the mean
is `q` and, since `c q log N < 1`, the tail probability is `q = 2 c' / N > c' / N`.
The bound `c q log N < 1` follows from `log N = 2 log m ≤ 2 (m - 1)` and `m > 4 c c'`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := by
  rintro ⟨c, c', hc, hc', H⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈4 * c * c' + 2 * c'⌉₊ + 2 := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hM : 4 * c * c' + 2 * c' + 2 ≤ (m : ℝ) := by
    rw [hm]
    push_cast
    linarith [Nat.le_ceil (4 * c * c' + 2 * c')]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = m * m := ⟨_, rfl⟩
  have hn3 : 3 ≤ N := by
    rw [hN]
    nlinarith
  have h0 : 0 < N := by omega
  have h1 : 1 < N := by omega
  have NR : (N : ℝ) = (m : ℝ) * m := by
    rw [hN]
    push_cast
    ring
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hcc : 0 ≤ 4 * c * c' := by positivity
  have hMpos : (0 : ℝ) < m := by linarith
  have hNpos : (0 : ℝ) < N := by
    rw [NR]
    positivity
  have hLM : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hMpos
  have hL2 : Real.log 2 ≤ Real.log m := Real.log_le_log two_pos (by linarith)
  have hL0 : 0 ≤ Real.log m := by linarith [Real.log_two_gt_d9]
  have hlogN : Real.log N = 2 * Real.log m := by
    rw [NR, Real.log_mul hMpos.ne' hMpos.ne']
    ring
  have hlog1 : ((1 : ℕ) : ℝ) ≤ Real.log N := by
    rw [Nat.cast_one, hlogN]
    linarith [Real.log_two_gt_d9]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * c' / N := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one hNpos, NR]
    nlinarith
  have hqgt : c' / N < q := by
    rw [hq, div_lt_div_iff_of_pos_right hNpos]
    linarith
  have hlt1 : c * q * Real.log N < 1 := by
    have e : c * q * Real.log N = (4 * c * c' * Real.log m) / N := by
      rw [hlogN, hq]
      ring
    rw [e, div_lt_one hNpos, NR]
    nlinarith [mul_le_mul_of_nonneg_left hLM hcc,
      mul_pos (by linarith : (0 : ℝ) < m - 4 * c * c') (by linarith : (0 : ℝ) < m - 1)]
  have hneg : ¬ (c * q * Real.log N < 0) := not_lt.mpr (by positivity)
  let G : Bool → OMA.S_mo_143115.Edge N → Bool :=
    fun ω e => ω && decide (e.1.1.val = 0 ∧ e.1.2.val = 1)
  let wt : Bool → ℝ := fun ω => if ω then q else 1 - q
  let pe : OMA.S_mo_143115.Edge N → ℝ :=
    fun e => if e.1.1.val = 0 ∧ e.1.2.val = 1 then q else 0
  have hind : OMA.S_mo_143115.IsIndependentBernoulliLaw Bool wt G pe := by
    unfold OMA.S_mo_143115.IsIndependentBernoulliLaw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ω
      cases ω
      · show 0 ≤ 1 - q
        linarith
      · exact hq0
    · rw [Fintype.sum_bool]
      show q + (1 - q) = 1
      ring
    · intro e
      show 0 ≤ (if e.1.1.val = 0 ∧ e.1.2.val = 1 then q else 0) ∧
        (if e.1.1.val = 0 ∧ e.1.2.val = 1 then q else 0) ≤ 1
      split_ifs
      · exact ⟨hq0, hq1⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · intro S
      by_cases hS : ∀ e ∈ S, (e.1.1.val = 0 ∧ e.1.2.val = 1)
      · rcases S.eq_empty_or_nonempty with rfl | ⟨e1, he1⟩
        · have hE : ∀ ω, ∀ e ∈ (∅ : Finset (OMA.S_mo_143115.Edge N)), G ω e = true :=
            fun ω e he => absurd he (Finset.notMem_empty e)
          rw [Fintype.sum_bool, Finset.prod_empty, if_pos (hE true), if_pos (hE false)]
          show q + (1 - q) = 1
          ring
        · have hS1 : S = {e1} := by
            rw [Finset.eq_singleton_iff_unique_mem]
            refine ⟨he1, fun x hx => ?_⟩
            obtain ⟨a1, a2⟩ := hS x hx
            obtain ⟨b1, b2⟩ := hS e1 he1
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext (a1.trans b1.symm)
            · exact Fin.ext (a2.trans b2.symm)
          have hP := hS e1 he1
          subst hS1
          have hT : ∀ e ∈ ({e1} : Finset (OMA.S_mo_143115.Edge N)), G true e = true := by
            intro e he
            rw [Finset.mem_singleton] at he
            rw [he]
            simp only [G, Bool.true_and, decide_eq_true_eq]
            exact hP
          have hF : ¬ ∀ e ∈ ({e1} : Finset (OMA.S_mo_143115.Edge N)), G false e = true := by
            intro hall
            have := hall e1 (Finset.mem_singleton_self e1)
            simp [G] at this
          rw [Fintype.sum_bool, Finset.prod_singleton, if_pos hT, if_neg hF]
          show q + 0 = if (e1.1.1.val = 0 ∧ e1.1.2.val = 1) then q else 0
          rw [if_pos hP, add_zero]
      · rw [not_forall] at hS
        obtain ⟨e, he⟩ := hS
        rw [Classical.not_imp] at he
        have hpe : pe e = 0 := if_neg he.2
        have hF : ∀ ω, ¬ ∀ e' ∈ S, G ω e' = true := by
          intro ω hall
          have := hall e he.1
          simp only [G, Bool.and_eq_true, decide_eq_true_eq] at this
          exact he.2 this.2
        rw [Finset.prod_eq_zero he.1 hpe, Fintype.sum_bool, if_neg (hF true), if_neg (hF false),
          add_zero]
  let z0 : Fin N := ⟨0, h0⟩
  let z1 : Fin N := ⟨1, h1⟩
  have hHd : ∀ Γ : OMA.S_mo_143115.Edge N → Bool,
      OMA.S_mo_143115.Hd Γ 1 = ∑ j : Fin N, OMA.S_mo_143115.walkLevel Γ 1 j := by
    intro Γ
    show ∑ k ∈ Finset.Icc 1 1, ∑ j : Fin N, OMA.S_mo_143115.walkLevel Γ k j = _
    rw [Finset.Icc_self, Finset.sum_singleton]
  have hw1 : ∀ (Γ : OMA.S_mo_143115.Edge N → Bool) (j : Fin N),
      OMA.S_mo_143115.walkLevel Γ 1 j =
        if j.val = 0 then 0 else (if OMA.S_mo_143115.adj Γ z0 j then 1 else 0) := by
    intro Γ j
    show (if j.val = 0 then 0 else ∑ i : Fin N, OMA.S_mo_143115.walkLevel Γ 0 i *
      (if OMA.S_mo_143115.adj Γ i j then 1 else 0)) = _
    rw [Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _)]
    · show (if j.val = 0 then 0 else (if (0 : ℕ) = 0 then (1 : ℝ) else 0) *
        (if OMA.S_mo_143115.adj Γ z0 j then 1 else 0)) = _
      rw [if_pos rfl, one_mul]
    · intro i _ hi
      show (if i.val = 0 then (1 : ℝ) else 0) * _ = 0
      rw [if_neg (fun h => hi (Fin.ext h)), zero_mul]
  have hadjF : ∀ j : Fin N, OMA.S_mo_143115.adj (G false) z0 j = false := by
    intro j
    unfold OMA.S_mo_143115.adj
    split_ifs <;> rfl
  have hadjT : ∀ j : Fin N, j.val ≠ 0 → OMA.S_mo_143115.adj (G true) z0 j = decide (j.val = 1) := by
    intro j hj
    have hlt : z0 < j := by
      rw [Fin.lt_def]
      show 0 < j.val
      omega
    unfold OMA.S_mo_143115.adj
    rw [dif_pos hlt]
    show (true && decide ((0 : ℕ) = 0 ∧ j.val = 1)) = decide (j.val = 1)
    simp
  have hd0 : OMA.S_mo_143115.Hd (G false) 1 = 0 := by
    rw [hHd]
    simp [hw1, hadjF]
  have hwT : ∀ j : Fin N, OMA.S_mo_143115.walkLevel (G true) 1 j = if j = z1 then 1 else 0 := by
    intro j
    rw [hw1]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, if_neg (fun h => by rw [h] at hj0; exact one_ne_zero hj0)]
    · rw [if_neg hj0, hadjT j hj0]
      by_cases hj1 : j.val = 1
      · rw [if_pos (Fin.ext hj1)]
        simp [hj1]
      · rw [if_neg (show ¬ j = z1 from fun h => hj1 (by rw [h]))]
        simp [hj1]
  have hd1 : OMA.S_mo_143115.Hd (G true) 1 = 1 := by
    rw [hHd]
    simp [hwT]
  have hmean : OMA.S_mo_143115.MeanHd Bool wt G 1 = q := by
    unfold OMA.S_mo_143115.MeanHd
    rw [Fintype.sum_bool, hd1, hd0]
    show q * 1 + (1 - q) * 0 = q
    ring
  have key := H N hn3 1 le_rfl hlog1 Bool wt G pe hind
  unfold OMA.S_mo_143115.TailHd at key
  rw [Fintype.sum_bool, hmean, hd1, hd0, if_pos hlt1, if_neg hneg] at key
  have key' : q + 0 ≤ c' / N := key
  linarith
