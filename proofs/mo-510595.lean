import OMAStatements.S_mo_510595

-- Credit: @kent234535

/-!
# Proof of `OMA.S_mo_510595.main`

We prove that for a uniformly random permutation `π ∈ S_n`, the expected number of longest
increasing subsequences `EM n` satisfies `Real.exp (c * Real.sqrt n) ≤ EM n` for an explicit
constant `c > 0` and all sufficiently large `n`.

Architecture (100% elementary, self-contained):
1. Elementary combinatorial & real inequalities: `b! ≥ (b/3)^b`, `choose A B ≤ (3A/B)^B`,
   AM-GM on `Fin d`, Erdős–Szekeres `lis π * lds π ≥ n`, Stirling upper tail
   `P(lis ≥ 3√n) ≤ (8/9)^{3√n}`, and window lower bound `P(√n/2 ≤ lis < 3√n) ≥ 1/12`.
2. Continuous-to-discrete bridge on `([0,1]²)ⁿ` with `μ n = Measure.pi (fun _ => u2)`:
   open simplex cells `Cell σ τ` give `∫ numLISPts P d(μ n) = EM n` and transfer the
   `lis` window bound to `μ n`.
3. Product rectangle bounds and `Fin n` coordinate-splitting `MeasurePreserving` lemmas.
4. Two-scale grid lemma (`M = 8, C₀ = 10⁸, r = 3, S = 2`): on an event of probability `≥ 1/20`,
   an `n'`-point configuration has `≥ d₀ = ⌊√n'/80⌋` distinct empty fine cells strictly bracketed
   by two elements of an LIS separated by `≤ 7` intermediate LIS points.
5. Super-highway diamond insertion (`s = 34` points in a fine cell): deterministic `2^{K(P)} ≤ numLISPts P`
   and `t = 1` coupling `∫ K d(μ n) ≥ c₁ √n`.
6. Jensen's inequality for `exp` yields `EM n ≥ exp((log 2 * c₁) √n)`.
-/

namespace OMA.P_mo_510595

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_510595
open scoped ENNReal BigOperators

/-! ## Section 1: Elementary Combinatorial & Real Inequalities -/

lemma exp_one_le_three : Real.exp 1 ≤ 3 :=
  le_trans Real.exp_one_lt_d9.le (by norm_num)

lemma pow_div_three_le_factorial (b : ℕ) : ((b : ℝ) / 3) ^ b ≤ (b.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) :=
    Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
  have hexp3 : Real.exp (b : ℝ) ≤ 3 ^ b := by
    rw [show (b : ℝ) = (b : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_three b
  have h1 : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ 3 ^ b := le_trans hexp hexp3
  have h2 : (b : ℝ) ^ b ≤ 3 ^ b * (b.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp h1
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ b)).mpr (by linarith)

lemma choose_le_three_mul_div_pow (A B : ℕ) (hB : 1 ≤ B) :
    (A.choose B : ℝ) ≤ (3 * (A : ℝ) / (B : ℝ)) ^ B := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfac_pos : (0 : ℝ) < (B.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos B
  have hdesc : (A.choose B : ℝ) * (B.factorial : ℝ) ≤ (A : ℝ) ^ B := by
    have h1 : B.factorial * A.choose B = A.descFactorial B :=
      Nat.descFactorial_eq_factorial_mul_choose A B |>.symm
    have h2 : A.descFactorial B ≤ A ^ B := Nat.descFactorial_le_pow A B
    have h3 : (B.factorial * A.choose B : ℕ) ≤ A ^ B := h1 ▸ h2
    have h4 : (B.factorial : ℝ) * (A.choose B : ℝ) ≤ (A : ℝ) ^ B := by exact_mod_cast h3
    linarith
  have hfac_lb : ((B : ℝ) / 3) ^ B ≤ (B.factorial : ℝ) := pow_div_three_le_factorial B
  have h3B_pos : (0 : ℝ) < ((B : ℝ) / 3) ^ B := by positivity
  have hmul : (A.choose B : ℝ) * ((B : ℝ) / 3) ^ B ≤ (A : ℝ) ^ B :=
    le_trans (mul_le_mul_of_nonneg_left hfac_lb (Nat.cast_nonneg _)) hdesc
  have hdiv : (A.choose B : ℝ) ≤ (A : ℝ) ^ B / ((B : ℝ) / 3) ^ B :=
    (le_div_iff₀ h3B_pos).mpr hmul
  refine le_trans hdiv (le_of_eq ?_)
  rw [← div_pow]
  congr 1
  field_simp [hB_pos.ne']

lemma prod_le_sum_div_pow {d : ℕ} (hd : 1 ≤ d) (f : Fin d → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (∏ t : Fin d, f t) ≤ ((∑ t : Fin d, f t) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hw_nn : ∀ t ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ (d : ℝ)⁻¹ := fun _ _ => by positivity
  have hw_sum : ∑ _t ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hd_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (d : ℝ)⁻¹) f
    hw_nn hw_sum (fun t _ => hf t)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun t _ => Real.rpow_nonneg (hf t) _) hgm d
  have hlhs : (∏ t : Fin d, f t ^ (d : ℝ)⁻¹) ^ d = ∏ t : Fin d, f t := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf t), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hrhs : ∑ t : Fin d, (d : ℝ)⁻¹ * f t = (∑ t : Fin d, f t) / (d : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpow

/-- Decreasing subsequence predicate for permutations (used for Erdős–Szekeres). -/
abbrev IsDecr {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → π j < π i

/-- Length of a longest decreasing subsequence. -/
def lds {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (IsDecr π)).sup Finset.card

lemma card_le_lis {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (hs : IsIncr π s) :
    s.card ≤ lis π :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

lemma card_le_lds {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Finset (Fin n)} (hs : IsDecr π s) :
    s.card ≤ lds π :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- Reversing input indices swaps `lis` and `lds`. -/
def revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π

lemma revPerm_involutive {n : ℕ} : Function.Involutive (@revPerm n) := by
  intro π
  ext i
  simp [revPerm, Equiv.trans_apply, Fin.revPerm_apply]

lemma lds_eq_lis_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π = lis (revPerm π) := by
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    have hdec : IsDecr π s := (Finset.mem_filter.mp hs).2
    let t := s.map Fin.revPerm.toEmbedding
    have hinc : IsIncr (revPerm π) t := by
      intro i hi j hj hij
      rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩
      simp only [Equiv.toEmbedding_apply, revPerm, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
      have hba : b < a := by
        have := Fin.rev_lt_rev.mpr hij
        simpa [Fin.revPerm_apply] using this
      exact hdec b hb a ha hba
    calc s.card = t.card := (Finset.card_map _).symm
      _ ≤ lis (revPerm π) := card_le_lis hinc
  · refine Finset.sup_le fun s hs => ?_
    have hinc : IsIncr (revPerm π) s := (Finset.mem_filter.mp hs).2
    let t := s.map Fin.revPerm.toEmbedding
    have hdec : IsDecr π t := by
      intro i hi j hj hij
      rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩
      have hba : b < a := by
        have := Fin.rev_lt_rev.mpr hij
        simpa [Fin.revPerm_apply] using this
      have hlt := hinc b hb a ha hba
      simpa [Equiv.toEmbedding_apply, revPerm, Equiv.trans_apply, Fin.revPerm_apply] using hlt
    calc s.card = t.card := (Finset.card_map _).symm
      _ ≤ lds π := card_le_lds hdec

/-- Erdős–Szekeres theorem on `Equiv.Perm (Fin n)`: `n ≤ lis π * lds π`. -/
lemma erdos_szekeres {n : ℕ} (π : Equiv.Perm (Fin n)) : n ≤ lis π * lds π := by
  let incEnd (i : Fin n) : ℕ :=
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)).sup Finset.card
  let decEnd (i : Fin n) : ℕ :=
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)).sup Finset.card
  have hinc_pos : ∀ i : Fin n, 1 ≤ incEnd i := fun i => by
    have hmem : ({i} : Finset (Fin n)) ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_singleton_self i, fun j hj => ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (Finset.mem_singleton.mp hj).le
    exact Finset.le_sup (f := Finset.card) hmem
  have hdec_pos : ∀ i : Fin n, 1 ≤ decEnd i := fun i => by
    have hmem : ({i} : Finset (Fin n)) ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_singleton_self i, fun j hj => ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (Finset.mem_singleton.mp hj).le
    exact Finset.le_sup (f := Finset.card) hmem
  have hinc_le : ∀ i : Fin n, incEnd i ≤ lis π := fun i =>
    Finset.sup_le fun s hs => card_le_lis (Finset.mem_filter.mp hs).2.1
  have hdec_le : ∀ i : Fin n, decEnd i ≤ lds π := fun i =>
    Finset.sup_le fun s hs => card_le_lds (Finset.mem_filter.mp hs).2.1
  have hinc_att : ∀ i : Fin n, ∃ s : Finset (Fin n),
      IsIncr π s ∧ i ∈ s ∧ (∀ j ∈ s, j ≤ i) ∧ s.card = incEnd i := by
    intro i
    let F := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => IsIncr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)
    have hne : F.Nonempty := ⟨{i}, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_singleton_self i, fun j hj => ?_⟩
      · intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (Finset.mem_singleton.mp hj).le⟩
    obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F Finset.card hne
    refine ⟨s, (Finset.mem_filter.mp hsF).2.1, (Finset.mem_filter.mp hsF).2.2.1,
      (Finset.mem_filter.mp hsF).2.2.2, ?_⟩
    exact le_antisymm (Finset.le_sup (f := Finset.card) hsF) (Finset.sup_le hmax)
  have hdec_att : ∀ i : Fin n, ∃ s : Finset (Fin n),
      IsDecr π s ∧ i ∈ s ∧ (∀ j ∈ s, j ≤ i) ∧ s.card = decEnd i := by
    intro i
    let F := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => IsDecr π s ∧ i ∈ s ∧ ∀ j ∈ s, j ≤ i)
    have hne : F.Nonempty := ⟨{i}, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_singleton_self i, fun j hj => ?_⟩
      · intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
        exact (lt_irrefl _ hab).elim
      · exact (Finset.mem_singleton.mp hj).le⟩
    obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F Finset.card hne
    refine ⟨s, (Finset.mem_filter.mp hsF).2.1, (Finset.mem_filter.mp hsF).2.2.1,
      (Finset.mem_filter.mp hsF).2.2.2, ?_⟩
    exact le_antisymm (Finset.le_sup (f := Finset.card) hsF) (Finset.sup_le hmax)
  let φ : Fin n → Fin (lis π) × Fin (lds π) := fun i =>
    (⟨incEnd i - 1, by have := hinc_pos i; have := hinc_le i; omega⟩,
     ⟨decEnd i - 1, by have := hdec_pos i; have := hdec_le i; omega⟩)
  have hinj : Function.Injective φ := by
    have hlt_ne : ∀ {i j : Fin n}, i < j → φ i ≠ φ j := by
      intro i j hlt hij
      have h1 : incEnd i = incEnd j := by
        have := congrArg (fun p => p.1.val) hij
        dsimp only [φ] at this
        have hi := hinc_pos i; have hj := hinc_pos j; omega
      have h2 : decEnd i = decEnd j := by
        have := congrArg (fun p => p.2.val) hij
        dsimp only [φ] at this
        have hi := hdec_pos i; have hj := hdec_pos j; omega
      rcases lt_or_gt_of_ne (π.injective.ne hlt.ne) with hpi | hpi
      · obtain ⟨s, hs_inc, hi_s, hs_le, hs_card⟩ := hinc_att i
        have hj_not : j ∉ s := fun hj => not_lt.mpr (hs_le j hj) hlt
        have hs'_inc : IsIncr π (insert j s) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (lt_irrefl _ hab).elim
            · exact (not_lt.mpr (le_trans (hs_le b hb') hlt.le) hab).elim
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · rcases eq_or_lt_of_le (hs_le a ha') with rfl | hal
              · exact hpi
              · exact lt_trans (hs_inc a ha' i hi_s hal) hpi
            · exact hs_inc a ha' b hb' hab
        have hs'_mem : insert j s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun t => IsIncr π t ∧ j ∈ t ∧ ∀ k ∈ t, k ≤ j) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_inc, Finset.mem_insert_self j s,
            fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact le_rfl
          · exact le_trans (hs_le k hk') hlt.le
        have hge : (insert j s).card ≤ incEnd j := Finset.le_sup (f := Finset.card) hs'_mem
        rw [Finset.card_insert_of_notMem hj_not, hs_card] at hge
        omega
      · obtain ⟨s, hs_dec, hi_s, hs_le, hs_card⟩ := hdec_att i
        have hj_not : j ∉ s := fun hj => not_lt.mpr (hs_le j hj) hlt
        have hs'_dec : IsDecr π (insert j s) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact (lt_irrefl _ hab).elim
            · exact (not_lt.mpr (le_trans (hs_le b hb') hlt.le) hab).elim
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · rcases eq_or_lt_of_le (hs_le a ha') with rfl | hal
              · exact hpi
              · exact lt_trans hpi (hs_dec a ha' i hi_s hal)
            · exact hs_dec a ha' b hb' hab
        have hs'_mem : insert j s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun t => IsDecr π t ∧ j ∈ t ∧ ∀ k ∈ t, k ≤ j) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_dec, Finset.mem_insert_self j s,
            fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact le_rfl
          · exact le_trans (hs_le k hk') hlt.le
        have hge : (insert j s).card ≤ decEnd j := Finset.le_sup (f := Finset.card) hs'_mem
        rw [Finset.card_insert_of_notMem hj_not, hs_card] at hge
        omega
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_ne hlt hij
    · exact hlt_ne hlt hij.symm
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa [Fintype.card_fin, Fintype.card_prod] using hcard

lemma avg_lis_ge_sqrt (n : ℕ) :
    Real.sqrt (n : ℝ) ≤ (∑ π : Equiv.Perm (Fin n), (lis π : ℝ)) / (Nat.factorial n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), (lds π : ℝ) =
      ∑ π : Equiv.Perm (Fin n), (lis π : ℝ) := by
    simp_rw [lds_eq_lis_revPerm]
    exact Equiv.sum_comp (Equiv.ofBijective revPerm revPerm_involutive.bijective)
      (fun π : Equiv.Perm (Fin n) => (lis π : ℝ))
  have hpt : ∀ π : Equiv.Perm (Fin n), 2 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ) + (lds π : ℝ) := by
    intro π
    have hes : (n : ℝ) ≤ (lis π : ℝ) * (lds π : ℝ) := by exact_mod_cast erdos_szekeres π
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ ((lis π : ℝ) + (lds π : ℝ)) ^ 2 := by
      have h0 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith [sq_nonneg ((lis π : ℝ) - (lds π : ℝ)), h0, hes]
    nlinarith [Real.sqrt_nonneg (n : ℝ), (Nat.cast_nonneg (lis π) : (0 : ℝ) ≤ lis π),
      (Nat.cast_nonneg (lds π) : (0 : ℝ) ≤ lds π)]
  have hsum_lb : (Nat.factorial n : ℝ) * (2 * Real.sqrt (n : ℝ)) ≤
      ∑ π : Equiv.Perm (Fin n), ((lis π : ℝ) + (lds π : ℝ)) := by
    calc (Nat.factorial n : ℝ) * (2 * Real.sqrt (n : ℝ))
        = ∑ _π : Equiv.Perm (Fin n), 2 * Real.sqrt (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ π : Equiv.Perm (Fin n), ((lis π : ℝ) + (lds π : ℝ)) :=
          Finset.sum_le_sum fun π _ => hpt π
  rw [Finset.sum_add_distrib, hsum_eq] at hsum_lb
  rw [le_div_iff₀ hfac_pos]
  linarith

/-- Any strictly monotone function `Fin k → Fin k` is the identity. -/
lemma strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) (a : Fin k) : f a = a := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hge : ∀ x : Fin (m + 1), x ≤ f x := by
      intro x
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : f x.castSucc < f x.succ := hf Fin.castSucc_lt_succ
        have h1 : x.castSucc.val ≤ (f x.castSucc).val := ih
        have h2 : (f x.castSucc).val < (f x.succ).val := hlt
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (by simpa using h1) h2))
    have hbij : Function.Bijective f := ⟨hf.injective, Finite.injective_iff_surjective.mp hf.injective⟩
    let e : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective f hbij
    have hinv_sm : StrictMono e.symm := by
      intro x y hxy
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
      · exact hxy.ne (e.symm.injective heq).symm
      · have h1 : e (e.symm y) < e (e.symm x) := hf hlt
        simp only [Equiv.apply_symm_apply] at h1
        exact lt_asymm hxy h1
    have hge_inv : ∀ x : Fin (m + 1), x ≤ e.symm x := by
      intro x
      induction x using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ x ih =>
        have hlt : e.symm x.castSucc < e.symm x.succ := hinv_sm Fin.castSucc_lt_succ
        have h1 : x.castSucc.val ≤ (e.symm x.castSucc).val := ih
        have h2 : (e.symm x.castSucc).val < (e.symm x.succ).val := hlt
        exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (by simpa using h1) h2))
    have hle : f a ≤ a := by
      have := hge_inv (f a)
      have he : e.symm (f a) = a := by
        change e.symm (e a) = a
        exact e.symm_apply_apply a
      rwa [he] at this
    exact le_antisymm hle (hge a)

/-- Number of permutations of `Fin n` mapping a `k`-subset `I` increasingly onto a `k`-subset `J`
is `(n - k)!`. -/
lemma card_perm_fixing_subset {n k : ℕ} (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π : Equiv.Perm (Fin n) => I.image π = J ∧ IsIncr π I)).card = (n - k).factorial := by
  let eI : Fin k ≃o I := I.orderIsoOfFin hI
  let eJ : Fin k ≃o J := J.orderIsoOfFin hJ
  have hchar : ∀ π : Equiv.Perm (Fin n),
      (I.image π = J ∧ IsIncr π I) ↔
        ∀ a : Fin k, π (eI a).1 = (eJ a).1 := by
    intro π
    constructor
    · rintro ⟨him, hinc⟩
      have hmem : ∀ x : I, π x.1 ∈ J := fun x => him ▸ Finset.mem_image_of_mem π x.2
      let f : Fin k → Fin k := fun a => eJ.symm ⟨π (eI a).1, hmem (eI a)⟩
      have hf_sm : StrictMono f := by
        intro a b hab
        have h1 : (eI a).1 < (eI b).1 := eI.strictMono hab
        have h2 : π (eI a).1 < π (eI b).1 := hinc _ (eI a).2 _ (eI b).2 h1
        exact eJ.symm.strictMono h2
      intro a
      have hfa : f a = a := strictMono_fin_eq_id hf_sm a
      have := congrArg (fun x => (eJ x).1) hfa
      simpa [f] using this
    · intro hfix
      constructor
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          let a := eI.symm ⟨x, hx⟩
          have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
          rw [← ha, hfix a]
          exact (eJ a).2
        · intro hy
          let a := eJ.symm ⟨y, hy⟩
          refine ⟨(eI a).1, (eI a).2, ?_⟩
          rw [hfix a]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨y, hy⟩)
      · intro x hx y hy hxy
        let a := eI.symm ⟨x, hx⟩
        let b := eI.symm ⟨y, hy⟩
        have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
        have hb : (eI b).1 = y := congrArg Subtype.val (eI.apply_symm_apply ⟨y, hy⟩)
        have hab : a < b := by
          have : (⟨x, hx⟩ : I) < ⟨y, hy⟩ := hxy
          exact eI.symm.strictMono this
        rw [← ha, ← hb, hfix a, hfix b]
        exact eJ.strictMono hab
  have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π : Equiv.Perm (Fin n) => I.image π = J ∧ IsIncr π I) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π : Equiv.Perm (Fin n) => ∀ a : Fin k, π (eI a).1 = (eJ a).1) := by
    ext π; simp [hchar]
  rw [hfilt]
  have hIc : (Iᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hI]
  have hJc : (Jᶜ : Finset (Fin n)).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hJ]
  have hcardI : Fintype.card {x : Fin n // x ∈ Iᶜ} = n - k := by
    rw [Fintype.card_coe]; exact hIc
  have hcardJ : Fintype.card {x : Fin n // x ∈ Jᶜ} = n - k := by
    rw [Fintype.card_coe]; exact hJc
  let eIc : Fin (n - k) ≃ {x : Fin n // x ∉ I} :=
    (Fintype.equivFinOfCardEq hcardI).symm.trans
      (Equiv.subtypeEquivRight fun x => Finset.mem_compl)
  let eJc : Fin (n - k) ≃ {x : Fin n // x ∉ J} :=
    (Fintype.equivFinOfCardEq hcardJ).symm.trans
      (Equiv.subtypeEquivRight fun x => Finset.mem_compl)
  let toPerm : Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) := fun σ =>
    let f : Fin n → Fin n := fun x =>
      if hx : x ∈ I then (eJ (eI.symm ⟨x, hx⟩)).1
      else (eJc (σ (eIc.symm ⟨x, hx⟩))).1
    let g : Fin n → Fin n := fun y =>
      if hy : y ∈ J then (eI (eJ.symm ⟨y, hy⟩)).1
      else (eIc (σ.symm (eJc.symm ⟨y, hy⟩))).1
    { toFun := f
      invFun := g
      left_inv := fun x => by
        dsimp only [f, g]
        by_cases hx : x ∈ I
        · simp only [dif_pos hx]
          have hmem : (eJ (eI.symm ⟨x, hx⟩)).1 ∈ J := (eJ _).2
          simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply]
          exact congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
        · simp only [dif_neg hx]
          have hnot : (eJc (σ (eIc.symm ⟨x, hx⟩))).1 ∉ J := (eJc _).2
          simp only [dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
          exact congrArg Subtype.val (eIc.apply_symm_apply ⟨x, hx⟩)
      right_inv := fun y => by
        dsimp only [f, g]
        by_cases hy : y ∈ J
        · simp only [dif_pos hy]
          have hmem : (eI (eJ.symm ⟨y, hy⟩)).1 ∈ I := (eI _).2
          simp only [dif_pos hmem, Subtype.coe_eta, OrderIso.symm_apply_apply]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨y, hy⟩)
        · simp only [dif_neg hy]
          have hnot : (eIc (σ.symm (eJc.symm ⟨y, hy⟩))).1 ∉ I := (eIc _).2
          simp only [dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }
  have hbij : Set.BijOn toPerm (Finset.univ : Finset (Equiv.Perm (Fin (n - k))))
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ a : Fin k, π (eI a).1 = (eJ a).1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
      change (if hx : (eI a).1 ∈ I then (eJ (eI.symm ⟨(eI a).1, hx⟩)).1 else _) = (eJ a).1
      rw [dif_pos (eI a).2]
      simp
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.ext
      intro t
      have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π (eIc t).1) heq
      change (if hx : (eIc t).1 ∈ I then _ else (eJc (σ₁ (eIc.symm ⟨(eIc t).1, hx⟩))).1) =
        (if hx : (eIc t).1 ∈ I then _ else (eJc (σ₂ (eIc.symm ⟨(eIc t).1, hx⟩))).1) at h1
      rw [dif_neg (eIc t).2, dif_neg (eIc t).2] at h1
      have h2 : σ₁ (eIc.symm (eIc t)) = σ₂ (eIc.symm (eIc t)) := eJc.injective (Subtype.ext h1)
      simpa using h2
    · intro π hπ
      have hfix := (Finset.mem_filter.mp hπ).2
      have hmaps : ∀ x : Fin n, x ∈ I ↔ π x ∈ J := by
        intro x
        constructor
        · intro hx
          let a := eI.symm ⟨x, hx⟩
          have ha : (eI a).1 = x := congrArg Subtype.val (eI.apply_symm_apply ⟨x, hx⟩)
          rw [← ha, hfix a]; exact (eJ a).2
        · intro hy
          let a := eJ.symm ⟨π x, hy⟩
          have ha : (eJ a).1 = π x := congrArg Subtype.val (eJ.apply_symm_apply ⟨π x, hy⟩)
          have heq : π (eI a).1 = π x := (hfix a).trans ha
          rw [← π.injective heq]; exact (eI a).2
      let σ : Equiv.Perm (Fin (n - k)) :=
        { toFun := fun t => eJc.symm ⟨π (eIc t).1, fun h => (eIc t).2 ((hmaps _).mpr h)⟩
          invFun := fun u => eIc.symm ⟨π.symm (eJc u).1, fun h => (eJc u).2 (by
            have := (hmaps _).mp h; simpa using this)⟩
          left_inv := fun t => by simp
          right_inv := fun u => by simp }
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro x
      change (if hx : x ∈ I then (eJ (eI.symm ⟨x, hx⟩)).1
        else (eJc (σ (eIc.symm ⟨x, hx⟩))).1) = π x
      by_cases hx : x ∈ I
      · rw [dif_pos hx]
        have := hfix (eI.symm ⟨x, hx⟩)
        simpa using this.symm
      · rw [dif_neg hx]
        simp [σ]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin (n - k)))).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ a : Fin k, π (eI a).1 = (eJ a).1)).card :=
    Finset.card_bij (fun σ _ => toPerm σ)
      (fun σ hσ => hbij.mapsTo hσ)
      (fun a ha b hb h => hbij.injOn ha hb h)
      (fun π hπ => by obtain ⟨σ, hσ, rfl⟩ := hbij.surjOn hπ; exact ⟨σ, hσ, rfl⟩)
  simpa [Fintype.card_perm, Fintype.card_fin] using hcard.symm

/-- Elementary first-moment upper tail for `lis`:
`#{π | L ≤ lis π} / n! ≤ (n ^ L) / (L!)^2`. -/
lemma card_lis_ge_le (n L : ℕ) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card : ℝ) ≤
      (Nat.factorial n : ℝ) * ((n : ℝ) ^ L / ((L.factorial : ℝ) ^ 2)) := by
  by_cases hLn : L ≤ n
  · have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) ⊆
        (Finset.powersetCard L (Finset.univ : Finset (Fin n)) ×ˢ
          Finset.powersetCard L (Finset.univ : Finset (Fin n))).biUnion
        (fun p => (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => p.1.image π = p.2 ∧ IsIncr π p.1)) := by
      intro π hπ
      have hL : L ≤ lis π := (Finset.mem_filter.mp hπ).2
      have hex : ∃ s : Finset (Fin n), IsIncr π s ∧ s.card = lis π := by
        let F := (Finset.univ : Finset (Finset (Fin n))).filter (IsIncr π)
        have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a ha => (Finset.notMem_empty a ha).elim⟩⟩
        obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F Finset.card hne
        exact ⟨s, (Finset.mem_filter.mp hsF).2,
          le_antisymm (Finset.le_sup (f := Finset.card) hsF) (Finset.sup_le hmax)⟩
      obtain ⟨s, hs_inc, hs_card⟩ := hex
      obtain ⟨I, hIs, hI_card⟩ := Finset.exists_subset_card_eq (hs_card.symm ▸ hL)
      have hI_inc : IsIncr π I := fun a ha b hb hab => hs_inc a (hIs ha) b (hIs hb) hab
      refine Finset.mem_biUnion.mpr ⟨(I, I.image π), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
        rw [Finset.card_image_of_injective _ π.injective, hI_card]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hI_inc⟩
    have hcard_le : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card ≤
        (n.choose L) ^ 2 * (n - L).factorial := by
      calc ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card
          ≤ ((Finset.powersetCard L (Finset.univ : Finset (Fin n)) ×ˢ
              Finset.powersetCard L (Finset.univ : Finset (Fin n))).biUnion
            (fun p => (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) => p.1.image π = p.2 ∧ IsIncr π p.1))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ (Finset.powersetCard L (Finset.univ : Finset (Fin n)) ×ˢ
              Finset.powersetCard L (Finset.univ : Finset (Fin n))),
            ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun π : Equiv.Perm (Fin n) => p.1.image π = p.2 ∧ IsIncr π p.1)).card :=
            Finset.card_biUnion_le
        _ = ∑ _p ∈ (Finset.powersetCard L (Finset.univ : Finset (Fin n)) ×ˢ
              Finset.powersetCard L (Finset.univ : Finset (Fin n))), (n - L).factorial := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            exact card_perm_fixing_subset p.1 p.2
              (Finset.mem_powersetCard.mp hp1).2 (Finset.mem_powersetCard.mp hp2).2
        _ = (n.choose L) ^ 2 * (n - L).factorial := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
    have hcard_real : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => L ≤ lis π)).card : ℝ) ≤
        ((n.choose L : ℝ) ^ 2) * ((n - L).factorial : ℝ) := by exact_mod_cast hcard_le
    have hchoose_id : (n.choose L : ℝ) * (L.factorial : ℝ) * ((n - L).factorial : ℝ) =
        (n.factorial : ℝ) := by
      have hnat : n.choose L * L.factorial * (n - L).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hLn
      exact_mod_cast hnat
    have hchoose_le : (n.choose L : ℝ) * (L.factorial : ℝ) ≤ (n : ℝ) ^ L := by
      have h1 : L.factorial * n.choose L = n.descFactorial L :=
        (Nat.descFactorial_eq_factorial_mul_choose n L).symm
      have h2 : n.descFactorial L ≤ n ^ L := Nat.descFactorial_le_pow n L
      have h3 : (L.factorial : ℝ) * (n.choose L : ℝ) ≤ (n : ℝ) ^ L := by
        exact_mod_cast h1.symm ▸ h2
      linarith
    have hLfac_pos : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
    have hnm_pos : (0 : ℝ) < ((n - L).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - L)
    refine le_trans hcard_real ?_
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hLfac_pos)]
    calc (n.choose L : ℝ) ^ 2 * ((n - L).factorial : ℝ) * (L.factorial : ℝ) ^ 2
        = ((n.choose L : ℝ) * (L.factorial : ℝ) * ((n - L).factorial : ℝ)) *
            ((n.choose L : ℝ) * (L.factorial : ℝ)) := by ring
      _ = (n.factorial : ℝ) * ((n.choose L : ℝ) * (L.factorial : ℝ)) := by rw [hchoose_id]
      _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ L :=
          mul_le_mul_of_nonneg_left hchoose_le (Nat.cast_nonneg _)
  · have hemp : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hL
      have hle : lis π ≤ n := Finset.sup_le fun s _ => by
        simpa [Fintype.card_fin] using Finset.card_le_univ s
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

lemma prob_lis_ge_three_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) / (Nat.factorial n : ℝ) ≤
      (8 / 9 : ℝ) ^ (Nat.ceil (3 * Real.sqrt (n : ℝ))) := by
  let L := Nat.ceil (3 * Real.sqrt (n : ℝ))
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hL_ge : 3 * Real.sqrt (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by linarith) hL_ge
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ)) ⊆
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π) := by
    intro π hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Nat.ceil_le.mpr (Finset.mem_filter.mp hπ).2
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => 3 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) / (Nat.factorial n : ℝ) ≤
      (n : ℝ) ^ L / ((L.factorial : ℝ) ^ 2) := by
    have hc : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => 3 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ))).card : ℝ) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => L ≤ lis π)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 := le_trans hc (card_lis_ge_le n L)
    exact (div_le_iff₀ hfac_pos).mpr (by linarith)
  refine le_trans h1 ?_
  have hLfac_lb : ((L : ℝ) / Real.exp 1) ^ L ≤ (L.factorial : ℝ) := by
    have hfac_pos' : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
    have hexp : (L : ℝ) ^ L / (L.factorial : ℝ) ≤ Real.exp (L : ℝ) :=
      Real.pow_div_factorial_le_exp (L : ℝ) (Nat.cast_nonneg L) L
    have hexp2 : Real.exp (L : ℝ) = (Real.exp 1) ^ L := by
      rw [show (L : ℝ) = (L : ℕ) * (1 : ℝ) by ring, Real.exp_nat_mul]
    rw [hexp2] at hexp
    have h2 : (L : ℝ) ^ L ≤ (Real.exp 1) ^ L * (L.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos').mp hexp
    rw [div_pow]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (Real.exp 1) ^ L)).mpr (by linarith)
  have hLfac_sq : (((L : ℝ) / Real.exp 1) ^ L) ^ 2 ≤ (L.factorial : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hLfac_lb 2
  have hden_pos : 0 < (((L : ℝ) / Real.exp 1) ^ L) ^ 2 := by positivity
  have h2 : (n : ℝ) ^ L / (L.factorial : ℝ) ^ 2 ≤
      (n : ℝ) ^ L / (((L : ℝ) / Real.exp 1) ^ L) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hLfac_sq
  refine le_trans h2 ?_
  have hrw : (n : ℝ) ^ L / (((L : ℝ) / Real.exp 1) ^ L) ^ 2 =
      ((Real.exp 1) ^ 2 * (n : ℝ) / (L : ℝ) ^ 2) ^ L := by
    rw [div_pow, div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm 2 L]
    field_simp [hL_pos.ne', (Real.exp_pos 1).ne']
  rw [hrw]
  refine pow_le_pow_left₀ (by positivity) ?_ L
  have hLsq : 9 * (n : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  have he2 : (Real.exp 1) ^ 2 ≤ 8 := by
    have hlt := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
  nlinarith

/-- Elementary decay bound `n * (8/9)^{ceil(3 √n)} ≤ √n / 4` for `n ≥ 10000`. -/
lemma tail_mul_le_quarter_sqrt (n : ℕ) (hn : 10000 ≤ n) :
    (n : ℝ) * (8 / 9 : ℝ) ^ (Nat.ceil (3 * Real.sqrt (n : ℝ))) ≤ Real.sqrt (n : ℝ) / 4 := by
  have hsn_ge : (100 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  -- Use `(9/8)^k ≥ 1 + k/8`? Too weak for quadratic `n`; use `(9/8)^k ≥ (k/27)^3 / 6`?
  -- Even cleaner: `(9/8)^L = (1 + 1/8)^L ≥ 1 + L/8 + L(L-1)/128 ≥ (L-1)^2 / 128`!
  -- Wait: `n / √n = √n`, so we ONLY need `(9/8)^L ≥ 4 * √n`!
  -- Since `L ≥ 3 √n ≥ 300`, `(9/8)^L ≥ (9/8)^20 * (9/8)^(L - 20)`! Wait: `(1 + 1/8)^20 > 10` AND
  -- even simpler: `(9/8)^L = (1 + 1/8)^L ≥ 1 + L*(L-1)/(2 * 64)` (binomial theorem degree 2)!
  -- Check: for `L ≥ 300`, `L*(L-1)/128 ≥ 3*√n * 299 / 128 > 7 * √n > 4 * √n`!! 3 LINES!!
  let L := Nat.ceil (3 * Real.sqrt (n : ℝ))
  have hL_ge_real : 3 * Real.sqrt (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_ge : 300 ≤ L := by
    have : (300 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hbinom : (1 + (1 / 8 : ℝ)) ^ L ≥ 1 + (L : ℝ) * ((L : ℝ) - 1) / 128 := by
    have hadd := add_pow (1 / 8 : ℝ) (1 : ℝ) L
    rw [add_comm] at hadd
    have h2mem : 2 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have h0mem : 0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range (L + 1) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h0mem
      · rw [Finset.mem_singleton.mp hx2]; exact h2mem
    have hge : ∑ k ∈ ({0, 2} : Finset ℕ), (1 / 8 : ℝ) ^ k * 1 ^ (L - k) * (L.choose k : ℝ) ≤
        (1 + (1 / 8 : ℝ)) ^ L := by
      rw [hadd]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2)] at hge
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hge
    have hch2 : (L.choose 2 : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ L * (L - 1) := Nat.even_mul_pred_self L |>.two_dvd
      have hcast : ((L * (L - 1) / 2 : ℕ) : ℝ) = (L * (L - 1) : ℕ) / (2 : ℝ) := by
        rw [Nat.cast_div hdiv (by norm_num)]; norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    rw [hch2] at hge
    linarith
  have h98 : 4 * Real.sqrt (n : ℝ) ≤ (9 / 8 : ℝ) ^ L := by
    have heq : (1 + (1 / 8 : ℝ)) = 9 / 8 := by norm_num
    rw [← heq]
    nlinarith [hbinom, hL_ge_real, hsn_ge]
  have hinv : (8 / 9 : ℝ) ^ L = ((9 / 8 : ℝ) ^ L)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hinv]
  have h98_pos : 0 < (9 / 8 : ℝ) ^ L := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h98_pos]
  have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  nlinarith [h98, hnsq, hsn_pos]

/-- For `n ≥ 10000`, at least `1/12` of all permutations in `S_n` have `√n / 2 ≤ lis π < 3 √n`. -/
lemma prob_lis_in_window (n : ℕ) (hn : 10000 ≤ n) :
    (1 / 12 : ℝ) ≤
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => Real.sqrt (n : ℝ) / 2 ≤ (lis π : ℝ) ∧
            (lis π : ℝ) < 3 * Real.sqrt (n : ℝ))).card : ℝ) / (Nat.factorial n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let A_low := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => (lis π : ℝ) < Real.sqrt (n : ℝ) / 2)
  let A_mid := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => Real.sqrt (n : ℝ) / 2 ≤ (lis π : ℝ) ∧ (lis π : ℝ) < 3 * Real.sqrt (n : ℝ))
  let A_hi := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => 3 * Real.sqrt (n : ℝ) ≤ (lis π : ℝ))
  have hsum_le : ∑ π : Equiv.Perm (Fin n), (lis π : ℝ) ≤
      (Real.sqrt (n : ℝ) / 2) * (Nat.factorial n : ℝ) +
      (3 * Real.sqrt (n : ℝ)) * (A_mid.card : ℝ) +
      (n : ℝ) * (A_hi.card : ℝ) := by
    have hpt : ∀ π : Equiv.Perm (Fin n), (lis π : ℝ) ≤
        (Real.sqrt (n : ℝ) / 2) +
        (if π ∈ A_mid then 3 * Real.sqrt (n : ℝ) else 0) +
        (if π ∈ A_hi then (n : ℝ) else 0) := by
      intro π
      have hle_n : (lis π : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.sup_le fun s _ => by simpa [Fintype.card_fin] using Finset.card_le_univ s)
      by_cases h1 : (lis π : ℝ) < Real.sqrt (n : ℝ) / 2
      · have hnot_m : π ∉ A_mid := by simp [A_mid, not_le.mpr h1]
        have hnot_h : π ∉ A_hi := by simp [A_hi]; linarith
        simp [hnot_m, hnot_h, h1.le]
      · push Not at h1
        by_cases h2 : (lis π : ℝ) < 3 * Real.sqrt (n : ℝ)
        · have hm : π ∈ A_mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          have hnot_h : π ∉ A_hi := by simp [A_hi, h2]
          simp [hm, hnot_h]; linarith
        · push Not at h2
          have hh : π ∈ A_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hnot_m : π ∉ A_mid := by simp [A_mid]; intro _; exact h2
          simp [hh, hnot_m]; linarith
    calc ∑ π : Equiv.Perm (Fin n), (lis π : ℝ)
        ≤ ∑ π : Equiv.Perm (Fin n),
            ((Real.sqrt (n : ℝ) / 2) +
              (if π ∈ A_mid then 3 * Real.sqrt (n : ℝ) else 0) +
              (if π ∈ A_hi then (n : ℝ) else 0)) := Finset.sum_le_sum fun π _ => hpt π
      _ = (Real.sqrt (n : ℝ) / 2) * (Nat.factorial n : ℝ) +
            (3 * Real.sqrt (n : ℝ)) * (A_mid.card : ℝ) +
            (n : ℝ) * (A_hi.card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
            Finset.univ_inter]
          ring
  have havg := avg_lis_ge_sqrt n
  have hdiv : (∑ π : Equiv.Perm (Fin n), (lis π : ℝ)) / (Nat.factorial n : ℝ) ≤
      Real.sqrt (n : ℝ) / 2 +
      3 * Real.sqrt (n : ℝ) * ((A_mid.card : ℝ) / (Nat.factorial n : ℝ)) +
      (n : ℝ) * ((A_hi.card : ℝ) / (Nat.factorial n : ℝ)) := by
    rw [div_le_iff₀ hfac_pos]
    calc ∑ π : Equiv.Perm (Fin n), (lis π : ℝ)
        ≤ (Real.sqrt (n : ℝ) / 2) * (Nat.factorial n : ℝ) +
          (3 * Real.sqrt (n : ℝ)) * (A_mid.card : ℝ) +
          (n : ℝ) * (A_hi.card : ℝ) := hsum_le
      _ = _ := by field_simp [hfac_pos.ne']
  have hhi_prob : (A_hi.card : ℝ) / (Nat.factorial n : ℝ) ≤
      (8 / 9 : ℝ) ^ (Nat.ceil (3 * Real.sqrt (n : ℝ))) := prob_lis_ge_three_sqrt n hn1
  have hhi_term : (n : ℝ) * ((A_hi.card : ℝ) / (Nat.factorial n : ℝ)) ≤ Real.sqrt (n : ℝ) / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hhi_prob (Nat.cast_nonneg n))
      (tail_mul_le_quarter_sqrt n hn)
  have hcomb : Real.sqrt (n : ℝ) / 4 ≤
      3 * Real.sqrt (n : ℝ) * ((A_mid.card : ℝ) / (Nat.factorial n : ℝ)) := by
    linarith [havg, hdiv, hhi_term]
  nlinarith [hsn_pos]

/-! ## Section 2: Point Configurations on `(0, 1)²` and Continuous-to-Discrete Bridge -/

/-- Uniform probability measure on `(0, 1)`. -/
noncomputable def uMeas : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Uniform probability measure on `(0, 1) × (0, 1)`. -/
noncomputable def u2 : Measure (ℝ × ℝ) := uMeas.prod uMeas

/-- Uniform product probability measure on `Fin n → ℝ × ℝ`. -/
noncomputable def μ (n : ℕ) : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => u2)

/-- Uniform product probability measure on `Fin n → ℝ`. -/
noncomputable def μ1 (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => uMeas)

instance instIsProb_uMeas : IsProbabilityMeasure uMeas := by
  constructor
  rw [uMeas, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

instance instIsProb_u2 : IsProbabilityMeasure u2 :=
  Measure.prod.instIsProbabilityMeasure uMeas uMeas

instance instIsProb_μ (n : ℕ) : IsProbabilityMeasure (μ n) :=
  Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => u2)

instance instIsProb_μ1 (n : ℕ) : IsProbabilityMeasure (μ1 n) :=
  Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => uMeas)

/-- All points lie in `(0, 1) × (0, 1)`. -/
def InBox {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, P i ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- All `x`-coordinates and all `y`-coordinates are distinct. -/
def AllDistinct {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective (fun i => (P i).1) ∧ Function.Injective (fun i => (P i).2)

/-- Coordinatewise strict increasing subsequence of a point configuration `P : Fin n → ℝ × ℝ`. -/
def IsIncrPts {n : ℕ} (P : Fin n → ℝ × ℝ) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    (((P i).1 < (P j).1 ∧ (P i).2 < (P j).2) ∨ ((P j).1 < (P i).1 ∧ (P j).2 < (P i).2))

noncomputable instance instDecidable_IsIncrPts {n : ℕ} (P : Fin n → ℝ × ℝ) (s : Finset (Fin n)) :
    Decidable (IsIncrPts P s) := by
  unfold IsIncrPts; infer_instance

/-- Length of a longest increasing subsequence of a point configuration `P`. -/
noncomputable def lisPts {n : ℕ} (P : Fin n → ℝ × ℝ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).sup Finset.card

/-- Number of longest increasing subsequences of a point configuration `P`. -/
noncomputable def numLISPts {n : ℕ} (P : Fin n → ℝ × ℝ) : ℕ :=
  (((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
    (fun s => s.card = lisPts P)).card

lemma measurableSet_isIncrPts {n : ℕ} (s : Finset (Fin n)) :
    MeasurableSet {P : Fin n → ℝ × ℝ | IsIncrPts P s} := by
  have heq : {P : Fin n → ℝ × ℝ | IsIncrPts P s} =
      ⋂ i ∈ (s : Set (Fin n)), ⋂ j ∈ (s : Set (Fin n)), ⋂ (_ : i ≠ j),
        ({P : Fin n → ℝ × ℝ | (P i).1 < (P j).1} ∩ {P : Fin n → ℝ × ℝ | (P i).2 < (P j).2}) ∪
        ({P : Fin n → ℝ × ℝ | (P j).1 < (P i).1} ∩ {P : Fin n → ℝ × ℝ | (P j).2 < (P i).2}) := by
    ext P; simp [IsIncrPts]
  rw [heq]
  refine MeasurableSet.biInter (Finset.countable_toSet s) fun i _ =>
    MeasurableSet.biInter (Finset.countable_toSet s) fun j _ =>
      MeasurableSet.iInter fun (_ : i ≠ j) => ?_
  have h1 : MeasurableSet {P : Fin n → ℝ × ℝ | (P i).1 < (P j).1} :=
    measurableSet_lt (measurable_fst.comp (measurable_pi_apply i))
      (measurable_fst.comp (measurable_pi_apply j))
  have h2 : MeasurableSet {P : Fin n → ℝ × ℝ | (P i).2 < (P j).2} :=
    measurableSet_lt (measurable_snd.comp (measurable_pi_apply i))
      (measurable_snd.comp (measurable_pi_apply j))
  have h3 : MeasurableSet {P : Fin n → ℝ × ℝ | (P j).1 < (P i).1} :=
    measurableSet_lt (measurable_fst.comp (measurable_pi_apply j))
      (measurable_fst.comp (measurable_pi_apply i))
  have h4 : MeasurableSet {P : Fin n → ℝ × ℝ | (P j).2 < (P i).2} :=
    measurableSet_lt (measurable_snd.comp (measurable_pi_apply j))
      (measurable_snd.comp (measurable_pi_apply i))
  exact (h1.inter h2).union (h3.inter h4)

lemma measurable_lisPts (n : ℕ) : Measurable (@lisPts n) := by
  intro A _
  rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable A) fun k _ => ?_
  have heq : (@lisPts n) ⁻¹' {k} =
      {P : Fin n → ℝ × ℝ | (∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k) ∧
        (∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k)} := by
    ext P
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨fun s hs => hk ▸ Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), ?_⟩
      let F := (Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)
      have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a ha => (Finset.notMem_empty a ha).elim⟩⟩
      obtain ⟨s, hsF, hmax⟩ := Finset.exists_max_image F Finset.card hne
      refine ⟨s, (Finset.mem_filter.mp hsF).2, ?_⟩
      rw [← hk]
      exact le_antisymm (Finset.le_sup (f := Finset.card) hsF) (Finset.sup_le hmax)
    · rintro ⟨hle, s, hs, hsc⟩
      exact le_antisymm (Finset.sup_le fun t ht => hle t (Finset.mem_filter.mp ht).2)
        (hsc ▸ Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
  rw [heq]
  have h1 : {P : Fin n → ℝ × ℝ | ∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k} =
      ⋂ s : Finset (Fin n), if s.card ≤ k then Set.univ else {P | IsIncrPts P s}ᶜ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun s => ?_
    by_cases hsk : s.card ≤ k <;> simp [hsk]
  have h2 : {P : Fin n → ℝ × ℝ | ∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k} =
      ⋃ s : Finset (Fin n), if s.card = k then {P | IsIncrPts P s} else ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine exists_congr fun s => ?_
    by_cases hsk : s.card = k <;> simp [hsk]
  have hsplit : {P : Fin n → ℝ × ℝ | (∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k) ∧
        (∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k)} =
      {P | ∀ s : Finset (Fin n), IsIncrPts P s → s.card ≤ k} ∩
      {P | ∃ s : Finset (Fin n), IsIncrPts P s ∧ s.card = k} := rfl
  rw [hsplit, h1, h2]
  refine (MeasurableSet.iInter fun s : Finset (Fin n) => ?_).inter
    (MeasurableSet.iUnion fun s : Finset (Fin n) => ?_)
  · by_cases hsk : s.card ≤ k
    · simp [hsk]
    · simp [hsk, (measurableSet_isIncrPts s).compl]
  · by_cases hsk : s.card = k
    · simp [hsk, measurableSet_isIncrPts s]
    · simp [hsk]

lemma measurable_numLISPts (n : ℕ) : Measurable (@numLISPts n) := by
  intro A _
  rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable A) fun m _ => ?_
  have heq : (@numLISPts n) ⁻¹' {m} =
      ⋃ k ∈ Finset.range (n + 1),
        ((@lisPts n) ⁻¹' {k}) ∩
        ⋃ S ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
            (fun S => S.card = m ∧ ∀ s ∈ S, s.card = k),
          (⋂ s ∈ S, {P : Fin n → ℝ × ℝ | IsIncrPts P s}) ∩
          (⋂ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k ∧ s ∉ S),
            {P : Fin n → ℝ × ℝ | IsIncrPts P s}ᶜ) := by
    ext P
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_range, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hm
      have hle : lisPts P ≤ n := Finset.sup_le fun s _ => by
        simpa [Fintype.card_fin] using Finset.card_le_univ s
      refine ⟨lisPts P, by omega, rfl,
        ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
          (fun s => s.card = lisPts P), ?_, ?_, ?_⟩
      · exact ⟨hm, fun s hs => (Finset.mem_filter.mp hs).2⟩
      · intro s hs; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      · intro s ⟨hsc, hnot⟩ hinc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, hsc⟩)
    · rintro ⟨k, _, hk, S, ⟨hScard, hSk⟩, hS_in, hS_out⟩
      have hEq : ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter
          (fun s => s.card = lisPts P) = S := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
        constructor
        · rintro ⟨hinc, hsc⟩
          by_contra hnot
          exact hS_out s ⟨hsc, hnot⟩ hinc
        · intro hs
          exact ⟨hS_in s hs, hSk s hs⟩
      rw [numLISPts, hEq, hScard]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
    ((measurable_lisPts n) (measurableSet_singleton k)).inter
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ =>
        (MeasurableSet.biInter (Finset.countable_toSet _) fun s _ => measurableSet_isIncrPts s).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun s _ => (measurableSet_isIncrPts s).compl))

/-- Open simplex `Simplex σ` in `(Fin n → ℝ)`. -/
def Simplex {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i j : Fin n, i < j → x (σ i) < x (σ j)}

lemma measurableSet_simplex {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet (Simplex σ) := by
  have heq : Simplex σ = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      {x : Fin n → ℝ | x (σ i) < x (σ j)} := by
    ext x; simp [Simplex]
  rw [heq]
  refine MeasurableSet.iInter fun i : Fin n => MeasurableSet.iInter fun j : Fin n =>
    MeasurableSet.iInter fun (_ : i < j) => ?_
  exact measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))

lemma pairwise_disjoint_simplex (n : ℕ) :
    Pairwise (Function.onFun Disjoint (@Simplex n)) := by
  intro σ τ hne
  change Disjoint (Simplex σ) (Simplex τ)
  rw [Set.disjoint_left]
  intro x hσ hτ
  have hex : ∃ i j : Fin n, i < j ∧ τ.symm (σ j) < τ.symm (σ i) := by
    by_contra hall
    push Not at hall
    have hsm : StrictMono (fun i : Fin n => τ.symm (σ i)) := fun i j hij =>
      lt_of_le_of_ne (hall i j hij) ((τ.symm.injective.comp σ.injective).ne hij.ne)
    apply hne
    apply Equiv.ext
    intro i
    have h1 : τ.symm (σ i) = i := strictMono_fin_eq_id hsm i
    simpa using congrArg τ h1
  obtain ⟨i, j, hij, hji⟩ := hex
  have h1 : x (σ i) < x (σ j) := hσ i j hij
  have h2 : x (τ (τ.symm (σ j))) < x (τ (τ.symm (σ i))) := hτ _ _ hji
  simp only [Equiv.apply_symm_apply] at h2
  linarith

lemma uMeas_diag_zero (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    μ1 n {x : Fin n → ℝ | x i = x j} = 0 := by
  have hle : μ1 n {x : Fin n → ℝ | x i = x j} ≤
      (uMeas.prod uMeas) {p : ℝ × ℝ | p.1 = p.2} := by
    let e : Fin 2 ≃ {k : Fin n // k = i ∨ k = j} :=
      { toFun := fun a => if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
        invFun := fun k => if k.1 = i then 0 else 1
        left_inv := fun a => by fin_cases a <;> simp [hij.symm]
        right_inv := fun k => by
          rcases k with ⟨k, rfl | rfl⟩
          · simp
          · simp [hij.symm] }
    have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => uMeas) (fun k => k = i ∨ k = j)
    have hmp2 := measurePreserving_piCongrLeft (fun _ : {k : Fin n // k = i ∨ k = j} => uMeas) e
    have hmp_fst : MeasurePreserving Prod.fst
        ((Measure.pi fun _ : {k : Fin n // k = i ∨ k = j} => uMeas).prod
          (Measure.pi fun _ : {k : Fin n // ¬(k = i ∨ k = j)} => uMeas))
        (Measure.pi fun _ : {k : Fin n // k = i ∨ k = j} => uMeas) :=
      measurePreserving_fst
    have hmp_pair : MeasurePreserving (fun x : Fin n → ℝ => (x i, x j)) (μ1 n) (uMeas.prod uMeas) := by
      let ev2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
      have hmp_ev2 : MeasurePreserving ev2 (Measure.pi fun _ : Fin 2 => uMeas) (uMeas.prod uMeas) := by
        refine ⟨ev2.measurable, ?_⟩
        have : IsProbabilityMeasure (Measure.map ev2 (Measure.pi fun _ : Fin 2 => uMeas)) :=
          Measure.isProbabilityMeasure_map ev2.measurable.aemeasurable
        refine Measure.ext_prod fun {s t} hs ht => ?_
        rw [Measure.map_apply ev2.measurable (hs.prod ht), Measure.prod_prod]
        have hpre : ev2 ⁻¹' (s ×ˢ t) = Set.univ.pi (fun a : Fin 2 => if a = 0 then s else t) := by
          ext f
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
            ev2, MeasurableEquiv.finTwoArrow_apply]
          constructor
          · rintro ⟨h0, h1⟩ a; fin_cases a <;> assumption
          · intro h; exact ⟨h 0, h 1⟩
        rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
        simp
      have hcomp := hmp_ev2.comp (hmp2.symm.comp (hmp_fst.comp hmp1))
      have hfun : (ev2 ∘ (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e).symm ∘ Prod.fst ∘
          MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun k => k = i ∨ k = j)) =
          fun x : Fin n → ℝ => (x i, x j) := by
        ext x <;> simp [ev2, e, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piCongrLeft]
      rwa [hfun] at hcomp
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [← hmp_pair.measure_preimage hmeas.nullMeasurableSet]
    rfl
  refine le_antisymm (le_trans hle (le_of_eq ?_)) bot_le
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have h0 : ∀ a : ℝ, uMeas (Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun a => by
    have heq : Prod.mk a ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {a} := by ext b; simp [eq_comm]
    rw [heq, uMeas, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  simp_rw [h0]
  simp

lemma μ1_injective_eq_one (n : ℕ) :
    μ1 n {x : Fin n → ℝ | Function.Injective x} = 1 := by
  have hcompl : {x : Fin n → ℝ | Function.Injective x}ᶜ =
      ⋃ i : Fin n, ⋃ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j),
        {x : Fin n → ℝ | x i = x j} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall,
      Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, j, hxy, hne⟩; exact ⟨i, j, hne, hxy⟩
    · rintro ⟨i, j, hne, hxy⟩; exact ⟨i, j, hxy, hne⟩
  have hnull : μ1 n {x : Fin n → ℝ | Function.Injective x}ᶜ = 0 := by
    rw [hcompl]
    refine measure_iUnion_null fun i =>
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj => ?_
    exact uMeas_diag_zero n (Finset.mem_filter.mp hj).2
  have hmeas : MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
    rw [← MeasurableSet.compl_iff, hcompl]
    exact MeasurableSet.iUnion fun i => MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ =>
      (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  have h1 : μ1 n {x : Fin n → ℝ | Function.Injective x} +
      μ1 n {x : Fin n → ℝ | Function.Injective x}ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  rw [hnull, add_zero] at h1
  exact h1

lemma μ1_simplex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    μ1 n (Simplex σ) = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  have hsame : ∀ τ : Equiv.Perm (Fin n), μ1 n (Simplex τ) = μ1 n (Simplex 1) := by
    intro τ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => uMeas) τ
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ) ⁻¹' (Simplex τ) = Simplex 1 := by
      ext x
      simp only [Set.mem_preimage, Simplex, Set.mem_ofPred_eq, Equiv.Perm.one_apply,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      constructor
      · intro h i j hij
        have := h i j hij
        simpa using this
      · intro h i j hij
        simpa using h i j hij
    rw [μ1, ← hmp.measure_preimage (measurableSet_simplex τ).nullMeasurableSet, hpre]
  have hunion : (⋃ τ : Equiv.Perm (Fin n), Simplex τ) = {x : Fin n → ℝ | Function.Injective x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨τ, hτ⟩ i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (τ.symm.injective.ne hne) with hlt | hlt
      · have := hτ _ _ hlt; simp at this; linarith
      · have := hτ _ _ hlt; simp at this; linarith
    · intro hx
      let S : Finset ℝ := Finset.univ.image x
      have hScard : S.card = n := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      let eS : Fin n ≃o S := S.orderIsoOfFin hScard
      let f : Fin n ≃ Fin n :=
        { toFun := fun i => (Finset.mem_image.mp (eS i).2).choose
          invFun := fun k => eS.symm ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
          left_inv := fun i => by
            dsimp only
            have hspec := (Finset.mem_image.mp (eS i).2).choose_spec.2
            have : (⟨x (Finset.mem_image.mp (eS i).2).choose,
              Finset.mem_image_of_mem x (Finset.mem_univ _)⟩ : S) = eS i := Subtype.ext hspec
            rw [this, OrderIso.symm_apply_apply]
          right_inv := fun k => by
            dsimp only
            have hspec := (Finset.mem_image.mp (eS (eS.symm ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩)).2).choose_spec.2
            exact hx (hspec.trans (congrArg Subtype.val (eS.apply_symm_apply _))) }
      refine ⟨f, fun i j hij => ?_⟩
      have hi := (Finset.mem_image.mp (eS i).2).choose_spec.2
      have hj := (Finset.mem_image.mp (eS j).2).choose_spec.2
      change x (Finset.mem_image.mp (eS i).2).choose < x (Finset.mem_image.mp (eS j).2).choose
      rw [hi, hj]
      exact eS.strictMono hij
  have htot : (Nat.factorial n : ℝ≥0∞) * μ1 n (Simplex 1) = 1 := by
    have h1 := measure_iUnion (μ := μ1 n) (pairwise_disjoint_simplex n) (fun τ => measurableSet_simplex τ)
    rw [hunion, μ1_injective_eq_one n] at h1
    rw [tsum_fintype] at h1
    simp_rw [hsame] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1.symm
  have hfac_ne0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hfac_netop : (Nat.factorial n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hsame σ]
  calc μ1 n (Simplex 1)
      = (Nat.factorial n : ℝ≥0∞)⁻¹ * ((Nat.factorial n : ℝ≥0∞) * μ1 n (Simplex 1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_netop, one_mul]
    _ = (Nat.factorial n : ℝ≥0∞)⁻¹ := by rw [htot, mul_one]

/-- Open cell `Cell σ τ` in `(Fin n → ℝ × ℝ)` where `σ` sorts `x` and `τ` sorts `y`. -/
def Cell {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ × ℝ) :=
  {P : Fin n → ℝ × ℝ |
    (∀ i j : Fin n, i < j → (P (σ i)).1 < (P (σ j)).1) ∧
    (∀ i j : Fin n, i < j → (P (τ i)).2 < (P (τ j)).2)}

lemma measurableSet_cell {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : MeasurableSet (Cell σ τ) := by
  have hpre : Cell σ τ = (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      (Simplex σ ×ˢ Simplex τ) := by
    ext P; rfl
  rw [hpre]
  exact (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable
    ((measurableSet_simplex σ).prod (measurableSet_simplex τ))

lemma μ_cell (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    μ n (Cell σ τ) = ((Nat.factorial n : ℝ≥0∞)⁻¹) ^ 2 := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => uMeas) (fun _ => uMeas)
  have hpre : Cell σ τ = (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      (Simplex σ ×ˢ Simplex τ) := by ext P; rfl
  rw [μ, u2, hpre, hmp.measure_preimage ((measurableSet_simplex σ).prod (measurableSet_simplex τ)).nullMeasurableSet,
    Measure.prod_prod]
  change μ1 n (Simplex σ) * μ1 n (Simplex τ) = _
  rw [μ1_simplex, μ1_simplex, sq]

lemma pairwise_disjoint_cell (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Cell p.1 p.2) := by
  intro p q hpq
  change Disjoint (Cell p.1 p.2) (Cell q.1 q.2)
  rw [Set.disjoint_left]
  intro P hP1 hP2
  apply hpq
  have h1 : p.1 = q.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_simplex n hne)
      (show (fun i => (P i).1) ∈ Simplex p.1 from hP1.1)
      (show (fun i => (P i).1) ∈ Simplex q.1 from hP2.1)
  have h2 : p.2 = q.2 := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_simplex n hne)
      (show (fun i => (P i).2) ∈ Simplex p.2 from hP1.2)
      (show (fun i => (P i).2) ∈ Simplex q.2 from hP2.2)
  exact Prod.ext h1 h2

lemma μ_allDistinct_eq_one (n : ℕ) : μ n {P : Fin n → ℝ × ℝ | AllDistinct P} = 1 := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => uMeas) (fun _ => uMeas)
  have hpre : {P : Fin n → ℝ × ℝ | AllDistinct P} =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ⁻¹'
      ({x : Fin n → ℝ | Function.Injective x} ×ˢ {y : Fin n → ℝ | Function.Injective y}) := by
    ext P; rfl
  have hmeas_inj : MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
    have hcompl : {x : Fin n → ℝ | Function.Injective x}ᶜ =
        ⋃ i : Fin n, ⋃ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j),
          {x : Fin n → ℝ | x i = x j} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.Injective, not_forall,
        Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, j, hxy, hne⟩; exact ⟨i, j, hne, hxy⟩
      · rintro ⟨i, j, hne, hxy⟩; exact ⟨i, j, hxy, hne⟩
    rw [← MeasurableSet.compl_iff, hcompl]
    exact MeasurableSet.iUnion fun i => MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ =>
      (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
  rw [μ, u2, hpre, hmp.measure_preimage (hmeas_inj.prod hmeas_inj).nullMeasurableSet, Measure.prod_prod]
  change μ1 n {x | Function.Injective x} * μ1 n {y | Function.Injective y} = 1
  rw [μ1_injective_eq_one, mul_one]

lemma μ_inBox_eq_one (n : ℕ) : μ n {P : Fin n → ℝ × ℝ | InBox P} = 1 := by
  have heq : {P : Fin n → ℝ × ℝ | InBox P} =
      Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext P; simp [InBox]
  rw [heq, μ, Measure.pi_pi]
  have hu2 : u2 (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [u2, Measure.prod_prod, uMeas, Measure.restrict_apply measurableSet_Ioo, Set.inter_self,
      Real.volume_Ioo]
    norm_num
  simp [hu2]

lemma iUnion_cell_eq_allDistinct (n : ℕ) :
    (⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) =
      {P : Fin n → ℝ × ℝ | AllDistinct P} := by
  have hunion1 : (⋃ σ : Equiv.Perm (Fin n), Simplex σ) = {x : Fin n → ℝ | Function.Injective x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ⟩ i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (σ.symm.injective.ne hne) with hlt | hlt
      · have := hσ _ _ hlt; simp at this; linarith
      · have := hσ _ _ hlt; simp at this; linarith
    · intro hx
      let S : Finset ℝ := Finset.univ.image x
      have hScard : S.card = n := by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      let eS : Fin n ≃o S := S.orderIsoOfFin hScard
      let f : Fin n ≃ Fin n :=
        { toFun := fun i => (Finset.mem_image.mp (eS i).2).choose
          invFun := fun k => eS.symm ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
          left_inv := fun i => by
            dsimp only
            have hspec := (Finset.mem_image.mp (eS i).2).choose_spec.2
            have : (⟨x (Finset.mem_image.mp (eS i).2).choose,
              Finset.mem_image_of_mem x (Finset.mem_univ _)⟩ : S) = eS i := Subtype.ext hspec
            rw [this, OrderIso.symm_apply_apply]
          right_inv := fun k => by
            dsimp only
            have hspec := (Finset.mem_image.mp (eS (eS.symm ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩)).2).choose_spec.2
            exact hx (hspec.trans (congrArg Subtype.val (eS.apply_symm_apply _))) }
      refine ⟨f, fun i j hij => ?_⟩
      have hi := (Finset.mem_image.mp (eS i).2).choose_spec.2
      have hj := (Finset.mem_image.mp (eS j).2).choose_spec.2
      change x (Finset.mem_image.mp (eS i).2).choose < x (Finset.mem_image.mp (eS j).2).choose
      rw [hi, hj]
      exact eS.strictMono hij
  ext P
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, AllDistinct]
  constructor
  · rintro ⟨⟨σ, τ⟩, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : (fun i => (P i).1) ∈ ⋃ σ : Equiv.Perm (Fin n), Simplex σ :=
        Set.mem_iUnion.mpr ⟨σ, h1⟩
      rwa [hunion1] at this
    · have : (fun i => (P i).2) ∈ ⋃ τ : Equiv.Perm (Fin n), Simplex τ :=
        Set.mem_iUnion.mpr ⟨τ, h2⟩
      rwa [hunion1] at this
  · rintro ⟨hx, hy⟩
    have hx' : (fun i => (P i).1) ∈ ⋃ σ : Equiv.Perm (Fin n), Simplex σ := by rwa [hunion1]
    have hy' : (fun i => (P i).2) ∈ ⋃ τ : Equiv.Perm (Fin n), Simplex τ := by rwa [hunion1]
    rcases Set.mem_iUnion.mp hx' with ⟨σ, hσ⟩
    rcases Set.mem_iUnion.mp hy' with ⟨τ, hτ⟩
    exact ⟨(σ, τ), hσ, hτ⟩

lemma lisPts_and_numLISPts_on_cell {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {P : Fin n → ℝ × ℝ}
    (hP : P ∈ Cell σ τ) :
    lisPts P = lis (τ⁻¹ * σ) ∧ numLISPts P = numLIS (τ⁻¹ * σ) := by
  have hx_iff : ∀ a b : Fin n, (P (σ a)).1 < (P (σ b)).1 ↔ a < b := by
    intro a b
    constructor
    · intro h
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
      · exact lt_irrefl _ h
      · exact lt_asymm h (hP.1 b a hba)
    · exact hP.1 a b
  have hy_iff : ∀ a b : Fin n, (P (τ a)).2 < (P (τ b)).2 ↔ a < b := by
    intro a b
    constructor
    · intro h
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hba
      · exact lt_irrefl _ h
      · exact lt_asymm h (hP.2 b a hba)
    · exact hP.2 a b
  have hincr_iff : ∀ s : Finset (Fin n), IsIncr (τ⁻¹ * σ) s ↔ IsIncrPts P (s.map σ.toEmbedding) := by
    intro s
    constructor
    · intro hs i hi j hj hij
      rcases Finset.mem_map.mp hi with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hj with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hij (by simp [h])
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · left
        refine ⟨(hx_iff a b).mpr hlt, ?_⟩
        have h1 : (τ⁻¹ * σ) a < (τ⁻¹ * σ) b := hs a ha b hb hlt
        have h2 := (hy_iff ((τ⁻¹ * σ) a) ((τ⁻¹ * σ) b)).mpr h1
        simpa [Equiv.Perm.mul_apply] using h2
      · right
        refine ⟨(hx_iff b a).mpr hlt, ?_⟩
        have h1 : (τ⁻¹ * σ) b < (τ⁻¹ * σ) a := hs b hb a ha hlt
        have h2 := (hy_iff ((τ⁻¹ * σ) b) ((τ⁻¹ * σ) a)).mpr h1
        simpa [Equiv.Perm.mul_apply] using h2
    · intro hs a ha b hb hab
      have h1 := hs (σ a) (Finset.mem_map_of_mem _ ha) (σ b) (Finset.mem_map_of_mem _ hb)
        (σ.injective.ne hab.ne)
      rcases h1 with ⟨_, hy⟩ | ⟨hx, _⟩
      · have hy' : (P (τ ((τ⁻¹ * σ) a))).2 < (P (τ ((τ⁻¹ * σ) b))).2 := by
          simpa [Equiv.Perm.mul_apply] using hy
        exact (hy_iff _ _).mp hy'
      · exact (lt_asymm hab ((hx_iff b a).mp hx)).elim
  have hlis : lisPts P = lis (τ⁻¹ * σ) := by
    apply le_antisymm
    · refine Finset.sup_le fun t ht => ?_
      have ht_inc : IsIncrPts P t := (Finset.mem_filter.mp ht).2
      let s := t.map σ.symm.toEmbedding
      have hmap : s.map σ.toEmbedding = t := by
        ext x; simp [s]
      have hs_inc : IsIncr (τ⁻¹ * σ) s := (hincr_iff s).mpr (hmap.symm ▸ ht_inc)
      calc t.card = s.card := (Finset.card_map _).symm
        _ ≤ lis (τ⁻¹ * σ) := card_le_lis hs_inc
    · refine Finset.sup_le fun s hs => ?_
      have hs_inc : IsIncr (τ⁻¹ * σ) s := (Finset.mem_filter.mp hs).2
      have hm_inc : IsIncrPts P (s.map σ.toEmbedding) := (hincr_iff s).mp hs_inc
      calc s.card = (s.map σ.toEmbedding).card := (Finset.card_map _).symm
        _ ≤ lisPts P := Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_inc⟩)
  refine ⟨hlis, ?_⟩
  rw [numLISPts, numLIS, hlis]
  let φ : Finset (Fin n) → Finset (Fin n) := fun s => s.map σ.toEmbedding
  symm
  refine Finset.card_bij (fun s _ => φ s) ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs1, hsc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hincr_iff s).mp (Finset.mem_filter.mp hs1).2⟩, ?_⟩
    simpa [φ] using hsc
  · intro s₁ _ s₂ _ heq
    ext a
    have := congrArg (fun t => σ a ∈ t) heq
    simpa [φ] using this
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht1, htc⟩
    let s := t.map σ.symm.toEmbedding
    have hmap : s.map σ.toEmbedding = t := by ext x; simp [s]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hincr_iff s).mpr (hmap.symm ▸ (Finset.mem_filter.mp ht1).2)⟩, by simpa [s] using htc⟩, hmap⟩

/-- Exact bridge: `∫ P, numLISPts P d(μ n) = EM n`. -/
lemma integral_numLISPts_eq_EM (n : ℕ) :
    (∫ P : Fin n → ℝ × ℝ, (numLISPts P : ℝ) ∂(μ n)) = EM n := by
  have hint : Integrable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) (μ n) := by
    refine Integrable.of_bound
      (((continuous_of_discreteTopology (α := ℕ) : Continuous (Nat.cast : ℕ → ℝ)).measurable.comp
        (measurable_numLISPts n)).aestronglyMeasurable)
      ((2 ^ n : ℕ) : ℝ) (ae_of_all _ fun P => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : numLISPts P ≤ 2 ^ n := by
      calc numLISPts P ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
            Finset.card_le_univ _
        _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast hle
  have hae_union : (⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) =ᵐ[μ n] Set.univ := by
    rw [iUnion_cell_eq_allDistinct, ae_eq_univ]
    have h1 := μ_allDistinct_eq_one n
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | AllDistinct P} := by
      rw [← iUnion_cell_eq_allDistinct]
      exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [h1, measure_univ] at hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae_union,
    integral_iUnion_fintype (s := fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => Cell p.1 p.2)
      (fun p => measurableSet_cell p.1 p.2) (pairwise_disjoint_cell n)
      (fun _ => hint.integrableOn)]
  have hcell_int : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (∫ P in Cell p.1 p.2, (numLISPts P : ℝ) ∂(μ n)) =
        (numLIS (p.2⁻¹ * p.1) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
    intro p
    have hcongr : Set.EqOn (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ))
        (fun _ => (numLIS (p.2⁻¹ * p.1) : ℝ)) (Cell p.1 p.2) := fun P hP => by
      dsimp only
      rw [(lisPts_and_numLISPts_on_cell hP).2]
    rw [setIntegral_congr_fun (measurableSet_cell p.1 p.2) hcongr, setIntegral_const,
      Measure.real, μ_cell, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, inv_pow, div_eq_inv_mul]
  simp_rw [hcell_int]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ τ : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n), (numLIS (τ⁻¹ * σ) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) =
      (∑ π : Equiv.Perm (Fin n), (numLIS π : ℝ)) / ((Nat.factorial n : ℝ) ^ 2) := by
    intro τ
    rw [← Finset.sum_div]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (fun π : Equiv.Perm (Fin n) => (numLIS π : ℝ))
  have hsum : ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
      (numLIS (q⁻¹ * p) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) =
      ∑ q : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
      (numLIS (q⁻¹ * p) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := Finset.sum_comm
  rw [hsum]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, EM]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp [hfac_ne]

/-- Transfer of the `lis` window probability bound from `S_n` to `(μ n)`. -/
lemma prob_lisPts_in_window (n : ℕ) (hn : 10000 ≤ n) :
    (1 / 12 : ℝ) ≤ (μ n).real {P : Fin n → ℝ × ℝ |
      InBox P ∧ AllDistinct P ∧
      Real.sqrt (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * Real.sqrt (n : ℝ)} := by
  let W : Set (Fin n → ℝ × ℝ) := {P |
    Real.sqrt (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * Real.sqrt (n : ℝ)}
  have hW_meas : MeasurableSet W := by
    have hm : Measurable (fun P : Fin n → ℝ × ℝ => (lisPts P : ℝ)) :=
      (continuous_of_discreteTopology (α := ℕ) : Continuous (Nat.cast : ℕ → ℝ)).measurable.comp
        (measurable_lisPts n)
    exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hbox_ae : ∀ᵐ P ∂(μ n), InBox P := by
    rw [ae_iff]
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | InBox P} := by
      have heq : {P : Fin n → ℝ × ℝ | InBox P} =
          Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
        ext P; simp [InBox]
      rw [heq]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [μ_inBox_eq_one, measure_univ] at hadd
    change μ n {P : Fin n → ℝ × ℝ | InBox P}ᶜ = 0
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  have hdist_ae : ∀ᵐ P ∂(μ n), AllDistinct P := by
    rw [ae_iff]
    have hmeas : MeasurableSet {P : Fin n → ℝ × ℝ | AllDistinct P} := by
      rw [← iUnion_cell_eq_allDistinct]
      exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
    have hadd := measure_add_measure_compl hmeas (μ := μ n)
    rw [μ_allDistinct_eq_one, measure_univ] at hadd
    change μ n {P : Fin n → ℝ × ℝ | AllDistinct P}ᶜ = 0
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
  have hcongr : (μ n).real {P : Fin n → ℝ × ℝ |
      InBox P ∧ AllDistinct P ∧
      Real.sqrt (n : ℝ) / 2 ≤ (lisPts P : ℝ) ∧ (lisPts P : ℝ) < 3 * Real.sqrt (n : ℝ)} =
      (μ n).real (W ∩ ⋃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cell p.1 p.2) := by
    rw [Measure.real, Measure.real]
    congr 1
    refine measure_congr ?_
    filter_upwards [hbox_ae, hdist_ae] with P hPb hPd
    rw [iUnion_cell_eq_allDistinct]
    exact propext ⟨fun ⟨_, _, h1, h2⟩ => ⟨⟨h1, h2⟩, hPd⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨hPb, hPd, h1, h2⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      W ∩ Cell p.1 p.2) :=
    fun p q hpq => (pairwise_disjoint_cell n hpq).mono Set.inter_subset_right Set.inter_subset_right
  rw [hcongr, Set.inter_iUnion, Measure.real,
    measure_iUnion hdisj (fun p => hW_meas.inter (measurableSet_cell p.1 p.2)),
    tsum_fintype, ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)]
  let goodPerm := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => Real.sqrt (n : ℝ) / 2 ≤ (lis π : ℝ) ∧ (lis π : ℝ) < 3 * Real.sqrt (n : ℝ))
  have hterm : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (μ n (W ∩ Cell p.1 p.2)).toReal =
        if p.2⁻¹ * p.1 ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0 := by
    intro p
    by_cases hg : p.2⁻¹ * p.1 ∈ goodPerm
    · have hsub : Cell p.1 p.2 ⊆ W := fun P hP => by
        have h1 := (Finset.mem_filter.mp hg).2
        rw [← (lisPts_and_numLISPts_on_cell hP).1] at h1
        exact h1
      rw [Set.inter_eq_right.mpr hsub, μ_cell, if_pos hg, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, inv_pow, one_div]
    · have hemp : W ∩ Cell p.1 p.2 = ∅ := by
        ext P
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hPW hPC
        apply hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← (lisPts_and_numLISPts_on_cell hPC).1]
        exact hPW
      rw [hemp, measure_empty, ENNReal.toReal_zero, if_neg hg]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hsw : ∑ p : Equiv.Perm (Fin n), ∑ q : Equiv.Perm (Fin n),
      (if q⁻¹ * p ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0) =
      ∑ q : Equiv.Perm (Fin n), ∑ p : Equiv.Perm (Fin n),
      (if q⁻¹ * p ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0) := Finset.sum_comm
  rw [hsw]
  have hinner : ∀ q : Equiv.Perm (Fin n),
      ∑ p : Equiv.Perm (Fin n),
        (if q⁻¹ * p ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0) =
      (goodPerm.card : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
    intro q
    change (∑ p : Equiv.Perm (Fin n),
        if (Equiv.mulLeft q⁻¹) p ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0) = _
    rw [Equiv.sum_comp (Equiv.mulLeft q⁻¹)
      (fun π : Equiv.Perm (Fin n) => if π ∈ goodPerm then 1 / ((Nat.factorial n : ℝ) ^ 2) else 0)]
    simp [Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hsimp : (Nat.factorial n : ℝ) * ((goodPerm.card : ℝ) / (Nat.factorial n : ℝ) ^ 2) =
      (goodPerm.card : ℝ) / (Nat.factorial n : ℝ) := by field_simp [hfac_ne]
  rw [hsimp]
  exact prob_lis_in_window n hn

/-! ## Section 3: Product Rectangle Probabilities & Coordinate Splitting -/

lemma uMeas_Ico {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    uMeas (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [uMeas, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ioo a b ⊆ Set.Ico a b ∩ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨⟨hx.1.le, hx.2⟩, ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩⟩
  have hsup : Set.Ico a b ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc a b := fun x hx =>
    ⟨hx.1.1, hx.1.2.le⟩
  apply le_antisymm
  · exact le_trans (measure_mono hsup) (by rw [Real.volume_Icc])
  · exact le_trans (by rw [Real.volume_Ioo]) (measure_mono hsub)

lemma u2_Ico_prod_Ico {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    u2 (Set.Ico x₁ x₂ ×ˢ Set.Ico y₁ y₂) = ENNReal.ofReal ((x₂ - x₁) * (y₂ - y₁)) := by
  rw [u2, Measure.prod_prod, uMeas_Ico hx₁ hx hx₂, uMeas_Ico hy₁ hy hy₂,
    ENNReal.ofReal_mul (sub_nonneg.mpr hx)]

/-- Union bound over injective tuples `f : Fin m → Fin n` landing in measurable sets `R t`. -/
lemma prob_exists_distinct_in_rects {n m : ℕ} (R : Fin m → Set (ℝ × ℝ))
    (_hR : ∀ t, MeasurableSet (R t)) :
    (μ n).real {P : Fin n → ℝ × ℝ | ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ t, P (f t) ∈ R t} ≤
      (n : ℝ) ^ m * ∏ t : Fin m, (u2 (R t)).toReal := by
  let E (f : Fin m → Fin n) : Set (Fin n → ℝ × ℝ) := {P | ∀ t, P (f t) ∈ R t}
  have hsub : {P : Fin n → ℝ × ℝ | ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ t, P (f t) ∈ R t} ⊆
      ⋃ f ∈ (Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective, E f := by
    intro P ⟨f, hf, hP⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩) hP
  have hprob_f : ∀ f : Fin m → Fin n, Function.Injective f →
      (μ n (E f)).toReal = ∏ t : Fin m, (u2 (R t)).toReal := by
    intro f hf
    let A : Fin n → Set (ℝ × ℝ) := fun i =>
      if h : ∃ t : Fin m, f t = i then R h.choose else Set.univ
    have hE_eq : E f = Set.univ.pi A := by
      ext P
      simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro hP i
        dsimp only [A]
        split_ifs with h
        · have := hP h.choose; rwa [h.choose_spec] at this
        · trivial
      · intro hP t
        have h1 := hP (f t)
        dsimp only [A] at h1
        have hex : ∃ t' : Fin m, f t' = f t := ⟨t, rfl⟩
        rw [dif_pos hex] at h1
        have heq : hex.choose = t := hf hex.choose_spec
        rwa [heq] at h1
    rw [hE_eq, μ, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod_split : (∏ i : Fin n, (u2 (A i)).toReal) =
        (∏ i ∈ Finset.univ.image f, (u2 (A i)).toReal) *
        (∏ i ∈ (Finset.univ.image f)ᶜ, (u2 (A i)).toReal) :=
      (Finset.prod_mul_prod_compl (Finset.univ.image f) (fun i => (u2 (A i)).toReal)).symm
    rw [hprod_split]
    have hcompl_one : ∏ i ∈ (Finset.univ.image f)ᶜ, (u2 (A i)).toReal = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : ¬ ∃ t : Fin m, f t = i := by
        intro ⟨t, ht⟩
        exact (Finset.mem_compl.mp hi) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
      simp [A, dif_neg hnot]
    rw [hcompl_one, mul_one, Finset.prod_image (fun a _ b _ hab => hf hab)]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hex : ∃ t' : Fin m, f t' = f t := ⟨t, rfl⟩
    simp only [A, dif_pos hex]
    rw [hf hex.choose_spec]
  calc (μ n).real {P | ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ t, P (f t) ∈ R t}
      ≤ (μ n (⋃ f ∈ (Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective, E f)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ f ∈ (Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective, (μ n (E f)).toReal := by
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ = ∑ _f ∈ (Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective,
          ∏ t : Fin m, (u2 (R t)).toReal :=
        Finset.sum_congr rfl fun f hf => hprob_f f (Finset.mem_filter.mp hf).2
    _ = (((Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective).card : ℝ) *
          ∏ t : Fin m, (u2 (R t)).toReal := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ m * ∏ t : Fin m, (u2 (R t)).toReal := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        have hle : ((Finset.univ : Finset (Fin m → Fin n)).filter Function.Injective).card ≤ n ^ m := by
          calc _ ≤ (Finset.univ : Finset (Fin m → Fin n)).card := Finset.card_le_univ _
            _ = n ^ m := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact_mod_cast hle

/-- Splitting `Fin n` along an `s`-element subset `S` via an equivalence `Fin s ⊕ Fin (n - s) ≃ Fin n`
is measure-preserving from `μ n` to `(μ s).prod (μ (n - s))`. -/
lemma measurePreserving_split {n s : ℕ} (e : Fin s ⊕ Fin (n - s) ≃ Fin n) :
    MeasurePreserving (fun P : Fin n → ℝ × ℝ => (fun i : Fin s => P (e (Sum.inl i)),
      fun j : Fin (n - s) => P (e (Sum.inr j)))) (μ n) ((μ s).prod (μ (n - s))) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n => u2) e
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin s ⊕ Fin (n - s) => u2)
  have hcomp := h2.comp h1.symm
  have hfun : (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin s ⊕ Fin (n - s) => ℝ × ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) e).symm) =
      fun P : Fin n → ℝ × ℝ => (fun i : Fin s => P (e (Sum.inl i)),
        fun j : Fin (n - s) => P (e (Sum.inr j))) := by
    ext P i <;> rfl
  rwa [hfun] at hcomp

/-- Coordinate swap `(x, y) ↦ (y, x)` on all `n` points is measure-preserving on `μ n`. -/
lemma measurePreserving_swap_pts (n : ℕ) :
    MeasurePreserving (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) (μ n) (μ n) := by
  have hswap1 : MeasurePreserving Prod.swap u2 u2 := Measure.measurePreserving_swap
  have hm : Measurable (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) :=
    measurable_pi_lambda _ fun i => measurable_swap.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun P : Fin n → ℝ × ℝ => fun i => (P i).swap) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Prod.swap ⁻¹' s i) := by
    ext P; simp
  rw [hpre, μ, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact hswap1.measure_preimage (hs i).nullMeasurableSet

/-! ## Section 4: Two-Scale Grid Lemma (`M = 8, C₀ = 10⁸, r = 3, S = 2`) -/

def C0 : ℕ := 10 ^ 8
noncomputable def k0 (n' : ℕ) : ℕ := C0 * Nat.floor (Real.sqrt (n' : ℝ))
noncomputable def d0 (n' : ℕ) : ℕ := Nat.floor (Real.sqrt (n' : ℝ) / 80)
noncomputable def kFine (n' : ℕ) : ℕ := 2 * k0 n'

lemma param_bounds (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    1000 ≤ Real.sqrt (n' : ℝ) ∧
    1 ≤ k0 n' ∧
    (C0 : ℝ) * Real.sqrt (n' : ℝ) / 2 ≤ (k0 n' : ℝ) ∧
    (k0 n' : ℝ) ≤ (C0 : ℝ) * Real.sqrt (n' : ℝ) ∧
    12 ≤ d0 n' ∧
    Real.sqrt (n' : ℝ) / 160 ≤ (d0 n' : ℝ) ∧
    (d0 n' : ℝ) ≤ Real.sqrt (n' : ℝ) / 80 ∧
    2 * d0 n' ≤ k0 n' := by
  have hn'_r : (1000 : ℝ) ^ 2 ≤ (n' : ℝ) := by
    have : (10 ^ 6 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'
    linarith
  have hsqrt : (1000 : ℝ) ≤ Real.sqrt (n' : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hn'_r
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)] at h1
  have hr_ge : 1000 ≤ Nat.floor (Real.sqrt (n' : ℝ)) :=
    Nat.le_floor (by exact_mod_cast hsqrt)
  have hr_le : (Nat.floor (Real.sqrt (n' : ℝ)) : ℝ) ≤ Real.sqrt (n' : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hr_lt : Real.sqrt (n' : ℝ) < (Nat.floor (Real.sqrt (n' : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hr_ge_r : (1000 : ℝ) ≤ (Nat.floor (Real.sqrt (n' : ℝ)) : ℝ) := by exact_mod_cast hr_ge
  have hk0_ge1 : 1 ≤ k0 n' := by
    dsimp only [k0, C0]
    omega
  have hk0_lb : (C0 : ℝ) * Real.sqrt (n' : ℝ) / 2 ≤ (k0 n' : ℝ) := by
    rw [k0, Nat.cast_mul]
    have hC0 : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
    have h1 : Real.sqrt (n' : ℝ) / 2 ≤ (Nat.floor (Real.sqrt (n' : ℝ)) : ℝ) := by linarith
    nlinarith
  have hk0_ub : (k0 n' : ℝ) ≤ (C0 : ℝ) * Real.sqrt (n' : ℝ) := by
    rw [k0, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)
  have hd0_ge : 12 ≤ d0 n' := by
    refine Nat.le_floor ?_
    change (12 : ℝ) ≤ Real.sqrt (n' : ℝ) / 80
    linarith
  have hd0_ge_r : (12 : ℝ) ≤ (d0 n' : ℝ) := by exact_mod_cast hd0_ge
  have hd0_ub : (d0 n' : ℝ) ≤ Real.sqrt (n' : ℝ) / 80 :=
    Nat.floor_le (by positivity)
  have hd0_lt : Real.sqrt (n' : ℝ) / 80 < (d0 n' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd0_lb : Real.sqrt (n' : ℝ) / 160 ≤ (d0 n' : ℝ) := by linarith
  have h2d_le_k : 2 * d0 n' ≤ k0 n' := by
    have h1 : (2 * d0 n' : ℝ) ≤ (k0 n' : ℝ) := by
      have hC0 : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
      have hk0_lb' : (10 ^ 8 : ℝ) * Real.sqrt (n' : ℝ) / 2 ≤ (k0 n' : ℝ) := by rwa [hC0] at hk0_lb
      linarith
    exact_mod_cast h1
  exact ⟨hsqrt, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, hd0_ub, h2d_le_k⟩

/-- Grid cell `[a/k, (a+1)/k) × [b/k, (b+1)/k)`. -/
def gridCell (k a b : ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((a : ℝ) / (k : ℝ)) (((a + 1 : ℕ) : ℝ) / (k : ℝ)) ×ˢ
  Set.Ico ((b : ℝ) / (k : ℝ)) (((b + 1 : ℕ) : ℝ) / (k : ℝ))

lemma measurableSet_gridCell (k a b : ℕ) : MeasurableSet (gridCell k a b) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma u2_gridCell {k a b : ℕ} (ha : a < k) (hb : b < k) :
    u2 (gridCell k a b) = ENNReal.ofReal (1 / ((k : ℝ) ^ 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) ha)
  have ha1 : (((a + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast ha)
  have hb1 : (((b + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast hb)
  have hax : (a : ℝ) / (k : ℝ) ≤ (((a + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    push_cast; linarith
  have hby : (b : ℝ) / (k : ℝ) ≤ (((b + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    push_cast; linarith
  rw [gridCell, u2_Ico_prod_Ico (by positivity) hax ha1 (by positivity) hby hb1]
  congr 1
  push_cast
  field_simp [hk_pos.ne']
  ring

lemma disjoint_gridCell {k a₁ b₁ a₂ b₂ : ℕ} (hk : 0 < k) (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (gridCell k a₁ b₁) (gridCell k a₂ b₂) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hIco : ∀ {u v : ℕ} {x : ℝ},
      x ∈ Set.Ico ((u : ℝ) / (k : ℝ)) (((u + 1 : ℕ) : ℝ) / (k : ℝ)) →
      x ∈ Set.Ico ((v : ℝ) / (k : ℝ)) (((v + 1 : ℕ) : ℝ) / (k : ℝ)) → u = v := by
    intro u v x hu hv
    have h1 : (u : ℝ) < (v + 1 : ℕ) := by
      have := lt_of_le_of_lt hu.1 hv.2
      exact (div_lt_div_iff_of_pos_right hk_pos).mp this
    have h2 : (v : ℝ) < (u + 1 : ℕ) := by
      have := lt_of_le_of_lt hv.1 hu.2
      exact (div_lt_div_iff_of_pos_right hk_pos).mp this
    have h1' : u < v + 1 := by exact_mod_cast h1
    have h2' : v < u + 1 := by exact_mod_cast h2
    omega
  exact hne (Prod.ext (hIco hz1.1 hz2.1) (hIco hz1.2 hz2.2))

lemma fineCell_subset_coarseCell {k a b da db : ℕ} (hk : 0 < k) (hda : da < 2) (hdb : db < 2) :
    gridCell (2 * k) (2 * a + da) (2 * b + db) ⊆ gridCell k a b := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro z hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : (a : ℝ) / (k : ℝ) ≤ ((2 * a + da : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      push_cast
      nlinarith
    exact le_trans h1 hz.1.1
  · have h1 : (((2 * a + da + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (((a + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hda_r : (da : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ hda)
      push_cast
      nlinarith
    exact lt_of_lt_of_le hz.1.2 h1
  · have h1 : (b : ℝ) / (k : ℝ) ≤ ((2 * b + db : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      push_cast
      nlinarith
    exact le_trans h1 hz.2.1
  · have h1 : (((2 * b + db + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ (((b + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      have hdb_r : (db : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ hdb)
      push_cast
      nlinarith
    exact lt_of_lt_of_le hz.2.2 h1

/-- Wrapper around `prob_exists_distinct_in_rects` for `Fin d × Fin r` indices. -/
lemma prob_exists_distinct_in_rects_prod {n d r : ℕ} (R : Fin d → Set (ℝ × ℝ))
    (hR : ∀ t, MeasurableSet (R t)) :
    (μ n).real {P : Fin n → ℝ × ℝ |
      ∃ f : Fin d × Fin r → Fin n, Function.Injective f ∧ ∀ t j, P (f (t, j)) ∈ R t} ≤
      (n : ℝ) ^ (d * r) * (∏ t : Fin d, (u2 (R t)).toReal) ^ r := by
  let R' : Fin (d * r) → Set (ℝ × ℝ) := fun idx => R (finProdFinEquiv.symm idx).1
  have hR' : ∀ idx, MeasurableSet (R' idx) := fun idx => hR _
  have heq : {P : Fin n → ℝ × ℝ |
      ∃ f : Fin d × Fin r → Fin n, Function.Injective f ∧ ∀ t j, P (f (t, j)) ∈ R t} =
      {P : Fin n → ℝ × ℝ |
      ∃ g : Fin (d * r) → Fin n, Function.Injective g ∧ ∀ idx, P (g idx) ∈ R' idx} := by
    ext P
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, hP⟩
      refine ⟨fun idx => f (finProdFinEquiv.symm idx),
        hf.comp finProdFinEquiv.symm.injective, fun idx => ?_⟩
      exact hP _ _
    · rintro ⟨g, hg, hP⟩
      refine ⟨fun p => g (finProdFinEquiv p), hg.comp finProdFinEquiv.injective, fun t j => ?_⟩
      have := hP (finProdFinEquiv (t, j))
      simpa only [R', Equiv.symm_apply_apply] using this
  rw [heq]
  refine le_trans (prob_exists_distinct_in_rects R' hR') (le_of_eq ?_)
  congr 1
  have hprod : (∏ idx : Fin (d * r), (u2 (R' idx)).toReal) =
      ∏ p : Fin d × Fin r, (u2 (R p.1)).toReal := by
    have := Equiv.prod_comp finProdFinEquiv (fun idx : Fin (d * r) => (u2 (R' idx)).toReal)
    rw [← this]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [R', Equiv.symm_apply_apply]
  rw [hprod, Fintype.prod_prod_type]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

/-- Stars-and-bars bound: the number of monotone maps `Fin d → Fin k` is at most `(k + d).choose d`. -/
lemma card_monotone_fin_le (d k : ℕ) :
    ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone).card ≤ (k + d).choose d := by
  let enc : (Fin d → Fin k) → Finset (Fin (k + d)) := fun a =>
    Finset.univ.image (fun t : Fin d => ⟨(a t).1 + t.1, by omega⟩)
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin d → Fin k)).filter Monotone,
      enc a ∈ (Finset.univ : Finset (Fin (k + d))).powersetCard d := by
    intro a ha
    have hmon : Monotone a := (Finset.mem_filter.mp ha).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    have hinj : Function.Injective (fun t : Fin d => (⟨(a t).1 + t.1, by omega⟩ : Fin (k + d))) := by
      intro t₁ t₂ h
      have hval : (a t₁).1 + t₁.1 = (a t₂).1 + t₂.1 := congrArg Fin.val h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (a t₁).1 ≤ (a t₂).1 := hmon hlt.le
        have : t₁.1 < t₂.1 := hlt
        omega
      · have : (a t₂).1 ≤ (a t₁).1 := hmon hlt.le
        have : t₂.1 < t₁.1 := hlt
        omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn enc ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hmon₁ : Monotone a₁ := (Finset.mem_filter.mp ha₁).2
    have hmon₂ : Monotone a₂ := (Finset.mem_filter.mp ha₂).2
    let f₁ : Fin d → Fin (k + d) := fun t => ⟨(a₁ t).1 + t.1, by omega⟩
    let f₂ : Fin d → Fin (k + d) := fun t => ⟨(a₂ t).1 + t.1, by omega⟩
    have hsm₁ : StrictMono f₁ := fun t₁ t₂ hlt => by
      have : (a₁ t₁).1 ≤ (a₁ t₂).1 := hmon₁ hlt.le
      have : t₁.1 < t₂.1 := hlt
      exact Fin.mk_lt_mk.mpr (by omega)
    have hsm₂ : StrictMono f₂ := fun t₁ t₂ hlt => by
      have : (a₂ t₁).1 ≤ (a₂ t₂).1 := hmon₂ hlt.le
      have : t₁.1 < t₂.1 := hlt
      exact Fin.mk_lt_mk.mpr (by omega)
    have hmem : ∀ t : Fin d, f₁ t ∈ Finset.univ.image f₂ := fun t => by
      have : f₁ t ∈ enc a₁ := Finset.mem_image_of_mem f₁ (Finset.mem_univ t)
      rwa [heq] at this
    let g : Fin d → Fin d := fun t => (Finset.mem_image.mp (hmem t)).choose
    have hg_eq : ∀ t : Fin d, f₂ (g t) = f₁ t := fun t =>
      (Finset.mem_image.mp (hmem t)).choose_spec.2
    have hg_sm : StrictMono g := by
      intro t₁ t₂ hlt
      by_contra hnot
      have hle : g t₂ ≤ g t₁ := not_lt.mp hnot
      have hf2 : f₂ (g t₂) ≤ f₂ (g t₁) := hsm₂.monotone hle
      rw [hg_eq, hg_eq] at hf2
      exact (lt_irrefl _ (lt_of_lt_of_le (hsm₁ hlt) hf2))
    funext t
    have hgt : g t = t := strictMono_fin_eq_id hg_sm t
    have hft : f₂ t = f₁ t := by simpa [hgt] using hg_eq t
    have hval : (a₂ t).1 + t.1 = (a₁ t).1 + t.1 := congrArg Fin.val hft
    exact Fin.ext (by omega)
  calc ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone).card
      ≤ ((Finset.univ : Finset (Fin (k + d))).powersetCard d).card :=
        Finset.card_le_card_of_injOn enc hmaps hinj
    _ = (k + d).choose d := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Telescoping bound on non-overlapping ordered intervals `[b t, b' t]` inside `{0, ..., k-1}`. -/
lemma sum_ordered_interval_lengths {d k : ℕ} (b b' : Fin d → Fin k)
    (_hle : ∀ t : Fin d, b t ≤ b' t)
    (hstep : ∀ t₁ t₂ : Fin d, t₁ < t₂ → b' t₁ ≤ b t₂) :
    (∑ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ))) ≤ (k : ℝ) + (d : ℝ) := by
  have hdiff : (∑ t : Fin d, (((b' t).1 : ℝ) - ((b t).1 : ℝ))) ≤ (k : ℝ) := by
    induction d with
    | zero => simp
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        rw [Fin.sum_univ_one]
        have hb' : ((b' 0).1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (b' 0).2.le
        have hb : (0 : ℝ) ≤ ((b 0).1 : ℝ) := Nat.cast_nonneg _
        linarith
      · have htele : ∀ (q : ℕ) (hq : q ≤ m),
            (∑ t : Fin (q + 1), (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ))) ≤
              ((b' ⟨q, by omega⟩).1 : ℝ) := by
          intro q
          induction q with
          | zero =>
            intro _
            rw [Fin.sum_univ_one]
            simp only [Fin.val_zero]
            have : (0 : ℝ) ≤ ((b ⟨0, by omega⟩).1 : ℝ) := Nat.cast_nonneg _
            linarith
          | succ r ihr =>
            intro hr
            rw [Fin.sum_univ_castSucc]
            have hprev := ihr (by omega)
            have hst : ((b' ⟨r, by omega⟩).1 : ℝ) ≤ ((b ⟨r + 1, by omega⟩).1 : ℝ) := by
              have hlt : (⟨r, by omega⟩ : Fin (m + 1)) < ⟨r + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (by omega)
              exact_mod_cast hstep _ _ hlt
            have hcast : ∀ t : Fin (r + 1),
                (((b' ⟨t.castSucc.1, by omega⟩).1 : ℝ) - ((b ⟨t.castSucc.1, by omega⟩).1 : ℝ)) =
                (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ)) := fun _ => rfl
            simp_rw [hcast]
            change (∑ t : Fin (r + 1), (((b' ⟨t.1, by omega⟩).1 : ℝ) - ((b ⟨t.1, by omega⟩).1 : ℝ))) +
              (((b' ⟨r + 1, by omega⟩).1 : ℝ) - ((b ⟨r + 1, by omega⟩).1 : ℝ)) ≤ _
            linarith
        have htop := htele m (le_refl m)
        have hbk : ((b' ⟨m, by omega⟩).1 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (b' ⟨m, by omega⟩).2.le
        exact le_trans htop hbk
  have hsplit : (∑ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ))) =
      (∑ t : Fin d, (((b' t).1 : ℝ) - ((b t).1 : ℝ))) + (d : ℝ) := by
    have : ∀ t : Fin d, ((((b' t).1 + 1 : ℕ) : ℝ) - ((b t).1 : ℝ)) =
        (((b' t).1 : ℝ) - ((b t).1 : ℝ)) + 1 := fun t => by push_cast; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  linarith

/-- Valid `(a, b, b')` coarse-grid index tuple for `d` X-bad segments. -/
def ValidXTuple {k d : ℕ}
    (T : (Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) : Prop :=
  Monotone T.1 ∧ (∀ t : Fin d, T.2.1 t ≤ T.2.2 t) ∧
    (∀ t₁ t₂ : Fin d, t₁ < t₂ → T.2.2 t₁ ≤ T.2.1 t₂)

open Classical in
lemma card_validXTuple_le (k d : ℕ) :
    (((Finset.univ : Finset ((Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k))).filter
      ValidXTuple).card : ℝ) ≤
      ((k + d).choose d : ℝ) * ((k + 2 * d).choose (2 * d) : ℝ) := by
  let enc : ((Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) →
      (Fin d → Fin k) × (Fin (2 * d) → Fin k) :=
    fun T => (T.1, fun u => if u.1 % 2 = 0 then T.2.1 ⟨u.1 / 2, by omega⟩ else T.2.2 ⟨u.1 / 2, by omega⟩)
  let tgt := ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone) ×ˢ
    ((Finset.univ : Finset (Fin (2 * d) → Fin k)).filter Monotone)
  have hmaps : ∀ T ∈ (Finset.univ.filter (@ValidXTuple k d)), enc T ∈ tgt := by
    intro T hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨hmon, hle, hstep⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmon⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u v huv
    dsimp only [enc]
    have huv_val : u.1 ≤ v.1 := huv
    by_cases hdiv : u.1 / 2 = v.1 / 2
    · by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0
      · simp only [if_pos hu, if_pos hv]
        exact le_of_eq (congrArg T.2.1 (Fin.ext hdiv))
      · simp only [if_pos hu, if_neg hv]
        have heq : (⟨u.1 / 2, by omega⟩ : Fin d) = ⟨v.1 / 2, by omega⟩ := Fin.ext hdiv
        rw [heq]; exact hle _
      · omega
      · simp only [if_neg hu, if_neg hv]
        exact le_of_eq (congrArg T.2.2 (Fin.ext hdiv))
    · have hlt : (⟨u.1 / 2, by omega⟩ : Fin d) < ⟨v.1 / 2, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hmid := hstep _ _ hlt
      split_ifs
      · exact le_trans (hle _) hmid
      · exact le_trans (hle _) (le_trans hmid (hle _))
      · exact hmid
      · exact le_trans hmid (hle _)
  have hinj : Set.InjOn enc (Finset.univ.filter (@ValidXTuple k d)) := by
    intro T₁ _ T₂ _ heq
    have h1 : T₁.1 = T₂.1 :=
      congrArg (fun p : (Fin d → Fin k) × (Fin (2 * d) → Fin k) => p.1) heq
    have h2 : (enc T₁).2 = (enc T₂).2 :=
      congrArg (fun p : (Fin d → Fin k) × (Fin (2 * d) → Fin k) => p.2) heq
    have hb : T₁.2.1 = T₂.2.1 := by
      funext t
      have := congrFun h2 ⟨2 * t.1, by omega⟩
      dsimp only [enc] at this
      have hmod : (2 * t.1) % 2 = 0 := by omega
      have hdiv : (2 * t.1) / 2 = t.1 := by omega
      simp only [if_pos hmod] at this
      simpa [hdiv] using this
    have hb' : T₁.2.2 = T₂.2.2 := by
      funext t
      have := congrFun h2 ⟨2 * t.1 + 1, by omega⟩
      dsimp only [enc] at this
      have hmod : (2 * t.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * t.1 + 1) / 2 = t.1 := by omega
      simp only [if_neg hmod] at this
      simpa [hdiv] using this
    exact Prod.ext h1 (Prod.ext hb hb')
  have hle_nat : ((Finset.univ.filter (@ValidXTuple k d)).card) ≤
      (k + d).choose d * (k + 2 * d).choose (2 * d) := by
    calc (Finset.univ.filter (@ValidXTuple k d)).card
        ≤ tgt.card := Finset.card_le_card_of_injOn enc hmaps hinj
      _ = ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone).card *
            ((Finset.univ : Finset (Fin (2 * d) → Fin k)).filter Monotone).card :=
          Finset.card_product _ _
      _ ≤ (k + d).choose d * (k + 2 * d).choose (2 * d) :=
          Nat.mul_le_mul (card_monotone_fin_le d k) (card_monotone_fin_le (2 * d) k)
  exact_mod_cast hle_nat

/-- Rectangle for an X-bad segment with coarse x-index `a` and y-range `[b, b']`. -/
def xRect (k : ℕ) (a b b' : Fin k) : Set (ℝ × ℝ) :=
  Set.Ico ((a.1 : ℝ) / (k : ℝ)) (min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1) ×ˢ
  Set.Ico ((b.1 : ℝ) / (k : ℝ)) (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ))

lemma measurableSet_xRect (k : ℕ) (a b b' : Fin k) : MeasurableSet (xRect k a b b') :=
  measurableSet_Ico.prod measurableSet_Ico

lemma u2_xRect_le {k : ℕ} (a b b' : Fin k) (hbb' : b ≤ b') :
    (u2 (xRect k a b b')).toReal ≤
      (2 / (k : ℝ)) * (((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a.1) a.2)
  have hx1 : (0 : ℝ) ≤ (a.1 : ℝ) / (k : ℝ) := by positivity
  have hx_le : (a.1 : ℝ) / (k : ℝ) ≤ min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 := by
    refine le_min ?_ ?_
    · apply div_le_div_of_nonneg_right _ hk_pos.le
      push_cast; linarith
    · exact (div_le_one hk_pos).mpr (by exact_mod_cast a.2.le)
  have hx2 : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hy1 : (0 : ℝ) ≤ (b.1 : ℝ) / (k : ℝ) := by positivity
  have hy_le : (b.1 : ℝ) / (k : ℝ) ≤ (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hk_pos.le
    have : (b.1 : ℝ) ≤ (b'.1 : ℝ) := by exact_mod_cast hbb'
    push_cast; linarith
  have hy2 : (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast b'.2)
  rw [xRect, u2_Ico_prod_Ico hx1 hx_le hx2 hy1 hy_le hy2, ENNReal.toReal_ofReal]
  · have hw : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 - (a.1 : ℝ) / (k : ℝ) ≤ 2 / (k : ℝ) := by
      have h1 : min (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) 1 ≤ (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) :=
        min_le_left _ _
      have h2 : (((a.1 + 2 : ℕ) : ℝ) / (k : ℝ)) - (a.1 : ℝ) / (k : ℝ) = 2 / (k : ℝ) := by
        push_cast; ring
      linarith
    have hh_eq : (((b'.1 + 1 : ℕ) : ℝ) / (k : ℝ)) - (b.1 : ℝ) / (k : ℝ) =
        ((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ)) := by ring
    rw [hh_eq]
    have hh_nn : 0 ≤ ((((b'.1 + 1 : ℕ) : ℝ) - (b.1 : ℝ)) / (k : ℝ)) := by
      rw [← hh_eq]; linarith
    exact mul_le_mul_of_nonneg_right hw hh_nn
  · exact mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hy_le)

/-- X-bad event: `d₀` ordered thin vertical strips each contain 7 distinct points of `P'`. -/
def BadX (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  ∃ T : (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')),
    ValidXTuple T ∧
    ∃ f : Fin (d0 n') × Fin 7 → Fin n', Function.Injective f ∧
      ∀ t j, P' (f (t, j)) ∈ xRect (k0 n') (T.1 t) (T.2.1 t) (T.2.2 t)

lemma measurableSet_badX (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | BadX n' P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | BadX n' P'} =
      ⋃ T : (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')) × (Fin (d0 n') → Fin (k0 n')),
      ⋃ (_ : ValidXTuple T),
      ⋃ f : Fin (d0 n') × Fin 7 → Fin n',
      ⋃ (_ : Function.Injective f),
      ⋂ t : Fin (d0 n'), ⋂ j : Fin 7,
        (fun P' : Fin n' → ℝ × ℝ => P' (f (t, j))) ⁻¹' xRect (k0 n') (T.1 t) (T.2.1 t) (T.2.2 t) := by
    ext P'; simp [BadX]
  rw [heq]
  exact MeasurableSet.iUnion fun T => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun t => MeasurableSet.iInter fun j =>
      (measurable_pi_apply (f (t, j))) (measurableSet_xRect _ _ _ _)

lemma prob_badX_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | BadX n' P'} ≤ 1 / 1000 := by
  classical
  obtain ⟨hsqrt, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, hd0_ub, h2d_le_k⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 12) hd0_ge)
  have hC0_val : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by linarith
  let E (T : (Fin d → Fin k) × (Fin d → Fin k) × (Fin d → Fin k)) : Set (Fin n' → ℝ × ℝ) :=
    {P' | ∃ f : Fin d × Fin 7 → Fin n', Function.Injective f ∧
      ∀ t j, P' (f (t, j)) ∈ xRect k (T.1 t) (T.2.1 t) (T.2.2 t)}
  have hsub : {P' : Fin n' → ℝ × ℝ | BadX n' P'} ⊆
      ⋃ T ∈ (Finset.univ.filter (@ValidXTuple k d)), E T := by
    intro P' ⟨T, hT, f, hf, hP⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) ⟨f, hf, hP⟩
  have hper : ∀ T ∈ (Finset.univ.filter (@ValidXTuple k d)),
      (μ n').real (E T) ≤ ((1280 / (C0 : ℝ)) ^ 7) ^ d := by
    intro T hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨_, hle, hstep⟩
    have h1 := prob_exists_distinct_in_rects_prod (n := n') (d := d) (r := 7)
      (fun t => xRect k (T.1 t) (T.2.1 t) (T.2.2 t))
      (fun t => measurableSet_xRect k (T.1 t) (T.2.1 t) (T.2.2 t))
    have hsum_le : (∑ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ≤ 4 / (k : ℝ) := by
      have hterm : ∀ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal ≤
          (2 / (k : ℝ)) * (((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) / (k : ℝ)) :=
        fun t => u2_xRect_le (T.1 t) (T.2.1 t) (T.2.2 t) (hle t)
      calc ∑ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal
          ≤ ∑ t : Fin d, (2 / (k : ℝ)) * (((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) / (k : ℝ)) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (2 / ((k : ℝ) ^ 2)) * ∑ t : Fin d, ((((T.2.2 t).1 + 1 : ℕ) : ℝ) - ((T.2.1 t).1 : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ (2 / ((k : ℝ) ^ 2)) * ((k : ℝ) + (d : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_ordered_interval_lengths T.2.1 T.2.2 hle hstep) (by positivity)
        _ ≤ (2 / ((k : ℝ) ^ 2)) * (2 * (k : ℝ)) := by
            have hdk : (d : ℝ) ≤ (k : ℝ) := by
              have : d ≤ k := by omega
              exact_mod_cast this
            nlinarith [show (0 : ℝ) ≤ 2 / ((k : ℝ) ^ 2) by positivity]
        _ = 4 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    have hprod_le : (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ≤
        (4 / ((k : ℝ) * (d : ℝ))) ^ d := by
      have hgm := prod_le_sum_div_pow (by omega : 1 ≤ d)
        (fun t : Fin d => (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal)
        (fun _ => ENNReal.toReal_nonneg)
      refine le_trans hgm (pow_le_pow_left₀ (by positivity) ?_ d)
      rw [← div_div]
      exact div_le_div_of_nonneg_right hsum_le hd_pos.le
    have hpow7 : (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7 ≤
        ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d := by
      calc (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7
          ≤ ((4 / ((k : ℝ) * (d : ℝ))) ^ d) ^ 7 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) hprod_le 7
        _ = ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm d 7]
    have hratio : (n' : ℝ) * (4 / ((k : ℝ) * (d : ℝ))) ≤ 1280 / (C0 : ℝ) := by
      have hkd : (C0 : ℝ) * (n' : ℝ) / 320 ≤ (k : ℝ) * (d : ℝ) := by
        have hsq : Real.sqrt (n' : ℝ) * Real.sqrt (n' : ℝ) = (n' : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n')
        have hmul := mul_le_mul hk0_lb hd0_lb (by positivity) (by positivity)
        have hrew : (C0 : ℝ) * Real.sqrt (n' : ℝ) / 2 * (Real.sqrt (n' : ℝ) / 160) =
            (C0 : ℝ) * (Real.sqrt (n' : ℝ) * Real.sqrt (n' : ℝ)) / 320 := by ring
        rw [hrew, hsq] at hmul
        exact hmul
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hC0_pos]
      nlinarith
    calc (μ n').real (E T)
        ≤ (n' : ℝ) ^ (d * 7) * (∏ t : Fin d, (u2 (xRect k (T.1 t) (T.2.1 t) (T.2.2 t))).toReal) ^ 7 := h1
      _ ≤ (n' : ℝ) ^ (d * 7) * ((4 / ((k : ℝ) * (d : ℝ))) ^ 7) ^ d :=
          mul_le_mul_of_nonneg_left hpow7 (by positivity)
      _ = (((n' : ℝ) * (4 / ((k : ℝ) * (d : ℝ)))) ^ 7) ^ d := by
          rw [mul_comm d 7, pow_mul, ← mul_pow, ← mul_pow]
      _ ≤ ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hratio 7) d
  have hkd_ub : (k : ℝ) / (d : ℝ) ≤ 160 * (C0 : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (k : ℝ) ≤ (C0 : ℝ) * Real.sqrt (n' : ℝ) := hk0_ub
      _ = 160 * (C0 : ℝ) * (Real.sqrt (n' : ℝ) / 160) := by ring
      _ ≤ 160 * (C0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd0_lb (by positivity)
  have hcount : (((Finset.univ.filter (@ValidXTuple k d)).card : ℝ)) ≤
      (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d := by
    have hch1 : ((k + d).choose d : ℝ) ≤ (6 * (k : ℝ) / (d : ℝ)) ^ d := by
      refine le_trans (choose_le_three_mul_div_pow (k + d) d (by omega))
        (pow_le_pow_left₀ (by positivity) ?_ d)
      have hkd : ((k + d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : k + d ≤ 2 * k := by omega
        exact_mod_cast this
      rw [div_le_div_iff_of_pos_right hd_pos]
      linarith
    have hch2 : ((k + 2 * d).choose (2 * d) : ℝ) ≤ (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d := by
      have h1 := choose_le_three_mul_div_pow (k + 2 * d) (2 * d) (by omega)
      have hbase : 3 * ((k + 2 * d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) ≤ 3 * ((k : ℝ) / (d : ℝ)) := by
        have hkd2 : ((k + 2 * d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
          have : k + 2 * d ≤ 2 * k := by omega
          exact_mod_cast this
        have hrew : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
        rw [hrew, div_le_iff₀ (by positivity)]
        have : 3 * ((k : ℝ) / (d : ℝ)) * (2 * (d : ℝ)) = 6 * (k : ℝ) := by
          field_simp [hd_pos.ne']; ring
        linarith
      calc ((k + 2 * d).choose (2 * d) : ℝ)
          ≤ (3 * ((k + 2 * d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ)) ^ (2 * d) := h1
        _ ≤ (3 * ((k : ℝ) / (d : ℝ))) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hbase (2 * d)
        _ = ((3 * ((k : ℝ) / (d : ℝ))) ^ 2) ^ d := by rw [pow_mul]
        _ = (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d := by congr 1; ring
    calc (((Finset.univ.filter (@ValidXTuple k d)).card : ℝ))
        ≤ ((k + d).choose d : ℝ) * ((k + 2 * d).choose (2 * d) : ℝ) := card_validXTuple_le k d
      _ ≤ (6 * (k : ℝ) / (d : ℝ)) ^ d * (9 * ((k : ℝ) / (d : ℝ)) ^ 2) ^ d :=
          mul_le_mul hch1 hch2 (by positivity) (by positivity)
      _ = (54 * ((k : ℝ) / (d : ℝ)) ^ 3) ^ d := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (54 * (160 * (C0 : ℝ)) ^ 3) ^ d :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkd_ub 3) (by norm_num)) d
      _ ≤ (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have hC3 : (0 : ℝ) ≤ (C0 : ℝ) ^ 3 := by positivity
          nlinarith
  have hbase_half : (10 ^ 9 * (C0 : ℝ) ^ 3) * (1280 / (C0 : ℝ)) ^ 7 ≤ 1 / 2 := by
    rw [hC0_val]; norm_num
  calc (μ n').real {P' : Fin n' → ℝ × ℝ | BadX n' P'}
      ≤ (μ n' (⋃ T ∈ (Finset.univ.filter (@ValidXTuple k d)), E T)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ T ∈ (Finset.univ.filter (@ValidXTuple k d)), (μ n').real (E T) := by
        simp only [Measure.real]
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _T ∈ (Finset.univ.filter (@ValidXTuple k d)), ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
        Finset.sum_le_sum hper
    _ = (((Finset.univ.filter (@ValidXTuple k d)).card : ℝ)) * ((1280 / (C0 : ℝ)) ^ 7) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 ^ 9 * (C0 : ℝ) ^ 3) ^ d * ((1280 / (C0 : ℝ)) ^ 7) ^ d :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((10 ^ 9 * (C0 : ℝ) ^ 3) * (1280 / (C0 : ℝ)) ^ 7) ^ d := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase_half d
    _ ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd0_ge
    _ ≤ 1 / 1000 := by norm_num

/-- Y-bad event: symmetric image of `BadX` under coordinate swap `(x, y) ↦ (y, x)`. -/
def BadY (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  BadX n' (fun i => (P' i).swap)

lemma measurableSet_badY (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | BadY n' P'} :=
  (measurePreserving_swap_pts n').measurable (measurableSet_badX n')

lemma prob_badY_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | BadY n' P'} ≤ 1 / 1000 := by
  have hpre : {P' : Fin n' → ℝ × ℝ | BadY n' P'} =
      (fun P' : Fin n' → ℝ × ℝ => fun i => (P' i).swap) ⁻¹' {P' | BadX n' P'} := rfl
  rw [Measure.real, hpre,
    (measurePreserving_swap_pts n').measure_preimage (measurableSet_badX n').nullMeasurableSet]
  exact prob_badX_le n' hn'

/-- Heavy coarse chain event: `d₀` strictly increasing coarse squares each contain ≥ 3 points. -/
def Heavy (n' : ℕ) (P' : Fin n' → ℝ × ℝ) : Prop :=
  ∃ (a b : Fin (d0 n') → Fin (k0 n')), StrictMono a ∧ StrictMono b ∧
    ∃ f : Fin (d0 n') × Fin 3 → Fin n', Function.Injective f ∧
      ∀ t j, P' (f (t, j)) ∈ gridCell (k0 n') (a t).1 (b t).1

lemma measurableSet_heavy (n' : ℕ) : MeasurableSet {P' : Fin n' → ℝ × ℝ | Heavy n' P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | Heavy n' P'} =
      ⋃ a : Fin (d0 n') → Fin (k0 n'), ⋃ b : Fin (d0 n') → Fin (k0 n'),
      ⋃ (_ : StrictMono a ∧ StrictMono b),
      ⋃ f : Fin (d0 n') × Fin 3 → Fin n', ⋃ (_ : Function.Injective f),
      ⋂ t : Fin (d0 n'), ⋂ j : Fin 3,
        (fun P' : Fin n' → ℝ × ℝ => P' (f (t, j))) ⁻¹' gridCell (k0 n') (a t).1 (b t).1 := by
    ext P'; simp [Heavy]
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun f =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun j => (measurable_pi_apply (f (t, j))) (measurableSet_gridCell _ _ _)

lemma prob_heavy_le (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (μ n').real {P' : Fin n' → ℝ × ℝ | Heavy n' P'} ≤ 1 / 1000 := by
  classical
  obtain ⟨_, hk0_ge1, hk0_lb, hk0_ub, hd0_ge, hd0_lb, _, h2d_le_k⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 12) hd0_ge)
  have hC0_val : (C0 : ℝ) = 10 ^ 8 := by norm_num [C0]
  have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by linarith
  let Chains : Finset ((Fin d → Fin k) × (Fin d → Fin k)) :=
    ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone) ×ˢ
    ((Finset.univ : Finset (Fin d → Fin k)).filter Monotone)
  let E (p : (Fin d → Fin k) × (Fin d → Fin k)) : Set (Fin n' → ℝ × ℝ) :=
    {P' | ∃ f : Fin d × Fin 3 → Fin n', Function.Injective f ∧
      ∀ t j, P' (f (t, j)) ∈ gridCell k (p.1 t).1 (p.2 t).1}
  have hsub : {P' : Fin n' → ℝ × ℝ | Heavy n' P'} ⊆ ⋃ p ∈ Chains, E p := by
    intro P' hP'
    rcases hP' with ⟨a, b, ha, hb, f, hf, hP⟩
    have hmem : (a, b) ∈ Chains :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.monotone⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.monotone⟩⟩
    exact Set.mem_biUnion hmem (show P' ∈ E (a, b) from ⟨f, hf, hP⟩)
  have hper : ∀ p ∈ Chains, (μ n').real (E p) ≤ (64 / (C0 : ℝ) ^ 6) ^ d := by
    intro p _
    have h1 := prob_exists_distinct_in_rects_prod (n := n') (d := d) (r := 3)
      (fun t => gridCell k (p.1 t).1 (p.2 t).1)
      (fun t => measurableSet_gridCell k (p.1 t).1 (p.2 t).1)
    have hprod : ∏ t : Fin d, (u2 (gridCell k (p.1 t).1 (p.2 t).1)).toReal =
        (1 / ((k : ℝ) ^ 2)) ^ d := by
      have hterm : ∀ t : Fin d, (u2 (gridCell k (p.1 t).1 (p.2 t).1)).toReal = 1 / ((k : ℝ) ^ 2) := by
        intro t
        rw [u2_gridCell (p.1 t).2 (p.2 t).2, ENNReal.toReal_ofReal (by positivity)]
      simp_rw [hterm]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnk2 : (n' : ℝ) / ((k : ℝ) ^ 2) ≤ 4 / ((C0 : ℝ) ^ 2) := by
      have hsq : (C0 : ℝ) ^ 2 * (n' : ℝ) / 4 ≤ (k : ℝ) ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) hk0_lb 2
        have hsr : Real.sqrt (n' : ℝ) ^ 2 = (n' : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n')
        have hrew : ((C0 : ℝ) * Real.sqrt (n' : ℝ) / 2) ^ 2 =
            (C0 : ℝ) ^ 2 * Real.sqrt (n' : ℝ) ^ 2 / 4 := by ring
        rw [hrew, hsr] at h2
        exact h2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (μ n').real (E p)
        ≤ (n' : ℝ) ^ (d * 3) * ((1 / ((k : ℝ) ^ 2)) ^ d) ^ 3 := by rwa [hprod] at h1
      _ = (((n' : ℝ) / ((k : ℝ) ^ 2)) ^ 3) ^ d := by
          rw [pow_mul (n' : ℝ) d 3, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm d 3, pow_mul]
          congr 2; ring
      _ ≤ ((4 / ((C0 : ℝ) ^ 2)) ^ 3) ^ d :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hnk2 3) d
      _ = (64 / (C0 : ℝ) ^ 6) ^ d := by congr 1; ring
  have hkd_ub : (k : ℝ) / (d : ℝ) ≤ 160 * (C0 : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc (k : ℝ) ≤ (C0 : ℝ) * Real.sqrt (n' : ℝ) := hk0_ub
      _ = 160 * (C0 : ℝ) * (Real.sqrt (n' : ℝ) / 160) := by ring
      _ ≤ 160 * (C0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd0_lb (by positivity)
  have hcount : (Chains.card : ℝ) ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d := by
    have hch1 : ((k + d).choose d : ℝ) ≤ (960 * (C0 : ℝ)) ^ d := by
      refine le_trans (choose_le_three_mul_div_pow (k + d) d (by omega))
        (pow_le_pow_left₀ (by positivity) ?_ d)
      have hkd : ((k + d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : k + d ≤ 2 * k := by omega
        exact_mod_cast this
      calc 3 * ((k + d : ℕ) : ℝ) / (d : ℝ)
          ≤ 6 * ((k : ℝ) / (d : ℝ)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
        _ ≤ 6 * (160 * (C0 : ℝ)) := mul_le_mul_of_nonneg_left hkd_ub (by norm_num)
        _ = 960 * (C0 : ℝ) := by ring
    have hcard_nat : Chains.card ≤ (k + d).choose d * (k + d).choose d := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (card_monotone_fin_le d k) (card_monotone_fin_le d k)
    calc (Chains.card : ℝ)
        ≤ ((k + d).choose d : ℝ) * ((k + d).choose d : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (960 * (C0 : ℝ)) ^ d * (960 * (C0 : ℝ)) ^ d :=
          mul_le_mul hch1 hch1 (by positivity) (by positivity)
      _ = ((960 * (C0 : ℝ)) ^ 2) ^ d := by rw [← mul_pow, sq]
      _ ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have : (0 : ℝ) ≤ (C0 : ℝ) ^ 2 := by positivity
          nlinarith
  have hbase_half : (10 ^ 6 * (C0 : ℝ) ^ 2) * (64 / (C0 : ℝ) ^ 6) ≤ 1 / 2 := by
    rw [hC0_val]; norm_num
  calc (μ n').real {P' : Fin n' → ℝ × ℝ | Heavy n' P'}
      ≤ (μ n' (⋃ p ∈ Chains, E p)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ∑ p ∈ Chains, (μ n').real (E p) := by
        simp only [Measure.real]
        rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _p ∈ Chains, (64 / (C0 : ℝ) ^ 6) ^ d := Finset.sum_le_sum hper
    _ = (Chains.card : ℝ) * (64 / (C0 : ℝ) ^ 6) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 ^ 6 * (C0 : ℝ) ^ 2) ^ d * (64 / (C0 : ℝ) ^ 6) ^ d :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = ((10 ^ 6 * (C0 : ℝ) ^ 2) * (64 / (C0 : ℝ) ^ 6)) ^ d := by rw [← mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase_half d
    _ ≤ (1 / 2 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd0_ge
    _ ≤ 1 / 1000 := by norm_num

/-- An empty fine cell `B` strictly bracketed by two LIS points `u, v` with at most 7
intermediate LIS points between `u` and `v`. -/
def EmptyAndBracketed (n' : ℕ) (B : Fin (kFine n') × Fin (kFine n'))
    (P' : Fin n' → ℝ × ℝ) : Prop :=
  (∀ i : Fin n', P' i ∉ gridCell (kFine n') B.1.1 B.2.1) ∧
  ∃ I : Finset (Fin n'), IsIncrPts P' I ∧ I.card = lisPts P' ∧
    ∃ u ∈ I, ∃ v ∈ I,
      (P' u).1 < (B.1.1 : ℝ) / (kFine n' : ℝ) ∧
      (P' u).2 < (B.2.1 : ℝ) / (kFine n' : ℝ) ∧
      (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).1 ∧
      (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).2 ∧
      ∃ J : Finset (Fin n'), J.card ≤ 7 ∧
        ∀ w ∈ I, (P' u).1 < (P' w).1 → (P' w).1 < (P' v).1 → w ∈ J

lemma measurableSet_emptyAndBracketed (n' : ℕ) (B : Fin (kFine n') × Fin (kFine n')) :
    MeasurableSet {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
  have heq : {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} =
      (⋂ i : Fin n', ((fun P' : Fin n' → ℝ × ℝ => P' i) ⁻¹' gridCell (kFine n') B.1.1 B.2.1)ᶜ) ∩
      (⋃ I : Finset (Fin n'),
        {P' | IsIncrPts P' I} ∩ {P' | lisPts P' = I.card} ∩
        (⋃ u ∈ I, ⋃ v ∈ I,
          {P' | (P' u).1 < (B.1.1 : ℝ) / (kFine n' : ℝ)} ∩
          {P' | (P' u).2 < (B.2.1 : ℝ) / (kFine n' : ℝ)} ∩
          {P' | (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).1} ∩
          {P' | (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ (P' v).2} ∩
          (⋃ J : Finset (Fin n'), ⋃ (_ : J.card ≤ 7),
            ⋂ w ∈ I, ⋂ (_ : w ∉ J),
              {P' | (P' w).1 ≤ (P' u).1} ∪ {P' | (P' v).1 ≤ (P' w).1}))) := by
    ext P'
    simp only [Set.mem_ofPred_eq, EmptyAndBracketed, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_union, exists_prop, and_assoc]
    refine and_congr_right fun _ => exists_congr fun I => and_congr_right fun _ => ?_
    refine and_congr eq_comm ?_
    refine exists_congr fun u => and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun J => and_congr_right fun _ => ?_
    constructor
    · intro h w hw hwnJ
      by_contra hnot
      push Not at hnot
      exact hwnJ (h w hw hnot.1 hnot.2)
    · intro h w hw h1 h2
      by_contra hwnJ
      rcases h w hw hwnJ with hle | hle <;> linarith
  rw [heq]
  refine (MeasurableSet.iInter fun i =>
    ((measurable_pi_apply i) (measurableSet_gridCell _ _ _)).compl).inter ?_
  refine MeasurableSet.iUnion fun I => ?_
  refine ((measurableSet_isIncrPts I).inter
    ((measurable_lisPts n') (MeasurableSet.singleton I.card))).inter ?_
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun u _ =>
    MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ => ?_
  have hux : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have huy : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' u).2) :=
    measurable_snd.comp (measurable_pi_apply u)
  have hvx : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' v).1) :=
    measurable_fst.comp (measurable_pi_apply v)
  have hvy : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' v).2) :=
    measurable_snd.comp (measurable_pi_apply v)
  refine ((((measurableSet_lt hux measurable_const).inter
    (measurableSet_lt huy measurable_const)).inter
    (measurableSet_le measurable_const hvx)).inter
    (measurableSet_le measurable_const hvy)).inter ?_
  refine MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ =>
    MeasurableSet.biInter (Finset.countable_toSet _) fun w _ =>
    MeasurableSet.iInter fun _ => ?_
  have hwx : Measurable (fun P' : Fin n' → ℝ × ℝ => (P' w).1) :=
    measurable_fst.comp (measurable_pi_apply w)
  exact (measurableSet_le hwx hux).union (measurableSet_le hvx hwx)

lemma exists_lisPts_finset {n : ℕ} (P : Fin n → ℝ × ℝ) :
    ∃ I : Finset (Fin n), IsIncrPts P I ∧ I.card = lisPts P := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (Finset.mem_filter.mp hI).2, hmax.symm⟩

open Classical in
/-- Deterministic two-scale grid lemma: on the good event (in-box, distinct coords, `L ≥ √n'/2`,
and avoiding `BadX`, `BadY`, `Heavy`), at least `d₀(n')` fine cells satisfy `EmptyAndBracketed`. -/
lemma card_emptyAndBracketed_ge (n' : ℕ) (hn' : 10 ^ 6 ≤ n') (P' : Fin n' → ℝ × ℝ)
    (hBox : InBox P') (hDist : AllDistinct P')
    (hL : Real.sqrt (n' : ℝ) / 2 ≤ (lisPts P' : ℝ))
    (hBX : ¬BadX n' P') (hBY : ¬BadY n' P') (hH : ¬Heavy n' P') :
    d0 n' ≤ ((Finset.univ : Finset (Fin (kFine n') × Fin (kFine n'))).filter
      (fun B => EmptyAndBracketed n' B P')).card := by
  obtain ⟨hsqrt, hk0_ge1, _, _, hd0_ge, _, hd0_ub, _⟩ := param_bounds n' hn'
  set k := k0 n'
  set d := d0 n'
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0_ge1
  obtain ⟨I, hI_inc, hI_card⟩ := exists_lisPts_finset P'
  set L := lisPts P'
  have h32d_lt_L : 32 * d < L := by
    have h1 : (32 * d : ℝ) < (L : ℝ) := by
      have : (d : ℝ) ≤ Real.sqrt (n' : ℝ) / 80 := hd0_ub
      linarith
    exact_mod_cast h1
  -- Sort `I` by increasing x-coordinate as `q : Fin L → Fin n'`.
  let X : Finset ℝ := I.image (fun i => (P' i).1)
  have hXcard : X.card = L := by
    rw [Finset.card_image_of_injective _ hDist.1, hI_card]
  let eX : Fin L ≃o X := X.orderIsoOfFin hXcard
  let q : Fin L → Fin n' := fun r => (Finset.mem_image.mp (eX r).2).choose
  have hq_mem : ∀ r : Fin L, q r ∈ I := fun r => (Finset.mem_image.mp (eX r).2).choose_spec.1
  have hq_x : ∀ r : Fin L, (P' (q r)).1 = (eX r).1 := fun r =>
    (Finset.mem_image.mp (eX r).2).choose_spec.2
  have hq_inj : Function.Injective q := fun r₁ r₂ h => by
    apply eX.injective
    apply Subtype.ext
    rw [← hq_x r₁, ← hq_x r₂, h]
  have hq_lt : ∀ {r₁ r₂ : Fin L}, r₁ < r₂ →
      (P' (q r₁)).1 < (P' (q r₂)).1 ∧ (P' (q r₁)).2 < (P' (q r₂)).2 := by
    intro r₁ r₂ hlt
    have hx : (P' (q r₁)).1 < (P' (q r₂)).1 := by
      rw [hq_x r₁, hq_x r₂]
      exact eX.strictMono hlt
    rcases hI_inc (q r₁) (hq_mem r₁) (q r₂) (hq_mem r₂) (hq_inj.ne hlt.ne) with
      ⟨_, hy⟩ | ⟨hx', _⟩
    · exact ⟨hx, hy⟩
    · linarith
  have hI_eq_img : I = Finset.univ.image q := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      exact hq_mem r
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin, hI_card]
  -- Coarse grid indices `(ax r, ay r)` of `P' (q r)`.
  have hfloor_lt : ∀ x : ℝ, 0 < x → x < 1 → Nat.floor (x * (k : ℝ)) < k := by
    intro x hx0 hx1
    have hlt : x * (k : ℝ) < (k : ℝ) := by nlinarith
    exact (Nat.floor_lt (by positivity)).mpr hlt
  let ax : Fin L → Fin k := fun r =>
    ⟨Nat.floor ((P' (q r)).1 * (k : ℝ)), hfloor_lt _ (hBox (q r)).1.1 (hBox (q r)).1.2⟩
  let ay : Fin L → Fin k := fun r =>
    ⟨Nat.floor ((P' (q r)).2 * (k : ℝ)), hfloor_lt _ (hBox (q r)).2.1 (hBox (q r)).2.2⟩
  have hax_mem : ∀ r : Fin L,
      ((ax r).1 : ℝ) / (k : ℝ) ≤ (P' (q r)).1 ∧ (P' (q r)).1 < (((ax r).1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro r
    have h1 := Nat.floor_le (show 0 ≤ (P' (q r)).1 * (k : ℝ) by
      exact mul_nonneg (hBox (q r)).1.1.le hk_pos.le)
    have h2 := Nat.lt_floor_add_one ((P' (q r)).1 * (k : ℝ))
    constructor
    · exact (div_le_iff₀ hk_pos).mpr h1
    · rw [lt_div_iff₀ hk_pos]; push_cast; linarith
  have hay_mem : ∀ r : Fin L,
      ((ay r).1 : ℝ) / (k : ℝ) ≤ (P' (q r)).2 ∧ (P' (q r)).2 < (((ay r).1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    intro r
    have h1 := Nat.floor_le (show 0 ≤ (P' (q r)).2 * (k : ℝ) by
      exact mul_nonneg (hBox (q r)).2.1.le hk_pos.le)
    have h2 := Nat.lt_floor_add_one ((P' (q r)).2 * (k : ℝ))
    constructor
    · exact (div_le_iff₀ hk_pos).mpr h1
    · rw [lt_div_iff₀ hk_pos]; push_cast; linarith
  have hax_mono : Monotone ax := fun r₁ r₂ hle => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact Fin.mk_le_mk.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right (hq_lt hlt).1.le hk_pos.le))
  have hay_mono : Monotone ay := fun r₁ r₂ hle => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · exact Fin.mk_le_mk.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right (hq_lt hlt).2.le hk_pos.le))
  -- Define `m = 4 * d` disjoint 8-step segments `j : Fin (4 * d)` from `8 * j` to `8 * (j + 1)`.
  set m := 4 * d
  let r0 : Fin m → Fin L := fun j => ⟨8 * j.1, by omega⟩
  let r1 : Fin m → Fin L := fun j => ⟨8 * (j.1 + 1), by omega⟩
  let segBadX : Fin m → Prop := fun j => (ax (r1 j)).1 ≤ (ax (r0 j)).1 + 1
  let segBadY : Fin m → Prop := fun j => (ay (r1 j)).1 ≤ (ay (r0 j)).1 + 1
  -- Claim 4a: fewer than `d` segments are X-bad.
  have hcard_badX : ((Finset.univ : Finset (Fin m)).filter segBadX).card < d := by
    by_contra hge
    have hd_le : d ≤ ((Finset.univ : Finset (Fin m)).filter segBadX).card := not_lt.mp hge
    let eS := ((Finset.univ : Finset (Fin m)).filter segBadX).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_bad : ∀ t : Fin d, segBadX (s t) := fun t =>
      (Finset.mem_filter.mp (eS ⟨t.1, by omega⟩).2).2
    apply hBX
    let a : Fin d → Fin k := fun t => ax (r0 (s t))
    let b : Fin d → Fin k := fun t => ay (r0 (s t))
    let b' : Fin d → Fin k := fun t => ay (r1 (s t))
    refine ⟨(a, b, b'), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t₁ t₂ hle
      exact hax_mono (Fin.mk_le_mk.mpr (Nat.mul_le_mul_left 8 (hs_sm.monotone hle)))
    · intro t
      exact hay_mono (Fin.mk_le_mk.mpr (by omega))
    · intro t₁ t₂ hlt
      have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
      exact hay_mono (Fin.mk_le_mk.mpr (by omega))
    · let f : Fin d × Fin 7 → Fin n' := fun p => q ⟨8 * (s p.1).1 + p.2.1 + 1, by omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro p₁ p₂ hfeq
        have hidx : (⟨8 * (s p₁.1).1 + p₁.2.1 + 1, by omega⟩ : Fin L) =
            ⟨8 * (s p₂.1).1 + p₂.2.1 + 1, by omega⟩ := hq_inj hfeq
        have hval : 8 * (s p₁.1).1 + p₁.2.1 + 1 = 8 * (s p₂.1).1 + p₂.2.1 + 1 :=
          congrArg Fin.val hidx
        have h1 : (s p₁.1).1 = (s p₂.1).1 := by omega
        have h2 : p₁.2.1 = p₂.2.1 := by omega
        exact Prod.ext (hs_sm.injective (Fin.ext h1)) (Fin.ext h2)
      · intro t u
        have hr_lo : r0 (s t) < ⟨8 * (s t).1 + u.1 + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hr_hi : (⟨8 * (s t).1 + u.1 + 1, by omega⟩ : Fin L) < r1 (s t) :=
          Fin.mk_lt_mk.mpr (by omega)
        have hlo := hq_lt hr_lo
        have hhi := hq_lt hr_hi
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact le_trans (hax_mem (r0 (s t))).1 hlo.1.le
        · refine lt_min ?_ (hBox _).1.2
          have h1 : (P' (q (r1 (s t)))).1 < (((ax (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) :=
            (hax_mem (r1 (s t))).2
          have h2 : (((ax (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤
              (((ax (r0 (s t))).1 + 2 : ℕ) : ℝ) / (k : ℝ) := by
            apply div_le_div_of_nonneg_right _ hk_pos.le
            have : (ax (r1 (s t))).1 + 1 ≤ (ax (r0 (s t))).1 + 2 := by
              have := hs_bad t; dsimp only [segBadX] at this; omega
            exact_mod_cast this
          exact lt_of_lt_of_le (lt_trans hhi.1 h1) h2
        · exact le_trans (hay_mem (r0 (s t))).1 hlo.2.le
        · exact lt_trans hhi.2 (hay_mem (r1 (s t))).2
  -- Claim 4b: fewer than `d` segments are Y-bad.
  have hcard_badY : ((Finset.univ : Finset (Fin m)).filter segBadY).card < d := by
    by_contra hge
    have hd_le : d ≤ ((Finset.univ : Finset (Fin m)).filter segBadY).card := not_lt.mp hge
    let eS := ((Finset.univ : Finset (Fin m)).filter segBadY).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_bad : ∀ t : Fin d, segBadY (s t) := fun t =>
      (Finset.mem_filter.mp (eS ⟨t.1, by omega⟩).2).2
    apply hBY
    let a : Fin d → Fin k := fun t => ay (r0 (s t))
    let b : Fin d → Fin k := fun t => ax (r0 (s t))
    let b' : Fin d → Fin k := fun t => ax (r1 (s t))
    refine ⟨(a, b, b'), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t₁ t₂ hle
      exact hay_mono (Fin.mk_le_mk.mpr (Nat.mul_le_mul_left 8 (hs_sm.monotone hle)))
    · intro t
      exact hax_mono (Fin.mk_le_mk.mpr (by omega))
    · intro t₁ t₂ hlt
      have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
      exact hax_mono (Fin.mk_le_mk.mpr (by omega))
    · let f : Fin d × Fin 7 → Fin n' := fun p => q ⟨8 * (s p.1).1 + p.2.1 + 1, by omega⟩
      refine ⟨f, ?_, ?_⟩
      · intro p₁ p₂ hfeq
        have hidx : (⟨8 * (s p₁.1).1 + p₁.2.1 + 1, by omega⟩ : Fin L) =
            ⟨8 * (s p₂.1).1 + p₂.2.1 + 1, by omega⟩ := hq_inj hfeq
        have hval : 8 * (s p₁.1).1 + p₁.2.1 + 1 = 8 * (s p₂.1).1 + p₂.2.1 + 1 :=
          congrArg Fin.val hidx
        have h1 : (s p₁.1).1 = (s p₂.1).1 := by omega
        have h2 : p₁.2.1 = p₂.2.1 := by omega
        exact Prod.ext (hs_sm.injective (Fin.ext h1)) (Fin.ext h2)
      · intro t u
        have hr_lo : r0 (s t) < ⟨8 * (s t).1 + u.1 + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (by omega)
        have hr_hi : (⟨8 * (s t).1 + u.1 + 1, by omega⟩ : Fin L) < r1 (s t) :=
          Fin.mk_lt_mk.mpr (by omega)
        have hlo := hq_lt hr_lo
        have hhi := hq_lt hr_hi
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact le_trans (hay_mem (r0 (s t))).1 hlo.2.le
        · refine lt_min ?_ (hBox _).2.2
          have h1 : (P' (q (r1 (s t)))).2 < (((ay (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) :=
            (hay_mem (r1 (s t))).2
          have h2 : (((ay (r1 (s t))).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤
              (((ay (r0 (s t))).1 + 2 : ℕ) : ℝ) / (k : ℝ) := by
            apply div_le_div_of_nonneg_right _ hk_pos.le
            have : (ay (r1 (s t))).1 + 1 ≤ (ay (r0 (s t))).1 + 2 := by
              have := hs_bad t; dsimp only [segBadY] at this; omega
            exact_mod_cast this
          exact lt_of_lt_of_le (lt_trans hhi.2 h1) h2
        · exact le_trans (hax_mem (r0 (s t))).1 hlo.1.le
        · exact lt_trans hhi.1 (hax_mem (r1 (s t))).2
  -- At least `2 * d` segments are GOOD (`ax(r1 j) ≥ ax(r0 j) + 2` and `ay(r1 j) ≥ ay(r0 j) + 2`).
  let GoodSeg : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun j => ¬segBadX j ∧ ¬segBadY j)
  have hGood_card : 2 * d ≤ GoodSeg.card := by
    have hcov : (Finset.univ : Finset (Fin m)) ⊆
        GoodSeg ∪ ((Finset.univ.filter segBadX) ∪ (Finset.univ.filter segBadY)) := by
      intro j _
      by_cases hx : segBadX j
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
      · by_cases hy : segBadY j
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩)
    have hle := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le GoodSeg ((Finset.univ.filter segBadX) ∪ (Finset.univ.filter segBadY))
    have hu2 := Finset.card_union_le (Finset.univ.filter segBadX) (Finset.univ.filter segBadY)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  -- Intermediate coarse cell `(cx j, cy j) = (ax(r0 j) + 1, ay(r0 j) + 1)` for `j ∈ GoodSeg`.
  let isHeavySeg : Fin m → Prop := fun j =>
    3 ≤ ((Finset.univ : Finset (Fin n')).filter
      (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card
  -- Claim 4c: fewer than `d` GOOD segments have heavy intermediate coarse cells.
  have hcard_heavySeg : (GoodSeg.filter isHeavySeg).card < d := by
    by_contra hge
    have hd_le : d ≤ (GoodSeg.filter isHeavySeg).card := not_lt.mp hge
    let eS := (GoodSeg.filter isHeavySeg).orderIsoOfFin rfl
    let s : Fin d → Fin m := fun t => (eS ⟨t.1, by omega⟩).1
    have hs_sm : StrictMono s := fun t₁ t₂ hlt => eS.strictMono (Fin.mk_lt_mk.mpr hlt)
    have hs_good : ∀ t : Fin d, ¬segBadX (s t) ∧ ¬segBadY (s t) := fun t =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (eS ⟨t.1, by omega⟩).2).1).2
    have hs_heavy : ∀ t : Fin d, isHeavySeg (s t) := fun t =>
      (Finset.mem_filter.mp (eS ⟨t.1, by omega⟩).2).2
    apply hH
    let a : Fin d → Fin k := fun t => ⟨(ax (r0 (s t))).1 + 1, by
      have h1 : ¬((ax (r1 (s t))).1 ≤ (ax (r0 (s t))).1 + 1) := (hs_good t).1
      have h2 := (ax (r1 (s t))).2
      omega⟩
    let b : Fin d → Fin k := fun t => ⟨(ay (r0 (s t))).1 + 1, by
      have h1 : ¬((ay (r1 (s t))).1 ≤ (ay (r0 (s t))).1 + 1) := (hs_good t).2
      have h2 := (ay (r1 (s t))).2
      omega⟩
    have ha_sm : StrictMono a := by
      intro t₁ t₂ hlt
      have h1 : (ax (r0 (s t₁))).1 + 2 ≤ (ax (r1 (s t₁))).1 := by
        have := (hs_good t₁).1; dsimp only [segBadX] at this; omega
      have h2 : (ax (r1 (s t₁))).1 ≤ (ax (r0 (s t₂))).1 := by
        have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
        exact hax_mono (Fin.mk_le_mk.mpr (by omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    have hb_sm : StrictMono b := by
      intro t₁ t₂ hlt
      have h1 : (ay (r0 (s t₁))).1 + 2 ≤ (ay (r1 (s t₁))).1 := by
        have := (hs_good t₁).2; dsimp only [segBadY] at this; omega
      have h2 : (ay (r1 (s t₁))).1 ≤ (ay (r0 (s t₂))).1 := by
        have hst : (s t₁).1 + 1 ≤ (s t₂).1 := hs_sm hlt
        exact hay_mono (Fin.mk_le_mk.mpr (by omega))
      exact Fin.mk_lt_mk.mpr (by omega)
    let pts (t : Fin d) : Finset (Fin n') :=
      (Finset.univ : Finset (Fin n')).filter (fun i => P' i ∈ gridCell k (a t).1 (b t).1)
    have hpts_card : ∀ t : Fin d, 3 ≤ (pts t).card := fun t => hs_heavy t
    let f : Fin d × Fin 3 → Fin n' := fun p =>
      ((pts p.1).orderIsoOfFin rfl ⟨p.2.1, lt_of_lt_of_le p.2.2 (hpts_card p.1)⟩).1
    refine ⟨a, b, ha_sm, hb_sm, f, ?_, ?_⟩
    · intro p₁ p₂ hfeq
      have hmem1 : P' (f p₁) ∈ gridCell k (a p₁.1).1 (b p₁.1).1 :=
        (Finset.mem_filter.mp ((pts p₁.1).orderIsoOfFin rfl _).2).2
      have hmem2 : P' (f p₂) ∈ gridCell k (a p₂.1).1 (b p₂.1).1 :=
        (Finset.mem_filter.mp ((pts p₂.1).orderIsoOfFin rfl _).2).2
      have ht : p₁.1 = p₂.1 := by
        by_contra hne
        have hdisj := disjoint_gridCell hk0_ge1
          (show ((a p₁.1).1, (b p₁.1).1) ≠ ((a p₂.1).1, (b p₂.1).1) from
            fun h => hne (ha_sm.injective (Fin.ext (congrArg Prod.fst h))))
        rw [hfeq] at hmem1
        exact Set.disjoint_left.mp hdisj hmem1 hmem2
      rcases p₁ with ⟨t₁, j₁⟩
      rcases p₂ with ⟨t₂, j₂⟩
      dsimp only at ht
      subst ht
      have heq_sub : ((pts t₁).orderIsoOfFin rfl ⟨j₁.1, lt_of_lt_of_le j₁.2 (hpts_card t₁)⟩) =
          ((pts t₁).orderIsoOfFin rfl ⟨j₂.1, lt_of_lt_of_le j₂.2 (hpts_card t₁)⟩) :=
        Subtype.ext hfeq
      have heq_idx := ((pts t₁).orderIsoOfFin rfl).injective heq_sub
      have heq_val : j₁.1 = j₂.1 := congrArg (fun x : Fin (pts t₁).card => x.1) heq_idx
      exact Prod.ext rfl (Fin.ext heq_val)
    · intro t j
      exact (Finset.mem_filter.mp ((pts t).orderIsoOfFin rfl _).2).2
  -- At least `d` GOOD segments have light (`≤ 2` points) intermediate coarse cells!
  let LightGood : Finset (Fin m) := GoodSeg.filter (fun j => ¬isHeavySeg j)
  have hLight_card : d ≤ LightGood.card := by
    have hcov : GoodSeg ⊆ (GoodSeg.filter isHeavySeg) ∪ LightGood := fun j hj => by
      by_cases hh : isHeavySeg j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hh⟩)
    have h1 := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    omega
  -- Each `j ∈ LightGood` yields an `EmptyAndBracketed` fine cell `B_j` inside `(ax(r0 j)+1, ay(r0 j)+1)`.
  have hex_fine : ∀ j ∈ LightGood,
      ∃ B : Fin (kFine n') × Fin (kFine n'),
        B.1.1 / 2 = (ax (r0 j)).1 + 1 ∧ B.2.1 / 2 = (ay (r0 j)).1 + 1 ∧
        EmptyAndBracketed n' B P' := by
    intro j hj
    have hj_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hj_light : ((Finset.univ : Finset (Fin n')).filter
        (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card ≤ 2 := by
      have := (Finset.mem_filter.mp hj).2
      dsimp only [isHeavySeg] at this
      omega
    have hax_lt : (ax (r0 j)).1 + 1 < k := by
      have h1 : ¬((ax (r1 j)).1 ≤ (ax (r0 j)).1 + 1) := hj_good.1
      have h2 := (ax (r1 j)).2
      omega
    have hay_lt : (ay (r0 j)).1 + 1 < k := by
      have h1 : ¬((ay (r1 j)).1 ≤ (ay (r0 j)).1 + 1) := hj_good.2
      have h2 := (ay (r1 j)).2
      omega
    -- Pigeonhole over the 4 fine sub-cells `(da, db) : Fin 2 × Fin 2`!
    have hex_empty : ∃ p : Fin 2 × Fin 2,
        ∀ i : Fin n', P' i ∉ gridCell (2 * k) (2 * ((ax (r0 j)).1 + 1) + p.1.1)
          (2 * ((ay (r0 j)).1 + 1) + p.2.1) := by
      by_contra hall
      push Not at hall
      let pick : Fin 2 × Fin 2 → Fin n' := fun p => (hall p).choose
      have hpick_mem : ∀ p : Fin 2 × Fin 2,
          P' (pick p) ∈ gridCell (2 * k) (2 * ((ax (r0 j)).1 + 1) + p.1.1)
            (2 * ((ay (r0 j)).1 + 1) + p.2.1) := fun p => (hall p).choose_spec
      have hpick_coarse : ∀ p : Fin 2 × Fin 2,
          pick p ∈ (Finset.univ : Finset (Fin n')).filter
            (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1)) := fun p =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fineCell_subset_coarseCell hk0_ge1 p.1.2 p.2.2 (hpick_mem p)⟩
      have hpick_inj : Function.Injective pick := by
        intro p₁ p₂ heq
        by_contra hne
        have hpair_ne : (2 * ((ax (r0 j)).1 + 1) + p₁.1.1, 2 * ((ay (r0 j)).1 + 1) + p₁.2.1) ≠
            (2 * ((ax (r0 j)).1 + 1) + p₂.1.1, 2 * ((ay (r0 j)).1 + 1) + p₂.2.1) := by
          intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        have hdisj := disjoint_gridCell (by omega : 0 < 2 * k) hpair_ne
        have hm1 := hpick_mem p₁
        rw [heq] at hm1
        exact Set.disjoint_left.mp hdisj hm1 (hpick_mem p₂)
      have h4 : 4 ≤ ((Finset.univ : Finset (Fin n')).filter
          (fun i => P' i ∈ gridCell k ((ax (r0 j)).1 + 1) ((ay (r0 j)).1 + 1))).card := by
        have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 2 × Fin 2))) pick
          (fun p _ => hpick_coarse p) (fun _ _ _ _ h => hpick_inj h)
        simpa using this
      omega
    obtain ⟨⟨da, db⟩, hempty⟩ := hex_empty
    let B : Fin (kFine n') × Fin (kFine n') :=
      (⟨2 * ((ax (r0 j)).1 + 1) + da.1, by dsimp only [kFine]; omega⟩,
       ⟨2 * ((ay (r0 j)).1 + 1) + db.1, by dsimp only [kFine]; omega⟩)
    refine ⟨B, by dsimp only [B]; omega, by dsimp only [B]; omega, ?_⟩
    refine ⟨hempty, I, hI_inc, hI_card, q (r0 j), hq_mem _, q (r1 j), hq_mem _, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := (hax_mem (r0 j)).2
      have h2 : (((ax (r0 j)).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (B.1.1 : ℝ) / (kFine n' : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (by dsimp only [kFine]; positivity)]
        have : 2 * ((ax (r0 j)).1 + 1) ≤ B.1.1 := by dsimp only [B]; omega
        have h3 : (2 * ((ax (r0 j)).1 + 1) : ℝ) ≤ (B.1.1 : ℝ) := by exact_mod_cast this
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; push_cast; nlinarith
      exact lt_of_lt_of_le h1 h2
    · have h1 := (hay_mem (r0 j)).2
      have h2 : (((ay (r0 j)).1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (B.2.1 : ℝ) / (kFine n' : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (by dsimp only [kFine]; positivity)]
        have : 2 * ((ay (r0 j)).1 + 1) ≤ B.2.1 := by dsimp only [B]; omega
        have h3 : (2 * ((ay (r0 j)).1 + 1) : ℝ) ≤ (B.2.1 : ℝ) := by exact_mod_cast this
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; push_cast; nlinarith
      exact lt_of_lt_of_le h1 h2
    · have h1 := (hax_mem (r1 j)).1
      have h2 : (((B.1.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ ((ax (r1 j)).1 : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by dsimp only [kFine]; positivity) hk_pos]
        have hgap : (ax (r0 j)).1 + 2 ≤ (ax (r1 j)).1 := by
          have := hj_good.1; dsimp only [segBadX] at this; omega
        have hle : B.1.1 + 1 ≤ 2 * (ax (r1 j)).1 := by dsimp only [B]; omega
        have h3 : ((B.1.1 + 1 : ℕ) : ℝ) ≤ 2 * ((ax (r1 j)).1 : ℝ) := by exact_mod_cast hle
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; nlinarith
      exact le_trans h2 h1
    · have h1 := (hay_mem (r1 j)).1
      have h2 : (((B.2.1 + 1 : ℕ) : ℝ) / (kFine n' : ℝ)) ≤ ((ay (r1 j)).1 : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by dsimp only [kFine]; positivity) hk_pos]
        have hgap : (ay (r0 j)).1 + 2 ≤ (ay (r1 j)).1 := by
          have := hj_good.2; dsimp only [segBadY] at this; omega
        have hle : B.2.1 + 1 ≤ 2 * (ay (r1 j)).1 := by dsimp only [B]; omega
        have h3 : ((B.2.1 + 1 : ℕ) : ℝ) ≤ 2 * ((ay (r1 j)).1 : ℝ) := by exact_mod_cast hle
        have h4 : (kFine n' : ℝ) = 2 * (k : ℝ) := by dsimp only [kFine]; push_cast; ring
        rw [h4]; nlinarith
      exact le_trans h2 h1
    · let Jmid : Finset (Fin n') :=
        Finset.univ.image (fun u : Fin 7 => q ⟨8 * j.1 + u.1 + 1, by omega⟩)
      refine ⟨Jmid, ?_, ?_⟩
      · calc Jmid.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
          _ = 7 := by simp
      · intro w hw hlo hhi
        rw [hI_eq_img] at hw
        rcases Finset.mem_image.mp hw with ⟨r, _, rfl⟩
        have hr_gt : r0 j < r := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
          · exact lt_irrefl _ hlo
          · exact lt_asymm hlo (hq_lt hlt).1
        have hr_lt : r < r1 j := by
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
          · exact lt_irrefl _ hhi
          · exact lt_asymm hhi (hq_lt hlt).1
        have hr_lo_val : 8 * j.1 < r.1 := hr_gt
        have hr_hi_val : r.1 < 8 * (j.1 + 1) := hr_lt
        refine Finset.mem_image.mpr ⟨⟨r.1 - (8 * j.1 + 1), by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        exact Fin.ext (by dsimp only; omega)
  -- Injection from `LightGood` into `{B | EmptyAndBracketed n' B P'}`.
  let pickB : Fin m → Fin (kFine n') × Fin (kFine n') := fun j =>
    if hj : j ∈ LightGood then (hex_fine j hj).choose else (⟨0, by dsimp only [kFine]; omega⟩, ⟨0, by dsimp only [kFine]; omega⟩)
  have hmaps : ∀ j ∈ LightGood,
      pickB j ∈ (Finset.univ : Finset (Fin (kFine n') × Fin (kFine n'))).filter
        (fun B => EmptyAndBracketed n' B P') := by
    intro j hj
    simp only [pickB, dif_pos hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex_fine j hj).choose_spec.2.2⟩
  have hinj : Set.InjOn pickB LightGood := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' : j₁ ∈ LightGood := hj₁
    have hj₂' : j₂ ∈ LightGood := hj₂
    dsimp only [pickB] at heq
    rw [dif_pos hj₁', dif_pos hj₂'] at heq
    have hx1 := (hex_fine j₁ hj₁).choose_spec.1
    have hx2 := (hex_fine j₂ hj₂).choose_spec.1
    have hax_eq : (ax (r0 j₁)).1 = (ax (r0 j₂)).1 := by
      have : ((hex_fine j₁ hj₁).choose).1.1 / 2 = ((hex_fine j₂ hj₂).choose).1.1 / 2 :=
        congrArg (fun B => B.1.1 / 2) heq
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hj1_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2.1
      have hgap : (ax (r0 j₁)).1 + 2 ≤ (ax (r1 j₁)).1 := by dsimp only [segBadX] at hj1_good; omega
      have hstep : (ax (r1 j₁)).1 ≤ (ax (r0 j₂)).1 :=
        hax_mono (Fin.mk_le_mk.mpr (by have : j₁.1 + 1 ≤ j₂.1 := hlt; omega))
      omega
    · have hj2_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2.1
      have hgap : (ax (r0 j₂)).1 + 2 ≤ (ax (r1 j₂)).1 := by dsimp only [segBadX] at hj2_good; omega
      have hstep : (ax (r1 j₂)).1 ≤ (ax (r0 j₁)).1 :=
        hax_mono (Fin.mk_le_mk.mpr (by have : j₂.1 + 1 ≤ j₁.1 := hlt; omega))
      omega
  exact le_trans hLight_card (Finset.card_le_card_of_injOn pickB hmaps hinj)

/-- Expected number of `EmptyAndBracketed` fine cells is at least `d₀(n') / 20`. -/
lemma sum_prob_emptyAndBracketed_ge (n' : ℕ) (hn' : 10 ^ 6 ≤ n') :
    (d0 n' : ℝ) / 20 ≤
      ∑ B : Fin (kFine n') × Fin (kFine n'),
        (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
  classical
  let W : Set (Fin n' → ℝ × ℝ) := {P' |
    InBox P' ∧ AllDistinct P' ∧
    Real.sqrt (n' : ℝ) / 2 ≤ (lisPts P' : ℝ) ∧ (lisPts P' : ℝ) < 3 * Real.sqrt (n' : ℝ)}
  let Bad : Set (Fin n' → ℝ × ℝ) :=
    {P' | BadX n' P'} ∪ ({P' | BadY n' P'} ∪ {P' | Heavy n' P'})
  let Good : Set (Fin n' → ℝ × ℝ) := W \ Bad
  have hGood_prob : (1 / 20 : ℝ) ≤ (μ n').real Good := by
    have hW : (1 / 12 : ℝ) ≤ (μ n').real W := prob_lisPts_in_window n' (by omega)
    have hBad : (μ n').real Bad ≤ 3 / 1000 := by
      have h1 : (μ n').real Bad ≤ (μ n').real {P' | BadX n' P'} +
          (μ n').real ({P' | BadY n' P'} ∪ {P' | Heavy n' P'}) := measureReal_union_le _ _
      have h2 : (μ n').real ({P' | BadY n' P'} ∪ {P' | Heavy n' P'}) ≤
          (μ n').real {P' | BadY n' P'} + (μ n').real {P' | Heavy n' P'} := measureReal_union_le _ _
      have hx := prob_badX_le n' hn'
      have hy := prob_badY_le n' hn'
      have hh := prob_heavy_le n' hn'
      linarith
    have hW_le : (μ n').real W ≤ (μ n').real Good + (μ n').real Bad := by
      have hsub : W ⊆ Good ∪ Bad := fun P' hP' => by
        by_cases hB : P' ∈ Bad
        · exact Or.inr hB
        · exact Or.inl ⟨hP', hB⟩
      exact le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
    linarith
  let N_cnt (P' : Fin n' → ℝ × ℝ) : ℝ :=
    ∑ B : Fin (kFine n') × Fin (kFine n'),
      Set.indicator {Q | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)) P'
  have hint_ind : ∀ B : Fin (kFine n') × Fin (kFine n'),
      Integrable (Set.indicator {Q : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)))
        (μ n') := fun B =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_emptyAndBracketed n' B)
  have hint_N : Integrable N_cnt (μ n') := integrable_finsetSum _ fun B _ => hint_ind B
  have hsum_eq : (∑ B : Fin (kFine n') × Fin (kFine n'),
      (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}) =
      ∫ P', N_cnt P' ∂(μ n') := by
    rw [integral_finsetSum _ (fun B _ => hint_ind B)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_indicator_const (1 : ℝ) (measurableSet_emptyAndBracketed n' B), smul_eq_mul, mul_one]
  have hGood_meas : MeasurableSet Good := by
    have hW_meas : MeasurableSet W := by
      have hm_box : MeasurableSet {P' : Fin n' → ℝ × ℝ | InBox P'} := by
        have : {P' : Fin n' → ℝ × ℝ | InBox P'} =
            Set.univ.pi (fun _ : Fin n' => Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
          ext P'; simp [InBox]
        rw [this]
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo.prod measurableSet_Ioo
      have hm_dist : MeasurableSet {P' : Fin n' → ℝ × ℝ | AllDistinct P'} := by
        rw [← iUnion_cell_eq_allDistinct]
        exact MeasurableSet.iUnion fun p => measurableSet_cell p.1 p.2
      have hm_lis : Measurable (fun P' : Fin n' → ℝ × ℝ => (lisPts P' : ℝ)) :=
        (continuous_of_discreteTopology (α := ℕ) : Continuous (Nat.cast : ℕ → ℝ)).measurable.comp
          (measurable_lisPts n')
      have hWeq : W = {P' | InBox P'} ∩ {P' | AllDistinct P'} ∩
          {P' | Real.sqrt (n' : ℝ) / 2 ≤ (lisPts P' : ℝ)} ∩
          {P' | (lisPts P' : ℝ) < 3 * Real.sqrt (n' : ℝ)} := by
        ext P'; simp [W, and_assoc]
      rw [hWeq]
      exact ((hm_box.inter hm_dist).inter (measurableSet_le measurable_const hm_lis)).inter
        (measurableSet_lt hm_lis measurable_const)
    have hBad_meas : MeasurableSet Bad :=
      (measurableSet_badX n').union ((measurableSet_badY n').union (measurableSet_heavy n'))
    exact hW_meas.diff hBad_meas
  have hpt : ∀ P' : Fin n' → ℝ × ℝ,
      Set.indicator Good (fun _ => (d0 n' : ℝ)) P' ≤ N_cnt P' := by
    intro P'
    by_cases hG : P' ∈ Good
    · rw [Set.indicator_of_mem hG]
      rcases hG with ⟨⟨hBox, hDist, hL, _⟩, hnotBad⟩
      have hBX : ¬BadX n' P' := fun h => hnotBad (Or.inl h)
      have hBY : ¬BadY n' P' := fun h => hnotBad (Or.inr (Or.inl h))
      have hH : ¬Heavy n' P' := fun h => hnotBad (Or.inr (Or.inr h))
      have hcard := card_emptyAndBracketed_ge n' hn' P' hBox hDist hL hBX hBY hH
      have hN_eq : N_cnt P' =
          (((Finset.univ : Finset (Fin (kFine n') × Fin (kFine n'))).filter
            (fun B => EmptyAndBracketed n' B P')).card : ℝ) := by
        dsimp only [N_cnt]
        have : ∀ B : Fin (kFine n') × Fin (kFine n'),
            Set.indicator {Q | EmptyAndBracketed n' B Q} (fun _ => (1 : ℝ)) P' =
              if EmptyAndBracketed n' B P' then 1 else 0 := fun B => by
          by_cases h : EmptyAndBracketed n' B P'
          · rw [Set.indicator_of_mem (show P' ∈ {Q | EmptyAndBracketed n' B Q} from h), if_pos h]
          · rw [Set.indicator_of_notMem (show P' ∉ {Q | EmptyAndBracketed n' B Q} from h), if_neg h]
        simp_rw [this]
        rw [Finset.sum_boole]
      rw [hN_eq]
      exact_mod_cast hcard
    · rw [Set.indicator_of_notMem hG]
      exact Finset.sum_nonneg fun B _ => Set.indicator_nonneg (fun _ _ => zero_le_one) P'
  have hint_lhs : Integrable (Set.indicator Good (fun _ => (d0 n' : ℝ))) (μ n') :=
    (integrable_const _).indicator hGood_meas
  rw [hsum_eq]
  calc (d0 n' : ℝ) / 20
      = (d0 n' : ℝ) * (1 / 20) := by ring
    _ ≤ (d0 n' : ℝ) * (μ n').real Good :=
        mul_le_mul_of_nonneg_left hGood_prob (Nat.cast_nonneg _)
    _ = ∫ P', Set.indicator Good (fun _ => (d0 n' : ℝ)) P' ∂(μ n') := by
        rw [integral_indicator_const _ hGood_meas, smul_eq_mul, mul_comm]
    _ ≤ ∫ P', N_cnt P' ∂(μ n') := integral_mono hint_lhs hint_N hpt

/-! ## Section 5: Super-Highway Diamond (`s = 34`), `2^K ≤ numLISPts`, and `t = 1` Coupling -/

def subBL (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico x0 (x0 + h / 3) ×ˢ Set.Ico y0 (y0 + h / 3)

def subMidTL (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + h / 3) (x0 + h / 2) ×ˢ Set.Ico (y0 + h / 2) (y0 + 2 * h / 3)

def subMidBR (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + h / 2) (x0 + 2 * h / 3) ×ˢ Set.Ico (y0 + h / 3) (y0 + h / 2)

def subTR (k : ℕ) (B : Fin k × Fin k) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  Set.Ico (x0 + 2 * h / 3) (x0 + h) ×ˢ Set.Ico (y0 + 2 * h / 3) (y0 + h)

/-- The 34 disjoint rectangular slots of a super-highway diamond inside fine cell `B`:
`0..15` form a 16-point diagonal chain in `subBL`, `16` and `17` form a 2-point antichain in
`subMidTL`/`subMidBR`, and `18..33` form a 16-point diagonal chain in `subTR`. -/
def shBox (k : ℕ) (B : Fin k × Fin k) (j : Fin 34) : Set (ℝ × ℝ) :=
  let x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  let y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  let h : ℝ := 1 / (k : ℝ)
  if j.1 < 16 then
    Set.Ico (x0 + (j.1 : ℝ) * h / 48) (x0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) ×ˢ
    Set.Ico (y0 + (j.1 : ℝ) * h / 48) (y0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48)
  else if j.1 = 16 then
    subMidTL k B
  else if j.1 = 17 then
    subMidBR k B
  else
    let r : ℕ := j.1 - 18
    Set.Ico (x0 + 2 * h / 3 + (r : ℝ) * h / 48) (x0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) ×ˢ
    Set.Ico (y0 + 2 * h / 3 + (r : ℝ) * h / 48) (y0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48)

def SuperHighwayTuple (k : ℕ) (B : Fin k × Fin k) : Set (Fin 34 → ℝ × ℝ) :=
  Set.univ.pi (shBox k B)

lemma measurableSet_subBL (k : ℕ) (B : Fin k × Fin k) : MeasurableSet (subBL k B) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_subTR (k : ℕ) (B : Fin k × Fin k) : MeasurableSet (subTR k B) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_shBox (k : ℕ) (B : Fin k × Fin k) (j : Fin 34) : MeasurableSet (shBox k B j) := by
  unfold shBox subMidTL subMidBR
  split_ifs <;> exact measurableSet_Ico.prod measurableSet_Ico

lemma measurableSet_superHighwayTuple (k : ℕ) (B : Fin k × Fin k) :
    MeasurableSet (SuperHighwayTuple k B) :=
  MeasurableSet.univ_pi fun j => measurableSet_shBox k B j

lemma gridCell_eq_Ico_add {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) :
    gridCell k B.1.1 B.2.1 =
      Set.Ico ((B.1.1 : ℝ) / (k : ℝ)) ((B.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ)) ×ˢ
      Set.Ico ((B.2.1 : ℝ) / (k : ℝ)) ((B.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hx : (((B.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (B.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
    push_cast; field_simp [hk_ne]
  have hy : (((B.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (B.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
    push_cast; field_simp [hk_ne]
  rw [gridCell, hx, hy]

lemma shBox_subset_subBL {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j : Fin 34} (hj : j.1 < 16) :
    shBox k B j ⊆ subBL k B := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  intro z hz
  simp only [shBox, if_pos hj, Set.mem_prod, Set.mem_Ico] at hz
  have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 + 1 ≤ 16 by omega)
  have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma shBox_subset_subTR {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j : Fin 34} (hj : 18 ≤ j.1) :
    shBox k B j ⊆ subTR k B := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  intro z hz
  have h1 : ¬(j.1 < 16) := by omega
  have h2 : ¬(j.1 = 16) := by omega
  have h3 : ¬(j.1 = 17) := by omega
  simp only [shBox, if_neg h1, if_neg h2, if_neg h3, Set.mem_prod, Set.mem_Ico] at hz
  have hr1 : (((j.1 - 18 + 1 : ℕ) : ℝ)) ≤ 16 := by exact_mod_cast (show j.1 - 18 + 1 ≤ 16 by omega)
  have hr0 : (0 : ℝ) ≤ ((j.1 - 18 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

lemma shBox_subset_gridCell {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) (j : Fin 34) :
    shBox k B j ⊆ gridCell k B.1.1 B.2.1 := by
  rw [gridCell_eq_Ico_add hk B]
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  intro z hz
  by_cases h1 : j.1 < 16
  · have h := shBox_subset_subBL hk B h1 hz
    simp only [subBL, Set.mem_prod, Set.mem_Ico] at h
    exact ⟨⟨h.1.1, by linarith⟩, ⟨h.2.1, by linarith⟩⟩
  · by_cases h2 : j.1 = 16
    · simp only [shBox, if_neg h1, if_pos h2, subMidTL, Set.mem_prod, Set.mem_Ico] at hz
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · by_cases h3 : j.1 = 17
      · simp only [shBox, if_neg h1, if_neg h2, if_pos h3, subMidBR, Set.mem_prod, Set.mem_Ico] at hz
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have h := shBox_subset_subTR hk B (by omega) hz
        simp only [subTR, Set.mem_prod, Set.mem_Ico] at h
        exact ⟨⟨by linarith, h.1.2⟩, ⟨by linarith, h.2.2⟩⟩

lemma shBox_lt_of_lt {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) {j₁ j₂ : Fin 34}
    (hlt : j₁ < j₂) (hnot : ¬(j₁.1 = 16 ∧ j₂.1 = 17)) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ shBox k B j₁) (hz₂ : z₂ ∈ shBox k B j₂) :
    z₁.1 < z₂.1 ∧ z₁.2 < z₂.2 := by
  have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
  have hlt_v : j₁.1 < j₂.1 := hlt
  by_cases h1 : j₁.1 < 16
  · by_cases h2 : j₂.1 < 16
    · simp only [shBox, if_pos h1, Set.mem_prod, Set.mem_Ico] at hz₁
      simp only [shBox, if_pos h2, Set.mem_prod, Set.mem_Ico] at hz₂
      have hle : ((j₁.1 + 1 : ℕ) : ℝ) ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt_v
      exact ⟨by nlinarith, by nlinarith⟩
    · have hbl := shBox_subset_subBL hk B h1 hz₁
      simp only [subBL, Set.mem_prod, Set.mem_Ico] at hbl
      by_cases h2a : j₂.1 = 16
      · simp only [shBox, if_neg h2, if_pos h2a, subMidTL, Set.mem_prod, Set.mem_Ico] at hz₂
        exact ⟨by linarith, by linarith⟩
      · by_cases h2b : j₂.1 = 17
        · simp only [shBox, if_neg h2, if_neg h2a, if_pos h2b, subMidBR, Set.mem_prod, Set.mem_Ico] at hz₂
          exact ⟨by linarith, by linarith⟩
        · have htr := shBox_subset_subTR hk B (by omega) hz₂
          simp only [subTR, Set.mem_prod, Set.mem_Ico] at htr
          exact ⟨by linarith, by linarith⟩
  · by_cases h1a : j₁.1 = 16
    · have h2ge : 18 ≤ j₂.1 := by omega
      simp only [shBox, if_neg h1, if_pos h1a, subMidTL, Set.mem_prod, Set.mem_Ico] at hz₁
      have htr := shBox_subset_subTR hk B h2ge hz₂
      simp only [subTR, Set.mem_prod, Set.mem_Ico] at htr
      exact ⟨by linarith, by linarith⟩
    · by_cases h1b : j₁.1 = 17
      · have h2ge : 18 ≤ j₂.1 := by omega
        simp only [shBox, if_neg h1, if_neg h1a, if_pos h1b, subMidBR, Set.mem_prod, Set.mem_Ico] at hz₁
        have htr := shBox_subset_subTR hk B h2ge hz₂
        simp only [subTR, Set.mem_prod, Set.mem_Ico] at htr
        exact ⟨by linarith, by linarith⟩
      · have h1ge : 18 ≤ j₁.1 := by omega
        have h2ge : 18 ≤ j₂.1 := by omega
        have h2a : ¬(j₂.1 < 16) := by omega
        have h2b : ¬(j₂.1 = 16) := by omega
        have h2c : ¬(j₂.1 = 17) := by omega
        simp only [shBox, if_neg h1, if_neg h1a, if_neg h1b, Set.mem_prod, Set.mem_Ico] at hz₁
        simp only [shBox, if_neg h2a, if_neg h2b, if_neg h2c, Set.mem_prod, Set.mem_Ico] at hz₂
        have hle : (((j₁.1 - 18 + 1 : ℕ) : ℝ)) ≤ ((j₂.1 - 18 : ℕ) : ℝ) := by
          exact_mod_cast (show j₁.1 - 18 + 1 ≤ j₂.1 - 18 by omega)
        exact ⟨by nlinarith, by nlinarith⟩

lemma shBox_16_17_incomp {k : ℕ} (_hk : 0 < k) (B : Fin k × Fin k) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ shBox k B ⟨16, by omega⟩) (hz₂ : z₂ ∈ shBox k B ⟨17, by omega⟩) :
    z₁.1 < z₂.1 ∧ z₂.2 < z₁.2 := by
  simp only [shBox, show ¬(16 < 16) by omega, ↓reduceIte, show ¬(17 < 16) by omega,
    show ¬(17 = 16) by omega, subMidTL, subMidBR, Set.mem_prod, Set.mem_Ico] at hz₁ hz₂
  exact ⟨by linarith, by linarith⟩

lemma u2_shBox_ge {k : ℕ} (hk : 0 < k) (B : Fin k × Fin k) (j : Fin 34) :
    (1 / (48 * (k : ℝ))) ^ 2 ≤ (u2 (shBox k B j)).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set x0 : ℝ := (B.1.1 : ℝ) / (k : ℝ)
  set y0 : ℝ := (B.2.1 : ℝ) / (k : ℝ)
  set h : ℝ := 1 / (k : ℝ)
  have hh_pos : 0 < h := by positivity
  have hx0_nn : 0 ≤ x0 := by positivity
  have hy0_nn : 0 ≤ y0 := by positivity
  have hx1_le : x0 + h ≤ 1 := by
    have : ((B.1.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast B.1.2
    have heq : x0 + h = ((B.1.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [x0, h]; push_cast; field_simp [hk_pos.ne']
    rw [heq]; exact (div_le_one hk_pos).mpr this
  have hy1_le : y0 + h ≤ 1 := by
    have : ((B.2.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast B.2.2
    have heq : y0 + h = ((B.2.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [y0, h]; push_cast; field_simp [hk_pos.ne']
    rw [heq]; exact (div_le_one hk_pos).mpr this
  have h48 : h / 48 = 1 / (48 * (k : ℝ)) := by dsimp only [h]; ring
  by_cases h1 : j.1 < 16
  · have hdef : shBox k B j =
        Set.Ico (x0 + (j.1 : ℝ) * h / 48) (x0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) ×ˢ
        Set.Ico (y0 + (j.1 : ℝ) * h / 48) (y0 + ((j.1 + 1 : ℕ) : ℝ) * h / 48) := by
      simp [shBox, if_pos h1, x0, y0, h]
    rw [hdef]
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 + 1 ≤ 16 by omega)
    have hdiff : ((j.1 + 1 : ℕ) : ℝ) - (j.1 : ℝ) = 1 := by push_cast; ring
    rw [u2_Ico_prod_Ico (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
        (by nlinarith) (by push_cast; nlinarith) (by nlinarith),
      ENNReal.toReal_ofReal (by push_cast; nlinarith)]
    apply le_of_eq
    rw [← h48]
    push_cast; ring
  · by_cases h2 : j.1 = 16
    · have hdef : shBox k B j =
          Set.Ico (x0 + h / 3) (x0 + h / 2) ×ˢ Set.Ico (y0 + h / 2) (y0 + 2 * h / 3) := by
        simp [shBox, if_neg h1, if_pos h2, subMidTL, x0, y0, h]
      rw [hdef, u2_Ico_prod_Ico (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith),
        ENNReal.toReal_ofReal (by nlinarith)]
      rw [← h48]; nlinarith
    · by_cases h3 : j.1 = 17
      · have hdef : shBox k B j =
            Set.Ico (x0 + h / 2) (x0 + 2 * h / 3) ×ˢ Set.Ico (y0 + h / 3) (y0 + h / 2) := by
          simp [shBox, if_neg h1, if_neg h2, if_pos h3, subMidBR, x0, y0, h]
        rw [hdef, u2_Ico_prod_Ico (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith),
          ENNReal.toReal_ofReal (by nlinarith)]
        rw [← h48]; nlinarith
      · set r : ℕ := j.1 - 18
        have hdef : shBox k B j =
            Set.Ico (x0 + 2 * h / 3 + (r : ℝ) * h / 48) (x0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) ×ˢ
            Set.Ico (y0 + 2 * h / 3 + (r : ℝ) * h / 48) (y0 + 2 * h / 3 + ((r + 1 : ℕ) : ℝ) * h / 48) := by
          simp [shBox, if_neg h1, if_neg h2, if_neg h3, x0, y0, h, r]
        rw [hdef]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show j.1 - 18 + 1 ≤ 16 by omega)
        rw [u2_Ico_prod_Ico (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
            (by nlinarith) (by push_cast; nlinarith) (by nlinarith),
          ENNReal.toReal_ofReal (by push_cast; nlinarith)]
        apply le_of_eq
        rw [← h48]
        push_cast; ring

lemma μ34_superHighwayTuple_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n)
    (B : Fin (kFine (n - 34)) × Fin (kFine (n - 34))) :
    (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34 ≤
      (μ 34).real (SuperHighwayTuple (kFine (n - 34)) B) := by
  obtain ⟨_, hk0_ge1, _, hk0_ub, _, _, _, _⟩ := param_bounds (n - 34) (by omega)
  have hk_pos : 0 < kFine (n - 34) := by dsimp only [kFine]; omega
  have hk_ub : (kFine (n - 34) : ℝ) ≤ 2 * (C0 : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt ((n - 34 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n 34))
    have h2 : (kFine (n - 34) : ℝ) = 2 * (k0 (n - 34) : ℝ) := by dsimp only [kFine]; push_cast; ring
    have hC0 : (0 : ℝ) ≤ (C0 : ℝ) := Nat.cast_nonneg _
    rw [h2]
    nlinarith
  have hsingle : 1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ)) ≤ (1 / (48 * (kFine (n - 34) : ℝ))) ^ 2 := by
    have hden : 48 * (kFine (n - 34) : ℝ) ≤ 96 * (C0 : ℝ) * Real.sqrt (n : ℝ) := by linarith
    have h48_pos : (0 : ℝ) < 48 * (kFine (n - 34) : ℝ) := by
      have : (0 : ℝ) < (kFine (n - 34) : ℝ) := by exact_mod_cast hk_pos
      positivity
    have hsq : (48 * (kFine (n - 34) : ℝ)) ^ 2 ≤ (96 * (C0 : ℝ)) ^ 2 * (n : ℝ) := by
      have h1 := pow_le_pow_left₀ h48_pos.le hden 2
      have hsr : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hrew : (96 * (C0 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 =
          (96 * (C0 : ℝ)) ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
      rwa [hrew, hsr] at h1
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hsq
  rw [Measure.real, SuperHighwayTuple, μ, Measure.pi_pi, ENNReal.toReal_prod]
  calc (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34
      = ∏ _j : Fin 34, (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin 34, (u2 (shBox (kFine (n - 34)) B j)).toReal :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
          le_trans hsingle (u2_shBox_ge hk_pos B j)

/-- Fine cell `B` contains exactly 34 points of `P` arranged as a super-highway diamond. -/
def HasSuperHighway {n : ℕ} (k : ℕ) (B : Fin k × Fin k) (P : Fin n → ℝ × ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = 34 ∧
    (∀ i : Fin n, P i ∈ gridCell k B.1.1 B.2.1 ↔ i ∈ S) ∧
    ∃ e : Fin 34 ≃ S, (fun j => P (e j).1) ∈ SuperHighwayTuple k B

/-- Fine cell `B` is counted for `P` if it contains a super-highway diamond AND every LIS of `P`
intersects both `subBL k B` and `subTR k B`. -/
def CountedCell {n : ℕ} (k : ℕ) (B : Fin k × Fin k) (P : Fin n → ℝ × ℝ) : Prop :=
  HasSuperHighway k B P ∧
    ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
      (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)

lemma measurableSet_countedCell {n : ℕ} (k : ℕ) (B : Fin k × Fin k) :
    MeasurableSet {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
  have hSH : MeasurableSet {P : Fin n → ℝ × ℝ | HasSuperHighway k B P} := by
    have heq : {P : Fin n → ℝ × ℝ | HasSuperHighway k B P} =
        ⋃ S : Finset (Fin n), ⋃ (_ : S.card = 34),
          (⋂ i : Fin n,
            if i ∈ S then (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' gridCell k B.1.1 B.2.1
            else ((fun P : Fin n → ℝ × ℝ => P i) ⁻¹' gridCell k B.1.1 B.2.1)ᶜ) ∩
          (⋃ e : Fin 34 ≃ S,
            ⋂ j : Fin 34, (fun P : Fin n → ℝ × ℝ => P (e j).1) ⁻¹' shBox k B j) := by
      ext P
      simp only [Set.mem_ofPred_eq, HasSuperHighway, SuperHighwayTuple, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_pi, Set.mem_univ, true_implies, exists_prop]
      refine exists_congr fun S => and_congr_right fun _ => and_congr ?_ (by simp)
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [heq]
    refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => ?_
    refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iUnion fun e =>
      MeasurableSet.iInter fun j => (measurable_pi_apply (e j).1) (measurableSet_shBox k B j))
    split_ifs
    · exact (measurable_pi_apply i) (measurableSet_gridCell _ _ _)
    · exact ((measurable_pi_apply i) (measurableSet_gridCell _ _ _)).compl
  have hHit : MeasurableSet {P : Fin n → ℝ × ℝ |
      ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
        (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)} := by
    have heq : {P : Fin n → ℝ × ℝ |
        ∀ J : Finset (Fin n), IsIncrPts P J → J.card = lisPts P →
          (∃ i ∈ J, P i ∈ subBL k B) ∧ (∃ i ∈ J, P i ∈ subTR k B)} =
        ⋂ J : Finset (Fin n),
          ({P : Fin n → ℝ × ℝ | IsIncrPts P J}ᶜ ∪ {P | lisPts P = J.card}ᶜ ∪
            ((⋃ i ∈ J, (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' subBL k B) ∩
             (⋃ i ∈ J, (fun P : Fin n → ℝ × ℝ => P i) ⁻¹' subTR k B))) := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine forall_congr' fun J => ?_
      constructor
      · intro h
        by_cases h1 : IsIncrPts P J
        · by_cases h2 : lisPts P = J.card
          · exact Or.inr (h h1 h2.symm)
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
      · rintro ((h1 | h2) | h3) hinc hcard
        · exact (h1 hinc).elim
        · exact (h2 hcard.symm).elim
        · exact h3
    rw [heq]
    refine MeasurableSet.iInter fun J => ?_
    refine ((measurableSet_isIncrPts J).compl.union
      (((measurable_lisPts n) (MeasurableSet.singleton J.card)).compl)).union ?_
    exact (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ =>
      (measurable_pi_apply i) (measurableSet_subBL k B)).inter
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ =>
        (measurable_pi_apply i) (measurableSet_subTR k B))
  exact hSH.inter hHit

open Classical in
/-- Number of counted super-highway fine cells in `P`. -/
noncomputable def K_cnt (n : ℕ) (P : Fin n → ℝ × ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin (kFine (n - 34)) × Fin (kFine (n - 34)))).filter
    (fun B => CountedCell (kFine (n - 34)) B P)).card

/-- Deterministic exponential multiplicity lower bound: `2 ^ K_cnt n P ≤ numLISPts P`. -/
lemma two_pow_K_cnt_le_numLISPts (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) (P : Fin n → ℝ × ℝ) :
    2 ^ K_cnt n P ≤ numLISPts P := by
  classical
  obtain ⟨_, hk0_ge1, _, _, _, _, _, _⟩ := param_bounds (n - 34) (by omega)
  set k := kFine (n - 34)
  have hk_pos : 0 < k := by dsimp only [k, kFine]; omega
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let counted : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k × Fin k)).filter (fun B => CountedCell k B P)
  have hK_eq : K_cnt n P = counted.card := by
    dsimp only [K_cnt, counted]
  rw [hK_eq]
  -- Fix one longest increasing subsequence `J₀` of `P`.
  obtain ⟨J₀, hJ0_inc, hJ0_card⟩ := exists_lisPts_finset P
  -- For each `B ∈ counted`, extract the active middle point `c_in B ∈ J₀` and its partner `c_out B ∉ J₀`.
  have hcell_data : ∀ B ∈ counted,
      ∃ (c_in c_out : Fin n),
        c_in ∈ J₀ ∧ c_out ∉ J₀ ∧
        P c_in ∈ gridCell k B.1.1 B.2.1 ∧ P c_out ∈ gridCell k B.1.1 B.2.1 ∧
        (∀ w ∈ J₀, w ≠ c_in →
          ((P w).1 < (P c_out).1 ∧ (P w).2 < (P c_out).2) ∨
          ((P c_out).1 < (P w).1 ∧ (P c_out).2 < (P w).2)) := by
    intro B hB
    rcases (Finset.mem_filter.mp hB).2 with ⟨⟨S, hScard, hSiff, e, he⟩, hHit⟩
    have hHit0 := hHit J₀ hJ0_inc hJ0_card
    obtain ⟨u, huJ, huBL⟩ := hHit0.1
    obtain ⟨v, hvJ, hvTR⟩ := hHit0.2
    let a : Fin n := (e ⟨16, by omega⟩).1
    let b : Fin n := (e ⟨17, by omega⟩).1
    have ha_sh : P a ∈ shBox k B ⟨16, by omega⟩ := he ⟨16, by omega⟩ (Set.mem_univ _)
    have hb_sh : P b ∈ shBox k B ⟨17, by omega⟩ := he ⟨17, by omega⟩ (Set.mem_univ _)
    have ha_cell : P a ∈ gridCell k B.1.1 B.2.1 := shBox_subset_gridCell hk_pos B _ ha_sh
    have hb_cell : P b ∈ gridCell k B.1.1 B.2.1 := shBox_subset_gridCell hk_pos B _ hb_sh
    have hcomp : ∀ w ∈ J₀, w ≠ a → w ≠ b →
        (((P w).1 < (P a).1 ∧ (P w).2 < (P a).2) ∧ ((P w).1 < (P b).1 ∧ (P w).2 < (P b).2)) ∨
        (((P a).1 < (P w).1 ∧ (P a).2 < (P w).2) ∧ ((P b).1 < (P w).1 ∧ (P b).2 < (P w).2)) := by
      intro w hwJ hwa hwb
      have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have ha_mid : P a ∈ subMidTL k B := by
        simpa [shBox, show ¬(16 < 16) by omega] using ha_sh
      have hb_mid : P b ∈ subMidBR k B := by
        simpa [shBox, show ¬(17 < 16) by omega, show ¬(17 = 16) by omega] using hb_sh
      simp only [subBL, Set.mem_prod, Set.mem_Ico] at huBL
      simp only [subTR, Set.mem_prod, Set.mem_Ico] at hvTR
      simp only [subMidTL, Set.mem_prod, Set.mem_Ico] at ha_mid
      simp only [subMidBR, Set.mem_prod, Set.mem_Ico] at hb_mid
      by_cases hwu : w = u
      · subst hwu; left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · by_cases hwv : w = v
        · subst hwv; right; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · rcases hJ0_inc w hwJ u huJ hwu with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
          · left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          · rcases hJ0_inc w hwJ v hvJ hwv with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
            · -- `P u < P w < P v`, so `P w ∈ gridCell k B.1.1 B.2.1`, hence `w ∈ S`!
              have hw_cell : P w ∈ gridCell k B.1.1 B.2.1 := by
                rw [gridCell_eq_Ico_add hk_pos B]
                exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              have hwS : w ∈ S := (hSiff w).mp hw_cell
              let j : Fin 34 := e.symm ⟨w, hwS⟩
              have hjw : (e j).1 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwS⟩)
              have hw_sh : P w ∈ shBox k B j := by
                have htmp := he j (Set.mem_univ _)
                dsimp only at htmp
                rwa [hjw] at htmp
              have hj16 : j.1 ≠ 16 := fun h => hwa (by
                rw [← hjw]; dsimp only [a]; congr 1; congr 1; exact Fin.ext h)
              have hj17 : j.1 ≠ 17 := fun h => hwb (by
                rw [← hjw]; dsimp only [b]; congr 1; congr 1; exact Fin.ext h)
              by_cases hj_lo : j.1 < 16
              · left
                exact ⟨shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hw_sh ha_sh,
                  shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hw_sh hb_sh⟩
              · right
                exact ⟨shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) ha_sh hw_sh,
                  shBox_lt_of_lt hk_pos B (Fin.lt_def.mpr (by dsimp only; omega))
                    (fun h => by dsimp only at h; omega) hb_sh hw_sh⟩
            · right; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hnot_both : ¬(a ∈ J₀ ∧ b ∈ J₀) := by
      rintro ⟨haJ, hbJ⟩
      have hab_incomp := shBox_16_17_incomp hk_pos B ha_sh hb_sh
      have hab_ne : a ≠ b := fun h => by rw [h] at hab_incomp; linarith
      rcases hJ0_inc a haJ b hbJ hab_ne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
    have hex_one : a ∈ J₀ ∨ b ∈ J₀ := by
      by_contra hnone
      push Not at hnone
      have hins_inc : IsIncrPts P (insert a J₀) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxJ
        · rcases Finset.mem_insert.mp hy with rfl | hyJ
          · exact (hxy rfl).elim
          · have hyb : y ≠ b := fun h => hnone.2 (h ▸ hyJ)
            rcases hcomp y hyJ hxy.symm hyb with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
        · rcases Finset.mem_insert.mp hy with rfl | hyJ
          · have hxb : x ≠ b := fun h => hnone.2 (h ▸ hxJ)
            rcases hcomp x hxJ hxy hxb with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
          · exact hJ0_inc x hxJ y hyJ hxy
      have hcard_le : (insert a J₀).card ≤ lisPts P :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_inc⟩)
      rw [Finset.card_insert_of_notMem hnone.1, hJ0_card] at hcard_le
      omega
    by_cases haJ : a ∈ J₀
    · have hbJ : b ∉ J₀ := fun h => hnot_both ⟨haJ, h⟩
      refine ⟨a, b, haJ, hbJ, ha_cell, hb_cell, fun w hwJ hwa => ?_⟩
      have hwb : w ≠ b := fun h => hbJ (h ▸ hwJ)
      rcases hcomp w hwJ hwa hwb with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · have hbJ : b ∈ J₀ := hex_one.resolve_left haJ
      refine ⟨b, a, hbJ, haJ, hb_cell, ha_cell, fun w hwJ hwb => ?_⟩
      have hwa : w ≠ a := fun h => haJ (h ▸ hwJ)
      rcases hcomp w hwJ hwa hwb with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
  -- Define `c_in B` and `c_out B` via choice on `counted`.
  let dummy : Fin n := ⟨0, by omega⟩
  let c_in : Fin k × Fin k → Fin n := fun B =>
    if hB : B ∈ counted then (hcell_data B hB).choose else dummy
  let c_out : Fin k × Fin k → Fin n := fun B =>
    if hB : B ∈ counted then (hcell_data B hB).choose_spec.choose else dummy
  have hc_in_J0 : ∀ B ∈ counted, c_in B ∈ J₀ := fun B hB => by
    simp only [c_in, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.1
  have hc_out_notJ0 : ∀ B ∈ counted, c_out B ∉ J₀ := fun B hB => by
    simp only [c_out, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.1
  have hc_in_cell : ∀ B ∈ counted, P (c_in B) ∈ gridCell k B.1.1 B.2.1 := fun B hB => by
    simp only [c_in, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.2.1
  have hc_out_cell : ∀ B ∈ counted, P (c_out B) ∈ gridCell k B.1.1 B.2.1 := fun B hB => by
    simp only [c_out, dif_pos hB]; exact (hcell_data B hB).choose_spec.choose_spec.2.2.2.1
  have hc_out_comp : ∀ B ∈ counted, ∀ w ∈ J₀, w ≠ c_in B →
      ((P w).1 < (P (c_out B)).1 ∧ (P w).2 < (P (c_out B)).2) ∨
      ((P (c_out B)).1 < (P w).1 ∧ (P (c_out B)).2 < (P w).2) := fun B hB => by
    simp only [c_in, c_out, dif_pos hB]
    exact (hcell_data B hB).choose_spec.choose_spec.2.2.2.2
  have hc_in_inj : Set.InjOn c_in counted := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hpair_ne : (B₁.1.1, B₁.2.1) ≠ (B₂.1.1, B₂.2.1) := fun h =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    have hdisj := disjoint_gridCell hk_pos hpair_ne
    have h1 := hc_in_cell B₁ hB₁
    rw [heq] at h1
    exact Set.disjoint_left.mp hdisj h1 (hc_in_cell B₂ hB₂)
  have hc_out_inj : Set.InjOn c_out counted := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hpair_ne : (B₁.1.1, B₁.2.1) ≠ (B₂.1.1, B₂.2.1) := fun h =>
      hne (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    have hdisj := disjoint_gridCell hk_pos hpair_ne
    have h1 := hc_out_cell B₁ hB₁
    rw [heq] at h1
    exact Set.disjoint_left.mp hdisj h1 (hc_out_cell B₂ hB₂)
  -- Distinct counted cells are strictly ordered in BOTH grid coordinates!
  have hcell_strict : ∀ B₁ ∈ counted, ∀ B₂ ∈ counted, B₁ ≠ B₂ →
      (B₁.1.1 < B₂.1.1 ∧ B₁.2.1 < B₂.2.1) ∨ (B₂.1.1 < B₁.1.1 ∧ B₂.2.1 < B₁.2.1) := by
    intro B₁ hB₁ B₂ hB₂ hne
    have hcin_ne : c_in B₁ ≠ c_in B₂ := fun h => hne (hc_in_inj hB₁ hB₂ h)
    have haux : ∀ A₁ ∈ counted, ∀ A₂ ∈ counted, A₁ ≠ A₂ →
        (P (c_in A₁)).1 < (P (c_in A₂)).1 → (P (c_in A₁)).2 < (P (c_in A₂)).2 →
        A₁.1.1 < A₂.1.1 ∧ A₁.2.1 < A₂.2.1 := by
      intro A₁ hA₁ A₂ hA₂ hAne hltX hltY
      have hc1 := hc_in_cell A₁ hA₁
      have hc2 := hc_in_cell A₂ hA₂
      have hx_le : A₁.1.1 ≤ A₂.1.1 := by
        have h1 : (A₁.1.1 : ℝ) / (k : ℝ) < (((A₂.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          lt_of_le_of_lt hc1.1.1 (lt_trans hltX hc2.1.2)
        have h2 : (A₁.1.1 : ℝ) < ((A₂.1.1 + 1 : ℕ) : ℝ) := (div_lt_div_iff_of_pos_right hk_pos_r).mp h1
        have h3 : A₁.1.1 < A₂.1.1 + 1 := by exact_mod_cast h2
        omega
      have hy_le : A₁.2.1 ≤ A₂.2.1 := by
        have h1 : (A₁.2.1 : ℝ) / (k : ℝ) < (((A₂.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          lt_of_le_of_lt hc1.2.1 (lt_trans hltY hc2.2.2)
        have h2 : (A₁.2.1 : ℝ) < ((A₂.2.1 + 1 : ℕ) : ℝ) := (div_lt_div_iff_of_pos_right hk_pos_r).mp h1
        have h3 : A₁.2.1 < A₂.2.1 + 1 := by exact_mod_cast h2
        omega
      obtain ⟨_, hvTR⟩ := ((Finset.mem_filter.mp hA₁).2.2 J₀ hJ0_inc hJ0_card)
      obtain ⟨v₁, hv1J, hv1TR⟩ := hvTR
      obtain ⟨huBL, _⟩ := ((Finset.mem_filter.mp hA₂).2.2 J₀ hJ0_inc hJ0_card)
      obtain ⟨u₂, hu2J, hu2BL⟩ := huBL
      simp only [subTR, Set.mem_prod, Set.mem_Ico] at hv1TR
      simp only [subBL, Set.mem_prod, Set.mem_Ico] at hu2BL
      have hh_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have hx_lt : A₁.1.1 < A₂.1.1 := by
        rcases eq_or_lt_of_le hx_le with hx_eq | hx_lt
        · exfalso
          have hy_lt : A₁.2.1 < A₂.2.1 := by
            rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
            · exact (hAne (Prod.ext (Fin.ext hx_eq) (Fin.ext hy_eq))).elim
            · exact hy_lt
          have hx_rev : (P u₂).1 < (P v₁).1 := by
            have : (A₂.1.1 : ℝ) / (k : ℝ) = (A₁.1.1 : ℝ) / (k : ℝ) := by rw [hx_eq]
            linarith
          have hy_rev : (P v₁).2 < (P u₂).2 := by
            have hstep : (A₁.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ (A₂.2.1 : ℝ) / (k : ℝ) := by
              have h1 : ((A₁.2.1 + 1 : ℕ) : ℝ) ≤ (A₂.2.1 : ℝ) := by exact_mod_cast hy_lt
              have h2 := div_le_div_of_nonneg_right h1 hk_pos_r.le
              have h3 : (((A₁.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (A₁.2.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
                push_cast; field_simp [hk_pos_r.ne']
              linarith
            linarith
          have huv_ne : u₂ ≠ v₁ := fun h => by rw [h] at hx_rev; linarith
          rcases hJ0_inc u₂ hu2J v₁ hv1J huv_ne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
        · exact hx_lt
      have hy_lt : A₁.2.1 < A₂.2.1 := by
        rcases eq_or_lt_of_le hy_le with hy_eq | hy_lt
        · exfalso
          have hy_rev : (P u₂).2 < (P v₁).2 := by
            have : (A₂.2.1 : ℝ) / (k : ℝ) = (A₁.2.1 : ℝ) / (k : ℝ) := by rw [hy_eq]
            linarith
          have hx_rev : (P v₁).1 < (P u₂).1 := by
            have hstep : (A₁.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) ≤ (A₂.1.1 : ℝ) / (k : ℝ) := by
              have h1 : ((A₁.1.1 + 1 : ℕ) : ℝ) ≤ (A₂.1.1 : ℝ) := by exact_mod_cast hx_lt
              have h2 := div_le_div_of_nonneg_right h1 hk_pos_r.le
              have h3 : (((A₁.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (A₁.1.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by
                push_cast; field_simp [hk_pos_r.ne']
              linarith
            linarith
          have huv_ne : u₂ ≠ v₁ := fun h => by rw [h] at hx_rev; linarith
          rcases hJ0_inc u₂ hu2J v₁ hv1J huv_ne with ⟨hx, _⟩ | ⟨_, hy⟩ <;> linarith
        · exact hy_lt
      exact ⟨hx_lt, hy_lt⟩
    rcases hJ0_inc (c_in B₁) (hc_in_J0 B₁ hB₁) (c_in B₂) (hc_in_J0 B₂ hB₂) hcin_ne with
      ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (haux B₁ hB₁ B₂ hB₂ hne hx hy)
    · exact Or.inr (haux B₂ hB₂ B₁ hB₁ hne.symm hx hy)
  -- Map each subset `T ⊆ counted` to `swapSet T := (J₀ \ T.image c_in) ∪ T.image c_out`.
  let swapSet : Finset (Fin k × Fin k) → Finset (Fin n) := fun T =>
    (J₀ \ T.image c_in) ∪ T.image c_out
  let LIS_set : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncrPts P)).filter (fun s => s.card = lisPts P)
  have hmaps : ∀ T ∈ counted.powerset, swapSet T ∈ LIS_set := by
    intro T hT
    have hTsub : T ⊆ counted := Finset.mem_powerset.mp hT
    have hcard : (swapSet T).card = lisPts P := by
      have hdisj : Disjoint (J₀ \ T.image c_in) (T.image c_out) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨B, hBT, rfl⟩
        exact hc_out_notJ0 B (hTsub hBT) (Finset.mem_sdiff.mp hx1).1
      have hsub_in : T.image c_in ⊆ J₀ := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨B, hBT, rfl⟩
        exact hc_in_J0 B (hTsub hBT)
      have hc1 : (T.image c_in).card = T.card :=
        Finset.card_image_of_injOn (hc_in_inj.mono hTsub)
      have hc2 : (T.image c_out).card = T.card :=
        Finset.card_image_of_injOn (hc_out_inj.mono hTsub)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub_in, hc1, hc2]
      have hTle : T.card ≤ J₀.card := by
        rw [← hc1]; exact Finset.card_le_card hsub_in
      omega
    have hinc : IsIncrPts P (swapSet T) := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hJ0_inc x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1 hxy
      · rcases Finset.mem_image.mp hy2 with ⟨B, hBT, rfl⟩
        have hxJ : x ∈ J₀ := (Finset.mem_sdiff.mp hx1).1
        have hxne : x ≠ c_in B := fun h =>
          (Finset.mem_sdiff.mp hx1).2 (h ▸ Finset.mem_image_of_mem c_in hBT)
        exact hc_out_comp B (hTsub hBT) x hxJ hxne
      · rcases Finset.mem_image.mp hx2 with ⟨B, hBT, rfl⟩
        have hyJ : y ∈ J₀ := (Finset.mem_sdiff.mp hy1).1
        have hyne : y ≠ c_in B := fun h =>
          (Finset.mem_sdiff.mp hy1).2 (h ▸ Finset.mem_image_of_mem c_in hBT)
        exact (hc_out_comp B (hTsub hBT) y hyJ hyne).symm
      · rcases Finset.mem_image.mp hx2 with ⟨B₁, hB1T, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨B₂, hB2T, rfl⟩
        have hBne : B₁ ≠ B₂ := fun h => hxy (congrArg c_out h)
        have hcell1 := hc_out_cell B₁ (hTsub hB1T)
        have hcell2 := hc_out_cell B₂ (hTsub hB2T)
        rcases hcell_strict B₁ (hTsub hB1T) B₂ (hTsub hB2T) hBne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hx_le : (((B₁.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₂.1.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hk_pos_r.le
          have hy_le : (((B₁.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₂.2.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hk_pos_r.le
          exact ⟨lt_of_lt_of_le hcell1.1.2 (le_trans hx_le hcell2.1.1),
            lt_of_lt_of_le hcell1.2.2 (le_trans hy_le hcell2.2.1)⟩
        · right
          have hx_le : (((B₂.1.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₁.1.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h1) hk_pos_r.le
          have hy_le : (((B₂.2.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (B₁.2.1 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h2) hk_pos_r.le
          exact ⟨lt_of_lt_of_le hcell2.1.2 (le_trans hx_le hcell1.1.1),
            lt_of_lt_of_le hcell2.2.2 (le_trans hy_le hcell1.2.1)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, hcard⟩
  have hinj : Set.InjOn swapSet counted.powerset := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hsub1 : T₁ ⊆ counted := Finset.mem_powerset.mp hT₁
    have hsub2 : T₂ ⊆ counted := Finset.mem_powerset.mp hT₂
    have hmem_iff : ∀ T ⊆ counted, ∀ B ∈ counted, c_out B ∈ swapSet T ↔ B ∈ T := by
      intro T hT B hB
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (hc_out_notJ0 B hB (Finset.mem_sdiff.mp h1).1).elim
        · rcases Finset.mem_image.mp h2 with ⟨B', hB'T, hce⟩
          have : B' = B := hc_out_inj (hT hB'T) hB hce
          rwa [← this]
      · intro hBT
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem c_out hBT)
    ext B
    constructor
    · intro hB1
      have hBc := hsub1 hB1
      have h1 : c_out B ∈ swapSet T₁ := (hmem_iff T₁ hsub1 B hBc).mpr hB1
      rw [heq] at h1
      exact (hmem_iff T₂ hsub2 B hBc).mp h1
    · intro hB2
      have hBc := hsub2 hB2
      have h1 : c_out B ∈ swapSet T₂ := (hmem_iff T₂ hsub2 B hBc).mpr hB2
      rw [← heq] at h1
      exact (hmem_iff T₁ hsub1 B hBc).mp h1
  have hle := Finset.card_le_card_of_injOn swapSet hmaps hinj
  simpa [Finset.card_powerset, numLISPts, LIS_set] using hle

/-- Explicit positive constant for the `t = 1` super-highway coupling. -/
noncomputable def p0 : ℝ :=
  1 / ((Nat.factorial 34 : ℝ) * (2 * (96 * (C0 : ℝ)) ^ 2) ^ 34)

lemma p0_pos : 0 < p0 := by
  unfold p0 C0; positivity

lemma choose_34_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) :
    ((n : ℝ) / 2) ^ 34 / (Nat.factorial 34 : ℝ) ≤ (n.choose 34 : ℝ) := by
  have hdesc : ∀ r : ℕ, r ≤ 34 → ((n : ℝ) / 2) ^ r ≤ (n.descFactorial r : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
      have hstep : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
        have h1 : n ≤ 2 * (n - m) := by omega
        have h2 : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hprev := ih (by omega)
      nlinarith [show (0 : ℝ) ≤ ((n : ℝ) / 2) ^ m by positivity]
  have hfac_pos : (0 : ℝ) < (Nat.factorial 34 : ℝ) := by exact_mod_cast Nat.factorial_pos 34
  rw [div_le_iff₀ hfac_pos]
  have heq : (n.choose 34 : ℝ) * (Nat.factorial 34 : ℝ) = (n.descFactorial 34 : ℝ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n 34
    have hcast : ((n.descFactorial 34 : ℕ) : ℝ) = ((Nat.factorial 34 * n.choose 34 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    linarith
  rw [heq]
  exact hdesc 34 (le_refl 34)

/-- `t = 1` coupling lemma: planting a 34-point super-highway diamond into any `EmptyAndBracketed`
fine cell `B` produces a `CountedCell` with probability at least `p0` times the base probability. -/
lemma prob_countedCell_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n)
    (B : Fin (kFine (n - 34)) × Fin (kFine (n - 34))) :
    p0 * (μ (n - 34)).real {P' : Fin (n - 34) → ℝ × ℝ | EmptyAndBracketed (n - 34) B P'} ≤
      (μ n).real {P : Fin n → ℝ × ℝ | CountedCell (kFine (n - 34)) B P} := by
  classical
  let n' := n - 34
  let k := kFine n'
  obtain ⟨_, hk0_ge1, _, _, _, _, _, _⟩ := param_bounds n' (by omega)
  have hk_pos : 0 < k := by dsimp only [k, kFine]; omega
  let Sub34 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 34
  -- For each 34-element subset `S`, build a canonical equivalence `eS : Fin 34 ⊕ Fin n' ≃ Fin n`.
  have hex_equiv : ∀ S ∈ Sub34, ∃ e : Fin 34 ⊕ Fin n' ≃ Fin n,
      (∀ i : Fin 34, e (Sum.inl i) ∈ S) ∧ (∀ j : Fin n', e (Sum.inr j) ∉ S) := by
    intro S hS
    have hScard : S.card = 34 := (Finset.mem_powersetCard.mp hS).2
    have hSccard : Sᶜ.card = n' := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    have hcardS : Fintype.card {x : Fin n // x ∈ S} = 34 := by rw [Fintype.card_coe, hScard]
    have hcardSc : Fintype.card {x : Fin n // x ∈ Sᶜ} = n' := by rw [Fintype.card_coe, hSccard]
    let e1 : Fin 34 ≃ {x : Fin n // x ∈ S} :=
      (Fintype.equivFinOfCardEq hcardS).symm
    let e2 : Fin n' ≃ {x : Fin n // x ∉ S} :=
      (Fintype.equivFinOfCardEq hcardSc).symm.trans
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)
    let e : Fin 34 ⊕ Fin n' ≃ Fin n :=
      (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun x : Fin n => x ∈ S))
    refine ⟨e, fun i => ?_, fun j => ?_⟩
    · exact (e1 i).2
    · exact (e2 j).2
  let eS : ∀ S ∈ Sub34, Fin 34 ⊕ Fin n' ≃ Fin n := fun S hS => (hex_equiv S hS).choose
  have heS_in : ∀ S (hS : S ∈ Sub34) (i : Fin 34), eS S hS (Sum.inl i) ∈ S :=
    fun S hS => (hex_equiv S hS).choose_spec.1
  have heS_out : ∀ S (hS : S ∈ Sub34) (j : Fin n'), eS S hS (Sum.inr j) ∉ S :=
    fun S hS => (hex_equiv S hS).choose_spec.2
  let E (S : Finset (Fin n)) : Set (Fin n → ℝ × ℝ) :=
    if hS : S ∈ Sub34 then
      (fun P : Fin n → ℝ × ℝ =>
        (fun i : Fin 34 => P (eS S hS (Sum.inl i)),
         fun j : Fin n' => P (eS S hS (Sum.inr j)))) ⁻¹'
        (SuperHighwayTuple k B ×ˢ {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'})
    else ∅
  have hE_meas : ∀ S ∈ Sub34, MeasurableSet (E S) := by
    intro S hS
    simp only [E, dif_pos hS]
    exact (measurePreserving_split (eS S hS)).measurable
      ((measurableSet_superHighwayTuple k B).prod (measurableSet_emptyAndBracketed n' B))
  have hE_prob : ∀ S ∈ Sub34,
      (μ n).real (E S) =
        (μ 34).real (SuperHighwayTuple k B) *
        (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} := by
    intro S hS
    simp only [E, dif_pos hS, Measure.real]
    have hmp := measurePreserving_split (eS S hS)
    have hprod_meas := (measurableSet_superHighwayTuple k B).prod (measurableSet_emptyAndBracketed n' B)
    rw [hmp.measure_preimage hprod_meas.nullMeasurableSet, Measure.prod_prod, ENNReal.toReal_mul]
  have hE_exact_S : ∀ S ∈ Sub34, ∀ P ∈ E S,
      ∀ x : Fin n, P x ∈ gridCell k B.1.1 B.2.1 ↔ x ∈ S := by
    intro S hS P hP x
    simp only [E, dif_pos hS, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq] at hP
    rcases hP with ⟨hQ, hP'⟩
    have hx_eq : eS S hS ((eS S hS).symm x) = x := (eS S hS).apply_symm_apply x
    cases hsum : (eS S hS).symm x with
    | inl i =>
      have hx : x = eS S hS (Sum.inl i) := by rw [← hx_eq, hsum]
      rw [hx]
      have hmem_cell : P (eS S hS (Sum.inl i)) ∈ gridCell k B.1.1 B.2.1 :=
        shBox_subset_gridCell hk_pos B i (hQ i (Set.mem_univ _))
      exact ⟨fun _ => heS_in S hS i, fun _ => hmem_cell⟩
    | inr j =>
      have hx : x = eS S hS (Sum.inr j) := by rw [← hx_eq, hsum]
      rw [hx]
      have hnot_cell : P (eS S hS (Sum.inr j)) ∉ gridCell k B.1.1 B.2.1 := hP'.1 j
      exact ⟨fun h => (hnot_cell h).elim, fun h => (heS_out S hS j h).elim⟩
  have hE_disj : Set.PairwiseDisjoint (Sub34 : Set (Finset (Fin n))) E := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro P hP1 hP2
    apply hne
    ext x
    rw [← hE_exact_S S₁ hS₁ P hP1 x, hE_exact_S S₂ hS₂ P hP2 x]
  have hE_sub : ∀ S ∈ Sub34, E S ⊆ {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
    intro S hS P hP
    have hSiff := hE_exact_S S hS P hP
    have hScard : S.card = 34 := (Finset.mem_powersetCard.mp hS).2
    simp only [E, dif_pos hS, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq] at hP
    rcases hP with ⟨hQ, hP'⟩
    let Q : Fin 34 → ℝ × ℝ := fun i => P (eS S hS (Sum.inl i))
    let P' : Fin n' → ℝ × ℝ := fun j => P (eS S hS (Sum.inr j))
    -- 1. `HasSuperHighway k B P`.
    have hHas : HasSuperHighway k B P := by
      let f_in : Fin 34 → S := fun i => ⟨eS S hS (Sum.inl i), heS_in S hS i⟩
      have hf_inj : Function.Injective f_in := fun i₁ i₂ h => by
        have h1 : eS S hS (Sum.inl i₁) = eS S hS (Sum.inl i₂) := congrArg Subtype.val h
        have h2 := (eS S hS).injective h1
        exact Sum.inl.inj h2
      have hf_bij : Function.Bijective f_in := by
        refine ⟨hf_inj, ?_⟩
        have hcard_eq : Fintype.card (Fin 34) = Fintype.card S := by simp [hScard]
        exact (Fintype.bijective_iff_injective_and_card f_in).mpr ⟨hf_inj, hcard_eq⟩ |>.2
      refine ⟨S, hScard, hSiff, Equiv.ofBijective f_in hf_bij, fun j _ => hQ j (Set.mem_univ _)⟩
    -- 2. Lower bound `lisPts P' + 26 ≤ lisPts P` by splicing 33 super-highway points into `I`.
    rcases hP' with ⟨_, I, hI_inc, hI_card, u, huI, v, hvI, hux, huy, hvx, hvy, Jmid, hJmid_card, hJmid⟩
    have hlis_lb : lisPts P' + 26 ≤ lisPts P := by
      let embIn : Fin 34 ↪ Fin n :=
        ⟨fun i => eS S hS (Sum.inl i), fun _ _ h => Sum.inl.inj ((eS S hS).injective h)⟩
      let embOut : Fin n' ↪ Fin n :=
        ⟨fun j => eS S hS (Sum.inr j), fun _ _ h => Sum.inr.inj ((eS S hS).injective h)⟩
      let Iout : Finset (Fin n) := (I \ Jmid).map embOut
      let Ish : Finset (Fin n) := (Finset.univ.erase (⟨17, by omega⟩ : Fin 34)).map embIn
      have hdisj_io : Disjoint Iout Ish := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨j, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨i, _, hi⟩
        have := (eS S hS).injective hi
        cases this
      have hinc_union : IsIncrPts P (Iout ∪ Ish) := by
        intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · rcases Finset.mem_map.mp hx1 with ⟨w₁, hw1, rfl⟩
          rcases Finset.mem_map.mp hy1 with ⟨w₂, hw2, rfl⟩
          have hwne : w₁ ≠ w₂ := fun h => hxy (congrArg embOut h)
          exact hI_inc w₁ (Finset.mem_sdiff.mp hw1).1 w₂ (Finset.mem_sdiff.mp hw2).1 hwne
        · rcases Finset.mem_map.mp hx1 with ⟨w, hw, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨i, _, rfl⟩
          have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
          have hwnJ : w ∉ Jmid := (Finset.mem_sdiff.mp hw).2
          have hi_cell : P (embIn i) ∈ gridCell k B.1.1 B.2.1 :=
            shBox_subset_gridCell hk_pos B i (hQ i (Set.mem_univ _))
          by_cases hwu_le : (P' w).1 ≤ (P' u).1
          · left
            have hwy : (P' w).2 ≤ (P' u).2 := by
              by_cases hwu : w = u
              · rw [hwu]
              · rcases hI_inc w hwI u huI hwu with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_le_of_lt hwu_le (lt_of_lt_of_le hux hi_cell.1.1),
              lt_of_le_of_lt hwy (lt_of_lt_of_le huy hi_cell.2.1)⟩
          · have hvw_le : (P' v).1 ≤ (P' w).1 := by
              by_contra hnot
              exact hwnJ (hJmid w hwI (not_le.mp hwu_le) (not_le.mp hnot))
            right
            have hwy : (P' v).2 ≤ (P' w).2 := by
              by_cases hwv : w = v
              · rw [hwv]
              · rcases hI_inc v hvI w hwI (Ne.symm hwv) with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_lt_of_le hi_cell.1.2 (le_trans hvx hvw_le),
              lt_of_lt_of_le hi_cell.2.2 (le_trans hvy hwy)⟩
        · rcases Finset.mem_map.mp hx2 with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hy1 with ⟨w, hw, rfl⟩
          have hwI : w ∈ I := (Finset.mem_sdiff.mp hw).1
          have hwnJ : w ∉ Jmid := (Finset.mem_sdiff.mp hw).2
          have hi_cell : P (embIn i) ∈ gridCell k B.1.1 B.2.1 :=
            shBox_subset_gridCell hk_pos B i (hQ i (Set.mem_univ _))
          by_cases hwu_le : (P' w).1 ≤ (P' u).1
          · right
            have hwy : (P' w).2 ≤ (P' u).2 := by
              by_cases hwu : w = u
              · rw [hwu]
              · rcases hI_inc w hwI u huI hwu with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_le_of_lt hwu_le (lt_of_lt_of_le hux hi_cell.1.1),
              lt_of_le_of_lt hwy (lt_of_lt_of_le huy hi_cell.2.1)⟩
          · have hvw_le : (P' v).1 ≤ (P' w).1 := by
              by_contra hnot
              exact hwnJ (hJmid w hwI (not_le.mp hwu_le) (not_le.mp hnot))
            left
            have hwy : (P' v).2 ≤ (P' w).2 := by
              by_cases hwv : w = v
              · rw [hwv]
              · rcases hI_inc v hvI w hwI (Ne.symm hwv) with ⟨_, hy⟩ | ⟨hx, _⟩
                · exact hy.le
                · linarith
            exact ⟨lt_of_lt_of_le hi_cell.1.2 (le_trans hvx hvw_le),
              lt_of_lt_of_le hi_cell.2.2 (le_trans hvy hwy)⟩
        · rcases Finset.mem_map.mp hx2 with ⟨i₁, hi1, rfl⟩
          rcases Finset.mem_map.mp hy2 with ⟨i₂, hi2, rfl⟩
          have hi1_ne17 : i₁.1 ≠ 17 := fun h => (Finset.mem_erase.mp hi1).1 (Fin.ext h)
          have hi2_ne17 : i₂.1 ≠ 17 := fun h => (Finset.mem_erase.mp hi2).1 (Fin.ext h)
          have hine : i₁ ≠ i₂ := fun h => hxy (congrArg embIn h)
          rcases lt_or_gt_of_ne hine with hlt | hlt
          · exact Or.inl (shBox_lt_of_lt hk_pos B hlt (fun h => hi2_ne17 h.2)
              (hQ i₁ (Set.mem_univ _)) (hQ i₂ (Set.mem_univ _)))
          · exact Or.inr (shBox_lt_of_lt hk_pos B hlt (fun h => hi1_ne17 h.2)
              (hQ i₂ (Set.mem_univ _)) (hQ i₁ (Set.mem_univ _)))
      have hcard_le : (Iout ∪ Ish).card ≤ lisPts P :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_union⟩)
      have hIsh_card : Ish.card = 33 := by
        rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hIout_card : Iout.card = (I \ Jmid).card := Finset.card_map _
      have hsdiff_lb : I.card ≤ (I \ Jmid).card + Jmid.card := by
        have h1 := Finset.card_sdiff_add_card_inter I Jmid
        have h2 : (I ∩ Jmid).card ≤ Jmid.card := Finset.card_le_card Finset.inter_subset_right
        omega
      rw [Finset.card_union_of_disjoint hdisj_io, hIsh_card, hIout_card] at hcard_le
      change I.card = lisPts P' at hI_card
      omega
    -- 3. Every LIS `J` of `P` hits BOTH `subBL k B` and `subTR k B`.
    refine ⟨hHas, fun J hJ_inc hJ_card => ?_⟩
    have hJout_le : (J \ S).card ≤ lisPts P' := by
      let J' : Finset (Fin n') := (Finset.univ : Finset (Fin n')).filter (fun j => eS S hS (Sum.inr j) ∈ J \ S)
      have hJ'_inc : IsIncrPts P' J' := fun j₁ hj1 j₂ hj2 hjne =>
        hJ_inc (eS S hS (Sum.inr j₁)) (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj1).2).1
          (eS S hS (Sum.inr j₂)) (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj2).2).1
          (fun h => hjne (Sum.inr.inj ((eS S hS).injective h)))
      have hJ'_card_ge : (J \ S).card ≤ J'.card := by
        have hsub_map : J \ S ⊆ J'.image (fun j => eS S hS (Sum.inr j)) := by
          intro x hx
          have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          cases hsum : (eS S hS).symm x with
          | inl i =>
            have hx_eq : x = eS S hS (Sum.inl i) := by rw [← (eS S hS).apply_symm_apply x, hsum]
            exact (hxnotS (hx_eq ▸ heS_in S hS i)).elim
          | inr j =>
            have hx_eq : x = eS S hS (Sum.inr j) := by rw [← (eS S hS).apply_symm_apply x, hsum]
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hx_eq.symm⟩
            rwa [← hx_eq]
        exact le_trans (Finset.card_le_card hsub_map) Finset.card_image_le
      have hJ'_le : J'.card ≤ lisPts P' :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ'_inc⟩)
      exact le_trans hJ'_card_ge hJ'_le
    have hnot1617 : ¬(eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J ∧ eS S hS (Sum.inl ⟨17, by omega⟩) ∈ J) := by
      rintro ⟨h16, h17⟩
      have hinc := shBox_16_17_incomp hk_pos B (hQ ⟨16, by omega⟩ (Set.mem_univ _))
        (hQ ⟨17, by omega⟩ (Set.mem_univ _))
      have hne : eS S hS (Sum.inl ⟨16, by omega⟩) ≠ eS S hS (Sum.inl ⟨17, by omega⟩) := by
        intro h
        have hval := congrArg Fin.val (Sum.inl.inj ((eS S hS).injective h))
        simp at hval
      rcases hJ_inc _ h16 _ h17 hne with ⟨_, hy⟩ | ⟨hx, _⟩ <;> linarith
    have hsplit_J : J.card = (J \ S).card + (J ∩ S).card := (Finset.card_sdiff_add_card_inter J S).symm
    have hJin_sub : ∀ (A : Finset (Fin 34)),
        (∀ i : Fin 34, eS S hS (Sum.inl i) ∈ J ∩ S → i ∈ A) → (J ∩ S).card ≤ A.card := by
      intro A hA
      have hcov : J ∩ S ⊆ A.image (fun i => eS S hS (Sum.inl i)) := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_inter.mp hx).2
        cases hsum : (eS S hS).symm x with
        | inl i =>
          have hx_eq : x = eS S hS (Sum.inl i) := by rw [← (eS S hS).apply_symm_apply x, hsum]
          exact Finset.mem_image.mpr ⟨i, hA i (hx_eq ▸ hx), hx_eq.symm⟩
        | inr j =>
          have hx_eq : x = eS S hS (Sum.inr j) := by rw [← (eS S hS).apply_symm_apply x, hsum]
          exact (heS_out S hS j (hx_eq ▸ hxS)).elim
      exact le_trans (Finset.card_le_card hcov) Finset.card_image_le
    constructor
    · by_contra hnoBL
      push Not at hnoBL
      let A : Finset (Fin 34) :=
        if eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J then
          (Finset.univ : Finset (Fin 34)).filter (fun i => 16 ≤ i.1 ∧ i.1 ≠ 17)
        else
          (Finset.univ : Finset (Fin 34)).filter (fun i => 17 ≤ i.1)
      have hA_card : A.card ≤ 17 := by
        dsimp only [A]
        split_ifs <;> decide
      have hJin_le : (J ∩ S).card ≤ 17 := le_trans (hJin_sub A fun i hi => by
        have hiJ : eS S hS (Sum.inl i) ∈ J := (Finset.mem_inter.mp hi).1
        have hi_ge16 : 16 ≤ i.1 := by
          by_contra hlt
          exact hnoBL _ hiJ (shBox_subset_subBL hk_pos B (not_le.mp hlt) (hQ i (Set.mem_univ _)))
        dsimp only [A]
        split_ifs with h16
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ge16, fun h17 => ?_⟩
          have hi17 : i = ⟨17, by omega⟩ := Fin.ext h17
          exact hnot1617 ⟨h16, hi17 ▸ hiJ⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hi_ne16 : i.1 ≠ 16 := fun h => h16 ((Fin.ext h : i = ⟨16, by omega⟩) ▸ hiJ)
          omega) hA_card
      omega
    · by_contra hnoTR
      push Not at hnoTR
      let A : Finset (Fin 34) :=
        if eS S hS (Sum.inl ⟨16, by omega⟩) ∈ J then
          (Finset.univ : Finset (Fin 34)).filter (fun i => i.1 ≤ 16)
        else
          (Finset.univ : Finset (Fin 34)).filter (fun i => i.1 < 18 ∧ i.1 ≠ 16)
      have hA_card : A.card ≤ 17 := by
        dsimp only [A]
        split_ifs <;> decide
      have hJin_le : (J ∩ S).card ≤ 17 := le_trans (hJin_sub A fun i hi => by
        have hiJ : eS S hS (Sum.inl i) ∈ J := (Finset.mem_inter.mp hi).1
        have hi_lt18 : i.1 < 18 := by
          by_contra hge
          exact hnoTR _ hiJ (shBox_subset_subTR hk_pos B (not_lt.mp hge) (hQ i (Set.mem_univ _)))
        dsimp only [A]
        split_ifs with h16
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hi_ne17 : i.1 ≠ 17 := fun h => hnot1617 ⟨h16, (Fin.ext h : i = ⟨17, by omega⟩) ▸ hiJ⟩
          omega
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt18, fun h => ?_⟩
          exact h16 ((Fin.ext h : i = ⟨16, by omega⟩) ▸ hiJ)) hA_card
      omega
  -- Sum over all `S ∈ Sub34` using disjointness and `choose_34_ge`.
  have hunion_sub : (⋃ S ∈ Sub34, E S) ⊆ {P : Fin n → ℝ × ℝ | CountedCell k B P} :=
    Set.iUnion₂_subset hE_sub
  have hsum_eq : (μ n).real (⋃ S ∈ Sub34, E S) = ∑ S ∈ Sub34, (μ n).real (E S) := by
    rw [Measure.real, measure_biUnion_finset hE_disj hE_meas,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  have hprod_lb : p0 ≤ (n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B) := by
    have hch := choose_34_ge n hn
    have h34 := μ34_superHighwayTuple_ge n hn B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC0_pos : (0 : ℝ) < (C0 : ℝ) := by unfold C0; positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial 34 : ℝ) := by exact_mod_cast Nat.factorial_pos 34
    calc p0
        = (((n : ℝ) / 2) ^ 34 / (Nat.factorial 34 : ℝ)) *
            (1 / ((96 * (C0 : ℝ)) ^ 2 * (n : ℝ))) ^ 34 := by
          unfold p0
          field_simp [hn_pos.ne', hC0_pos.ne', hfac_pos.ne']
      _ ≤ (n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B) :=
          mul_le_mul hch h34 (by positivity) (by positivity)
  calc p0 * (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}
      ≤ ((n.choose 34 : ℝ) * (μ 34).real (SuperHighwayTuple k B)) *
          (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'} :=
        mul_le_mul_of_nonneg_right hprod_lb ENNReal.toReal_nonneg
    _ = (Sub34.card : ℝ) * ((μ 34).real (SuperHighwayTuple k B) *
          (μ n').real {P' : Fin n' → ℝ × ℝ | EmptyAndBracketed n' B P'}) := by
        have hSub_card : Sub34.card = n.choose 34 := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hSub_card]; ring
    _ = ∑ S ∈ Sub34, (μ n).real (E S) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun S hS => (hE_prob S hS).symm
    _ = (μ n).real (⋃ S ∈ Sub34, E S) := hsum_eq.symm
    _ ≤ (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} := measureReal_mono hunion_sub

/-- Expected number of counted super-highway cells grows at least linearly in `√n`. -/
lemma integral_K_cnt_ge (n : ℕ) (hn : 10 ^ 6 + 34 ≤ n) :
    (p0 / 6400) * Real.sqrt (n : ℝ) ≤ ∫ P, (K_cnt n P : ℝ) ∂(μ n) := by
  classical
  set n' := n - 34
  set k := kFine n'
  have hint_ind : ∀ B : Fin k × Fin k,
      Integrable (Set.indicator {P : Fin n → ℝ × ℝ | CountedCell k B P} (fun _ => (1 : ℝ))) (μ n) :=
    fun B => (integrable_const (1 : ℝ)).indicator (measurableSet_countedCell k B)
  have hK_eq_sum : (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) =
      fun P => ∑ B : Fin k × Fin k,
        Set.indicator {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P := by
    funext P
    have hterm : ∀ B : Fin k × Fin k,
        Set.indicator {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P =
          if CountedCell k B P then 1 else 0 := fun B => by
      by_cases h : CountedCell k B P
      · rw [Set.indicator_of_mem (show P ∈ {Q | CountedCell k B Q} from h), if_pos h]
      · rw [Set.indicator_of_notMem (show P ∉ {Q | CountedCell k B Q} from h), if_neg h]
    simp_rw [hterm, Finset.sum_boole]
    rfl
  rw [hK_eq_sum, integral_finsetSum _ (fun B _ => hint_ind B)]
  have hsum_real : (∑ B : Fin k × Fin k,
      ∫ P, Set.indicator {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P ∂(μ n)) =
      ∑ B : Fin k × Fin k, (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} := by
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_indicator_const (1 : ℝ) (measurableSet_countedCell k B), smul_eq_mul, mul_one]
  rw [hsum_real]
  obtain ⟨_, _, _, _, _, hd0_lb, _, _⟩ := param_bounds n' (by omega)
  have hsqrt_half : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (n' : ℝ) := by
    have h1 : (n : ℝ) / 4 ≤ (n' : ℝ) := by
      have : n ≤ 4 * n' := by omega
      have hcast : (n : ℝ) ≤ 4 * (n' : ℝ) := by exact_mod_cast this
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    have hrew : Real.sqrt ((n : ℝ) / 4) = Real.sqrt (n : ℝ) / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [hrew] at h2
  have hd0_sqrt : Real.sqrt (n : ℝ) / 320 ≤ (d0 n' : ℝ) := by linarith
  have hsum_eb := sum_prob_emptyAndBracketed_ge n' (by omega)
  calc (p0 / 6400) * Real.sqrt (n : ℝ)
      = p0 * ((Real.sqrt (n : ℝ) / 320) / 20) := by ring
    _ ≤ p0 * ((d0 n' : ℝ) / 20) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd0_sqrt (by norm_num)) p0_pos.le
    _ ≤ p0 * ∑ B : Fin k × Fin k, (μ n').real {P' | EmptyAndBracketed n' B P'} :=
        mul_le_mul_of_nonneg_left hsum_eb p0_pos.le
    _ = ∑ B : Fin k × Fin k, p0 * (μ n').real {P' | EmptyAndBracketed n' B P'} :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ B : Fin k × Fin k, (μ n).real {P : Fin n → ℝ × ℝ | CountedCell k B P} :=
        Finset.sum_le_sum fun B _ => prob_countedCell_ge n hn B

/-! ## Section 6: Jensen's Inequality for `exp` & Main Theorem -/

/-- Direct 5-line Jensen inequality for `Real.exp` on the probability measure `μ n`. -/
lemma jensen_exp_integral {n : ℕ} (g : (Fin n → ℝ × ℝ) → ℝ)
    (hg : Integrable g (μ n)) (hexp : Integrable (fun P => Real.exp (g P)) (μ n)) :
    Real.exp (∫ P, g P ∂(μ n)) ≤ ∫ P, Real.exp (g P) ∂(μ n) := by
  set a : ℝ := ∫ P, g P ∂(μ n)
  have hlin_int : Integrable (fun P => Real.exp a * (g P - a + 1)) (μ n) :=
    ((hg.sub (integrable_const a)).add (integrable_const 1)).const_mul (Real.exp a)
  have hpt : ∀ P, Real.exp a * (g P - a + 1) ≤ Real.exp (g P) := fun P => by
    have h1 : (g P - a) + 1 ≤ Real.exp (g P - a) := Real.add_one_le_exp (g P - a)
    have h2 : Real.exp a * Real.exp (g P - a) = Real.exp (g P) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
  have hint_lhs : (∫ P, Real.exp a * (g P - a + 1) ∂(μ n)) = Real.exp a := by
    have hsub_int : Integrable (fun P => g P - a) (μ n) := hg.sub (integrable_const a)
    rw [integral_const_mul, integral_add hsub_int (integrable_const (1 : ℝ)),
      integral_sub hg (integrable_const a), integral_const, integral_const]
    simp [Measure.real, measure_univ, a]
  rw [← hint_lhs]
  exact integral_mono hlin_int hexp hpt

lemma solution_main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (c * Real.sqrt n) ≤ EM n := by
  classical
  refine ⟨Real.log 2 * (p0 / 6400), ?_, 10 ^ 6 + 34, fun n hn => ?_⟩
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hp0 := p0_pos
    positivity
  · set k := kFine (n - 34)
    have hK_meas : Measurable (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) := by
      have hK_eq_sum : (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) =
          fun P => ∑ B : Fin k × Fin k,
            Set.indicator {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P := by
        funext P
        have hterm : ∀ B : Fin k × Fin k,
            Set.indicator {Q : Fin n → ℝ × ℝ | CountedCell k B Q} (fun _ => (1 : ℝ)) P =
              if CountedCell k B P then 1 else 0 := fun B => by
          by_cases h : CountedCell k B P
          · rw [Set.indicator_of_mem (show P ∈ {Q | CountedCell k B Q} from h), if_pos h]
          · rw [Set.indicator_of_notMem (show P ∉ {Q | CountedCell k B Q} from h), if_neg h]
        simp_rw [hterm, Finset.sum_boole]
        rfl
      rw [hK_eq_sum]
      exact Finset.measurable_sum _ fun B _ =>
        measurable_const.indicator (measurableSet_countedCell k B)
    have hK_le : ∀ P : Fin n → ℝ × ℝ, (K_cnt n P : ℝ) ≤ ((k * k : ℕ) : ℝ) := fun P => by
      have h1 : K_cnt n P ≤ k * k := by
        calc K_cnt n P ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp [Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast h1
    have hK_int : Integrable (fun P : Fin n → ℝ × ℝ => (K_cnt n P : ℝ)) (μ n) :=
      Integrable.of_bound hK_meas.aestronglyMeasurable ((k * k : ℕ) : ℝ)
        (Filter.Eventually.of_forall fun P => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact hK_le P)
    let g : (Fin n → ℝ × ℝ) → ℝ := fun P => Real.log 2 * (K_cnt n P : ℝ)
    have hg_int : Integrable g (μ n) := hK_int.const_mul (Real.log 2)
    have hexp_eq : ∀ P : Fin n → ℝ × ℝ, Real.exp (g P) = (2 : ℝ) ^ (K_cnt n P) := fun P => by
      dsimp only [g]
      rw [Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hexp_int : Integrable (fun P : Fin n → ℝ × ℝ => Real.exp (g P)) (μ n) := by
      have hm : Measurable (fun P : Fin n → ℝ × ℝ => Real.exp (g P)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hK_meas)
      refine Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ (k * k))
        (Filter.Eventually.of_forall fun P => ?_)
      rw [hexp_eq P, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : K_cnt n P ≤ k * k := by
        calc K_cnt n P ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp [Fintype.card_prod, Fintype.card_fin]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    have hnum_int : Integrable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) (μ n) := by
      have hmeas : Measurable (fun P : Fin n → ℝ × ℝ => (numLISPts P : ℝ)) :=
        (continuous_of_discreteTopology (α := ℕ) : Continuous (Nat.cast : ℕ → ℝ)).measurable.comp
          (measurable_numLISPts n)
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 ^ n : ℕ) : ℝ)
        (Filter.Eventually.of_forall fun P => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : numLISPts P ≤ 2 ^ n := by
        calc numLISPts P
            ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
              Finset.card_le_univ _
          _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      exact_mod_cast hle
    have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hmean_lb : Real.log 2 * (p0 / 6400) * Real.sqrt (n : ℝ) ≤ ∫ P, g P ∂(μ n) := by
      dsimp only [g]
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_K_cnt_ge n hn) hlog2_nn
    have hpt_le : ∀ P : Fin n → ℝ × ℝ, Real.exp (g P) ≤ (numLISPts P : ℝ) := fun P => by
      rw [hexp_eq P]
      exact_mod_cast two_pow_K_cnt_le_numLISPts n hn P
    calc Real.exp (Real.log 2 * (p0 / 6400) * Real.sqrt (n : ℝ))
        ≤ Real.exp (∫ P, g P ∂(μ n)) := Real.exp_le_exp.mpr hmean_lb
      _ ≤ ∫ P, Real.exp (g P) ∂(μ n) := jensen_exp_integral g hg_int hexp_int
      _ ≤ ∫ P, (numLISPts P : ℝ) ∂(μ n) := integral_mono hexp_int hnum_int hpt_le
      _ = EM n := integral_numLISPts_eq_EM n

end OMA.P_mo_510595

theorem OMA.solution : type_of% @OMA.S_mo_510595.main :=
  OMA.P_mo_510595.solution_main
