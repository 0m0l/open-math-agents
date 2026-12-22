import OMAStatements.S_mo_67477

namespace OMA.S_mo_67477

open Filter Set Function Dynamics ExpGrowth
open scoped ENNReal Uniformity
noncomputable section

variable {n : ℕ}

private theorem denominator_pos (n : ℕ) : 0 < ((n + 2 : ℕ) : ℝ) := by positivity

private theorem avg_add (f g : State n → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

private theorem avg_sub (f g : State n → ℝ) :
    average (fun i => f i - g i) = average f - average g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

private theorem avg_mul (b : ℝ) (f : State n → ℝ) :
    average (fun i => b * f i) = b * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem avg_const (b : ℝ) : average (fun _ : State n => b) = b := by
  have h := (denominator_pos n).ne'
  unfold average
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ h]

private theorem avg_nonneg (f : State n → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (denominator_pos n).le

private theorem apply_evolve (c t : ℝ) (f : State n → ℝ) (i : State n) :
    evolve c t f i = average f + Real.exp (-c * t) * (f i - average f) := by
  classical
  unfold evolve transition
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, ← Finset.mul_sum]
  unfold average
  ring

private theorem transition_symm (c t : ℝ) (i j : State n) :
    transition c t i j = transition c t j i := by simp [transition, eq_comm]

private theorem transition_nn (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) (i j : State n) :
    0 ≤ transition c t i j := by
  have he : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc ht])
  have hp : 0 ≤ (if i = j then Real.exp (-c * t) else 0) := by split <;> positivity
  exact add_nonneg hp (div_nonneg (sub_nonneg.mpr he) (denominator_pos n).le)

private theorem row_total (c t : ℝ) (i : State n) : (∑ j, transition c t i j) = 1 := by
  have h := apply_evolve c t (fun _ : State n => 1) i
  simpa [evolve, avg_const] using h

private theorem transition_pos (c : ℝ) (hc : 0 < c) (i j : State n) :
    0 < transition c 1 i j := by
  have he : Real.exp (-c * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 ≤ (if i = j then Real.exp (-c * 1) else 0) := by split <;> positivity
  exact add_pos_of_nonneg_of_pos hp (div_pos (sub_pos.mpr he) (denominator_pos n))

private theorem average_evolve (c t : ℝ) (f : State n → ℝ) :
    average (evolve c t f) = average f := by
  rw [show evolve c t f = (fun i => average f + Real.exp (-c * t) * (f i - average f))
    from funext (apply_evolve c t f)]
  rw [avg_add, avg_const, avg_mul, avg_sub, avg_const, sub_self, mul_zero, add_zero]

private theorem evolve_zero (c : ℝ) (f : State n → ℝ) : evolve c 0 f = f := by
  ext i
  simp only [apply_evolve, mul_zero, Real.exp_zero, one_mul]
  ring

private theorem evolve_add (c t u : ℝ) (f : State n → ℝ) :
    evolve c (t + u) f = evolve c t (evolve c u f) := by
  ext i
  rw [apply_evolve, apply_evolve, average_evolve, apply_evolve]
  rw [mul_add, Real.exp_add]
  ring

private theorem derivative_evolve (c : ℝ) (f : State n → ℝ) (i : State n) :
    HasDerivAt (fun t => evolve c t f i) (generator c f i) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp.mul_const
    (f i - average f)).const_add (average f)
  have hh : Real.exp (-c * 0) * (-c * 1) * (f i - average f) = generator c f i := by
    simp [generator]
    ring
  simpa only [apply_evolve, id_eq, hh] using h

private theorem variance_evolve (c t : ℝ) (f : State n → ℝ) :
    variance (evolve c t f) = Real.exp (-c * t) ^ 2 * variance f := by
  unfold variance
  rw [average_evolve, ← avg_mul]
  congr 1
  funext i
  rw [apply_evolve]
  ring

private theorem l2_evolve (c t : ℝ) (f : State n → ℝ) :
    l2Deviation (evolve c t f) = Real.exp (-c * t) * l2Deviation f := by
  unfold l2Deviation
  rw [variance_evolve, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

private theorem energy_eq (c : ℝ) (f : State n → ℝ) : energy c f = c * variance f := by
  unfold energy variance
  have hvar : average (fun i => (f i - average f)^2) =
      average (fun i => f i^2) - (average f)^2 := by
    have hv : (fun i => (f i - average f)^2) =
        (fun i => f i^2 - (2 * average f) * f i + (average f)^2) := by
      funext i
      ring
    rw [hv, avg_add, avg_sub, avg_mul, avg_const]
    ring
  rw [hvar]
  have he : (fun i => f i * generator c f i) =
      (fun i => c * (average f * f i - f i^2)) := by
    funext i
    simp [generator]
    ring
  rw [he, avg_mul, avg_sub, avg_mul]
  ring

private theorem nontrivial_variance (n : ℕ) : ∃ f : State n → ℝ, 0 < l2Deviation f := by
  classical
  let f : State n → ℝ := fun i => if i = 0 then 1 else 0
  have h01 : f (0 : State n) ≠ f (1 : State n) := by
    have h1 : (1 : State n) ≠ 0 := by
      intro hh
      have hv := congrArg Fin.val hh
      simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
    simp [f, h1]
  have hn : ∃ i : State n, f i - average f ≠ 0 := by
    by_contra! h
    exact h01 ((sub_eq_zero.mp (h 0)).trans (sub_eq_zero.mp (h 1)).symm)
  obtain ⟨i, hi⟩ := hn
  have hs : 0 < ∑ j, (f j - average f)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (f j - average f)) (Finset.mem_univ i))
  exact ⟨f, Real.sqrt_pos_of_pos (div_pos hs (denominator_pos n))⟩

private def prefixRel (A : Type) (k : ℕ) : SetRel (ℕ → A) (ℕ → A) :=
  {p | ∀ j < k, p.1 j = p.2 j}

private def coordinateRel (A : Type) (j : ℕ) : SetRel (ℕ → A) (ℕ → A) :=
  {p | p.1 j = p.2 j}

private theorem uniformity_shift (A : Type) [UniformSpace A]
    (hA : 𝓤 A = 𝓟 SetRel.id) :
    𝓤 (ℕ → A) = ⨅ j : ℕ, 𝓟 (coordinateRel A j) := by
  rw [Pi.uniformity]
  congr 1
  funext j
  rw [hA]
  rw [Filter.comap_principal]
  rfl

private theorem prefix_one_uniform (A : Type) [UniformSpace A]
    (hA : 𝓤 A = 𝓟 SetRel.id) : prefixRel A 1 ∈ 𝓤 (ℕ → A) := by
  rw [uniformity_shift A hA]
  apply (Filter.hasBasis_iInf_principal_finite (coordinateRel A)).mem_iff.mpr
  refine ⟨{0}, Set.finite_singleton _, ?_⟩
  intro p hp
  have he : p ∈ coordinateRel A 0 := by simpa using hp
  intro j hj
  have h0 : j = 0 := by omega
  change p.1 0 = p.2 0 at he
  simpa [h0] using he

private theorem prefix_basis (A : Type) [UniformSpace A] (hA : 𝓤 A = 𝓟 SetRel.id)
    {U : SetRel (ℕ → A) (ℕ → A)} (hU : U ∈ 𝓤 (ℕ → A)) : ∃ k, prefixRel A k ⊆ U := by
  rw [uniformity_shift A hA] at hU
  obtain ⟨S, hS, hsub⟩ := (Filter.hasBasis_iInf_principal_finite (coordinateRel A)).mem_iff.mp hU
  obtain ⟨k, hk⟩ := hS.bddAbove
  refine ⟨k + 1, fun p hp => hsub ?_⟩
  simp only [Set.mem_iInter]
  intro j hj
  exact hp j (Nat.lt_succ_of_le (hk hj))

private def alphabetShift (A : Type) (x : ℕ → A) (j : ℕ) : A := x (1 + j)

private theorem shift_iterate (A : Type) (k : ℕ) (x : ℕ → A) (j : ℕ) :
    (alphabetShift A)^[k] x j = x (k + j) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', show alphabetShift A ((alphabetShift A)^[k] x) j =
          (alphabetShift A)^[k] x (1+j) from rfl, ih]
    congr 1
    omega

private def word {A : Type} (x : ℕ → A) (m : ℕ) : Fin m → A := fun j => x j

private def extend {A : Type} [Inhabited A] {m : ℕ} (w : Fin m → A) : ℕ → A :=
  fun j => if hj : j < m then w ⟨j, hj⟩ else default

private theorem word_extend {A : Type} [Inhabited A] {m : ℕ} (w : Fin m → A) : word (extend w) m = w := by
  funext j
  simp [word, extend, j.isLt]

private theorem dynCover_upper (A : Type) [Fintype A] [Inhabited A] (k m : ℕ) :
    coverMincard (alphabetShift A) Set.univ (prefixRel A k) m ≤ (((Fintype.card A)^ (m + k) : ℕ) : ℕ∞) := by
  classical
  let F : Finset (ℕ → A) := Finset.univ.image (extend (m := m+k))
  have hc : IsDynCoverOf (alphabetShift A) Set.univ (prefixRel A k) m F := by
    intro x _
    refine ⟨extend (word x (m+k)), by simp [F], ?_⟩
    rw [mem_dynEntourage]
    intro i hi j hj
    change ((alphabetShift A)^[i] x) j = ((alphabetShift A)^[i] (extend (word x (m+k)))) j
    rw [shift_iterate, shift_iterate]
    have hlt : i + j < m + k := by omega
    simp [extend, word, hlt]
  refine hc.coverMincard_le_card.trans ?_
  exact_mod_cast (show F.card ≤ (Fintype.card A)^(m+k) from
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (m+k) → A)))).trans
      (by simp))

private theorem dynCover_lower (A : Type) [Fintype A] [Inhabited A] (m : ℕ) :
    (((Fintype.card A)^m : ℕ) : ℕ∞) ≤ coverMincard (alphabetShift A) Set.univ (prefixRel A 1) m := by
  classical
  apply le_iInf
  intro F
  apply le_iInf
  intro hc
  have hsurj : F.image (fun x => word x m) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    obtain ⟨y, hy, hxy⟩ := hc (x := extend w) (Set.mem_univ _)
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    have hm := mem_dynEntourage.mp hxy
    funext j
    have he := hm j j.isLt 0 (by decide)
    change ((alphabetShift A)^[j.val] (extend w)) 0 = ((alphabetShift A)^[j.val] y) 0 at he
    rw [shift_iterate, shift_iterate, Nat.add_zero] at he
    exact he.symm.trans (congrFun (word_extend w) j)
  have hcard := Finset.card_image_le (f := fun x => word x m) (s := F)
  rw [hsurj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  exact_mod_cast hcard

private theorem entropy_full_alphabet (A : Type) [UniformSpace A] [Fintype A] [Inhabited A]
    (hA : 𝓤 A = 𝓟 SetRel.id) :
    coverEntropy (alphabetShift A) Set.univ = ((Real.log (Fintype.card A)) : EReal) := by
  have hpos : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let b : ℝ≥0∞ := (Fintype.card A)
  have hlog : ENNReal.log b = ((Real.log (Fintype.card A)) : EReal) := by
    rw [show b = ENNReal.ofReal ((Fintype.card A) : ℝ) from (ENNReal.ofReal_natCast (Fintype.card A)).symm]
    exact ENNReal.log_ofReal_of_pos hpos
  have hn : b ≠ ∞ := ENNReal.natCast_ne_top _
  have hg : expGrowthSup (fun m : ℕ => b^m) = ((Real.log (Fintype.card A)) : EReal) :=
    expGrowthSup_pow.trans hlog
  have hupper (k : ℕ) :
      coverEntropyEntourage (alphabetShift A) Set.univ (prefixRel A k) ≤
        expGrowthSup (fun m : ℕ => b^m) := by
    unfold coverEntropyEntourage
    refine expGrowthSup_le_of_eventually_le (b := b^k) (ENNReal.pow_ne_top hn) ?_
    refine Filter.Eventually.of_forall fun m => ?_
    have h := ENat.toENNReal_mono (dynCover_upper A k m)
    simpa [b, pow_add, mul_comm] using h
  apply le_antisymm
  · unfold coverEntropy
    refine iSup₂_le fun U hU => ?_
    obtain ⟨k, hk⟩ := prefix_basis A hA hU
    exact (coverEntropyEntourage_antitone (alphabetShift A) Set.univ hk).trans ((hupper k).trans_eq hg)
  · rw [← hg]
    apply le_trans ?_ (coverEntropyEntourage_le_coverEntropy _ _ (prefix_one_uniform A hA))
    unfold coverEntropyEntourage
    refine expGrowthSup_monotone fun m => ?_
    have h := ENat.toENNReal_mono (dynCover_lower A m)
    simpa [b] using h

private theorem entropy_full (n : ℕ) :
    coverEntropy (shift n) Set.univ = ((Real.log (n + 2 : ℕ)) : EReal) := by
  rw [show shift n = alphabetShift (State n) from rfl]
  simpa only [Fintype.card_fin] using
    (entropy_full_alphabet (State n) (show 𝓤 (State n) = 𝓟 SetRel.id from bot_uniformity))

private theorem prove_separation : separation := by
  intro n c hc
  refine ⟨fun t ht i => ⟨fun j => ⟨transition_nn c t hc.le ht i j, transition_symm c t i j⟩,
    row_total c t i⟩,
    fun t u f => ⟨evolve_zero c f, evolve_add c t u f, average_evolve c t f⟩,
    derivative_evolve c, fun f t => ⟨l2_evolve c t f, energy_eq c f⟩, nontrivial_variance n, ?_, ?_⟩
  · intro x m
    exact div_pos (Finset.prod_pos fun k _ => transition_pos c hc _ _) (denominator_pos n)
  · have hpaths : admissiblePaths n c = Set.univ := by
      exact Set.eq_univ_of_forall fun x k => transition_pos c hc _ _
    exact ⟨hpaths, hpaths.symm ▸ entropy_full n⟩

private theorem iterateKernel_eq (c : ℝ) (k : ℕ) (f : State n → ℝ) :
    iterateKernel c k f = evolve c k f := by
  induction k with
  | zero => simpa [iterateKernel] using (evolve_zero c f).symm
  | succ k ih =>
    rw [iterateKernel, ih, ← evolve_add]
    exact congrArg (fun t : ℝ => evolve c t f) (by push_cast; ring)

private theorem covariance_decay (c : ℝ) (k : ℕ) (f g : State n → ℝ) :
    lagCovariance c k f g = Real.exp (-c * k) * lagCovariance c 0 f g := by
  let centered := fun j => g j - average g
  have hcenter : average centered = 0 := by
    simp [centered, avg_sub, avg_const]
  change average (fun i => (f i - average f) * iterateKernel c k centered i) =
    Real.exp (-c * k) * average (fun i => (f i - average f) * centered i)
  rw [iterateKernel_eq, ← avg_mul]
  congr 1
  funext i
  rw [apply_evolve, hcenter]
  ring

private def wordWeight (c : ℝ) (k : ℕ) (w : Fin (k + 1) → State n) : ℝ :=
  ∏ j : Fin k, transition c 1 (w j.castSucc) (w j.succ)

private theorem wordWeight_cons (c : ℝ) (k : ℕ) (i : State n) (w : Fin (k + 1) → State n) :
    wordWeight c (k + 1) (Fin.cons i w) = transition c 1 i (w 0) * wordWeight c k w := by
  rw [wordWeight, Fin.prod_univ_succ, wordWeight]
  rfl

private theorem sum_words_succ {k : ℕ} (F : (Fin (k + 1) → State n) → ℝ) :
    (∑ w, F w) = ∑ i : State n, ∑ w : Fin k → State n, F (Fin.cons i w) := by
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => State n)
  calc
    _ = ∑ p : State n × (Fin k → State n), F (e p) :=
      Fintype.sum_equiv e.symm F _ fun w => congrArg F (e.apply_symm_apply w).symm
    _ = _ := Fintype.sum_prod_type (fun p => F (e p))

private theorem iterateKernel_words (c : ℝ) (k : ℕ) (f : State n → ℝ) (i : State n) :
    iterateKernel c k f i = ∑ w : Fin k → State n,
      wordWeight c k (Fin.cons i w) *
        f ((Fin.cons (α := fun _ => State n) i w) (Fin.last k)) := by
  induction k generalizing i with
  | zero => simp [iterateKernel, wordWeight]
  | succ k ih =>
    rw [iterateKernel, evolve, sum_words_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordWeight_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    ring

private theorem cylinderMass_eq_weight (c : ℝ) (k : ℕ) (w : Fin (k + 1) → State n) :
    cylinderMass c (wordPath w) k = wordWeight c k w / (n + 2 : ℕ) := by
  unfold cylinderMass wordWeight
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [wordPath, dif_pos (Nat.lt_succ_of_lt j.isLt), dif_pos (Nat.succ_lt_succ j.isLt)]
  rfl

private theorem covariance_cylinders (c : ℝ) (k : ℕ) (f g : State n → ℝ) :
    lagCovariance c k f g =
      ∑ w : Fin (k + 1) → State n, cylinderMass c (wordPath w) k *
        (f (w 0) - average f) * (g (w (Fin.last k)) - average g) := by
  let f₀ := fun i => f i - average f
  let g₀ := fun i => g i - average g
  change (∑ i, f₀ i * iterateKernel c k g₀ i) / (n + 2 : ℕ) =
    ∑ w : Fin (k + 1) → State n, cylinderMass c (wordPath w) k * f₀ (w 0) * g₀ (w (Fin.last k))
  rw [sum_words_succ, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterateKernel_words, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [cylinderMass_eq_weight, Fin.cons_zero]
  ring

private theorem average_indicator (j : State n) :
    average (fun k => if j = k then (1 : ℝ) else 0) = 1 / (n + 2 : ℕ) := by
  classical
  simp [average]

private theorem alphabet_sub_one_pos (n : ℕ) : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < n + 2 by omega))

private theorem completeGraph_exit (n : ℕ) (i j : State n) :
    generator (completeGraphRate n) (fun k => if j = k then 1 else 0) i =
      if i = j then -1 else 1 / ((n + 2 : ℕ) - (1 : ℝ)) := by
  have hq : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := denominator_pos n
  have hq' := alphabet_sub_one_pos n
  rw [generator, average_indicator, completeGraphRate]
  by_cases h : i = j
  · simp only [h, if_true]
    field_simp [hq.ne', hq'.ne']
    ring
  · simp only [h, Ne.symm h, if_false, sub_zero]
    field_simp [hq.ne', hq'.ne']

private theorem prove_completeGraph : completeGraphRelation := by
  refine ⟨fun _ c k f g => ⟨covariance_cylinders c k f g, covariance_decay c k f g⟩, fun n => ?_⟩
  have hpos : 0 < completeGraphRate n :=
    div_pos (denominator_pos n) (alphabet_sub_one_pos n)
  have hfull : admissiblePaths n (completeGraphRate n) = Set.univ :=
    Set.eq_univ_of_forall fun _ _ => transition_pos _ hpos _ _
  refine ⟨Real.log (n + 2 : ℕ), hfull.symm ▸ entropy_full n, ?_, completeGraph_exit n⟩
  rw [Real.exp_log (denominator_pos n)]
  rfl

private def swap : State 2 ≃ State 2 where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private theorem avg_rev (f : State 2 → ℝ) :
    average (fun i => f i.rev) = average f := by
  unfold average
  rw [show (∑ i : State 2, f i.rev) = ∑ i : State 2, f i from swap.sum_comp f]

private theorem fixed_centered (c t : ℝ) (f : State 2 → ℝ) (i : State 2) :
    fixedEvolve c t f i = average f + Real.exp (-c * t) *
      ((f i - average f) + swapWeight c t * (f i.rev - f i)) := by
  simp only [fixedEvolve, apply_evolve]
  ring

private theorem avg_fixed (c t : ℝ) (f : State 2 → ℝ) :
    average (fixedEvolve c t f) = average f := by
  change average (fun i => evolve c t f i +
    swapWeight c t * (evolve c t f i.rev - evolve c t f i)) = average f
  rw [avg_add, avg_mul, avg_sub, avg_rev (evolve c t f), sub_self, mul_zero, add_zero,
    average_evolve]

private theorem weight_zero (c : ℝ) : swapWeight c 0 = 0 := by
  simp [swapWeight]

private theorem weight_add (c t u : ℝ) :
    swapWeight c (t + u) = swapWeight c t + swapWeight c u -
      2 * swapWeight c t * swapWeight c u := by
  simp only [swapWeight, mul_add, Real.exp_add]
  ring

private theorem weight_bounds (c t : ℝ) (hc : c ≤ 4 / 3) (ht : 0 ≤ t) :
    0 ≤ swapWeight c t ∧ swapWeight c t < 1 := by
  have hb : -(2 * swapRate c) ≤ 0 := by unfold swapRate; linarith
  have he : Real.exp (-(2 * swapRate c) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb ht)
  unfold swapWeight
  constructor <;> linarith [Real.exp_pos (-(2 * swapRate c) * t)]

private theorem fixed_apply (c t : ℝ) (f : State 2 → ℝ) (i : State 2) :
    fixedEvolve c t f i = ∑ j, fixedTransition c t i j * f j := by
  simp only [fixedEvolve, fixedTransition, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, evolve]
  ring

private theorem fixed_stochastic (c t : ℝ) (hc : 0 < c) (hc' : c ≤ 4 / 3)
    (ht : 0 ≤ t) (i : State 2) :
    (∀ j, 0 ≤ fixedTransition c t i j ∧ fixedTransition c t i j = fixedTransition c t j i) ∧
    ∑ j, fixedTransition c t i j = 1 := by
  obtain ⟨hw, hw'⟩ := weight_bounds c t hc' ht
  constructor
  · intro j
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw'.le) (transition_nn c t hc.le ht i j))
        (mul_nonneg hw (transition_nn c t hc.le ht i.rev j))
    · have he : i.rev = j ↔ j.rev = i := by
        constructor <;> intro h
        · rw [← h, Fin.rev_rev]
        · rw [← h, Fin.rev_rev]
      simp only [fixedTransition, transition, he, eq_comm (a := i) (b := j)]
  · simp only [fixedTransition, Finset.sum_add_distrib, ← Finset.mul_sum, row_total, mul_one]
    ring

private theorem fixed_semigroup (c t u : ℝ) (f : State 2 → ℝ) :
    fixedEvolve c 0 f = f ∧ fixedEvolve c (t + u) f = fixedEvolve c t (fixedEvolve c u f) := by
  constructor
  · funext i
    simp [fixedEvolve, weight_zero, evolve_zero]
  · funext i
    rw [fixed_centered, weight_add, mul_add (-c), Real.exp_add, fixed_centered c t, avg_fixed,
      fixed_centered c u f i, fixed_centered c u f i.rev, Fin.rev_rev]
    ring

private theorem derivative_fixed (c : ℝ) (f : State 2 → ℝ) (i : State 2) :
    HasDerivAt (fun t => fixedEvolve c t f i) (fixedGenerator c f i) 0 := by
  have hw : HasDerivAt (swapWeight c) (swapRate c) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * swapRate c))).exp
    convert (h.const_sub 1).div_const 2 using 1 <;> try rfl
    · simp
  have h := (derivative_evolve c f i).add
    (hw.mul ((derivative_evolve c f i.rev).sub (derivative_evolve c f i)))
  change HasDerivAt (fun t => fixedEvolve c t f i) _ 0 at h
  simpa only [fixedGenerator, Pi.sub_apply, weight_zero, evolve_zero, zero_mul, add_zero] using h

private theorem fixed_exit (c : ℝ) (i : State 2) :
    fixedGenerator c (fun j => if i = j then 1 else 0) i = -1 := by
  have hi : i ≠ i.rev := by fin_cases i <;> decide
  simp only [fixedGenerator, generator, average_indicator, hi, if_false, if_true, swapRate]
  change c * (1 / (4 : ℝ) - 1) + (1 - 3 * c / 4) * (0 - 1) = -1
  ring

private theorem fixed_variance_bound (c t : ℝ) (hc : c ≤ 4 / 3) (ht : 0 ≤ t)
    (f : State 2 → ℝ) :
    variance (fixedEvolve c t f) ≤ Real.exp (-c * t)^2 * variance f := by
  let w := swapWeight c t
  have hw : 0 ≤ w ∧ w < 1 := weight_bounds c t hc ht
  have hp (i : State 2) :
      (fixedEvolve c t f i - average f)^2 ≤ Real.exp (-c * t)^2 *
        ((1 - w) * (f i - average f)^2 + w * (f i.rev - average f)^2) := by
    rw [fixed_centered]
    change (average f + Real.exp (-c * t) *
      ((f i - average f) + w * (f i.rev - f i)) - average f)^2 ≤ _
    have h : 0 ≤ Real.exp (-c * t)^2 * (w * (1 - w)) * (f i - f i.rev)^2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hw.1 (by linarith [hw.2]))) (sq_nonneg _)
    nlinarith only [h]
  have havg (g : State 2 → ℝ) :
      average (fun i => (1 - w) * g i + w * g i.rev) = average g := by
    rw [avg_add, avg_mul, avg_mul, avg_rev]
    ring
  unfold variance
  rw [avg_fixed]
  calc
    _ ≤ average (fun i => Real.exp (-c * t)^2 *
          ((1 - w) * (f i - average f)^2 + w * (f i.rev - average f)^2)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hp i) (denominator_pos 2).le
    _ = _ := by rw [avg_mul, havg (fun i => (f i - average f)^2)]

private theorem fixed_sharp (c : ℝ) :
    ∃ f : State 2 → ℝ, 0 < l2Deviation f ∧ ∀ t ≥ 0,
      l2Deviation (fixedEvolve c t f) = Real.exp (-c * t) * l2Deviation f := by
  let f : State 2 → ℝ := fun i => if i.val = 0 ∨ i.val = 3 then 1 else 0
  have hf (i : State 2) : f i.rev = f i := by fin_cases i <;> norm_num [f, Fin.rev]
  have hn : ∃ i : State 2, f i - average f ≠ 0 := by
    by_contra! h
    have h01 := (sub_eq_zero.mp (h 0)).trans (sub_eq_zero.mp (h 1)).symm
    norm_num [f, Fin.val_natCast] at h01
  obtain ⟨i, hi⟩ := hn
  have hs : 0 < ∑ j, (f j - average f)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (f j - average f))
      (Finset.mem_univ i))
  refine ⟨f, Real.sqrt_pos_of_pos (div_pos hs (denominator_pos 2)), fun t _ => ?_⟩
  have he : fixedEvolve c t f = evolve c t f := by
    funext j
    rw [fixed_centered, apply_evolve, hf, sub_self, mul_zero, add_zero]
  rw [he, l2_evolve]

private theorem prove_fixed : fixedClockSeparation := by
  intro c hc hc'
  refine ⟨fun t ht => fixed_stochastic c t hc hc' ht, fixed_apply c,
    fixed_semigroup c, derivative_fixed c, fixed_exit c, ?_, fixed_sharp c, ?_⟩
  · intro t ht f
    unfold l2Deviation
    calc
      _ ≤ Real.sqrt (Real.exp (-c * t)^2 * variance f) :=
        Real.sqrt_le_sqrt (fixed_variance_bound c t hc' ht f)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  · have hfull : fixedPaths c = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x k
      obtain ⟨hw, hw'⟩ := weight_bounds c 1 hc' (by norm_num)
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hw') (transition_pos c hc _ _))
        (mul_nonneg hw (transition_pos c hc _ _).le)
    rw [hfull, entropy_full]
    norm_num

private theorem config_uniformity (n m : ℕ) : 𝓤 (Configuration n m) = 𝓟 SetRel.id := by
  rw [Pi.uniformity]
  simp only [show 𝓤 (State n) = 𝓟 SetRel.id from bot_uniformity, Filter.comap_principal]
  rw [Filter.iInf_principal]
  congr 1
  ext p
  change (p ∈ ⋂ a : Fin (m + 2), {q : Configuration n m × Configuration n m | q.1 a = q.2 a}) ↔
    p.1 = p.2
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨funext, fun h a => congrFun h a⟩

private theorem product_factor {m : ℕ} (rates : Fin (m + 2) → ℝ)
    (t : ℝ) (f : Fin (m + 2) → State n → ℝ) (i : Configuration n m) :
    productEvolve rates t (tensorObservable f) i = ∏ a, evolve (rates a) t (f a) (i a) := by
  unfold productEvolve productTransition tensorObservable evolve
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

private theorem centered_tensor {m : ℕ} (rates : Fin (m + 2) → ℝ) (t : ℝ)
    (f : State n → ℝ) (hf : average f = 0) (i : Configuration n m) :
    productEvolve rates t (tensorObservable (fun _ => f)) i =
      Real.exp (-(∑ a, rates a) * t) * tensorObservable (fun _ => f) i := by
  rw [product_factor]
  simp only [apply_evolve, hf, zero_add, sub_zero, Finset.prod_mul_distrib, tensorObservable,
    ← Real.exp_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

private theorem centered_coordinate {m : ℕ} (rates : Fin (m + 2) → ℝ) (t : ℝ)
    (f : State n → ℝ) (hf : average f = 0) (a : Fin (m + 2)) (i : Configuration n m) :
    productEvolve rates t (fun j => f (j a)) i = Real.exp (-(rates a) * t) * f (i a) := by
  let g : Fin (m + 2) → State n → ℝ := fun b => if b = a then f else fun _ => 1
  have hg : tensorObservable g = fun j => f (j a) := by
    funext j
    unfold tensorObservable
    rw [Finset.prod_eq_single a]
    · simp [g]
    · intro b _ hb
      simp [g, hb]
    · simp
  rw [← hg, product_factor, Finset.prod_eq_single a]
  · simp [g, apply_evolve, hf]
  · intro b _ hb
    simp [g, hb, evolve, row_total]
  · simp

private theorem prove_product : sampledProductRelation := by
  intro n m rates hp
  refine ⟨product_factor rates, centered_tensor rates, centered_coordinate rates, ?_⟩
  have hpaths : productPaths n rates = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x k
    exact Finset.prod_pos fun a _ => transition_pos (rates a) (hp a) _ _
  refine ⟨hpaths, ?_⟩
  rw [hpaths, show productShift n m = alphabetShift (Configuration n m) from rfl,
    entropy_full_alphabet _ (config_uniformity n m)]
  simp [Configuration, Nat.cast_pow, Real.log_pow]

end
end OMA.S_mo_67477

open OMA.S_mo_67477

theorem OMA.solution : type_of% @OMA.S_mo_67477.main :=
  ⟨prove_separation, prove_completeGraph, prove_fixed, prove_product⟩
