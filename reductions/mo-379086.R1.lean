import OMAStatements.S_mo_379086

/-!
# Stopping, extinction and terminal moments of the die game
Credit: @Oceanswave

A finite-word expansion gives the stopped expectation at every horizon.
The pending queue has nonnegative drift whenever the highest face adds rolls.
Playing out that queue gives successive truncations with arbitrarily large
expected lifetimes, including the critical case. Discounted generating
functions identify termination on the stream with extinction by generation.
The geometric sum for the offspring polynomial determines when extinction
has probability one. In the three-face case the claimed lattice masses imply
infinite means for both payoff tails by comparison with the harmonic series.
-/

namespace OMA.R_mo_379086_R1
open OMA.S_mo_379086
open DieStopped DieStream DieAnswer DieFinite MeasureTheory
open scoped ENNReal Topology

lemma faces (n : ℕ) :
    2 * (∑ i : Fin n, ((i.val : ℝ)+1)) = (n:ℝ)*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith only [ih]

lemma face_gain (n k : ℕ) (hk : k ≤ n) :
    2 * (∑ i : Fin n, gain k (i.val+1)) = 2*(k:ℝ)*(k+1)-(n:ℝ)*(n+1) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases he : k=n+1
    · subst k
      have e (i : Fin (n+1)) : gain (n+1) (i.val+1) = (i.val:ℝ)+1 := by
        simp [gain, Nat.succ_le_of_lt i.isLt]
      simp_rw [e]
      rw [faces]
      ring
    · have hk' : k≤n := by omega
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, gain, if_neg (show ¬n+1≤k by omega),
        Nat.cast_succ] at *
      linarith only [ih hk']

lemma cutoff (n k : ℕ) (hn : 0<n) : threshold n ≤ k ↔ 0 < drift n k := by
  unfold threshold drift
  have he : (Nat.sqrt (2*n*(n+1)+1)+1)/2 ≤ k ↔ Nat.sqrt (2*n*(n+1)+1) < 2*k+1 := by omega
  rw [he, Nat.sqrt_lt', div_pos_iff_of_pos_right (by positivity)]
  have hh : 2*n*(n+1)+1 < (2*k+1)^2 ↔ n*(n+1)<2*k*(k+1) := by
    constructor <;> intro h <;> nlinarith
  rw [hh, sub_pos]
  exact_mod_cast Iff.rfl

lemma atomProb (n : ℕ) (hn : 0<n) : IsProbabilityMeasure (atom n) := by
  constructor
  simp [atom, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ,
    ENNReal.inv_mul_cancel, hn.ne']

lemma wordIntegral (n N : ℕ) (hn : 0<n) (f : Word n N → ℝ) :
    (∫ ω, f (initialWord N ω) ∂law n) =
      ((n:ℝ)⁻¹)^N * ∑ w, f w := by
  classical
  let := atomProb n hn
  let s := Finset.range N
  let e : Fin N ≃ s := ⟨fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩,
    fun j => ⟨j.val, Finset.mem_range.mp j.property⟩, fun _ => rfl, fun _ => rfl⟩
  let E : (s → Fin n) ≃ Word n N := e.symm.arrowCongr (Equiv.refl _)
  let F : (s → Fin n) → ℝ := fun y => f (E y)
  change (∫ ω, F (s.restrict ω) ∂Measure.infinitePi (fun _ : ℕ => atom n)) = _
  rw [integral_restrict_infinitePi _ (measurable_of_finite F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have hm (w : s → Fin n) :
      (Measure.pi (fun _ : s => atom n)).real {w} = ((n:ℝ)⁻¹)^N := by
    rw [Measure.real, Measure.pi_singleton]
    simp [atom, Measure.smul_apply, smul_eq_mul, s]
  simp_rw [hm, smul_eq_mul]
  rw [← Finset.mul_sum]
  exact congrArg _ (E.sum_comp f)

lemma path_identity {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    (∑ w : Word n N, pathPay k (gain k) N s w) =
      drift n k * ∑ w : Word n N, pathPay k (fun _ => 1) N s w := by
  classical
  induction N generalizing s with
  | zero => simp [pathPay]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N+1) => Fin n)
    rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have tail (x : Fin n) (w : Word n N) : Fin.tail (e (x,w)) = w := Fin.tail_cons _ _
    simp only [tail, e, Fin.consEquiv_apply, pathPay, Fin.cons_zero, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih]
    have h := face_gain n k hk
    have he : (∑ i : Fin n, gain k (i.val+1)) = (n:ℝ)*drift n k := by
      unfold drift
      field_simp
      nlinarith
    simp only [← Finset.mul_sum, Fintype.card_fin, ← mul_assoc]
    simp only [he]
    ring

/-- Wald's identity on every bounded horizon, with an arbitrary initial counter. -/
lemma expected_pay {n k : ℕ} (hn : 0<n) (hk : k≤n) (N s : ℕ) :
    (∫ ω, pay k (gain k) N s ω ∂law n) =
      drift n k * ∫ ω, pay k (fun _ => 1) N s ω ∂law n := by
  unfold pay
  rw [wordIntegral n N hn, wordIntegral n N hn, path_identity hn hk]
  ring

lemma turns_nonneg {n : ℕ} (k N s : ℕ) (w : Word n N) :
    0 ≤ pathPay k (fun _ => 1) N s w := by
  induction N generalizing s with
  | zero => simp [pathPay]
  | succ N ih =>
    simp only [pathPay, mul_one]
    exact add_nonneg (by unfold alive; split <;> norm_num) (ih _ _)

lemma positive_horizon {n k : ℕ} (hn : 0<n) (hk : k≤n) (N : ℕ) :
    0 < (∫ ω, pay k (gain k) (N+1) 1 ω ∂law n) ↔ threshold n ≤ k := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [expected_pay hn hk, cutoff n k hn]
  have ht : 0 < ∫ ω, pay k (fun _ => 1) (N+1) 1 ω ∂law n := by
    unfold pay
    rw [wordIntegral n _ hn]
    apply mul_pos (by positivity)
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro w _
    simp only [pathPay, alive, one_ne_zero, if_false, mul_one]
    linarith only [turns_nonneg k N (move k 1 ((w 0).val+1)) (Fin.tail w)]
  exact mul_pos_iff_of_pos_right ht

lemma empty_pay {n : ℕ} (k : ℕ) (f : ℕ → ℝ) (N : ℕ) (w : Word n N) :
    pathPay k f N 0 w = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [pathPay, alive, move, ih]

lemma all_good_turns {n : ℕ} (N : ℕ) (w : Word n (N+1)) :
    pathPay n (fun _ => 1) (N+1) 1 w = 1 := by
  simp [pathPay, alive, move, children, Nat.succ_le_of_lt (w 0).isLt, empty_pay]

lemma diagonal_drift {n : ℕ} (hn : 0<n) : drift n n = ((n:ℝ)+1)/2 := by
  unfold drift
  field_simp
  ring

lemma diagonal {n : ℕ} (hn : 0<n) :
    1≤threshold n ∧ threshold n≤n ∧
      ∀ N : ℕ, (∫ ω, pay n (gain n) (N+1) 1 ω ∂law n)=((n:ℝ)+1)/2 := by
  have h : ¬threshold n ≤ 0 := by
    rw [cutoff n 0 hn]
    unfold drift
    rw [not_lt]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub, neg_nonpos]
    positivity
  refine ⟨by omega, (cutoff n n hn).mpr (by rw [diagonal_drift hn]; positivity), ?_⟩
  intro N
  let := atomProb n hn
  have : IsProbabilityMeasure (law n) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  rw [expected_pay hn le_rfl, diagonal_drift hn]
  simp [pay, all_good_turns]

lemma move_average {n k : ℕ} (hk : k<n) (s : ℕ) :
    n*s ≤ ∑ x : Fin n, move k s (x.val+1) := by
  cases s with
  | zero => simp [move]
  | succ s =>
    let last : Fin n := ⟨n-1, by omega⟩
    have hx : last.val+1=n := by dsimp [last]; omega
    have h := Finset.single_le_sum (f := fun x : Fin n => children k (x.val+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)
    rw [hx, children, if_neg (by omega)] at h
    simp [move, Finset.sum_add_distrib, Nat.mul_succ]
    omega

/-- Even at criticality the mean number left in the queue does not decrease. -/
lemma remaining_average {n k : ℕ} (hk : k<n) (N s : ℕ) :
    n^N*s ≤ ∑ w : Word n N, remaining k N s w := by
  classical
  induction N generalizing s with
  | zero => simp [remaining]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N+1) => Fin n)
    have tail (x : Fin n) (w : Word n N) : Fin.tail (e (x,w)) = w := Fin.tail_cons _ _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [remaining, tail, e, Fin.consEquiv_apply, Fin.cons_zero]
    calc
      n^(N+1)*s = n^N*(n*s) := by ring
      _ ≤ n^N * ∑ x : Fin n, move k s (x.val+1) := Nat.mul_le_mul_left _ (move_average hk s)
      _ = _ := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun x _ => ih _

lemma expected_queue {n k : ℕ} (hk : k<n) (N s : ℕ) :
    (s:ℝ) ≤ ∫ ω, (remaining k N s (initialWord N ω) : ℝ) ∂law n := by
  have hn : 0<n := by omega
  rw [wordIntegral n N hn (fun w => (remaining k N s w : ℝ))]
  have h : (n:ℝ)^N*s ≤ ∑ w : Word n N, (remaining k N s w:ℝ) := by
    exact_mod_cast remaining_average hk N s
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

lemma queue_bound {n : ℕ} (k N s : ℕ) (w : Word n N) :
    remaining k N s w ≤ s + N*n := by
  induction N generalizing s with
  | zero => simp [remaining]
  | succ N ih =>
    have hx := (w 0).isLt
    have hm : move k s ((w 0).val+1) ≤ s+n := by
      cases s with
      | zero => simp [move]
      | succ s => simp only [move, children]; split <;> omega
    simp only [remaining, Nat.succ_mul]
    have := ih (move k s ((w 0).val+1)) (Fin.tail w)
    omega

lemma guaranteed {n : ℕ} (k M s : ℕ) (w : Word n M) :
    (min M s : ℕ) ≤ pathPay k (fun _ => 1) M s w := by
  induction M generalizing s with
  | zero => simp [pathPay]
  | succ M ih =>
    cases s with
    | zero => simp [empty_pay]
    | succ s =>
      have hm : s ≤ move k (s+1) ((w 0).val+1) := by simp [move]
      have h := ih (move k (s+1) ((w 0).val+1)) (Fin.tail w)
      have h' : (min M s : ℝ) ≤ (min M (move k (s+1) ((w 0).val+1)) : ℕ) := by
        exact_mod_cast min_le_min_left M hm
      simp only [pathPay, alive, Nat.succ_ne_zero, if_false, one_mul, Nat.succ_min_succ, Nat.cast_succ]
      push_cast at *
      linarith

lemma turns_append {n : ℕ} (k N M s : ℕ) (ω : ℕ → Fin n) :
    pay k (fun _ => 1) (N+M) s ω =
      pay k (fun _ => 1) N s ω +
      pay k (fun _ => 1) M (remaining k N s (initialWord N ω)) (fun j => ω (N+j)) := by
  induction N generalizing s ω with
  | zero => rw [Nat.zero_add]; simp [pay, remaining, pathPay]
  | succ N ih =>
    rw [Nat.succ_add]
    let v := fun j : ℕ => ω (j+1)
    change alive s * 1 + pay k (fun _ => 1) (N+M) (move k s ((ω 0).val+1)) v =
      (alive s * 1 + pay k (fun _ => 1) N (move k s ((ω 0).val+1)) v) +
      pay k (fun _ => 1) M (remaining k N (move k s ((ω 0).val+1)) (initialWord N v))
        (fun j => ω ((N+1)+j))
    rw [ih]
    simp only [v, Nat.add_right_comm N 1, add_assoc]

lemma cylinder_integrable {n : ℕ} (hn : 0<n) (N : ℕ) (f : Word n N → ℝ) :
    Integrable (fun ω => f (initialWord N ω)) (law n) := by
  let := atomProb n hn
  have : IsProbabilityMeasure (law n) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  have hm : Measurable (@initialWord n N) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hm.aemeasurable).mp
    Integrable.of_finite

/-- A deterministic extension of every truncation adds at least one roll in expectation. -/
lemma extra_roll {n k : ℕ} (hk : k<n) (N : ℕ) :
    (∫ ω, pay k (fun _ => 1) N 1 ω ∂law n) + 1 ≤
      ∫ ω, pay k (fun _ => 1) (N+(1+N*n)) 1 ω ∂law n := by
  let M := 1+N*n
  have hn : 0<n := by omega
  have hp := cylinder_integrable hn N (pathPay k (fun _ => 1) N 1)
  have hr := cylinder_integrable hn N (fun w => (remaining k N 1 w : ℝ))
  have hq := expected_queue hk N 1
  calc
    _ ≤ (∫ ω, pay k (fun _ => 1) N 1 ω ∂law n) +
        ∫ ω, (remaining k N 1 (initialWord N ω) : ℝ) ∂law n := by gcongr; exact_mod_cast hq
    _ = _ := (integral_add hp hr).symm
    _ ≤ _ := by
      apply integral_mono (hp.add hr) (cylinder_integrable hn _ (pathPay k (fun _ => 1) _ 1))
      intro ω
      change pay k (fun _ => 1) N 1 ω + _ ≤ pay k (fun _ => 1) (N+M) 1 ω
      rw [turns_append]
      apply add_le_add_right
      have hg := guaranteed k M (remaining k N 1 (initialWord N ω))
        (initialWord M (fun j => ω (N+j)))
      rwa [min_eq_right (queue_bound k N 1 _)] at hg

lemma unbounded_lifetime {n k : ℕ} (hk : k<n) :
    (∫⁻ ω, lifetime k 1 ω ∂law n) = ⊤ := by
  have hu (m : ℕ) : ∃ N : ℕ, (m:ℝ) ≤ ∫ ω, pay k (fun _ => 1) N 1 ω ∂law n := by
    induction m with
    | zero => exact ⟨0, by simp [pay, pathPay]⟩
    | succ m ih =>
      obtain ⟨N,hN⟩ := ih
      refine ⟨_, le_trans ?_ (extra_roll hk N)⟩
      push_cast; linarith
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  apply iSup_le
  intro m
  obtain ⟨N,hN⟩ := hu m
  calc
    (m:ℝ≥0∞) = ENNReal.ofReal (m:ℝ) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal hN
    _ = _ := ofReal_integral_eq_lintegral_ofReal (cylinder_integrable (by omega : 0<n) N
      (pathPay k (fun _ => 1) N 1)) (ae_of_all _ fun ω => turns_nonneg _ _ _ _)
    _ ≤ _ := lintegral_mono fun ω => le_iSup (fun j => ENNReal.ofReal (pay k (fun _ => 1) j 1 ω)) N

lemma terminal_word {n : ℕ} (k N s : ℕ) (ω : ℕ → Fin n)
    (h : remaining k N s (initialWord N ω) = 0) :
    ∃ m : ℕ, (∀ L : ℕ, pay k (fun _ => 1) L s ω = (min L m : ℕ)) ∧
      ∀ f : ℕ → ℝ, pay k f m s ω = ∑ i : Fin m, f ((ω i.val).val+1) := by
  induction N generalizing s ω with
  | zero =>
    change s=0 at h
    subst s
    exact ⟨0, by simp [pay, empty_pay], by simp [pay, pathPay]⟩
  | succ N ih =>
    cases s with
    | zero => exact ⟨0, by simp [pay, empty_pay], by simp [pay, pathPay]⟩
    | succ s =>
      let v := fun j : ℕ => ω (j+1)
      obtain ⟨m,hm,hf⟩ := ih (move k (s+1) ((ω 0).val+1)) v h
      refine ⟨m+1, ?_, ?_⟩
      · intro L
        cases L with
        | zero => simp [pay, pathPay]
        | succ L =>
          change alive (s+1)*1 + pay k (fun _ => 1) L (move k (s+1) ((ω 0).val+1)) v = _
          rw [hm]
          simp [alive, Nat.succ_min_succ, add_comm]
      · intro f
        rw [Fin.sum_univ_succ]
        change alive (s+1)*f ((ω 0).val+1) + pay k f m (move k (s+1) ((ω 0).val+1)) v = _
        rw [hf]
        simp [alive, v]

lemma terminal_score {n : ℕ} (k : ℕ) (ω : ℕ → Fin n) (ht : ω ∈ terminates k 1) :
    DieDriftLaw.partialSum (score k) (firstHit k 1 ω) ω = cash k ω := by
  obtain ⟨N,hN⟩ := Set.mem_iUnion.mp ht
  obtain ⟨m,h,hf⟩ := terminal_word k N 1 ω hN
  have hl : lifetime k 1 ω = m := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rw [h]
      simpa only [ENNReal.ofReal_natCast] using (Nat.cast_le.mpr (min_le_right i m) : ((min i m : ℕ):ℝ≥0∞) ≤ m)
    · have he := le_iSup (fun i => ENNReal.ofReal (pay k (fun _ => 1) i 1 ω)) m
      simpa only [h m, min_self, ENNReal.ofReal_natCast, lifetime] using he
  have hit : firstHit k 1 ω = m := by simp [firstHit, hl]
  rw [cash, hit, hf]
  rfl

lemma parts_ae {n : ℕ} (k : ℕ) (sgn : ℝ) (value : ℝ≥0∞)
    (ht : ∀ᵐ ω ∂law n, ω ∈ terminates k 1) :
    terminalPart k sgn value =ᵐ[law n] fun ω => ENNReal.ofReal (sgn * cash k ω) := by
  filter_upwards [ht] with ω h
  simp [terminalPart, DieDriftLaw.onInfinite, h, terminal_score k ω h]

lemma diagonal_stops (n : ℕ) (ω : ℕ → Fin n) : ω ∈ terminates n 1 := by
  apply Set.mem_iUnion.mpr
  refine ⟨1, ?_⟩
  change move n 1 ((ω 0).val+1) = 0
  simp [move, children, Nat.succ_le_of_lt (ω 0).isLt]

lemma diagonal_positive {n : ℕ} (hn : 0<n) : finitePositive n n := by
  have hl (ω : ℕ → Fin n) : lifetime n 1 ω = 1 := by
    apply le_antisymm
    · apply iSup_le
      intro N
      cases N <;> simp [pay, pathPay, alive, move, children, initialWord,
        Nat.succ_le_of_lt (ω 0).isLt, empty_pay]
    · exact le_trans (by simp [pay, all_good_turns]) (le_iSup
        (fun i => ENNReal.ofReal (pay n (fun _ => 1) i 1 ω)) 1)
  have hc : cash (n:=n) n = pay n (gain n) 1 1 := by
    funext ω
    simp [cash, firstHit, hl]
  refine ⟨ae_of_all _ (diagonal_stops n), ?_, ?_⟩
  · rw [hc]
    exact cylinder_integrable hn _ _
  · rw [hc, (diagonal hn).2.2 0]
    positivity

open DieExtinction Filter

lemma pgf_mono {n k : ℕ} {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    pgf n k a ≤ pgf n k b := by
  unfold pgf
  gcongr with i hi

lemma depth_step (n k j : ℕ) : byDepth n k (j+1) = pgf n k (byDepth n k j) := by
  exact Function.iterate_succ_apply' .. 

lemma depth_bounds {n k : ℕ} (hn : 0<n) (hk : k≤n) (j : ℕ) :
    0≤byDepth n k j ∧ byDepth n k j≤1 := by
  induction j with
  | zero => simp [byDepth, generation]
  | succ j ih =>
    rw [depth_step]
    constructor
    · unfold pgf
      exact div_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => pow_nonneg ih.1 i)) (by positivity)
    · apply (pgf_mono ih.1 ih.2).trans
      simp [pgf, Nat.cast_sub hk, hn.ne']

lemma pgf_fixed {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    0 ≤ q n k ∧ q n k ≤ 1 ∧ pgf n k (q n k) = q n k := by
  have hb : BddAbove (Set.range (byDepth n k)) :=
    ⟨1, by rintro _ ⟨j,rfl⟩; exact (depth_bounds hn hk j).2⟩
  have hm : Monotone (byDepth n k) := by
    apply monotone_nat_of_le_succ
    intro j
    induction j with
    | zero => exact (depth_bounds hn hk 1).1
    | succ j ih =>
      rw [depth_step n k (j+1), depth_step n k j]
      exact pgf_mono (depth_bounds hn hk j).1 (by simpa only [← depth_step] using ih)
  have lim : Tendsto (byDepth n k) atTop (𝓝 (q n k)) := tendsto_atTop_ciSup hm hb
  have hc : Continuous (pgf n k) := by unfold pgf; fun_prop
  refine ⟨(depth_bounds hn hk 0).1.trans (le_ciSup hb 0), ciSup_le (fun j => (depth_bounds hn hk j).2), ?_⟩
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp lim)
    (show Tendsto (pgf n k ∘ byDepth n k) atTop (𝓝 (q n k)) from
      (lim.comp (tendsto_add_atTop_nat 1) : Tendsto (fun j => byDepth n k (j+1)) _ _)
      |> fun h => h.congr (fun j => depth_step n k j))

lemma pgf_factor {n k : ℕ} (hn : 0<n) (hk : k≤n) (x : ℝ) :
    (∑ i ∈ Finset.Ioc k n, ∑ j ∈ Finset.range i, x^j)*(1-x) = (n:ℝ)*(1-pgf n k x) := by
  rw [Finset.sum_mul]
  simp_rw [geom_sum_mul_neg]
  rw [Finset.sum_sub_distrib]
  simp [pgf, Nat.cast_sub hk, field]
  ring

/-- The iterated offspring generating function has limit one exactly in the
subcritical and critical cases. -/
lemma q_criterion {n k : ℕ} (h1 : 1≤k) (hk : k≤n) : q n k = 1 ↔ n-1≤k := by
  have hn : 0<n := by omega
  obtain ⟨hq0,hq1,hfix⟩ := pgf_fixed hn hk
  constructor
  · contrapose!
    intro h
    let G := fun x : ℝ => ∑ i ∈ Finset.Ioc k n, ∑ j ∈ Finset.range i, x^j
    have hc : Continuous G := by dsimp [G]; fun_prop
    have hg : (n:ℝ) < G 1 := by
      simp [G]
      have hs : {n-1,n} ⊆ Finset.Ioc k n := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Ioc]
        omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)) hs
        (fun _ _ _ => by positivity)
      rw [Finset.sum_pair (by omega : n-1≠n)] at hsum
      have hpos : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n-1)
      linarith
    have he : ∀ᶠ x in 𝓝 (1:ℝ), (n:ℝ)<G x := hc.continuousAt (IsOpen.mem_nhds isOpen_Ioi hg)
    have hpos : ∀ᶠ x in 𝓝 (1:ℝ), 0<x := Ioi_mem_nhds (by norm_num)
    obtain ⟨r,hr,hr0,hrg⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually
      (hpos.and he)).exists
    have hr' : pgf n k r ≤ r := by
      have eqn := pgf_factor hn hk r
      change G r * (1-r) = _ at eqn
      have hmul := mul_lt_mul_of_pos_right hrg (sub_pos.mpr hr)
      nlinarith [show (0:ℝ)<n by positivity]
    have hb (j : ℕ) : byDepth n k j ≤ r := by
      induction j with
      | zero => exact hr0.le
      | succ j ih => rw [depth_step]; exact (pgf_mono (depth_bounds hn hk j).1 ih).trans hr'
    exact ne_of_lt ((ciSup_le hb).trans_lt hr)
  · intro h
    by_cases eq : k=n
    · subst k
      simpa [pgf, hn.ne'] using hfix.symm
    · obtain rfl : n=k+1 := by omega
      by_contra hne
      have hlt := lt_of_le_of_ne hq1 hne
      have fac := pgf_factor hn hk (q (k+1) k)
      rw [hfix] at fac
      simp only [Nat.Ioc_succ_singleton, Finset.sum_singleton] at fac
      have hh : (∑ j ∈ Finset.range (k+1), q (k+1) k ^ j) < (k+1:ℕ) := by
        calc
          _ < ∑ _j ∈ Finset.range (k+1), (1:ℝ) := by
            apply Finset.sum_lt_sum (fun j _ => pow_le_one₀ hq0 hq1)
            exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩
          _ = _ := by simp
      exact (ne_of_lt (mul_lt_mul_of_pos_right hh (sub_pos.mpr hlt))) fac

lemma measurable_cash (n k : ℕ) : Measurable (cash (n:=n) k) := by
  have hp (f : ℕ → ℝ) (N : ℕ) : Measurable (pay (n:=n) k f N 1) :=
    (measurable_of_finite (pathPay k f N 1 (n:=n))).comp
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hl : Measurable (lifetime (n:=n) k 1) :=
    Measurable.iSup fun N => (hp _ N).ennreal_ofReal
  have hh : Measurable (firstHit (n:=n) k 1) := by unfold firstHit; fun_prop
  have hf : Measurable (fun p : (ℕ → Fin n) × ℕ => pay k (gain k) p.2 1 p.1) :=
    measurable_from_prod_countable_left (hp _)
  exact hf.comp (measurable_id.prodMk hh)

lemma summable_atoms {α : Type*} [MeasurableSpace α] {μ : Measure α} (X : α → ℝ)
    (hX : Measurable X) (hfin : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≠ ⊤) :
    Summable (fun j : ℕ => (j+2:ℝ) * μ.real {ω | X ω = (j+2:ℝ)}) := by
  classical
  let A := fun j : ℕ => {ω | X ω = (j+2:ℝ)}
  have hA (j : ℕ) : MeasurableSet (A j) := measurableSet_eq_fun hX measurable_const
  let g := fun j : ℕ => (A j).indicator (fun _ => ((j+2 : ℕ):ℝ≥0∞))
  have gmeas (j : ℕ) : Measurable (g j) := measurable_const.indicator (hA j)
  have hb (ω : α) : (∑' j, g j ω) ≤ ENNReal.ofReal (X ω) := by
    by_cases he : ∃ j, ω ∈ A j
    · obtain ⟨i,hi⟩ := he
      have hz (j : ℕ) (hj : j≠i) : g j ω = 0 := by
        apply Set.indicator_of_notMem
        have hv : X ω = (i+2:ℝ) := hi
        change ¬X ω = (j+2:ℝ)
        rw [hv]
        exact fun h => hj (by exact_mod_cast (show (j:ℝ)=i by linarith))
      rw [tsum_eq_single i hz]
      have hv : X ω = (i+2:ℝ) := hi
      rw [show g i ω = ((i+2:ℕ):ℝ≥0∞) from Set.indicator_of_mem hi _, hv]
      norm_cast
    · have hz (j : ℕ) : g j ω = 0 := Set.indicator_of_notMem (fun hj => he ⟨j,hj⟩) _
      simp [hz]
  have ht : (∑' j : ℕ, ((j+2 : ℕ):ℝ≥0∞)*μ (A j)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfin
    calc
      _ = ∑' j, ∫⁻ ω, g j ω ∂μ := tsum_congr fun j => (lintegral_indicator_const (hA j) _).symm
      _ = _ := (lintegral_tsum fun j => (gmeas j).aemeasurable).symm
      _ ≤ _ := lintegral_mono hb
  apply (ENNReal.summable_toReal ht).congr
  intro j
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp [A, Measure.real]

/-- The critical three-face mass function alone forces two divergent one-sided means. -/
lemma critical_tail
    (pmf : ∀ z : ℤ, (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1))) (e : ℤ) (he : e=1 ∨ e= -1) :
    (∫⁻ ω, ENNReal.ofReal ((e:ℝ) * cash (n:=3) 2 ω) ∂law 3) = ⊤ := by
  by_contra hf
  let C : ℝ := 6*Real.sqrt 3 / (225*Real.pi)
  have hC : 0<C := by dsimp [C]; positivity
  have S := summable_atoms (fun ω => (e:ℝ)*cash (n:=3) 2 ω)
    (measurable_const.mul (measurable_cash 3 2)) hf
  have lb (j : ℕ) : C/(j+2:ℝ) ≤ (j+2:ℝ)*(law 3).real {ω | (e:ℝ)*cash (n:=3) 2 ω=(j+2:ℝ)} := by
    have hset : {ω | (e:ℝ)*cash (n:=3) 2 ω=(j+2:ℝ)} =
        {ω | cash (n:=3) 2 ω = ((e*(j+2:ℤ):ℤ):ℝ)} := by
      ext ω
      rcases he with rfl|rfl <;> simp <;> constructor <;> intro h <;> linarith
    rw [hset, pmf]
    push_cast
    let u : ℝ := j+2
    have hu : 2≤u := by dsimp [u]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hu' : 0<u := by linarith
    have hd : 0 < 9*(2*((e:ℝ)*u)-3)^2-1 := by
      rcases he with rfl|rfl <;> norm_num <;> nlinarith [sq_nonneg (u-2)]
    have hupp : 9*(2*((e:ℝ)*u)-3)^2-1 ≤ 225*u^2 := by
      rcases he with rfl|rfl <;> norm_num <;> nlinarith [sq_nonneg (u-2)]
    change C/u ≤ u * (6*Real.sqrt 3/(Real.pi*(9*(2*((e:ℝ)*u)-3)^2-1)))
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos Real.pi_pos hd), div_mul_eq_mul_div, div_le_iff₀ hu']
    calc
      _ ≤ C*(Real.pi*(225*u^2)) := by gcongr
      _ = _ := by dsimp [C]; field_simp
  have Sh := S.of_nonneg_of_le (fun j : ℕ => (by positivity : 0≤C/(j+2:ℝ))) lb
  have Sc := Sh.mul_left C⁻¹
  have S' : Summable (fun j : ℕ => 1 / ((j+2:ℕ):ℝ)) := by
    apply Sc.congr
    intro j
    push_cast
    field_simp [hC.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp S')

lemma offspring_sum (n k : ℕ) (hk : k≤n) (r : ℝ) :
    (∑ x : Fin n, r^(children k (x.val+1))) = k + ∑ i ∈ Finset.Ioc k n, r^i := by
  induction n with
  | zero =>
    obtain rfl : k=0 := by omega
    simp
  | succ n ih =>
    by_cases he : k=n+1
    · subst k
      have hz (x : Fin (n+1)) : children (n+1) (x.val+1)=0 := by
        simp [children, Nat.succ_le_of_lt x.isLt]
      simp [hz]
    · have hkn : k≤n := by omega
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih hkn]
      have hi : Finset.Ioc k (n+1) = insert (n+1) (Finset.Ioc k n) := by
        ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hi]
      simp [children, show ¬ n+1≤k by omega, add_comm, add_left_comm, add_assoc]

lemma generating_step {n k : ℕ} (_hn : 0<n) (hk : k≤n) (s : ℕ) (r : ℝ) :
    (n:ℝ)⁻¹*(∑ x : Fin n, r^(move k (s+1) (x.val+1))) = r^s * pgf n k r := by
  simp only [move, pow_add, ← Finset.mul_sum, offspring_sum n k hk, pgf]
  ring

lemma empty_probability {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    (law n).real (emptyAt k N s) = (n:ℝ)⁻¹^N *
      ∑ w : Word n N, (if remaining k N s w=0 then (1:ℝ) else 0) := by
  classical
  have hm : Measurable (@initialWord n N) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hs : MeasurableSet (emptyAt (n:=n) k N s) :=
    (((measurable_of_finite (remaining k N s (n:=n))).comp hm) (measurableSet_singleton 0))
  rw [← integral_indicator_one hs]
  rw [← wordIntegral n N hn (fun w => if remaining k N s w=0 then 1 else 0)]
  apply integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases h : remaining k N s (initialWord N ω)=0 <;> simp [Set.indicator, emptyAt, h]

lemma empty_step {n : ℕ} (hn : 0<n) (k N s : ℕ) :
    (law n).real (emptyAt k (N+1) s) =
      (n:ℝ)⁻¹ * ∑ x : Fin n, (law n).real (emptyAt k N (move k s (x.val+1))) := by
  classical
  simp_rw [empty_probability hn]
  let e := Fin.consEquiv (fun _ : Fin (N+1) => Fin n)
  have tail (x : Fin n) (w : Word n N) : Fin.tail (e (x,w)) = w := Fin.tail_cons _ _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [remaining, tail, e, Fin.consEquiv_apply, Fin.cons_zero, ← Finset.mul_sum, pow_succ]
  ring

lemma queue_zero {n : ℕ} (k N : ℕ) (w : Word n N) : remaining k N 0 w=0 := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih _

lemma extinction_sandwich {n k : ℕ} (hn : 0<n) (hk : k≤n) {t r : ℝ}
    (ht0 : 0≤t) (ht1 : t≤1) (hr0 : 0≤r) (hr1 : r≤1) (hfix : t*pgf n k r=r)
    (N s : ℕ) :
    r^s ≤ (law n).real (emptyAt k N s) + t^N ∧
    (law n).real (emptyAt k N s) ≤ (q n k)^s := by
  let := atomProb n hn
  have : IsProbabilityMeasure (law n) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨hq0,hq1,hq⟩ := pgf_fixed hn hk
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => simp [emptyAt, remaining]
    | succ s =>
      simp [emptyAt, remaining, pow_le_one₀ hr0 hr1, pow_nonneg hq0]
  | succ N ih =>
    cases s with
    | zero =>
      have he : emptyAt (n:=n) k (N+1) 0=Set.univ := by ext; simp [emptyAt, queue_zero]
      simp [he, pow_nonneg ht0]
    | succ s =>
      rw [empty_step hn]
      let P := fun x : Fin n => (law n).real (emptyAt k N (move k (s+1) (x.val+1)))
      have bav := Finset.sum_le_sum (fun (x : Fin n) (_ : x∈Finset.univ) =>
        (ih (move k (s+1) (x.val+1))).1)
      change (∑ x : Fin n, r^(move k (s+1) (x.val+1))) ≤ ∑ x, (P x + t^N) at bav
      change r^(s+1) ≤ (n:ℝ)⁻¹ * ∑ x, P x + t^(N+1) ∧ _
      constructor
      · calc
          _ = t*((n:ℝ)⁻¹ * ∑ x : Fin n, r^(move k (s+1) (x.val+1))) := by
            rw [generating_step hn hk, pow_succ]; linear_combination -(r^s)*hfix
          _ ≤ t*((n:ℝ)⁻¹ * ∑ x, (P x + t^N)) := by gcongr
          _ = t*((n:ℝ)⁻¹ * ∑ x, P x) + t^(N+1) := by
            simp [Finset.sum_add_distrib, field]; ring
          _ ≤ _ := by
            apply add_le_add_left
            apply mul_le_of_le_one_left _ ht1
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ENNReal.toReal_nonneg)
      · calc
          _ ≤ (n:ℝ)⁻¹ * ∑ x : Fin n, (q n k)^(move k (s+1) (x.val+1)) := by
            gcongr with x
            exact (ih _).2
          _ = _ := by rw [generating_step hn hk, hq, pow_succ]

lemma empty_increasing {n : ℕ} (k s : ℕ) : Monotone (fun j => emptyAt (n:=n) k j s) := by
  apply monotone_nat_of_le_succ
  intro N ω h
  change remaining k (N+1) s (initialWord (N+1) ω) = 0
  change remaining k N s (initialWord N ω) = 0 at h
  induction N generalizing s ω with
  | zero => change s=0 at h; subst s; exact queue_zero .. 
  | succ N ih => exact ih (ω := fun j => ω (j+1)) (move k s ((ω 0).val+1)) h

lemma discounted_root {n k : ℕ} (hn : 0<n) (hk : k≤n) {t : ℝ} (ht : t∈Set.Icc 0 1) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, t*pgf n k r = r := by
  let F := fun x : ℝ => t*pgf n k x-x
  have hc : Continuous F := by dsimp [F, pgf]; fun_prop
  have h0 : 0≤F 0 := by
    dsimp [F]; rw [sub_zero]
    apply mul_nonneg ht.1
    unfold pgf
    positivity
  have h1 : F 1≤0 := by simpa [F, pgf, Nat.cast_sub hk, hn.ne'] using sub_nonpos.mpr ht.2
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hc.continuousOn ⟨h1,h0⟩
  exact ⟨r,hr,sub_eq_zero.mp he⟩

lemma termination_probability {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    (law n).real (terminates k 1) = q n k := by
  let := atomProb n hn
  have : IsProbabilityMeasure (law n) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  obtain ⟨hq0,hq1,hq⟩ := pgf_fixed hn hk
  let P := (law n).real (terminates k 1)
  change P = _
  apply le_antisymm
  · have hm := tendsto_measure_iUnion_atTop (μ := law n) (empty_increasing k 1)
    have lim : Tendsto (fun N => (law n).real (emptyAt k N 1)) atTop (𝓝 P) :=
      (ENNReal.continuousAt_toReal (measure_ne_top (law n) _)).tendsto.comp hm
    apply le_of_tendsto' lim
    intro N
    simpa using (extinction_sandwich hn hk (t:=1) zero_le_one le_rfl hq0 hq1
      (by simpa using hq) N 1).2
  · apply ciSup_le
    intro j
    let A := fun (t : ℝ) (i : ℕ) => (fun x : ℝ => t*pgf n k x)^[i] 0
    have hc (i : ℕ) : Continuous (fun t => A t i) := by
      induction i with
      | zero => exact continuous_const
      | succ i ih =>
        have eqn (t : ℝ) : A t (i+1) = t*pgf n k (A t i) := Function.iterate_succ_apply' ..
        simp_rw [eqn]
        exact continuous_id.mul ((show Continuous (pgf n k) by unfold pgf; fun_prop).comp ih)
    have lim : Tendsto (fun t => A t j) (𝓝[<] (1:ℝ)) (𝓝 (A 1 j)) :=
      (hc j).continuousAt.continuousWithinAt
    have finish : A 1 j = byDepth n k j := by simp [A, byDepth, generation]
    rw [← finish]
    apply le_of_tendsto lim
    have hpos : ∀ᶠ t in 𝓝[<] (1:ℝ), 0<t := nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht0 ht1
    obtain ⟨r,hr,hfix⟩ := discounted_root hn hk ⟨ht0.le,ht1.le⟩
    have hb (i : ℕ) : 0≤A t i ∧ A t i≤r := by
      induction i with
      | zero => exact ⟨le_rfl,hr.1⟩
      | succ i ih =>
        rw [show A t (i+1) = t*pgf n k (A t i) from Function.iterate_succ_apply' ..]
        constructor
        · apply mul_nonneg ht0.le
          unfold pgf
          exact div_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg ih.1 _)) (by positivity)
        · exact (mul_le_mul_of_nonneg_left (pgf_mono ih.1 ih.2) ht0.le).trans_eq hfix
    apply (hb j).2.trans
    have hl : Tendsto (fun N : ℕ => P+t^N) atTop (𝓝 (P+0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1)
    rw [add_zero] at hl
    apply ge_of_tendsto' hl
    intro N
    have h := (extinction_sandwich hn hk ht0.le ht1.le hr.1 hr.2 hfix N 1).1
    rw [pow_one] at h
    exact h.trans (add_le_add_left (measureReal_mono (μ := law n) (Set.subset_iUnion (fun j => emptyAt k j 1) N) (measure_ne_top _ _)) _)

/-- Signed terminal tails for a nonzero mean increment. -/
def H1 : Prop := ∀ n k : ℕ, 1≤k → k<n → ∀ sgn : ℝ, 0 < sgn*drift n k →
    (∫⁻ ω, terminalPart (n:=n) k (-sgn) 0 ω ∂law n)<⊤ ∧
    (∫⁻ ω, terminalPart (n:=n) k sgn ⊤ ω ∂law n)=⊤

/-- Oscillation of the unstopped centered face sums. -/
def H2 : Prop := ∀ n k : ℕ, 1≤k → k<n → drift n k=0 → ∀ᵐ ω ∂law n,
    let S := fun N => (DieDriftLaw.partialSum (score k) N ω : EReal)
    limsup S atTop = ⊤ ∧ liminf S atTop = ⊥

/-- Exact lattice masses for the critical three-face die. -/
def H3 : Prop := ∀ z : ℤ, (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
    6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1))

lemma finite_only (tails : H1) (mass : H3) {n k : ℕ} (h1 : 1≤k) (hk : k≤n) :
    finitePositive n k ↔ k=n := by
  have hn : 0<n := by omega
  let := atomProb n hn
  have : IsProbabilityMeasure (law n) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  refine ⟨?_, fun e => by subst k; exact diagonal_positive hn⟩
  rintro ⟨ht,hi,_⟩
  by_contra he
  have hkn : k<n := by omega
  have prob : (law n).real (terminates k 1) = 1 := by
    have eqn : terminates (n:=n) k 1 =ᵐ[law n] Set.univ := eventuallyEq_univ.mpr ht
    rw [measureReal_congr eqn]
    simp
  have hcrit := (q_criterion h1 hk).mp ((termination_probability hn hk).symm.trans prob)
  have hn' : n=k+1 := by omega
  by_cases hd : drift n k = 0
  · have hk2 : k=2 := by
      subst n
      unfold drift at hd
      have hh := (div_eq_zero_iff.mp hd).resolve_right (by positivity)
      push_cast at hh
      have hs : (k:ℝ)=2 := by
        have := Nat.cast_nonneg (α:=ℝ) k
        nlinarith [show ((k:ℝ)-2)*((k:ℝ)+1)=0 by linarith only [hh]]
      exact_mod_cast hs
    subst k; subst n
    have bad := critical_tail mass 1 (Or.inl rfl)
    simp only [Int.cast_one, one_mul] at bad
    exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt hi.2).ne bad
  · have hs : 0 < drift n k * drift n k := mul_self_pos.mpr hd
    have bad := (tails n k h1 hkn (drift n k) hs).2
    rw [lintegral_congr_ae (parts_ae k (drift n k) ⊤ ht)] at bad
    exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hi.const_mul (drift n k)).2).ne bad

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_379086.main := by
  intro tails osc mass
  refine ⟨?_, fun _ hn => diagonal hn, mass, ?_, ?_⟩
  · intro n k h1 hk
    have hn : 0<n := by omega
    have hp := termination_probability hn hk
    refine ⟨finite_only tails mass h1 hk, hp, hp ▸ q_criterion h1 hk, positive_horizon hn hk,
      unbounded_lifetime, tails n k h1, ?_⟩
    intro hd
    have hkn : k<n := by
      by_contra! h
      have eqn : k=n := by omega
      rw [eqn, diagonal_drift hn] at hd
      linarith [(show (0:ℝ)<n by positivity)]
    filter_upwards [osc n k h1 hkn hd] with ω h
    refine ⟨h.1,h.2,?_⟩
    rintro ⟨y,hy⟩
    exact top_ne_bot (h.1.symm.trans (hy.limsup_eq.trans (hy.liminf_eq.symm.trans h.2)))
  · simpa using critical_tail mass 1 (Or.inl rfl)
  · simpa using critical_tail mass (-1) (Or.inr rfl)

end OMA.R_mo_379086_R1
