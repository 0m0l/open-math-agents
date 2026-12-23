import OMAStatements.S_mo_236595

open OMA.S_mo_236595

namespace OMA.P_mo_236595

open Filter Topology

theorem scalar (s : ℕ → ℝ)
    (h : ∀ k j : ℕ → ℕ, StrictMono k → StrictMono j →
      Summable (fun n => |s (k n) - s (j n)| ^ (2 : ℕ))) :
    ∃ L : ℝ, Summable (fun n => (s n - L) ^ 2) := by
  have hc : CauchySeq s := by
    by_contra hc
    rw [Metric.cauchySeq_iff'] at hc
    push Not at hc
    obtain ⟨ε, hε, hN⟩ := hc
    choose g hg using hN
    let j : ℕ → ℕ := fun i => Nat.rec 0 (fun _ m => g m + 1) i
    have hjs : ∀ i, j (i + 1) = g (j i) + 1 := fun i => rfl
    have hj : StrictMono j := strictMono_nat_of_lt_succ fun i => by
      rw [hjs]; have := (hg (j i)).1; omega
    have hk : StrictMono (fun i => g (j i)) := strictMono_nat_of_lt_succ fun i => by
      have h1 := (hg (j (i + 1))).1; have h2 := hjs i; show g (j i) < g (j (i + 1)); omega
    have hT := (h _ _ hk hj).tendsto_atTop_zero
    obtain ⟨i, hi⟩ := ((tendsto_order.1 hT).2 (ε ^ 2) (by positivity)).exists
    have h2 : ε ≤ |s (g (j i)) - s (j i)| := by
      have := (hg (j i)).2; rwa [Real.dist_eq] at this
    have : ε ^ 2 ≤ |s (g (j i)) - s (j i)| ^ 2 := pow_le_pow_left₀ hε.le h2 2
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, ?_⟩
  have hev : ∀ n : ℕ, ∀ᶠ k in atTop, |s k - L| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
    filter_upwards [Metric.tendsto_nhds.1 hL _ hp] with k hk
    exact (by rw [Real.dist_eq] at hk; exact hk.le)
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_eventually hev
  have h1 : Summable (fun n => (s n - s (φ n)) ^ 2) := by
    have := h id φ strictMono_id hφ
    simpa [sq_abs] using this
  have h2 : Summable (fun n => (s (φ n) - L) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    have hb := hφP n
    have : (s (φ n) - L) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    calc (s (φ n) - L) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := this
      _ = (1 / 4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((h1.mul_left 2).add (h2.mul_left 2))
  have e : s n - L = (s n - s (φ n)) + (s (φ n) - L) := by ring
  rw [e]
  nlinarith [sq_nonneg ((s n - s (φ n)) - (s (φ n) - L))]

theorem general (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsWeaklyTwoSequentiallyComplete X := by
  intro x hx
  have hs : ∀ f : StrongDual ℝ X, ∃ L : ℝ, Summable (fun n => (f (x n) - L) ^ 2) := by
    intro f
    refine scalar (fun n => f (x n)) (fun k j hk hj => ?_)
    have := hx k j hk hj f
    simpa [map_sub] using this
  choose L hL using hs
  set S : StrongDual ℝ X → ℝ := fun f => ∑' n, (f (x n) - L f) ^ 2 with hSdef
  have hS0 : ∀ f, 0 ≤ S f := fun f => tsum_nonneg fun _ => sq_nonneg _
  let z : ℕ → X := fun N => ((N : ℝ) + 1)⁻¹ • ∑ n ∈ Finset.range (N + 1), x n
  let a : ℕ → ℝ := fun N => Real.sqrt (1 / ((N : ℝ) + 1))
  have ha0 : ∀ N, 0 < a N := fun N => Real.sqrt_pos.2 (by positivity)
  have key : ∀ f : StrongDual ℝ X, ∀ N, |f (z N) - L f| ≤ Real.sqrt (S f) * a N := by
    intro f N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have e : f (z N) - L f =
        ((N : ℝ) + 1)⁻¹ * ∑ n ∈ Finset.range (N + 1), (f (x n) - L f) := by
      simp only [z]
      rw [map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.range (N + 1))
      (f := fun n => f (x n) - L f)
    rw [Finset.card_range] at cs
    push_cast at cs
    have hle : ∑ n ∈ Finset.range (N + 1), (f (x n) - L f) ^ 2 ≤ S f :=
      (hL f).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have hsq : (f (z N) - L f) ^ 2 ≤ S f * (1 / ((N : ℝ) + 1)) := by
      rw [e, mul_pow]
      have h3 : (∑ n ∈ Finset.range (N + 1), (f (x n) - L f)) ^ 2 ≤ ((N : ℝ) + 1) * S f :=
        cs.trans (mul_le_mul_of_nonneg_left hle hN.le)
      calc ((N : ℝ) + 1)⁻¹ ^ 2 * (∑ n ∈ Finset.range (N + 1), (f (x n) - L f)) ^ 2
          ≤ ((N : ℝ) + 1)⁻¹ ^ 2 * (((N : ℝ) + 1) * S f) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = S f * (1 / ((N : ℝ) + 1)) := by field_simp
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hS0 f)] at this
  let g : ℕ × ℕ → StrongDual ℝ (StrongDual ℝ X) := fun p =>
    (a p.1 + a p.2)⁻¹ • NormedSpace.inclusionInDoubleDual ℝ X (z p.1 - z p.2)
  have hg : ∀ p f, g p f = (a p.1 + a p.2)⁻¹ * (f (z p.1) - f (z p.2)) := by
    intro p f
    simp [g, NormedSpace.dual_def]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) (fun f => by
    refine ⟨Real.sqrt (S f), fun p => ?_⟩
    have hpos : 0 < a p.1 + a p.2 := add_pos (ha0 _) (ha0 _)
    rw [hg, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hpos)]
    have h1 := key f p.1
    have h2 := key f p.2
    have : |f (z p.1) - f (z p.2)| ≤ Real.sqrt (S f) * (a p.1 + a p.2) := by
      calc |f (z p.1) - f (z p.2)| = |(f (z p.1) - L f) - (f (z p.2) - L f)| := by ring_nf
        _ ≤ |f (z p.1) - L f| + |f (z p.2) - L f| := abs_sub _ _
        _ ≤ _ := by nlinarith
    rw [inv_mul_le_iff₀ hpos]
    linarith)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0))
  have hzz : ∀ N M, ‖z N - z M‖ ≤ C * (a N + a M) := by
    intro N M
    have hpos : 0 < a N + a M := add_pos (ha0 _) (ha0 _)
    refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) (fun f => ?_)
    have h1 : ‖g (N, M) f‖ ≤ C * ‖f‖ :=
      ((g (N, M)).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    rw [hg, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hpos)] at h1
    rw [map_sub, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ hpos] at h1
    simp only at h1
    linarith
  have hat : Tendsto a atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.sqrt_zero] at this; exact this
  have hmono : ∀ N n, N ≤ n → a n ≤ a N := by
    intro N n hNn
    apply Real.sqrt_le_sqrt
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hNn 1
  have hz : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N => C * (2 * a N)) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      refine (hzz n m).trans ?_
      have := hmono N n hn
      have := hmono N m hm
      nlinarith
    · simpa using (hat.const_mul 2).const_mul C
  obtain ⟨a0, ha0'⟩ := cauchySeq_tendsto_of_complete hz
  refine ⟨a0, fun f => ?_⟩
  have hfz : Tendsto (fun N => f (z N)) atTop (𝓝 (L f)) := by
    have : Tendsto (fun N => f (z N) - L f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => Real.sqrt (S f) * a N) (fun N => ?_) ?_
      · rw [Real.norm_eq_abs]; exact key f N
      · simpa using hat.const_mul (Real.sqrt (S f))
    simpa using this.add_const (L f)
  have hfa : f a0 = L f := tendsto_nhds_unique ((f.continuous.tendsto a0).comp ha0') hfz
  show Summable (fun n => |f (x n - a0)| ^ (2 : ℕ))
  simpa [map_sub, sq_abs, hfa] using hL f

end OMA.P_mo_236595

theorem OMA.solution : type_of% @OMA.S_mo_236595.main := by
  exact OMA.P_mo_236595.general _
