import OMAReductions.R_mo_110601_R1
import Mathlib

-- Step mo-110601.R1.H1: Pick indices n_j increasing with seminorm distance below 2^-j beyond n_j and thresholds alpha_j increasing in the directed set; the increments truncated to beta above alpha_j are bounded by 2^-j everywhere, so v = u_(n_0) + their sum is defined pointwise; beyond alpha_m the partial sums telescope and |u_(n_m) - v| is at most 2 * 2^-m, which gives eventual boundedness of v and convergence of the whole Cauchy sequence.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_110601_R1.H1 := by
  show ∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ), (∀ k, OMA.S_mo_110601.EvBounded (u k)) → (∀ ε : ENNReal, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, OMA.S_mo_110601.lsn (u k - u l) < ε) → ∃ v : A → ℂ, OMA.S_mo_110601.EvBounded v ∧ Filter.Tendsto (fun k => OMA.S_mo_110601.lsn (u k - v)) Filter.atTop (nhds 0)
  intro A _ _ _ u hEB hC
  classical
  -- a small seminorm gives a pointwise bound far out
  have EXT : ∀ (f : A → ℂ) (r : ℝ), OMA.S_mo_110601.lsn f < ENNReal.ofReal r →
      ∃ α : A, ∀ β, α ≤ β → ‖f β‖ ≤ r := by
    intro f r h
    unfold OMA.S_mo_110601.lsn at h
    rw [iInf_lt_iff] at h
    obtain ⟨α, hα⟩ := h
    refine ⟨α, fun β hβ => ?_⟩
    have hle : ENNReal.ofReal ‖f β‖ ≤ ⨆ β : A, ⨆ (_ : α ≤ β), ENNReal.ofReal ‖f β‖ :=
      le_iSup₂ (f := fun β (_ : α ≤ β) => ENNReal.ofReal ‖f β‖) β hβ
    have hlt := lt_of_le_of_lt hle hα
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp hlt).le
  -- and a pointwise bound far out bounds the seminorm
  have BND : ∀ (f : A → ℂ) (r : ℝ) (α : A), (∀ β, α ≤ β → ‖f β‖ ≤ r) →
      OMA.S_mo_110601.lsn f ≤ ENNReal.ofReal r := by
    intro f r α h
    unfold OMA.S_mo_110601.lsn
    exact iInf_le_of_le α (iSup₂_le fun β hβ => ENNReal.ofReal_le_ofReal (h β hβ))
  have hpos : ∀ j : ℕ, (0 : ENNReal) < ENNReal.ofReal (((1 : ℝ) / 2) ^ j) := fun j =>
    ENNReal.ofReal_pos.mpr (by positivity)
  choose N hN using fun j : ℕ => hC (ENNReal.ofReal (((1 : ℝ) / 2) ^ j)) (hpos j)
  -- an increasing choice of indices
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, ∀ j, n j = ∑ i ∈ Finset.range (j + 1), N i := ⟨_, fun _ => rfl⟩
  have hNn : ∀ j, N j ≤ n j := by
    intro j
    rw [hn]
    exact Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hnn : ∀ j, n j ≤ n (j + 1) := by
    intro j
    rw [hn j, hn (j + 1), Finset.sum_range_succ _ (j + 1)]
    exact Nat.le_add_right _ _
  choose γ hγ using fun j : ℕ => EXT (u (n (j + 1)) - u (n j)) (((1 : ℝ) / 2) ^ j)
    (hN j (n (j + 1)) ((hNn j).trans (hnn j)) (n j) (hNn j))
  choose up hup1 hup2 using fun a b : A => exists_ge_ge a b
  -- an increasing choice of thresholds in the directed set
  obtain ⟨α, hα0, hαs⟩ : ∃ α : ℕ → A, α 0 = γ 0 ∧ ∀ j, α (j + 1) = up (α j) (γ (j + 1)) :=
    ⟨fun j => Nat.rec (motive := fun _ => A) (γ 0) (fun i a => up a (γ (i + 1))) j, rfl,
      fun _ => rfl⟩
  have hγα : ∀ j, γ j ≤ α j := by
    intro j
    cases j with
    | zero => exact le_of_eq hα0.symm
    | succ j =>
      rw [hαs]
      exact hup2 _ _
  have hαmono : Monotone α := monotone_nat_of_le_succ (fun j => by
    rw [hαs]
    exact hup1 _ _)
  -- truncated increments, uniformly small
  obtain ⟨d, hd⟩ : ∃ d : ℕ → A → ℂ, ∀ j β,
      d j β = if α j ≤ β then u (n (j + 1)) β - u (n j) β else 0 := ⟨_, fun _ _ => rfl⟩
  have hdb : ∀ j β, ‖d j β‖ ≤ ((1 : ℝ) / 2) ^ j := by
    intro j β
    rw [hd]
    split_ifs with h
    · exact hγ j β ((hγα j).trans h)
    · rw [norm_zero]
      positivity
  have hsum : ∀ β, Summable (fun j => d j β) := fun β =>
    Summable.of_norm_bounded summable_geometric_two (fun j => hdb j β)
  have htot : ∀ β, ‖∑' i, d i β‖ ≤ 2 := fun β =>
    tsum_of_norm_bounded hasSum_geometric_two (fun j => hdb j β)
  -- beyond the m-th threshold the partial sums telescope
  have htel : ∀ m β, α m ≤ β → u (n m) β = u (n 0) β + ∑ i ∈ Finset.range m, d i β := by
    intro m β hβ
    have h1 : ∑ i ∈ Finset.range m, d i β
        = ∑ i ∈ Finset.range m, (u (n (i + 1)) β - u (n i) β) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hd, if_pos ((hαmono (Finset.mem_range.mp hi).le).trans hβ)]
    rw [h1, Finset.sum_range_sub (fun i => u (n i) β) m]
    ring
  have htail : ∀ m β, α m ≤ β →
      ‖u (n m) β - (u (n 0) β + ∑' i, d i β)‖ ≤ 2 * ((1 : ℝ) / 2) ^ m := by
    intro m β hβ
    have h1 : u (n m) β - (u (n 0) β + ∑' i, d i β) = -∑' i, d (i + m) β := by
      rw [htel m β hβ, ← (hsum β).sum_add_tsum_nat_add m]
      ring
    rw [h1, norm_neg]
    have h2 : HasSum (fun i : ℕ => ((1 : ℝ) / 2) ^ m * ((1 : ℝ) / 2) ^ i)
        (((1 : ℝ) / 2) ^ m * 2) := hasSum_geometric_two.mul_left _
    have h3 := tsum_of_norm_bounded h2 (f := fun i => d (i + m) β) (fun i => by
      have := hdb (i + m) β
      rwa [pow_add, mul_comm] at this)
    exact h3.trans (mul_comm _ _).le
  refine ⟨fun β => u (n 0) β + ∑' i, d i β, ?_, ?_⟩
  · obtain ⟨α', M, hM⟩ := hEB (n 0)
    refine ⟨α', M + 2, fun β hβ => ?_⟩
    calc ‖u (n 0) β + ∑' i, d i β‖ ≤ ‖u (n 0) β‖ + ‖∑' i, d i β‖ := norm_add_le _ _
      _ ≤ M + 2 := add_le_add (hM β hβ) (htot β)
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases htop : ε = ⊤
    · rw [htop]
      exact Filter.Eventually.of_forall (fun k => le_top)
    have hr : 0 < ε.toReal / 3 := div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hr (by norm_num : ((1 : ℝ) / 2) < 1)
    refine Filter.eventually_atTop.mpr ⟨n j, fun k hk => ?_⟩
    obtain ⟨α1, hα1⟩ := EXT (u k - u (n j)) (((1 : ℝ) / 2) ^ j)
      (hN j k ((hNn j).trans hk) (n j) (hNn j))
    have hb : ∀ β, up α1 (α j) ≤ β →
        ‖(u k - fun β => u (n 0) β + ∑' i, d i β) β‖ ≤ ε.toReal := by
      intro β hβ
      have e1 := hα1 β ((hup1 _ _).trans hβ)
      have e2 := htail j β ((hup2 _ _).trans hβ)
      have e3 : (u k - fun β => u (n 0) β + ∑' i, d i β) β
          = (u k - u (n j)) β + (u (n j) β - (u (n 0) β + ∑' i, d i β)) := by
        simp only [Pi.sub_apply]
        ring
      rw [e3]
      have e4 := norm_add_le ((u k - u (n j)) β) (u (n j) β - (u (n 0) β + ∑' i, d i β))
      linarith
    exact (BND _ _ _ hb).trans (ENNReal.ofReal_toReal htop).le
