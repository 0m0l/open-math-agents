import OMAStatements.S_mo_225259

open OMA.S_mo_225259
open Filter Asymptotics Set
open scoped Topology Nat

namespace OMA.P_mo_225259

lemma rpowBound (n : ℕ) (r : ℝ) (hr : (n : ℝ) ≤ r) :
    (fun t : ℝ => |t| ^ r) =O[𝓝 0] (fun t : ℝ => t ^ n) := by
  apply IsBigO.of_bound'
  have h : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 := by
    have := (continuous_abs.continuousAt : ContinuousAt (fun t : ℝ => |t|) 0)
    exact this.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0) (by simp)
  filter_upwards [h] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht.le (by positivity) hr

lemma powSmall (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hn : r < (n : ℝ)) :
    (fun t : ℝ => t ^ n) =o[𝓝 0] (fun t : ℝ => |t| ^ r) := by
  have hd : 0 < (n : ℝ) - r := sub_pos.mpr hn
  have hc : Continuous (fun t : ℝ => |t| ^ ((n : ℝ) - r)) :=
    (Real.continuous_rpow_const hd.le).comp continuous_abs
  have hlim : Tendsto (fun t : ℝ => |t| ^ ((n : ℝ) - r)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using hc.tendsto (0 : ℝ)
  refine isLittleO_iff.mpr ?_
  intro c hcpos
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, |t| ^ ((n : ℝ) - r) < c :=
    hlim.eventually (gt_mem_nhds hcpos)
  filter_upwards [hlt] with t ht
  rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have he : (n : ℝ) = ((n : ℝ) - r) + r := by ring
  conv_lhs => rw [he, Real.rpow_add_of_nonneg (abs_nonneg _) hd.le hr]
  exact mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg (abs_nonneg _) _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma leading (h : ℝ → E) (n : ℕ) (hs : ContDiff ℝ ⊤ h)
    (hz : ∀ j < n, iteratedDeriv j h 0 = 0) :
    (fun t : ℝ => h t - t ^ n • ((n ! : ℝ)⁻¹ • iteratedDeriv n h 0))
      =o[𝓝 0] (fun t : ℝ => t ^ n) := by
  have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := n) (hs.of_le le_top)
  simp only [sub_zero] at ht
  apply ht.congr_left
  intro t
  congr 1
  rw [taylor_within_apply, Finset.sum_range_succ]
  simp only [iteratedDerivWithin_univ, sub_zero]
  rw [Finset.sum_eq_zero, zero_add, smul_smul, mul_comm]
  intro j hj
  rw [hz j (Finset.mem_range.mp hj), smul_zero]

lemma monomialZero (n : ℕ) (v : E)
    (h : (fun t : ℝ => t ^ n • v) =o[𝓝 0] (fun t : ℝ => t ^ n)) : v = 0 := by
  have ht := (h.mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).tendsto_inv_smul_nhds_zero
  have he : (fun t : ℝ => (t ^ n)⁻¹ • (t ^ n • v)) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => v) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hn), one_smul]
  exact tendsto_const_nhds_iff.mp (ht.congr' he)

lemma contact (h : ℝ → E) (m : ℕ) (r : ℝ) (hs : ContDiff ℝ ⊤ h)
    (hm : (m : ℝ) ≤ r) (hr : r < (m : ℝ) + 1) :
    ((h =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔ ∀ j ≤ m, iteratedDeriv j h 0 = 0) := by
  constructor
  · intro hh j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hp : h =o[𝓝 0] (fun t : ℝ => t ^ j) :=
        hh.trans_isBigO (rpowBound j r ((by exact_mod_cast hj : (j : ℝ) ≤ m).trans hm))
      have ht := leading h j hs (fun k hk => ih k hk (hk.le.trans hj))
      have ho : (fun t : ℝ => t ^ j • ((j ! : ℝ)⁻¹ • iteratedDeriv j h 0))
          =o[𝓝 0] (fun t : ℝ => t ^ j) := by
        exact (hp.sub ht).congr_left (fun t => by abel)
      have hz := monomialZero _ _ ho
      exact (smul_eq_zero.mp hz).resolve_left (by positivity)
  · intro hh
    have ht := leading h (m + 1) hs (fun j hj => hh j (Nat.lt_succ_iff.mp hj))
    let v := ((m + 1)! : ℝ)⁻¹ • iteratedDeriv (m + 1) h 0
    have hv : (fun t : ℝ => t ^ (m + 1) • v) =O[𝓝 0] (fun t : ℝ => t ^ (m + 1)) := by
      apply isBigO_of_le' (c := ‖v‖)
      intro t
      rw [norm_smul, mul_comm]
    have hb : h =O[𝓝 0] (fun t : ℝ => t ^ (m + 1)) :=
      (ht.isBigO.add hv).congr_left (fun t => by dsimp [v]; abel)
    exact hb.trans_isLittleO (powSmall (m + 1) r ((by positivity : (0 : ℝ) ≤ m).trans hm)
      (by exact_mod_cast hr))

end OMA.P_mo_225259

theorem OMA.solution : type_of% @OMA.S_mo_225259.main := by
  intro E _ _ f g m r hf hg hm hr
  have h := OMA.P_mo_225259.contact (f - g) m r (hf.sub hg) hm hr
  change ((f - g) =o[𝓝 0] (fun t : ℝ => |t| ^ r)) ↔ _
  rw [h]
  have hd (j : ℕ) : iteratedDeriv j (f - g) 0 =
      iteratedDeriv j f 0 - iteratedDeriv j g 0 :=
    iteratedDeriv_sub (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt
  simp only [hd, sub_eq_zero]
