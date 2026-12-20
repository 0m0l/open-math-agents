import OMAStatements.S_mo_451026
import Mathlib

-- Problem: mo-451026
-- Upstream: https://mathoverflow.net/questions/451026
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_451026 Filter Topology
namespace OMA.Aux_mo_451026
noncomputable section

lemma fine (g δ : ℝ → ℝ) (hd : ∀ t, 0 < δ t) {a b : ℝ} (hab : a ≤ b) :
    ∃ s, FineSum g δ a b s := by
  let S := {t : ℝ | t ≤ b ∧ a ≤ t ∧ ∃ s, FineSum g δ a t s}
  have ha : a ∈ S := ⟨hab, le_rfl, _, .single le_rfl le_rfl (by simpa using hd a)⟩
  have hb : b ∈ upperBounds S := fun _ h => h.1
  let c := sSup S
  have hc : c ≤ b := csSup_le ⟨_, ha⟩ hb
  have hu : ∀ t ∈ S, t ≤ c := fun _ h => le_csSup ⟨_, hb⟩ h
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, ha⟩
    (show c - δ c / 2 < c by linarith [hd c])
  have tc := hu t ht
  obtain ⟨_, at', s, hs⟩ := ht
  have step (u : ℝ) (cu : c ≤ u) (ub : u ≤ b) (ut : u - t < δ c) : u ∈ S :=
    ⟨ub, by linarith, _, .join at' (tc.trans cu) hs (.single tc cu ut)⟩
  have eq : c = b := by
    by_contra! h
    let u := min b (c + δ c / 4)
    have lt : c < u := lt_min (lt_of_le_of_ne hc h) (by linarith [hd c])
    exact lt.not_ge (hu u (step u lt.le (min_le_left _ _)
      (by have : u ≤ c + δ c / 4 := min_le_right _ _; linarith [hd c])))
  exact (step b hc le_rfl (by linarith [hd c])).2.2

lemma value {g δ : ℝ → ℝ} {a b s v : ℝ} (h : FineSum g δ a b s)
    (hv : ∀ y, a ≤ y → y ≤ b → g y = v) : s = (b-a)*v := by
  induction h with
  | single ha hb _ => rw [hv _ ha hb]
  | join hab hbc _ _ ih ik =>
    rw [ih (fun y l r => hv y l (r.trans hbc)), ik (fun y l r => hv y (hab.trans l) r)]
    ring

lemma small {g : ℝ → ℝ} (h : HK g) (hz : g 0 = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b v : ℝ, 0 ≤ a → a ≤ b → b < d →
      (∀ y, a ≤ y → y ≤ b → g y = v) → |(b-a)*v| < 1/4 := by
  obtain ⟨L, h⟩ := h
  obtain ⟨δ, hd, H⟩ := h (1/8) (by norm_num)
  refine ⟨min 1 (δ 0), lt_min one_pos (hd 0), ?_⟩
  intro a b v ha hab hb hv
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  obtain ⟨s,hs⟩ := fine g δ hd hab
  obtain ⟨t,ht⟩ := fine g δ hd h1.le
  have z (u : ℝ) (hu : 0 ≤ u) (hu' : u < δ 0) : FineSum g δ 0 u 0 := by
    simpa [hz] using (FineSum.single (g := g) (δ := δ) le_rfl hu (by simpa using hu'))
  rw [value hs hv] at hs
  have h3 := abs_lt.mp (H _ (.join ha (hab.trans h1.le) (z a ha (hab.trans_lt h2))
    (.join hab h1.le hs ht)))
  have h4 := abs_lt.mp (H _ (.join (ha.trans hab) h1.le (z b (ha.trans hab) h2) ht))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def r (n : ℕ) : ℝ := (1/10 : ℝ)^n
lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
lemma shrink : Tendsto r atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma sep {m n : ℕ} (h : m < n) : 8*r n < 2*r m := by
  have t : r n ≤ r (m+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have e : r (m+1) = r m * (1/10) := pow_succ _ _
  linarith [rp m]

def B (c : ℝ) : ContDiffBump c := ⟨1/2, 1, by norm_num, by norm_num⟩
def wave (n : ℕ) (p : ℝ × ℝ) :=
  r n ^ 2 * (B 3 (p.2 / r n) * Real.sin (p.1 / r n ^ 3) +
    B 7 (p.2 / r n) * Real.cos (p.1 / r n ^ 3))
def F (p : ℝ × ℝ) := ∑' n, wave n p

lemma vanish (n : ℕ) (p : ℝ × ℝ) (h : p.2 < 2*r n ∨ 8*r n < p.2) :
    wave n p = 0 := by
  have t : p.2 / r n < 2 ∨ 8 < p.2 / r n := by
    rwa [div_lt_iff₀ (rp n), lt_div_iff₀ (rp n)]
  have z (c : ℝ) (l : 3 ≤ c) (u : c ≤ 7) : B c (p.2 / r n) = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    change 1 ≤ _
    rcases t with t|t
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  simp [wave, z 3 (by norm_num) (by norm_num), z 7 (by norm_num) (by norm_num)]

lemma onBand (n : ℕ) (p : ℝ × ℝ) (l : 2*r n ≤ p.2) (u : p.2 ≤ 8*r n) :
    F p = wave n p := by
  apply tsum_eq_single
  intro m hm
  rcases hm.lt_or_gt with h|h
  · exact vanish m p (.inl (u.trans_lt (sep h)))
  · exact vanish m p (.inr ((sep h).trans_le l))


lemma bound (p : ℝ × ℝ) : |F p| ≤ p.2 ^ 2 := by
  by_cases h : ∃ n, 2*r n ≤ p.2 ∧ p.2 ≤ 8*r n
  · obtain ⟨n,l,u⟩ := h
    rw [onBand n p l u, wave, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have t (c v : ℝ) (hv : |v| ≤ 1) : |B c (p.2 / r n) * v| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (B c).nonneg]
      exact mul_le_one₀ (B c).le_one (abs_nonneg _) hv
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (t 3 _ (Real.abs_sin_le_one _)) (t 7 _ (Real.abs_cos_le_one _))) (sq_nonneg _))
    nlinarith [rp n]
  · have z (n : ℕ) : wave n p = 0 := by
      apply vanish
      by_contra! h'
      exact h ⟨n,h'⟩
    simpa [F,z] using sq_nonneg p.2

lemma zero (x : ℝ) : F (x,0) = 0 := by
  simpa using bound (x,0)

lemma smooth : Differentiable ℝ F := by
  rintro ⟨x,y⟩
  by_cases hy : y = 0
  · subst y
    suffices HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x,0) from this.differentiableAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    simp only [zero, zero_apply, sub_zero, Real.norm_eq_abs]
    apply (bound _).trans
    have le : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    simp only [Prod.snd_add, zero_add]
    rw [← sq_abs, sq]
    exact mul_le_mul (le.trans hp.le) le (abs_nonneg _) hc.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (shrink.eventually
    (gt_mem_nhds (show (0 : ℝ) < |y| / 16 by exact div_pos (abs_pos.mpr hy) (by norm_num))))
  have d (n : ℕ) : Differentiable ℝ (wave n) := by
    unfold wave
    simp only [div_eq_mul_inv]
    have b (c : ℝ) : Differentiable ℝ (fun p : ℝ × ℝ => B c (p.2 * (r n)⁻¹)) :=
      ((B c).contDiff (n := 1) |>.differentiable (by simp)).comp
        (differentiable_snd.mul_const _)

    exact (differentiable_const _).mul (((b 3).mul (differentiable_fst.mul_const _).sin).add
      ((b 7).mul (differentiable_fst.mul_const _).cos))
  have D : Differentiable ℝ (fun p => ∑ n ∈ Finset.range N, wave n p) :=
    Differentiable.fun_sum fun n _ => d n
  apply (D (x,y)).congr_of_eventuallyEq
  have E : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,y), |y| / 2 < |p.2| :=
    (continuous_snd.abs.tendsto (x,y)).eventually
      (lt_mem_nhds (show |y|/2 < |y| by linarith [abs_pos.mpr hy]))
  filter_upwards [E] with p hp
  apply tsum_eq_sum
  intro n hn
  have hn' : r n < |y| / 16 := hN n (by simpa using hn)
  apply vanish
  rcases lt_abs.mp hp with h|h
  · right; linarith
  · left; linarith [rp n, abs_nonneg y]


lemma slope (n : ℕ) (x y : ℝ) (l : 2*r n ≤ y) (u : y ≤ 8*r n) :
    deriv (fun t => F (t,y)) x =
      (B 3 (y / r n) * Real.cos (x / r n ^ 3) -
       B 7 (y / r n) * Real.sin (x / r n ^ 3)) / r n := by
  have e : (fun t => F (t,y)) = fun t => wave n (t,y) :=
    funext fun t => onBand n (t,y) l u
  rw [e]
  have d := (hasDerivAt_id' x).div_const (r n ^ 3)
  have D := ((d.sin.const_mul (B 3 (y / r n))).add
    (d.cos.const_mul (B 7 (y / r n)))).const_mul (r n ^ 2)
  rw [show deriv (fun t => wave n (t,y)) x = _ from D.deriv]
  have h := (rp n).ne'
  field_simp
  ring

lemma impossible (x : ℝ) : ¬ HK (fun y => deriv (fun t => F (t,y)) x) := by
  intro hk
  obtain ⟨d,hd,H⟩ := small hk (by simp [zero])
  obtain ⟨n,hn⟩ := (shrink.eventually (gt_mem_nhds
    (show (0 : ℝ) < d / 8 by positivity))).exists
  change r n < d / 8 at hn
  have hr := rp n
  let C := Real.cos (x / r n ^ 3)
  let S := Real.sin (x / r n ^ 3)
  have test (c v : ℝ) (hc : c = 3 ∨ c = 7)
      (hv : ∀ z : ℝ, c - 1/2 ≤ z → z ≤ c + 1/2 → B 3 z * C - B 7 z * S = v) :
      |v| < 1 / 4 := by
    have l : 2*r n ≤ (c - 1/2)*r n := by rcases hc with rfl|rfl <;> linarith
    have u : (c + 1/2)*r n ≤ 8*r n := by rcases hc with rfl|rfl <;> linarith
    have h := H ((c - 1/2)*r n) ((c + 1/2)*r n) (v / r n)
      (by linarith) (by linarith) (by linarith) (by
        intro y a b
        rw [slope n x y (l.trans a) (b.trans u)]
        exact congrArg (· / r n) (hv _ ((le_div_iff₀ hr).mpr a) ((div_le_iff₀ hr).mpr b)))
    rwa [show (c + 1/2)*r n - (c - 1/2)*r n = r n by ring,
      mul_div_cancel₀ _ hr.ne'] at h
  have one (c z : ℝ) (a : c - 1/2 ≤ z) (b : z ≤ c + 1/2) : B c z = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |z-c| ≤ 1/2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have off (c z : ℝ) (h : 1 ≤ |z-c|) : B c z = 0 :=
    (B c).zero_of_le_dist (by rwa [Real.dist_eq])
  have hc := test 3 C (.inl rfl) (by
    intro z a b
    rw [one 3 z a b, off 7 z (by linarith [neg_le_abs (z-7)])]
    ring)
  have hs := test 7 (-S) (.inr rfl) (by
    intro z a b
    rw [one 7 z a b, off 3 z (by linarith [le_abs_self (z-3)])]
    ring)
  rw [abs_neg] at hs
  have eq : S^2 + C^2 = 1 := Real.sin_sq_add_cos_sq _
  nlinarith [abs_nonneg C, abs_nonneg S, sq_abs C, sq_abs S]

end
end OMA.Aux_mo_451026

open OMA.Aux_mo_451026

theorem OMA.solution : type_of% @OMA.S_mo_451026.main := by
  exact ⟨F, smooth, fun x _ => impossible x⟩
