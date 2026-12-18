import OMAStatements.S_mo_315335
import Mathlib

namespace E8B
open ZeroAtInfty Filter Topology

variable {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] [T2Space K]

lemma eval_le (f : C₀(K, ℝ)) (x : K) : |f x| ≤ ‖f‖ := by
  have h : ‖f.toBCF x‖ ≤ ‖f.toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm _ x
  rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h
  simpa using h

lemma norm_le' (f : C₀(K, ℝ)) {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, |f y| ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr (fun y => by simpa using h y)

lemma bump (x : K) (U : Set K) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ g : C₀(K, ℝ), g x = 1 ∧ (∀ y, y ∉ U → g y = 0) ∧ ∀ y, |g y| ≤ 1 := by
  obtain ⟨g, h1, h0, hcs, hI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) hU.isClosed_compl
    (Set.disjoint_singleton_left.mpr (fun h => h hx))
  refine ⟨⟨g, hcs.is_zero_at_infty⟩, ?_, fun y hy => ?_, fun y => ?_⟩
  · show g x = 1
    simpa using h1 (Set.mem_singleton x)
  · show g y = 0
    simpa using h0 hy
  · have := hI y
    show |g y| ≤ 1
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma clamp (f : C₀(K, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : C₀(K, ℝ), (∀ y, |k y| ≤ ε) ∧ ∀ y, |f y| < ε → k y = f y := by
  let φ : ℝ → ℝ := fun t => max (-ε) (min ε t)
  have hφ : Continuous φ := continuous_const.max (continuous_const.min continuous_id)
  have hφ0 : φ 0 = 0 := by
    simp only [φ, min_eq_right hε.le]; exact max_eq_right (by linarith)
  refine ⟨⟨⟨φ ∘ f, hφ.comp f.continuous⟩, ?_⟩, fun y => ?_, fun y hy => ?_⟩
  · have := (hφ.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty f)
    rwa [hφ0] at this
  · show |max (-ε) (min ε (f y))| ≤ ε
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · show max (-ε) (min ε (f y)) = f y
    rw [abs_lt] at hy
    rw [min_eq_right hy.2.le, max_eq_right hy.1.le]

lemma key [ConnectedSpace K] (E F : Submodule ℝ C₀(K, ℝ)) (hc : IsCompl E F)
    (hmax : ∀ u ∈ E, ∀ v ∈ F, ‖u + v‖ = max ‖u‖ ‖v‖) (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    False := by
  set P := E.projection F hc
  set Q := F.projection E hc.symm
  have hPQ : ∀ f, P f + Q f = f := fun f => Submodule.projection_add_projection_eq_self hc f
  have hPm : ∀ f, P f ∈ E := fun f => Submodule.projection_apply_mem hc f
  have hQm : ∀ f, Q f ∈ F := fun f => Submodule.projection_apply_mem hc.symm f
  have hnorm : ∀ f, ‖f‖ = max ‖P f‖ ‖Q f‖ := fun f => by
    rw [← hmax _ (hPm f) _ (hQm f), hPQ]
  have hQle : ∀ f, ‖Q f‖ ≤ ‖f‖ := fun f => by rw [hnorm f]; exact le_max_right _ _
  have hPle : ∀ f, ‖P f‖ ≤ ‖f‖ := fun f => by rw [hnorm f]; exact le_max_left _ _
  have hpt : ∀ (k : C₀(K, ℝ)) x, k x ≤ ‖k‖ := fun k x => (le_abs_self _).trans (eval_le k x)
  have hev : ∀ f x, P f x + Q f x = f x := fun f x => by
    rw [← ZeroAtInftyContinuousMap.add_apply, hPQ]
  have L1 : ∀ (f : C₀(K, ℝ)) (x : K) (U : Set K), IsOpen U → x ∈ U →
      (∀ y ∈ U, f y = 0) → Q f x = 0 := by
    intro f x U hU hx hf
    obtain ⟨g, hg1, hg0, hgb⟩ := bump x U hU hx
    set t : ℝ := 1 / (‖f‖ + 1) with ht_def
    have ht : 0 < t := by positivity
    have htf : t * ‖f‖ ≤ 1 := by
      rw [ht_def, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    have hb : ∀ s : ℝ, |s| ≤ t → ‖g + s • f‖ ≤ 1 := by
      intro s hs
      apply norm_le' _ zero_le_one
      intro y
      simp only [ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
        smul_eq_mul]
      by_cases hy : y ∈ U
      · rw [hf y hy, mul_zero, add_zero]; exact hgb y
      · rw [hg0 y hy, zero_add, abs_mul]
        have := eval_le f y
        calc |s| * |f y| ≤ t * ‖f‖ :=
              mul_le_mul hs this (abs_nonneg _) ht.le
          _ ≤ 1 := htf
    have hlin : ∀ (s : ℝ) (R : C₀(K, ℝ) →ₗ[ℝ] C₀(K, ℝ)), R (g + s • f) x = R g x + s * R f x := by
      intro s R
      rw [map_add, map_smul, ZeroAtInftyContinuousMap.add_apply,
        ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    have hA := hpt (P (g + t • f) + Q (g + (-t) • f)) x
    rw [hmax _ (hPm _) _ (hQm _), ZeroAtInftyContinuousMap.add_apply] at hA
    have hA' : max ‖P (g + t • f)‖ ‖Q (g + (-t) • f)‖ ≤ 1 :=
      max_le ((hPle _).trans (hb t (by rw [abs_of_pos ht]))) ((hQle _).trans
        (hb (-t) (by rw [abs_neg, abs_of_pos ht])))
    have hB := hpt (P (g + (-t) • f) + Q (g + t • f)) x
    rw [hmax _ (hPm _) _ (hQm _), ZeroAtInftyContinuousMap.add_apply] at hB
    have hB' : max ‖P (g + (-t) • f)‖ ‖Q (g + t • f)‖ ≤ 1 :=
      max_le ((hPle _).trans (hb (-t) (by rw [abs_neg, abs_of_pos ht]))) ((hQle _).trans
        (hb t (by rw [abs_of_pos ht])))
    rw [hlin, hlin] at hA hB
    have e1 := hev g x
    have e2 := hev f x
    rw [hg1] at e1
    rw [hf x hx] at e2
    have : t * (P f x - Q f x) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have L2 : ∀ (f : C₀(K, ℝ)) (x : K), f x = 0 → Q f x = 0 := by
    intro f x hfx
    by_contra hne
    have hε : 0 < |Q f x| / 2 := by positivity
    obtain ⟨k, hk1, hk2⟩ := clamp f _ hε
    have hU : IsOpen {y | |f y| < |Q f x| / 2} :=
      isOpen_lt (continuous_abs.comp f.continuous) continuous_const
    have h0 := L1 (f - k) x _ hU (by simp [hfx, hε]) (fun y hy => by
      rw [ZeroAtInftyContinuousMap.sub_apply, hk2 y hy, sub_self])
    rw [map_sub, ZeroAtInftyContinuousMap.sub_apply, sub_eq_zero] at h0
    have h1 := eval_le (Q k) x
    have h2 := (hQle k).trans (norm_le' k hε.le hk1)
    rw [h0] at hne
    have : |Q k x| ≤ |Q k x| / 2 := by rw [h0] at *; linarith
    have : |Q k x| = 0 := by linarith [abs_nonneg (Q k x)]
    exact hne (abs_eq_zero.mp this)
  have L3 : ∀ x : K, ∃ g : C₀(K, ℝ), g x = 1 := fun x => by
    obtain ⟨g, hg, _, _⟩ := bump x Set.univ isOpen_univ (Set.mem_univ x)
    exact ⟨g, hg⟩
  have hform : ∀ x (g : C₀(K, ℝ)), g x = 1 → ∀ f, Q f x = f x * Q g x := by
    intro x g hg f
    have := L2 (f - f x • g) x (by
      rw [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, hg,
        smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, ZeroAtInftyContinuousMap.sub_apply,
      ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, sub_eq_zero] at this
    exact this
  have hQQ : ∀ f, Q (Q f) = Q f := fun f =>
    Submodule.projection_apply_of_mem_left hc.symm (hQm f)
  have hQE : ∀ e ∈ E, Q e = 0 := by
    intro e he
    have h1 := hPQ e
    rw [Submodule.projection_apply_of_mem_left hc he] at h1
    simpa using h1
  have hQF : ∀ v ∈ F, Q v = v := fun v hv => Submodule.projection_apply_of_mem_left hc.symm hv
  let ZE : Set K := {x | ∀ e : E, (e : C₀(K, ℝ)) x = 0}
  let ZF : Set K := {x | ∀ e : F, (e : C₀(K, ℝ)) x = 0}
  have hZE : IsClosed ZE := by
    have : ZE = ⋂ e : E, {x | (e : C₀(K, ℝ)) x = 0} := by ext; simp [ZE]
    rw [this]
    exact isClosed_iInter fun e => isClosed_eq (e : C₀(K, ℝ)).continuous continuous_const
  have hZF : IsClosed ZF := by
    have : ZF = ⋂ e : F, {x | (e : C₀(K, ℝ)) x = 0} := by ext; simp [ZF]
    rw [this]
    exact isClosed_iInter fun e => isClosed_eq (e : C₀(K, ℝ)).continuous continuous_const
  have hcov : ∀ x, x ∈ ZE ∨ x ∈ ZF := by
    intro x
    obtain ⟨g, hg⟩ := L3 x
    have hc2 : Q g x = Q g x * Q g x := by
      have := hform x g hg (Q g); rwa [hQQ] at this
    have : Q g x = 0 ∨ Q g x = 1 := by
      have : Q g x * (Q g x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases this with h | h
    · right
      intro v
      have := hform x g hg v
      rw [hQF v v.2, h, mul_zero] at this
      exact this
    · left
      intro e
      have := hform x g hg e
      rw [hQE e e.2, h, mul_one] at this
      exact this.symm
  have hdisj : ∀ x, x ∈ ZE → x ∈ ZF → False := by
    intro x h1 h2
    obtain ⟨g, hg⟩ := L3 x
    have := hev g x
    rw [h1 ⟨_, hPm g⟩, h2 ⟨_, hQm g⟩, hg] at this
    norm_num at this
  have hopen : IsOpen ZE := by
    have : ZE = ZFᶜ := by
      ext x; constructor
      · intro h h'; exact hdisj x h h'
      · intro h; rcases hcov x with h1 | h1
        · exact h1
        · exact absurd h1 h
    rw [this]; exact hZF.isOpen_compl
  rcases isClopen_iff.mp ⟨hZE, hopen⟩ with h | h
  · apply htop
    have hF : F = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      ext x
      rcases hcov x with h1 | h1
      · rw [h] at h1; exact absurd h1 (Set.notMem_empty x)
      · exact h1 ⟨v, hv⟩
    have := hc.sup_eq_top
    rwa [hF, sup_bot_eq] at this
  · apply hbot
    rw [Submodule.eq_bot_iff]
    intro e he
    ext x
    have : x ∈ ZE := by rw [h]; exact Set.mem_univ x
    exact this ⟨e, he⟩

end E8B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315335.main) := by
  rintro ⟨K, _, _, _, _, E, ⟨_, F, hc, hmax⟩, hbot, htop⟩
  exact E8B.key E F hc hmax hbot htop
