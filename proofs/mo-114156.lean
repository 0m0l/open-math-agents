import OMAStatements.S_mo_114156
import Mathlib

-- Problem: Does this construction yield an injective hull ?
-- Upstream: formal-conjectures statements/mo-114156.lean:0 (declaration OMA.S_mo_114156.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

namespace OMA.Aux

open OMA.S_mo_114156

universe u v w z

/-- The peak function: an odd function on `K` of norm at least `2‖a‖` whose pullback is within
`‖a‖ + ε` of `g`. -/
lemma key (𝕜 : Type w) [RCLike 𝕜] (X : Type u) (K : Type v)
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace X] [T2Space X]
    [CompactSpace K] [T2Space K] (p : C(X, K)) (σ : C(K, K)) (ρ : C(X, X))
    (hp : IsProjectiveCover p) (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (h : ∀ x, p (ρ x) = σ (p x)) (g : odd 𝕜 ρ) (x0 : X)
    (hx0 : ∀ x, ‖g.val x‖ ≤ ‖g.val x0‖) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : odd 𝕜 σ, 2 * ‖g.val x0‖ ≤ ‖f‖ ∧ ‖pullback 𝕜 p σ ρ h f - g‖ ≤ ‖g.val x0‖ + ε := by
  classical
  set a : 𝕜 := g.val x0 with ha
  let U : Set X := {x | ‖g.val x - a‖ < ε}
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hx0U : x0 ∈ U := by
    show ‖a - a‖ < ε
    simpa using hε
  have hF : IsClosed Uᶜ := hUo.isClosed_compl
  have hne : p '' Uᶜ ≠ Set.univ := by
    intro hall
    have := hp.2.2 Uᶜ hF hall
    have hx : x0 ∈ Uᶜ := by rw [this]; trivial
    exact hx hx0U
  obtain ⟨k, hk⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hVo : IsOpen (p '' Uᶜ)ᶜ :=
    ((hF.isCompact.image p.continuous).isClosed).isOpen_compl
  obtain ⟨A, B, hA, hB, hkA, hkB, hAB⟩ := t2_separation (hσ' k).symm
  let V : Set K := ((p '' Uᶜ)ᶜ ∩ A) ∩ σ ⁻¹' B
  have hVopen : IsOpen V := (hVo.inter hA).inter (hB.preimage σ.continuous)
  have hkV : k ∈ V := ⟨⟨hk, hkA⟩, hkB⟩
  have P1 : ∀ y ∈ V, σ y ∉ V := by
    intro y hy hy'
    exact Set.disjoint_left.mp hAB hy'.1.2 hy.2
  have P2 : ∀ x, p x ∈ V → ‖g.val x - a‖ < ε := by
    intro x hx
    by_contra hcon
    exact hx.1.1 ⟨x, hcon, rfl⟩
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_continuous_zero_one_of_isClosed
    hVopen.isClosed_compl (isClosed_singleton (x := k))
    (Set.disjoint_left.mpr fun y hy hyk => hy (by rw [Set.mem_singleton_iff.mp hyk]; exact hkV))
  have hbz : ∀ y, y ∉ V → b y = 0 := fun y hy => hb0 hy
  have hbk : b k = 1 := hb1 rfl
  let fK : C(K, 𝕜) :=
    ⟨fun y => (2 * a) * (((b y : ℝ) : 𝕜) - ((b (σ y) : ℝ) : 𝕜)), by fun_prop⟩
  have hodd : fK ∈ odd 𝕜 σ := by
    intro y
    change (2 * a) * (((b (σ y) : ℝ) : 𝕜) - ((b (σ (σ y)) : ℝ) : 𝕜)) =
      -((2 * a) * (((b y : ℝ) : 𝕜) - ((b (σ y) : ℝ) : 𝕜)))
    rw [hσ y]; ring
  refine ⟨⟨fK, hodd⟩, ?_, ?_⟩
  · have h1 : ‖fK k‖ ≤ ‖fK‖ := fK.norm_coe_le_norm k
    have h2 : fK k = 2 * a := by
      change (2 * a) * (((b k : ℝ) : 𝕜) - ((b (σ k) : ℝ) : 𝕜)) = 2 * a
      rw [hbk, hbz (σ k) (P1 k hkV)]
      simp
    rw [h2, norm_mul] at h1
    have h3 : ‖(2 : 𝕜)‖ = 2 := by simp
    rw [h3] at h1
    exact h1
  · have hnn : 0 ≤ ‖a‖ + ε := by positivity
    change ‖(fK.comp p - g.val : C(X, 𝕜))‖ ≤ ‖a‖ + ε
    rw [ContinuousMap.norm_le _ hnn]
    intro x
    change ‖(2 * a) * (((b (p x) : ℝ) : 𝕜) - ((b (σ (p x)) : ℝ) : 𝕜)) - g.val x‖ ≤ ‖a‖ + ε
    have real_bound : ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 → ∀ c : 𝕜, ‖c‖ < ε →
        ‖a * ((2 * β - 1 : ℝ) : 𝕜) + c‖ ≤ ‖a‖ + ε := by
      intro β hβ c hc
      have h1 : ‖a * ((2 * β - 1 : ℝ) : 𝕜)‖ ≤ ‖a‖ := by
        rw [norm_mul, RCLike.norm_ofReal]
        have : |2 * β - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
        exact mul_le_of_le_one_right (norm_nonneg _) this
      calc ‖a * ((2 * β - 1 : ℝ) : 𝕜) + c‖ ≤ ‖a * ((2 * β - 1 : ℝ) : 𝕜)‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖a‖ + ε := by linarith
    by_cases h1 : p x ∈ V
    · rw [hbz _ (P1 _ h1)]
      have hc := P2 x h1
      have := real_bound (b (p x)) (hb01 _) (a - g.val x) (by rw [← norm_neg]; simpa using hc)
      have e : (2 * a) * (((b (p x) : ℝ) : 𝕜) - (((0 : ℝ) : ℝ) : 𝕜)) - g.val x =
          a * ((2 * b (p x) - 1 : ℝ) : 𝕜) + (a - g.val x) := by
        push_cast; ring
      rw [e]; exact this
    · by_cases h2 : σ (p x) ∈ V
      · rw [hbz _ h1]
        have hc := P2 (ρ x) (by rw [h]; exact h2)
        have hg : g.val (ρ x) = -g.val x := g.property x
        rw [hg] at hc
        have := real_bound (b (σ (p x))) (hb01 _) (-(-g.val x - a)) (by rw [norm_neg]; exact hc)
        have e : (2 * a) * ((((0 : ℝ) : ℝ) : 𝕜) - ((b (σ (p x)) : ℝ) : 𝕜)) - g.val x =
            -(a * ((2 * b (σ (p x)) - 1 : ℝ) : 𝕜) + -(-g.val x - a)) := by
          push_cast; ring
        rw [e, norm_neg]; exact this
      · rw [hbz _ h1, hbz _ h2]
        simp only [sub_self, mul_zero, zero_sub, norm_neg, RCLike.ofReal_zero]
        linarith [hx0 x]

end OMA.Aux

open OMA.S_mo_114156 in
theorem OMA.solution : type_of% @OMA.S_mo_114156.main := by
  intro 𝕜 _ X K _ _ _ _ _ _ p σ ρ hp hσ hσ' _ _ h Z _ _ r hr hiso
  have hle : ∀ g : odd 𝕜 ρ, ‖r g‖ ≤ ‖g‖ := fun g => by
    have := r.le_opNorm g
    nlinarith [norm_nonneg g]
  refine AddMonoidHomClass.isometry_of_norm r fun g => le_antisymm (hle g) ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · have : g = 0 := by
      apply Subtype.ext
      ext x
      exact (hX.false x).elim
    rw [this]; simp
  · obtain ⟨x0, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((continuous_norm.comp g.val.continuous).continuousOn)
    have hx0 : ∀ x, ‖g.val x‖ ≤ ‖g.val x0‖ := fun x => hmax (Set.mem_univ x)
    have hM : ‖g‖ = ‖g.val x0‖ := by
      apply le_antisymm
      · change ‖(g.val : C(X, 𝕜))‖ ≤ _
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        exact hx0
      · exact g.val.norm_coe_le_norm x0
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨f, hf1, hf2⟩ := OMA.Aux.key 𝕜 X K p σ ρ hp hσ hσ' h g x0 hx0 ε hε
    have e1 : ‖r (pullback 𝕜 p σ ρ h f)‖ = ‖f‖ := by
      have := hiso.dist_eq f 0
      simpa [dist_eq_norm] using this
    have e2 := hle (pullback 𝕜 p σ ρ h f - g)
    have e3 : r (pullback 𝕜 p σ ρ h f) = r (pullback 𝕜 p σ ρ h f - g) + r g := by
      rw [map_sub]; abel
    have e4 := norm_add_le (r (pullback 𝕜 p σ ρ h f - g)) (r g)
    rw [← e3, e1] at e4
    rw [hM]
    linarith
