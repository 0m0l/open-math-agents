import OMAStatements.S_mo_153634
import Mathlib

-- Problem: mo-153634
-- Upstream: https://mathoverflow.net/questions/153634
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_153634

theorem OMA.solution : type_of% @OMA.S_mo_153634.main := by
  intro ι M N _ _ _ _ P _ b θ _ high x hx ht
  classical
  let L : M →ₗ[ℝ] ℝ := (LinearMap.applyₗ x).comp P.toLinearMap
  change L (P.root θ) = 1 at ht
  change ∀ j ∈ b.support, 0 < L (P.root j) at hx
  have sign (i : ι) :
      (b.IsPos i ∧ 0 < L (P.root i)) ∨ (¬ b.IsPos i ∧ L (P.root i) < 0) := by
    obtain ⟨f, hf, hs, he⟩ := b.exists_root_eq_sum_int i
    rw [b.isPos_iff, b.height_eq_sum he, he, map_sum]
    simp only [map_zsmul, zsmul_eq_mul]
    rcases hs with hp | hn
    · obtain ⟨j, hj⟩ := (Pi.lt_def.mp hp).2
      change 0 < f j at hj
      have hm := hf (show j ∈ Function.support f from hj.ne')
      exact Or.inl ⟨Finset.sum_pos' (fun k _ => hp.le k) ⟨j, hm, hj⟩,
        Finset.sum_pos' (fun k hk => mul_nonneg (by exact_mod_cast (show 0 ≤ f k from hp.le k)) (hx k hk).le)
          ⟨j, hm, mul_pos (Int.cast_pos.mpr hj) (hx j hm)⟩⟩
    · obtain ⟨j, hj⟩ := (Pi.lt_def.mp hn).2
      change f j < 0 at hj
      have hm := hf (show j ∈ Function.support f from hj.ne)
      exact Or.inr ⟨not_lt.mpr (Finset.sum_nonpos fun k _ => hn.le k),
        Finset.sum_neg' (fun k hk => mul_nonpos_of_nonpos_of_nonneg
          (Int.cast_nonpos.mpr (hn.le k)) (hx k hk).le)
          ⟨j, hm, mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hj) (hx j hm)⟩⟩
  have upper (i : ι) (hi : i ≠ θ) : L (P.root i) < 1 := by
    obtain ⟨c, hc⟩ := high i
    have hex : ∃ j ∈ b.support, 0 < c j := by
      by_contra! h
      have hz := Finset.sum_eq_zero (s := b.support) (f := fun j => (c j : ℝ) • P.root j)
        (fun j hj => by simp [Nat.eq_zero_of_le_zero (h j hj)])
      exact hi (P.root.injective (sub_eq_zero.mp (hc.trans hz)).symm)
    obtain ⟨j, hj, hj'⟩ := hex
    apply_fun L at hc
    simp only [map_sub, ht, map_sum, map_smul, smul_eq_mul] at hc
    apply sub_pos.mp
    rw [hc]
    exact Finset.sum_pos' (fun k hk => mul_nonneg (Nat.cast_nonneg _) (hx k hk).le)
      ⟨j, hj, mul_pos (Nat.cast_pos.mpr hj') (hx j hj)⟩
  let n := P.reflectionPerm θ θ
  have neg (i : ι) : P.root (P.reflectionPerm i i) = -P.root i := by
    simp [P.root_reflectionPerm]
  have hn : L (P.root n) = -1 := by rw [show P.root n = _ from neg θ, map_neg, ht]
  have lower (i : ι) (hi : i ≠ n) : -1 < L (P.root i) := by
    have h := upper (P.reflectionPerm i i) (by
      intro e
      apply hi
      apply P.root.injective
      rw [show P.root n = _ from neg θ, ← e, neg, neg_neg])
    rw [neg, map_neg] at h
    linarith
  have inv (g : ι × ℤ) : affineReflection P θ (affineReflection P θ g) = g := by
    simp [affineReflection, ← P.pairingIn_reflectionPerm]
  have swap : affineReflection P θ (n, 1) = (θ, -1) := by
    norm_num [affineReflection, n]
  have fixed (g : ι × ℤ) : affRootEval P x (affineReflection P θ g) = affRootEval P x g := by
    change ((g.2 + P.pairingIn ℤ g.1 θ : ℤ) : ℝ) +
      L (P.root (P.reflectionPerm θ g.1)) = (g.2 : ℝ) + L (P.root g.1)
    rw [P.root_reflectionPerm, P.reflection_apply_root' ℤ, map_sub, map_zsmul, ht]
    simp only [zsmul_eq_mul, Int.cast_add]
    ring
  have casesEval (g : ι × ℤ) :
      (0 < affRootEval P x g ↔ isPosAffRoot b g ∧ g ≠ (n, 1)) ∧
      (0 ≤ affRootEval P x g ↔ isPosAffRoot b g ∨ g = (θ, -1)) ∧
      (affRootEval P x g = 0 ↔ g = (n, 1) ∨ g = (θ, -1)) := by
    obtain ⟨i,k⟩ := g
    have hs := sign i
    have hu := upper i
    have hl := lower i
    have hk : (k ≤ -2 ∧ (k : ℝ) ≤ -2) ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨
        (2 ≤ k ∧ (2 : ℝ) ≤ k) := by
      by_cases h : k ≤ -2
      · exact Or.inl ⟨h, by exact_mod_cast h⟩
      by_cases h' : 2 ≤ k
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h', by exact_mod_cast h'⟩)))
      omega
    have he : affRootEval P x (i,k) = (k : ℝ) + L (P.root i) := rfl
    simp only [he, isPosAffRoot, Prod.mk.injEq, ne_eq]
    clear * - hs hu hl hk ht hn
    rcases hk with h | rfl | rfl | rfl | h
    · have hlt : (k : ℝ) + L (P.root i) < 0 := by
        by_cases e : i = θ
        · rw [e, ht]
          linarith [h.2]
        linarith [hu e, h.2]
      simp only [not_lt.mpr hlt.le, not_le.mpr hlt, hlt.ne]
      grind
    · norm_num
      grind
    · norm_num
      grind
    · norm_num
      grind
    · have hgt : 0 < (k : ℝ) + L (P.root i) := by
        by_cases e : i = n
        · rw [e, hn]
          linarith [h.2]
        linarith [hl e, h.2]
      simp only [hgt, hgt.le, hgt.ne']
      grind
  have strict := fun g => (casesEval g).1
  refine ⟨inv, swap, ?_, strict, ?_, fun g => (casesEval g).2.1,
    fun g => (casesEval g).2.2, ?_⟩
  · rintro ⟨i,k⟩
    rw [strict]
    have hn' : ¬ b.IsPos n := by
      rcases sign n with h | h
      · linarith [h.2]
      exact h.1
    simp only [isPosAffRoot, isUnipRadExplicit, Prod.mk.injEq, ne_eq]
    unfold n at *
    clear * - hn' i k
    grind
  · intro g
    constructor
    · intro h
      exact ⟨((strict g).mp h).1, ((strict _).mp (by rwa [fixed])).1⟩
    · rintro ⟨h, h'⟩
      refine (strict g).mpr ⟨h, ?_⟩
      rintro rfl
      rw [swap] at h'
      norm_num [isPosAffRoot] at h'
  · intro g d i hg hd hi
    unfold affRootEval at *
    simp only [Int.cast_add, hi, map_add, LinearMap.add_apply]
    linarith
