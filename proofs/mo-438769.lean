import OMAStatements.S_mo_438769
import Mathlib

/-!
Positive degree detects nonzero effective divisors. Use a separating
form on a quotient for the surface calculation, and the sum of squares
in higher dimension. Then vanishing gives sections of degree zero.
-/

open OMA.S_mo_438769 Module in
theorem OMA.solution : type_of% @OMA.S_mo_438769.main := by
  classical
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro Γ F J V _ _ _ _ _ n hn K s hs v I w res t p deg pair b U y pull
      const vt vp pos pd adj bd degree index hy hp hr alb num rr van
    have eff (A : Weil Γ) (ha : 0 ≤ A) (ht : t A = 0) : A = 0 := by
      by_contra h
      have he : ∑ i ∈ A.support, A i • primeDiv i = A := by
        simp [primeDiv]
        exact Finsupp.sum_single A
      apply ne_of_gt _ ht
      nth_rw 1 [← he]
      rw [map_sum]
      apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr h)
      intro i hi
      have hi' : 0 < A i := lt_of_le_of_ne (ha i) (Finsupp.mem_support_iff.mp hi).symm
      rw [map_zsmul, zsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hi') (pos i)
    have tr (A : Weil Γ) (h : ∀ i, res i A = 0) : t A = 0 := by
      rw [degree]; simp [h]
    have pr (h3 : 3 ≤ n) (A : Weil Γ) (h : ∀ i, res i A = 0) : p A = 0 := by
      have e := index h3 A
      simp [intersection, tr A h, h] at e
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_self_nonneg (p A i))).mp e j (Finset.mem_univ _)
      exact mul_self_eq_zero.mp hj
    have line (A : Weil Γ) (f : Fˣ) (hf : v (Additive.ofMul f) = -A) :
        sections v A = ℂ ∙ (f : F) ∧ hZero v A = 1 := by
      have ta : t A = 0 := by simpa [hf] using vt (Additive.ofMul f)
      have eq : sections v A = ℂ ∙ (f : F) := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨g, rfl, hg⟩
          have eg := eff _ hg (by rw [map_add, vt, ta, add_zero])
          obtain ⟨a, ha⟩ := const (g / f) (by
            change v (Additive.ofMul g - Additive.ofMul f) = 0
            rw [map_sub, hf, sub_neg_eq_add, eg])
          exact Submodule.mem_span_singleton.mpr ⟨a, by
            rw [Algebra.smul_def, ha, Units.val_div_eq_div_val, div_mul_cancel₀ _ f.ne_zero]⟩
        · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
            (Submodule.subset_span ⟨f, rfl, by simp [hf]⟩)
      exact ⟨eq, by rw [hZero, eq, finrank_span_singleton f.ne_zero]⟩
    have hz : hZero v 0 = 1 := (line 0 1 (by simp)).2
    have get (A : Weil Γ) (ta : t A = 0) (ha : 0 < (hZero v A : ℝ)) :
        ∃ f : Fˣ, v (Additive.ofMul f) = -A := by
      by_contra h
      have emp : {z | ∃ f : Fˣ, (f : F) = z ∧ 0 ≤ v (Additive.ofMul f) + A} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro _ ⟨f, rfl, hf⟩
        exact h ⟨f, eq_neg_of_add_eq_zero_left (eff _ hf (by rw [map_add, vt, ta, add_zero]))⟩
      have hb : sections v A = ⊥ := by unfold sections; rw [emp, Submodule.span_empty]
      rw [hZero, hb, finrank_bot, Nat.cast_zero] at ha
      exact lt_irrefl _ ha
    have ev (A : Weil Γ) (h : ∀ i, 0 < i → i ≤ n → b A i = 0) :
        euler v b n A = hZero v A := by
      unfold euler
      rw [Finset.sum_eq_zero, add_zero]
      intro i hi
      rw [h _ (Nat.succ_pos _) (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]
    let L := K + boundary s
    have rl (i) : res i L = 0 := by
      rw [show L = K + primeDiv i.val + (boundary s - primeDiv i.val) by unfold L; abel,
        map_add, adj, bd, neg_add_cancel]
    have tl := tr L rl
    have el : euler v b n L = hZero v L := ev L (van _ rfl rfl)
    have pl : p L = 0 := by
      by_cases h3 : 3 ≤ n
      · exact pr h3 L rl
      have h1 : b 0 1 = 0 := by
        apply alb
        apply (Set.finite_range (fun i : s => ℂ ∙ y i)).subset
        rintro _ ⟨x, hx, rfl⟩
        by_contra h
        let Q := ℂ ∙ x
        have hq (i : s) : Q.mkQ (y i) ≠ 0 := by
          intro e
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero Q).mp e)
          have an : a ≠ 0 := by intro az; exact (hy i).2 (by rw [← ha, az, zero_smul])
          exact h ⟨i, by change ℂ ∙ y i = ℂ ∙ x; rw [← ha, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr an)]⟩
        obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => Q.mkQ (y i)) hq
        let g := f.comp Q.mkQ
        obtain ⟨i, hi⟩ := hs
        obtain ⟨he, hne⟩ := hp g ⟨x, hx, by
          change f (Q.mkQ x) = 0
          rw [show Q.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr
            (Submodule.mem_span_singleton_self x), map_zero]⟩
          ⟨_, (hy ⟨i, hi⟩).1, hf ⟨i, hi⟩⟩
        exact hne (eff _ he (tr _ fun j => hr g j (hf j)))
      have hn2 : n = 2 := by omega
      have e := rr hn2 L
      rw [show L - K = boundary s by unfold L; abel] at e
      simp [intersection, tl, pd] at e
      rw [hn2] at el
      rw [el, show euler v b 2 0 = 1 + b 0 2 by simp [euler, Finset.sum_range_succ, hz, h1]] at e
      obtain ⟨f, hf⟩ := get L tl (by linarith [Nat.cast_nonneg (α := ℝ) (b 0 2)])
      simpa [hf] using vp (Additive.ofMul f)
    have va (A : Weil Γ) (ta : t A = 0) (pa : p A = 0) :
        ∀ i, 0 < i → i ≤ n → b A i = 0 := by
      unfold L at tl pl
      rw [map_add] at tl pl
      have h := van (A-K) (by rw [map_sub, ta]; linarith)
        (by rw [map_sub, pa, zero_sub]; exact neg_eq_of_add_eq_zero_right pl)
      rwa [add_sub_cancel] at h
    have principal (A : Weil Γ) (ta : t A = 0) (pa : p A = 0) :
        ∃ f : Fˣ, v (Additive.ofMul f) = -A := by
      have e := num A 0 (by rw [ta, map_zero]) (by rw [pa, map_zero])
      rw [ev A (va A ta pa), ev 0 (va 0 (map_zero _) (map_zero _)), hz] at e
      exact get A ta (by rw [e]; norm_num)
    obtain ⟨u, hu⟩ := principal L tl pl
    refine ⟨⟨u, hu, fun z => line _ _ ?_⟩, ?_, va, fun h A r => principal A (tr A r) (pr h A r)⟩
    · change v (z • Additive.ofMul u) = -(z • L)
      rw [map_zsmul, hu, smul_neg]
    · intro A
      refine ⟨fun h => principal A h.1 h.2, ?_⟩
      rintro ⟨f, hf⟩
      exact ⟨by simpa [hf] using vt (Additive.ofMul f), by simpa [hf] using vp (Additive.ofMul f)⟩
  · rintro ⟨a,b,c⟩
    change (a+b+c,a,a) = ((0,0,0) : ℤ × ℤ × ℤ) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl, _⟩
      exact ⟨b, rfl, rfl, by omega⟩
    · rintro ⟨m, rfl, rfl, rfl⟩
      simp
