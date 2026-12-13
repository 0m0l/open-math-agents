import OMAStatements.S_mo_93177
import Mathlib

-- Problem: mo-93177
-- Upstream: https://mathoverflow.net/questions/93177
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_93177

theorem OMA.solution : type_of% @OMA.S_mo_93177.main := by
  intro W M _ _ _ p s t F V L hs h
  obtain ⟨sa, sm, ta, tm, st, ts, sp⟩ := hs
  obtain ⟨⟨fa, fs, va, vs, fv, vf, reg⟩, ⟨lz, la, ls⟩, gen, inter⟩ := h
  have tp : t p = p := by simpa only [sp] using ts p
  have tz : t 0 = 0 := by
    have e := ta 0 0
    rw [zero_add] at e
    exact (add_left_cancel (show t 0 + t 0 = t 0 + 0 by rw [← e, add_zero]))
  have cancel : Function.Injective (fun x : M => p • x) := by
    intro x y he
    exact sub_eq_zero.mp (reg _ (by rw [smul_sub, show p • x = p • y from he, sub_self]))
  have fi : Function.Injective F := by
    intro x y e
    apply cancel
    simp only [← vf, e]
  have vi : Function.Injective V := by
    intro x y e
    apply cancel
    simp only [← fv, e]
  have df (φ : M → W) (hφ : IsWLinear W φ) : IsWLinear W (dualF s V φ) := by
    constructor
    · intro x y
      simp only [dualF, va, hφ.1, sa]
    · intro a x
      simp only [dualF, vs, hφ.2, smul_eq_mul, sm, st]
  have dv (φ : M → W) (hφ : IsWLinear W φ) : IsWLinear W (dualV t F φ) := by
    constructor
    · intro x y
      simp only [dualV, fa, hφ.1, ta]
    · intro a x
      simp only [dualV, fs, hφ.2, smul_eq_mul, tm, ts]
  refine ⟨⟨?_, ?_⟩, ⟨fun _ _ e => fi e, fun _ _ e => vi e, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro φ hφ
    refine ⟨df φ hφ, dv φ hφ, fun _ _ => sm _ _, fun _ _ => tm _ _, ?_, ?_⟩
    · intro x
      simp only [dualF, dualV, st, fv, hφ.2, smul_eq_mul]
    · intro x
      simp only [dualF, dualV, ts, vf, hφ.2, smul_eq_mul]
  · exact fun _ _ _ => ⟨sa _ _, ta _ _⟩
  · intro l m hl e
    obtain ⟨u, hu, eu⟩ := inter l m hl (vi (e.trans (vf m).symm))
    exact ⟨u, hu, by rw [eu, vs, tp]⟩
  · intro φ hφ
    refine ⟨dualV t F φ, dv φ hφ.1, ?_⟩
    intro x
    simp only [dualF, dualV, st, fv, hφ.1.2, smul_eq_mul]
  · intro ψ φ hψ hφ eq
    have van (l : M) (hl : L l) : φ (V l) = 0 := by
      rw [← ts (φ (V l)), show s (φ (V l)) = ψ l from (eq l).symm, hψ.2 l hl, tz]
    choose u y hu dec using gen
    have valAt (x l z : M) (hl : L l) (e : x = l + F z) : φ (y x) = φ z := by
      have subL : L (l - u x) := by
        simpa only [neg_one_smul, sub_eq_add_neg] using la _ _ hl (ls (-1) _ (hu x))
      have diff : l - u x = F (y x - z) := by
        refine add_right_cancel (b := F z) ?_
        rw [← fa, sub_add_cancel]
        have he := (dec x).symm.trans e
        rw [eq_sub_of_add_eq' he]
        abel
      obtain ⟨w, hw, ew⟩ := inter _ _ subL diff
      have hy : y x - z = V w := fi (diff.symm.trans (ew.trans (fv w).symm))
      rw [sub_eq_iff_eq_add.mp hy, hφ.1, van w hw, zero_add]
    refine ⟨fun x => s (φ (y x)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro a b
      rw [← sa, ← hφ.1]
      apply congrArg s
      apply valAt _ _ _ (la _ _ (hu a) (hu b))
      rw [fa, add_add_add_comm, ← dec, ← dec]
    · intro a b
      have aux := valAt (a • b) _ (t a • y b) (ls a _ (hu b)) (by rw [fs, st, ← smul_add, ← dec])
      simp only [aux, hφ.2, smul_eq_mul, sm, st]
    · intro l hl
      have sz : s 0 = 0 := by simpa only [tz] using st 0
      have fz : F 0 = 0 := by simpa only [zero_smul, sz] using fs (0 : W) (0 : M)
      change s (φ (y l)) = 0
      rw [valAt l l 0 hl (by rw [fz, add_zero]), show φ 0 = 0 by simpa using hφ.2 (0 : W) (0 : M), sz]
    · intro x
      conv => lhs; rw [dec x, hψ.1.1, hψ.2 _ (hu x), zero_add, eq]
      simp only [dualF, vf, hφ.2, smul_eq_mul, sm, sp]
  · intro π hπ rangeπ fixπ χ hχ
    choose g _ hg using rangeπ
    let φ := fun x => t (χ (g x))
    have lin : IsWLinear W φ := by
      constructor
      · intro x y
        have e : g (x + y) = g x + g y := vi (by rw [← hg, hπ.1, va, ← hg, ← hg])
        simp only [φ, e, hχ.1, ta]
      · intro a x
        have e : g (a • x) = s a • g x := vi (by rw [← hg, hπ.2, vs, ts, ← hg])
        simp only [φ, e, hχ.2, smul_eq_mul, tm, ts]
    have d := df φ lin
    refine ⟨fun x => χ x - dualF s V φ x, φ, ⟨⟨?_, ?_⟩, ?_⟩, lin, fun _ => (sub_add_cancel _ _).symm⟩
    · intro a b
      simp only [hχ.1, d.1]
      abel
    · intro a b
      simp only [hχ.2, d.2, smul_sub]
    · intro l hl
      have e : g (V l) = l := vi ((hg _).symm.trans (fixπ l hl))
      simp only [dualF, φ, st, e, sub_self]
  · intro N _ _ G U K f hf
    obtain ⟨lin, cf, cv, mem⟩ := hf
    have comp (φ : N → W) (hp : IsWLinear W φ) : IsWLinear W (dualMap f φ) := by
      constructor
      · intro x y
        simp only [dualMap, lin.1, hp.1]
      · intro a x
        simp only [dualMap, lin.2, hp.2]
    constructor
    · intro φ hp
      refine ⟨comp φ hp, ?_, ?_⟩
      · intro x
        simp only [dualMap, dualF, cv]
      · intro x
        simp only [dualMap, dualV, cf]
    · exact fun φ hp => ⟨comp φ hp.1, fun l hl => hp.2 _ (mem l hl)⟩
  · exact fun x φ => ⟨(st (φ (F x))).symm, (ts (φ (V x))).symm⟩
  · exact fun l hl _ hp => hp.2 l hl
