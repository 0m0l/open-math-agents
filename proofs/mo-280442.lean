import OMAStatements.S_mo_280442
import Mathlib

open OMA.S_mo_280442

private lemma periodic_zsmul {g : ℝ → ℝ} (hg : ∀ x, g (x + 2 * Real.pi) = g x) :
    ∀ (x : ℝ) (k : ℤ), g (x + 2 * Real.pi * k) = g x := by
  intro x k
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : x + 2 * Real.pi * ((n : ℤ) + 1 : ℤ) = (x + 2 * Real.pi * (n : ℤ)) + 2 * Real.pi := by
      push_cast; ring
    rw [h, hg, ih]
  | pred n ih =>
    have h := hg (x + 2 * Real.pi * (-(n : ℤ) - 1 : ℤ))
    have heq : x + 2 * Real.pi * (-(n : ℤ) - 1 : ℤ) + 2 * Real.pi = x + 2 * Real.pi * (-(n : ℤ)) := by
      push_cast; ring
    rw [heq] at h
    exact h.symm.trans (by push_cast at ih ⊢; exact ih)

theorem OMA.solution : type_of% @OMA.S_mo_280442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Lifted Morse potential on ℝ → S¹
    intro g c hc hg hper
    dsimp only
    have hshift : ∀ (x : ℝ) (k : ℤ),
        g (x + 2 * Real.pi * k) - c * (x + 2 * Real.pi * k) =
          (g x - c * x) - 2 * Real.pi * c * k := fun x k => by
      rw [periodic_zsmul hper x k]; ring
    have hpi : 0 < 2 * Real.pi * c := by positivity
    refine ⟨hshift, ?_, ?_, ?_⟩
    · intro x B
      obtain ⟨n, hn⟩ := exists_nat_gt ((g x - c * x - B) / (2 * Real.pi * c))
      refine ⟨(n : ℤ), ?_⟩
      rw [hshift]
      have hmul : g x - c * x - B < 2 * Real.pi * c * (n : ℝ) := (div_lt_iff₀ hpi).mp hn |>.trans_eq (by ring)
      push_cast; linarith
    · intro x B
      obtain ⟨n, hn⟩ := exists_nat_gt ((B - (g x - c * x)) / (2 * Real.pi * c))
      refine ⟨-(n : ℤ), ?_⟩
      rw [hshift]
      have hmul : B - (g x - c * x) < 2 * Real.pi * c * (n : ℝ) := (div_lt_iff₀ hpi).mp hn |>.trans_eq (by ring)
      push_cast; linarith
    · intro x
      have hd1 : HasDerivAt (fun t => g t - c * t) (deriv g (x + 2 * Real.pi) - c) (x + 2 * Real.pi) :=
        (hg (x + 2 * Real.pi)).hasDerivAt.sub (by simpa using (hasDerivAt_id' (x + 2 * Real.pi)).const_mul c)
      have hd2 : HasDerivAt (fun t => g t - c * t) (deriv g x - c) x :=
        (hg x).hasDerivAt.sub (by simpa using (hasDerivAt_id' x).const_mul c)
      have hgper_d : deriv g (x + 2 * Real.pi) = deriv g x := by
        have hcomp : HasDerivAt (fun t => g (t + 2 * Real.pi)) (deriv g (x + 2 * Real.pi)) x := by
          have h := (hg (x + 2 * Real.pi)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const (2 * Real.pi))
          simpa [Function.comp_def] using h
        have hfun : (fun t => g (t + 2 * Real.pi)) = g := funext hper
        rw [hfun] at hcomp
        exact hcomp.unique (hg x).hasDerivAt
      rw [hd1.deriv, hd2.deriv, hgper_d]
  · -- (2) Concrete Morse 1-form sin x - c x for 0 < c < 1
    intro c hc0 hc1
    dsimp only
    have h1mc : 0 < 1 - c ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1mc
    have hd1 : ∀ x : ℝ, HasDerivAt (fun t => Real.sin t - c * t) (Real.cos x - c) x := fun x =>
      (Real.hasDerivAt_sin x).sub (by simpa using (hasDerivAt_id' x).const_mul c)
    have hderiv1 : deriv (fun t => Real.sin t - c * t) = fun x => Real.cos x - c :=
      funext fun x => (hd1 x).deriv
    have hderiv2 : ∀ x : ℝ, deriv (deriv (fun t => Real.sin t - c * t)) x = -Real.sin x := fun x => by
      rw [hderiv1]
      exact ((Real.hasDerivAt_cos x).sub_const c).deriv
    intro k
    have hcos_p : Real.cos (Real.arccos c + 2 * Real.pi * k) = c := by
      rw [show (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_arccos (by linarith) (by linarith)]
    have hsin_p : Real.sin (Real.arccos c + 2 * Real.pi * k) = Real.sqrt (1 - c ^ 2) := by
      rw [show (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_arccos]
    have hcos_m : Real.cos (-Real.arccos c + 2 * Real.pi * k) = c := by
      rw [show (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]
    have hsin_m : Real.sin (-Real.arccos c + 2 * Real.pi * k) = -Real.sqrt (1 - c ^ 2) := by
      rw [show (2 : ℝ) * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_arccos]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hderiv1]; dsimp only; rw [hcos_p, sub_self]
    · rw [hderiv2, hsin_p]
    · rw [hderiv2, hsin_p]; linarith
    · rw [hderiv1]; dsimp only; rw [hcos_m, sub_self]
    · rw [hderiv2, hsin_m, neg_neg]
    · rw [hderiv2, hsin_m, neg_neg]; exact hsq_pos
  · -- (3) No zeros when c > 1
    intro c hc x
    have hd : HasDerivAt (fun t => Real.sin t - c * t) (Real.cos x - c) x :=
      (Real.hasDerivAt_sin x).sub (by simpa using (hasDerivAt_id' x).const_mul c)
    rw [hd.deriv]
    linarith [Real.cos_le_one x]
  · -- (4) Gradient-flow strict decrease
    intro f γ t hf hγ
    have hcomp := hf.hasDerivAt.comp t hγ
    dsimp only [Function.comp_def] at hcomp
    have heq : deriv f (γ t) * -deriv f (γ t) = -(deriv f (γ t)) ^ 2 := by ring
    rw [heq] at hcomp
    refine ⟨hcomp, by nlinarith [sq_nonneg (deriv f (γ t))], ?_⟩
    constructor
    · intro h; nlinarith [sq_nonneg (deriv f (γ t))]
    · intro h; simp [h]
  · -- (5) Novikov support finiteness and closure
    intro a b m ha hb
    refine ⟨?_, ?_, ?_⟩
    · have hfin := ha 0
      by_cases hemp : {k : ℤ | k ≤ 0 ∧ a k ≠ 0} = ∅
      · refine ⟨1, fun k hk => ?_⟩
        by_contra hne
        have hmem : k ∈ {k : ℤ | k ≤ 0 ∧ a k ≠ 0} := ⟨by omega, hne⟩
        rw [hemp] at hmem; exact hmem
      · have hne : hfin.toFinset.Nonempty := by
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hemp
          exact ⟨x, hfin.mem_toFinset.mpr hx⟩
        refine ⟨hfin.toFinset.min' hne, fun k hk => ?_⟩
        by_contra hanz
        have hk0 : k ≤ 0 := by
          have hm0 : hfin.toFinset.min' hne ≤ 0 :=
            (hfin.mem_toFinset.mp (Finset.min'_mem _ hne)).1
          omega
        have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hk0, hanz⟩
        have hle := Finset.min'_le _ k hmem
        omega
    · intro M
      refine ((ha M).union (hb M)).subset fun k hk => ?_
      by_cases h1 : a k = 0
      · right; exact ⟨hk.1, fun h2 => hk.2 (by simp [h1, h2])⟩
      · left; exact ⟨hk.1, h1⟩
    · intro M
      have hsub := ((ha (M - m)).image (fun j : ℤ => j + m))
      refine hsub.subset fun k hk => ⟨k - m, ⟨by simp only [Set.mem_setOf_eq] at hk ⊢; omega, hk.2⟩, by dsimp; omega⟩
