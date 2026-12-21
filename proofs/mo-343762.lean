import OMAStatements.S_mo_343762
import Mathlib.Tactic

-- Credit: @menelikbaye-digitalmethod

open scoped unitInterval
open OMA.S_mo_343762

private def peaks (x : ℝ) : ℝ := max (min (4*x) (2-4*x)) (min (8*x-4) (8-8*x))

private noncomputable def path : C(I, ℝ) :=
  ⟨fun x => peaks x, by unfold peaks; fun_prop⟩

private noncomputable def back : C(I, ℝ) :=
  path.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

private theorem regular : RegularPath path := by
  intro a b hab
  by_contra! h
  let y := peaks a
  let s : Finset ℝ := {y/4, (2-y)/4, (y+4)/8, (8-y)/8}
  apply Set.Icc_infinite (show (a : ℝ) < b from hab)
  apply s.finite_toSet.subset
  intro t ht
  have he := h (⟨t, a.property.1.trans ht.1, ht.2.trans b.property.2⟩ : I) ht
  change peaks t = y at he
  simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  unfold peaks at he
  simp only [max_def, min_def] at he
  split_ifs at he <;> grind

private theorem realize (a b : I) (hne : a ≠ b) :
    ∃ c d : I, c < d ∧ path c = path a ∧ path d = path b := by
  have bounds (t : I) : 0 ≤ peaks t ∧ peaks t ≤ 2 := by
    obtain ⟨lo, hi⟩ := t.property
    simp only [peaks, min_def, max_def]; split_ifs <;> constructor <;> linarith
  have top (t : I) (ht : peaks t = 2) : (t : ℝ) = 3/4 := by
    simp only [peaks, min_def, max_def] at ht; split_ifs at ht <;> linarith
  obtain ⟨a0, a2⟩ := bounds a
  obtain ⟨b0, b2⟩ := bounds b
  let c : I := ⟨(peaks a+4)/8, by constructor <;> linarith⟩
  let d : I := ⟨(8-peaks b)/8, by constructor <;> linarith⟩
  refine ⟨c, d, ?_, ?_, ?_⟩
  · change (peaks a + 4)/8 < (8-peaks b)/8
    by_contra! h
    exact hne (Subtype.ext ((top a (by linarith)).trans (top b (by linarith)).symm))
  · change peaks ((peaks a + 4)/8) = peaks a
    generalize peaks a = u at *
    simp only [peaks, min_def, max_def]; split_ifs <;> linarith
  · change peaks ((8 - peaks b)/8) = peaks b
    generalize peaks b = v at *
    simp only [peaks, min_def, max_def]; split_ifs <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  let flipTime := unitInterval.symm
  have rev (t : I) : back t = path (flipTime t) := rfl
  have inv (t : I) : flipTime (flipTime t) = t := unitInterval.symm_symm t
  refine ⟨path, back, regular, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨c, hc, hn⟩ := regular (flipTime b) (flipTime a) (unitInterval.strictAnti_symm hab)
    by_cases same : path (flipTime b) = path (flipTime a)
    · refine ⟨flipTime c, ⟨?_, ?_⟩, ?_⟩
      · simpa [flipTime] using unitInterval.strictAnti_symm.antitone hc.2
      · simpa [flipTime] using unitInterval.strictAnti_symm.antitone hc.1
      · simpa only [rev, inv, ← same] using hn
    · exact ⟨b, ⟨hab.le, le_rfl⟩, same⟩
  · norm_num [rev, flipTime, path, peaks]
  · norm_num [rev, flipTime, path, peaks]
  · ext y; constructor
    · rintro ⟨t, rfl⟩; exact ⟨flipTime t, by rw [rev, inv]⟩
    · rintro ⟨t, rfl⟩; exact ⟨flipTime t, rfl⟩
  · intro y
    exact ⟨{ toFun := fun t => ⟨flipTime t, by simpa only [rev, inv] using t.property⟩
             invFun := fun t => ⟨flipTime t, t.property⟩
             left_inv := fun t => Subtype.ext (inv t)
             right_inv := fun t => Subtype.ext (inv t) }⟩
  · intro a b h
    obtain ⟨c,d,hcd,hc,hd⟩ := realize b a h.ne'
    exact ⟨flipTime d, flipTime c, unitInterval.strictAnti_symm hcd, by rwa [rev, inv], by rwa [rev, inv]⟩
  · intro a b h
    exact realize (flipTime a) (flipTime b) (unitInterval.strictAnti_symm h).ne'
  · rintro ⟨e, inc, eqn⟩
    let m : I := ⟨1/2, by constructor <;> norm_num⟩
    let k : I := ⟨3/4, by constructor <;> norm_num⟩
    have hm := eqn m
    have hk := eqn k
    change peaks (1/2) = peaks (1 - (e m : ℝ)) at hm
    change peaks (3/4) = peaks (1 - (e k : ℝ)) at hk
    have hmk : (e m : ℝ) < (e k : ℝ) := inc (show m < k by change (1/2 : ℝ) < 3/4; norm_num)
    have h0 : 0 < (e m : ℝ) := lt_of_le_of_lt (e 0).property.1 (inc (show (0 : I) < m by change (0 : ℝ) < 1/2; norm_num))
    have hk' : (e k : ℝ) = 1/4 := by
      norm_num [peaks, min_def, max_def] at hk; split_ifs at hk <;> linarith
    norm_num [peaks, min_def, max_def] at hm; split_ifs at hm <;> linarith
