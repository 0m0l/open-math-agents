import OMAStatements.S_mo_244559

open OMA.S_mo_244559
open Set MeasureTheory

namespace OMA.P_mo_244559

noncomputable def a (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  positivity

lemma a_succ (n : ℕ) : a (n+1) = a n / 2 := by
  unfold a
  rw [pow_succ]
  ring

lemma a_anti : Antitone a := by
  exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).antitone

lemma scale {r : ℝ} (hr : 0 < r) (hr' : r < 1/4) :
    ∃ n : ℕ, a n / 8 ≤ r ∧ r < a n / 4 := by
  have h : ∃ k : ℕ, a k ≤ 4*r := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 4*r)
      (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨k,hk.le⟩
  have hp := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hp
    norm_num [a] at hp
    linarith
  | succ n =>
    rw [he,a_succ] at hp
    have hn := Nat.find_min h (show n < Nat.find h by omega)
    exact ⟨n, by linarith, by linarith [lt_of_not_ge hn]⟩

end OMA.P_mo_244559

open OMA.P_mo_244559

theorem OMA.solution : type_of% @OMA.S_mo_244559.main := by
  classical
  intro G hG hpos
  let b : ℕ → ℝ := fun n => min (a n / 8) (a n / 16 / G (a n / 8))
  have hb (n : ℕ) : 0 < b n := by
    have ha := a_pos n
    have hg := hpos (a n / 8) (by positivity)
    exact lt_min (by positivity) (by positivity)
  have hb' (n : ℕ) : b n ≤ a n / 8 := min_le_left .. 
  let Y : Set ℝ := ⋃ n : ℕ, Ioo (a n) (a n + b n)
  let X : Set ℝ := closure Y
  have hY : IsOpen Y := isOpen_iUnion fun _ => isOpen_Ioo
  have hX : X ⊆ Icc 0 2 := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have ha := a_pos n
    have ha' := a_anti (Nat.zero_le n)
    change a n ≤ a 0 at ha'
    have ha0 : a 0 = 1 := by norm_num [a]
    rw [ha0] at ha'
    exact ⟨by linarith [hn.1], by linarith [hn.2,hb' n]⟩
  have hc : IsCompact X := isCompact_Icc.of_isClosed_subset isClosed_closure hX
  have hm (n : ℕ) : a n ∈ X := by
    have hs : Icc (a n) (a n + b n) ⊆ X := by
      rw [← closure_Ioo (by linarith [hb n] : a n ≠ a n + b n)]
      exact closure_mono (subset_iUnion (fun i => Ioo (a i) (a i + b i)) n)
    exact hs ⟨le_rfl, by linarith [hb n]⟩
  refine ⟨X,hc,hY.perfect_closure,⟨a 0,hm 0⟩,?_,?_⟩
  · intro s hs
    rcases Measure.hausdorffMeasure_zero_or_top hs X with hz | ht
    · exact hz
    · rw [hausdorffMeasure_real] at ht
      exact False.elim ((ne_of_lt hc.measure_lt_top) ht)
  · intro r hr hr' C hC hdiam
    obtain ⟨n, hn, hn'⟩ := scale hr hr'
    have hcover : X ⊆ Iic (3*a n/4) ∪ Icc (a n) (a n+b n) ∪ Ici (2*a n) := by
      apply closure_minimal _ ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici)
      intro x hx
      obtain ⟨m,hm'⟩ := mem_iUnion.mp hx
      rcases lt_trichotomy m n with h | rfl | h
      · have haa := a_anti (Nat.succ_le_of_lt h)
        rw [a_succ] at haa
        exact Or.inr (show 2*a n ≤ x by linarith [hm'.1])
      · exact Or.inl (Or.inr ⟨hm'.1.le,hm'.2.le⟩)
      · have haa := a_anti (Nat.succ_le_of_lt h)
        rw [a_succ] at haa
        exact Or.inl (Or.inl (show x ≤ 3*a n/4 by linarith [hm'.2,hb' m,a_pos n]))
    have hmem : a n ∈ ⋃ U ∈ C, U := hC.symm ▸ hm n
    obtain ⟨U,hU⟩ := mem_iUnion.mp hmem
    obtain ⟨hUC,haU⟩ := mem_iUnion.mp hU
    have hsub : U ⊆ X := by
      intro x hx
      rw [← hC]
      exact mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨hUC,hx⟩⟩
    have hsmall : U ⊆ Icc (a n) (a n+b n) := by
      intro x hx
      have hd := (Metric.dist_le_diam_of_mem (hc.isBounded.subset hsub) haU hx).trans (hdiam U hUC)
      rw [Real.dist_eq, abs_le] at hd
      rcases hcover (hsub hx) with (hl | hmid) | hh
      · exfalso
        change x ≤ 3*a n/4 at hl
        linarith [hd.2]
      · exact hmid
      · exfalso
        change 2*a n ≤ x at hh
        linarith [hd.1, a_pos n]
    have hdu := Metric.diam_mono hsmall (isCompact_Icc.isBounded)
    rw [Real.diam_Icc (by linarith [hb n] : a n ≤ a n+b n)] at hdu
    have hgr := hpos r hr
    have hgn := hpos (a n/8) (by positivity [a_pos n])
    have hgle : G r ≤ G (a n/8) :=
      hG (by exact mem_Ioi.mpr (by positivity [a_pos n])) (mem_Ioi.mpr hr) hn
    have hbn : b n ≤ a n/16 / G (a n/8) := min_le_right ..
    have hprod : b n * G (a n/8) ≤ a n/16 := (le_div_iff₀ hgn).mp hbn
    refine ⟨U,hUC,?_⟩
    calc
      G r * Metric.diam U ≤ G r * b n := mul_le_mul_of_nonneg_left (by linarith) hgr.le
      _ ≤ G (a n/8) * b n := mul_le_mul_of_nonneg_right hgle (hb n).le
      _ ≤ a n/16 := by simpa [mul_comm] using hprod
      _ < r := by linarith [a_pos n]
