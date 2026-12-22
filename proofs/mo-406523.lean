import OMAStatements.S_mo_406523
import Mathlib

open MeasureTheory
open OMA.S_mo_406523

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro h
  set f : ℝ × Space → ℝ := fun z => 27 / 5 * z.1 ^ (2 / 3 : ℝ) + (z.2 0) ^ 2 + (z.2 1) ^ 2 + (z.2 2) ^ 2
    with hf
  have hsm : ContDiffOn ℝ ⊤ f {z | 0 < z.1} := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have h1 : ContDiffAt ℝ ⊤ (fun z : ℝ × Space => z.1 ^ (2 / 3 : ℝ)) z :=
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hz)).comp z contDiffAt_fst
    have hc : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun z : ℝ × Space => (z.2 i) ^ 2) := fun i =>
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd).pow 2
    exact ((((contDiffAt_const (c := (27 / 5 : ℝ))).mul h1).add (hc 0).contDiffAt).add
      (hc 1).contDiffAt).add (hc 2).contDiffAt
  have hdt : ∀ s : ℝ, 0 < s → ∀ x : Space, dt f s x = 27 / 5 * ((2 / 3) * s ^ ((2 / 3 : ℝ) - 1)) := by
    intro s hs x
    unfold dt
    have hd : HasDerivAt (fun s' => f (s', x)) (27 / 5 * ((2 / 3) * s ^ ((2 / 3 : ℝ) - 1))) s := by
      have := ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl (ne_of_gt hs))).const_mul
        (27 / 5 : ℝ)).add_const ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)
      have e : (fun s' => f (s', x)) =
          fun s' => 27 / 5 * s' ^ (2 / 3 : ℝ) + ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) := by
        funext s'
        simp only [hf]
        ring
      rw [e]; exact this
    exact hd.deriv
  have hlap : ∀ t : ℝ, ∀ x : Space, lap f t x = 6 := by
    intro t x
    unfold lap
    have hi : ∀ i : Fin 3, (fun r => f (t, Function.update x i r)) =
        fun r => r ^ 2 + (f (t, x) - (x i) ^ 2) := by
      intro i
      funext r
      fin_cases i <;> simp [hf] <;> ring
    have hd : ∀ (i : Fin 3) (s : ℝ), deriv (fun r => f (t, Function.update x i r)) s = 2 * s := by
      intro i s
      rw [hi i]
      have := (hasDerivAt_pow 2 s).add_const (f (t, x) - (x i) ^ 2)
      rw [this.deriv]
      push_cast
      ring
    have hd2 : ∀ (i : Fin 3) (y : ℝ),
        deriv (fun s => deriv (fun r => f (t, Function.update x i r)) s) y = 2 := by
      intro i y
      simp_rw [hd i]
      have := (hasDerivAt_id y).const_mul (2 : ℝ)
      simp [this.deriv]
    simp only [hd2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have heq : ∀ t : ℝ, 0 < t → ∀ x : Space,
      deriv (fun s => dt f s x) t + (2 / t) * dt f t x - t ^ (-4/3 : ℝ) * lap f t x = 0 := by
    intro t ht x
    have hev : (fun s => dt f s x) =ᶠ[nhds t] (fun s => 27 / 5 * ((2 / 3) * s ^ ((2 / 3 : ℝ) - 1))) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hdt s hs x
    have hD : HasDerivAt (fun s => 27 / 5 * ((2 / 3) * s ^ ((2 / 3 : ℝ) - 1)))
        (27 / 5 * ((2 / 3) * (((2 / 3 : ℝ) - 1) * t ^ ((2 / 3 : ℝ) - 1 - 1)))) t :=
      ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ) - 1) (Or.inl (ne_of_gt ht))).const_mul
        (2 / 3 : ℝ)).const_mul (27 / 5 : ℝ)
    rw [(hD.congr_of_eventuallyEq hev).deriv, hdt t ht x, hlap t x]
    have e1 : t ^ ((2 / 3 : ℝ) - 1) = t * t ^ (-4/3 : ℝ) := by
      rw [show ((2 / 3 : ℝ) - 1) = 1 + (-4/3 : ℝ) by norm_num, Real.rpow_add ht, Real.rpow_one]
    have e2 : t ^ ((2 / 3 : ℝ) - 1 - 1) = t ^ (-4/3 : ℝ) := by norm_num
    rw [e1, e2]
    field_simp
    ring
  obtain ⟨C, hC, T, hT, hbound⟩ := h f hsm heq
  set t := max T (C + 1) with ht_def
  have htT : T ≤ t := le_max_left _ _
  have htC : C + 1 ≤ t := le_max_right _ _
  have ht : 0 < t := lt_of_lt_of_le hT htT
  have hb := hbound t htT
  have hconst : dt f t = fun _ => 27 / 5 * ((2 / 3) * t ^ ((2 / 3 : ℝ) - 1)) := by
    funext x; exact hdt t ht x
  rw [hconst, eLpNormEssSup_const _ (NeZero.ne _)] at hb
  have hpos : 0 < 27 / 5 * ((2 / 3) * t ^ ((2 / 3 : ℝ) - 1)) := by positivity
  rw [Real.enorm_eq_ofReal hpos.le] at hb
  have hq : 0 ≤ C * t ^ (-4/3 : ℝ) := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff hq] at hb
  have e1 : t ^ ((2 / 3 : ℝ) - 1) = t * t ^ (-4/3 : ℝ) := by
    rw [show ((2 / 3 : ℝ) - 1) = 1 + (-4/3 : ℝ) by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [e1] at hb
  have hp : 0 < t ^ (-4/3 : ℝ) := Real.rpow_pos_of_pos ht _
  have : 18 / 5 * t ≤ C := by
    have h2 : (18 / 5 * t) * t ^ (-4/3 : ℝ) ≤ C * t ^ (-4/3 : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right h2 hp
  linarith
