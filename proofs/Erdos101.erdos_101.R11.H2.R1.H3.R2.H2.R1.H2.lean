import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1

-- Credit: @NathanNT
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1.H2 := by
  intro Z F G p q z pq off fZ f4 fline gZ g4 gline pf zf qg zg
  let d := q - p
  let u := fun w : ℂ => (w-p) / d
  let U := Z.filter (fun w => ((p-w) * starRingEnd ℂ (q-w)).im ≠ 0)
  let f := fun w : ℂ => ((u w).re / (u w).im, ((u w).re - 1) / (u w).im)
  let P := U.image f
  have dn : d ≠ 0 := sub_ne_zero.mpr pq.symm
  have up : u p = 0 := by simp [u]
  have uq : u q = 1 := div_self dn
  have back (x y : ℂ) : x - y = (u x - u y) * d := by
    dsimp [u]
    rw [sub_mul, div_mul_cancel₀ _ dn, div_mul_cancel₀ _ dn]
    ring
  have one : Function.Injective u := by
    intro x y he
    exact sub_eq_zero.mp (by rw [back x y, he, sub_self, zero_mul])
  -- Every signed area is multiplied by the same nonzero factor.
  have det (x y w : ℂ) :
      ((y-x) * starRingEnd ℂ (w-x)).im = 0 ↔
      ((u y-u x) * starRingEnd ℂ (u w-u x)).im = 0 := by
    have dd : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
      intro h
      exact dn (Complex.ext (by simp; nlinarith) (by simp; nlinarith))
    have h : ((y-x) * starRingEnd ℂ (w-x)).im =
        ((u y-u x) * starRingEnd ℂ (u w-u x)).im * (d.re ^ 2 + d.im ^ 2) := by
      rw [back y x, back w x]
      simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h, mul_eq_zero, or_iff_left dd]
  have height (w : ℂ) :
      ((p-w) * starRingEnd ℂ (q-w)).im = 0 ↔ (u w).im = 0 := by
    rw [det, up, uq]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
    constructor <;> intro h <;> linarith
  have nz : (u z).im ≠ 0 := fun h => off ((height z).mpr h)
  -- Subtracting the two chart coordinates recovers reciprocal height.
  have chart : Set.InjOn f U := by
    intro x hx y hy he
    have nx : (u x).im ≠ 0 := fun h => (mem_filter.mp hx).2 ((height x).mpr h)
    have h₁ : (u x).re / (u x).im = (u y).re / (u y).im := congrArg Prod.fst he
    have diff (w : ℂ) : (f w).1 - (f w).2 = (u w).im⁻¹ := by
      dsimp [f]
      rw [← sub_div]
      ring
    have same : (u x).im = (u y).im := inv_injective (by rw [← diff, he, diff])
    apply one
    exact Complex.ext ((div_left_inj' nx).mp (by rwa [← same] at h₁)) same
  have axis (H : Finset ℂ) (v : ℂ) (a : ℝ) (coord : ℝ × ℝ → ℝ)
      (cv : u v = (a : ℂ)) (form : ∀ w, coord (f w) = ((u w).re - a) / (u w).im)
      (sub : H ⊆ Z) (size : H.card = 4) (mem : v ∈ H)
      (line : ∀ w ∈ H, ((z-v) * starRingEnd ℂ (w-v)).im = 0) :
      3 ≤ (P.filter (fun t => coord t = coord (f z))).card := by
    have three : (H.erase v).card = 3 := by rw [card_erase_of_mem mem, size]
    have here : ∀ w ∈ H.erase v, w ∈ U ∧ coord (f w) = coord (f z) := by
      intro w hw
      obtain ⟨ne, wh⟩ := mem_erase.mp hw
      have h := (det v z w).mp (line w wh)
      rw [cv] at h
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h
      have wn : (u w).im ≠ 0 := by
        intro wz
        rw [wz, neg_zero, mul_zero, zero_add] at h
        have r := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)
        exact ne (one (by rw [cv]; exact Complex.ext (by simpa using r) (by simpa using wz)))
      refine ⟨mem_filter.mpr ⟨sub wh, fun t => wn ((height w).mp t)⟩, ?_⟩
      rw [form, form, div_eq_div_iff wn nz]
      linarith
    refine le_trans three.symm.le (card_le_card_of_injOn f ?_ ?_)
    · intro w hw
      exact mem_filter.mpr ⟨mem_image_of_mem f (here w hw).1, (here w hw).2⟩
    · exact chart.mono (fun w hw => (here w hw).1)
  exact ⟨axis F p 0 Prod.fst (by simpa using up) (by intro w; simp [f]) fZ f4 pf
            (fun w hw => fline p pf z zf w hw),
    axis G q 1 Prod.snd (by simpa using uq) (fun _ => rfl) gZ g4 qg
            (fun w hw => gline q qg z zg w hw)⟩
