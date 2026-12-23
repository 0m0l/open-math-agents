import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1
import Mathlib

/-! Distinct surviving quadruples through a point give distinct finite chart slopes. -/

-- Credit: @longvvy

open scoped Classical

private noncomputable def normCoord (p q a : ℂ) := (a - p) / (q - p)

private noncomputable def chart (a : ℂ) : ℝ × ℝ :=
  (a.re / a.im, (a.re - 1) / a.im)

-- Translation and rescaling multiply signed area by a fixed positive factor.
private lemma area (p q : ℂ) (hpq : p ≠ q) (a b t : ℂ) :
    ((b-a) * starRingEnd ℂ (t-a)).im =
      ((normCoord p q b - normCoord p q a) *
        starRingEnd ℂ (normCoord p q t - normCoord p q a)).im * Complex.normSq (q-p) := by
  have diff (x : ℂ) : (normCoord p q x - normCoord p q a) * (q-p) = x-a := by
    unfold normCoord
    rw [← sub_div, div_mul_cancel₀ _ (sub_ne_zero.mpr hpq.symm)]
    ring
  rw [← diff b, ← diff t, map_mul, mul_mul_mul_comm, Complex.mul_conj,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

private lemma offAxis (p q : ℂ) (hpq : p ≠ q) (a : ℂ)
    (h : ((p-a) * starRingEnd ℂ (q-a)).im ≠ 0) : (normCoord p q a).im ≠ 0 := by
  have hp : normCoord p q p = 0 := by simp [normCoord]
  have hq : normCoord p q q = 1 := div_self (sub_ne_zero.mpr hpq.symm)
  intro ha
  apply h
  rw [area p q hpq, hp, hq]
  simp [Complex.mul_im, ha]

-- Clearing the three denominators recovers the original collinearity test.
private lemma chartCollinear (a b t : ℂ) (ha : a.im ≠ 0) (hb : b.im ≠ 0) (ht : t.im ≠ 0)
    (h : ((b-a) * starRingEnd ℂ (t-a)).im = 0) :
    ((chart t).2 - (chart a).2) * ((chart b).1 - (chart a).1) =
      ((chart b).2 - (chart a).2) * ((chart t).1 - (chart a).1) := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im] at h
  dsimp [chart]
  field_simp
  linear_combination -a.im * h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H2_R1.H4 := by
  classical
  intro Z Q p q z hpq hQ U f P hz hinj hx hg
  let u := normCoord p q
  have off (a : ℂ) (ha : a ∈ U) : (u a).im ≠ 0 :=
    offAxis p q hpq a (Finset.mem_filter.mp ha).2
  let S := Q.filter (fun F => z ∈ F ∧ F ⊆ U)
  let fiber (m : ℝ) := P.filter (fun w => w.2 - (f z).2 = m * (w.1 - (f z).1))
  have bound (m : ℝ) : (fiber m).card ≤ 4 := by
    refine le_trans (Finset.card_le_card ?_) (hg m ((f z).2 - m * (f z).1))
    intro w hw
    obtain ⟨hw, he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, by linarith only [he]⟩
  have slope (F : Finset ℂ) (hF : F ∈ S) :
      ∃ m : ℝ, F.image f = fiber m ∧ (fiber m).card = 4 := by
    obtain ⟨hFQ, hzF, hFU⟩ := Finset.mem_filter.mp hF
    obtain ⟨_, hcard, hcol⟩ := hQ F hFQ
    have hc : (F.image f).card = 4 :=
      (Finset.card_image_of_injOn (hinj.mono hFU)).trans hcard
    have hsub : F.image f ⊆ P := Finset.image_subset_image hFU
    -- Four distinct images cannot all lie on the vertical through f z.
    obtain ⟨b, hb, hne⟩ : ∃ b ∈ F, (f b).1 ≠ (f z).1 := by
      by_contra! hv
      have small : (F.image f).card ≤ 3 := by
        refine le_trans (Finset.card_le_card ?_) (hx (f z).1)
        intro w hw
        refine Finset.mem_filter.mpr ⟨hsub hw, ?_⟩
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
        exact hv t ht
      omega
    let m := ((f b).2 - (f z).2) / ((f b).1 - (f z).1)
    have incl : F.image f ⊆ fiber m := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨hsub hw, ?_⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      have h := hcol z hzF b hb t ht
      rw [area p q hpq] at h
      have hzero := (mul_eq_zero.mp h).resolve_right
        (mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr hpq.symm))
      dsimp only [m]
      rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr hne)]
      exact chartCollinear (u z) (u b) (u t) (off z hz) (off b (hFU hb)) (off t (hFU ht)) hzero
    have eq := Finset.eq_of_subset_of_card_le incl ((bound m).trans hc.ge)
    exact ⟨m, eq, eq ▸ hc⟩
  choose m hm using slope
  let key (F : Finset ℂ) := if h : F ∈ S then m F h else 0
  have spec F (hF : F ∈ S) : F.image f = fiber (key F) ∧ (fiber (key F)).card = 4 := by
    simpa only [key, dif_pos hF] using hm F hF
  have hi : Set.InjOn key S := by
    intro F hF G hG he
    apply Finset.image_injOn_powerset_of_injOn hinj
      (Finset.mem_powerset.mpr (Finset.mem_filter.mp hF).2.2)
      (Finset.mem_powerset.mpr (Finset.mem_filter.mp hG).2.2)
    change F.image f = G.image f
    rw [(spec F hF).1, (spec G hG).1, he]
  refine ⟨S.image key, (Finset.card_image_of_injOn hi).ge, ?_⟩
  intro r hr
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hr
  exact (spec F hF).2
