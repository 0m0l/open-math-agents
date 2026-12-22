import OMAStatements.S_mo_222641
import Mathlib
open Set Filter Topology OMA.S_mo_222641
private theorem unequal {x y : ℂ} (h : ∀ u : ℂ, ‖u‖ = 1 → x + u*y ≠ 0) : ‖x‖ ≠ ‖y‖ := by
  intro e
  by_cases hy : y = 0
  · subst y
    simp at e
    simpa [e] using h 1 (by simp)
  · apply h (-x/y) (by rw [norm_div, norm_neg, e, div_self (norm_ne_zero_iff.mpr hy)])
    field_simp <;> ring

 theorem OMA.solution : type_of% @OMA.S_mo_222641.main := by
  intro D a p q n C hn ho ha hconn hfr hC hp hq lp lq hline hslit k z hz
  have hb (b : Circle) : C k b ∈ closure D \ {a} := by
    have h : C k b ∈ frontier D := by rw [hfr]; exact mem_iUnion.mpr ⟨k,b,rfl⟩
    rw [frontier, ho.interior_eq] at h
    exact ⟨h.1, fun (e : C k b = a) => h.2 (e ▸ ha)⟩
  have dom (b : Circle) : ‖G p q (C k b) - G p q z‖ < ‖F p q (C k b) - F p q z‖ := by
    let X := fun w => F p q (C k b) - F p q w
    let Y := fun w => G p q (C k b) - G p q w
    have ne (w) (hw : w ∈ D \ {a}) : ‖X w‖ ≠ ‖Y w‖ := by
      apply unequal
      intro u hu e
      apply hslit u hu k b w hw
      dsimp [X,Y] at e
      push_cast; linear_combination e
    have cont (w) (hw : w ∈ D \ {a}) : ContinuousAt p w ∧ ContinuousAt q w :=
      ⟨(hp w ⟨subset_closure hw.1,hw.2⟩).continuousAt,(hq w ⟨subset_closure hw.1,hw.2⟩).continuousAt⟩
    have cx : ContinuousOn X (D \ {a}) := fun w hw => (continuousAt_const.sub ((cont w hw).1.add (cont w hw).2)).continuousWithinAt
    have cy : ContinuousOn Y (D \ {a}) := fun w hw => (continuousAt_const.sub ((cont w hw).2.sub (cont w hw).1)).continuousWithinAt
    have l0 : Tendsto (fun w : ℂ => w-a) (𝓝[≠] a) (𝓝 0) := by simpa using (tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id (𝓝[≠] a) (𝓝 a)).sub_const a
    have lx : Tendsto (fun w => (w-a)*X w) (𝓝[≠] a) (𝓝 (-2)) := by
      convert (l0.mul_const (F p q (C k b))).sub (lp.add lq) using 1 <;> first | (funext w; dsimp [X,F]; ring) | norm_num
    have ly : Tendsto (fun w => (w-a)*Y w) (𝓝[≠] a) (𝓝 0) := by
      convert (l0.mul_const (G p q (C k b))).sub (lq.sub lp) using 1 <;> first | (funext w; dsimp [Y,G]; ring) | norm_num
    have ev := ly.norm.eventually_lt lx.norm (by norm_num)
    obtain ⟨w,hw,hd⟩ := (ev.and (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha))).exists
    have lt : ‖Y w‖ < ‖X w‖ := by simp only [norm_mul] at hw; by_contra! e; exact hw.not_ge (mul_le_mul_of_nonneg_left e (norm_nonneg _))
    by_contra! bad
    obtain ⟨v,hv,eq⟩ := hconn.intermediate_value₂ (a := w) (b := z) (by refine ⟨hd,?_⟩; intro e; have : w = a := e; subst w; simp at hw) hz cy.norm cx.norm lt.le bad
    exact ne v hv eq.symm
  let B := C k
  let H := fun (x : ℝ × Circle) => F p q (B x.2) + (min (2*x.1) 1 : ℝ) * (G p q (B x.2) - G p q z) + (max (2*x.1-1) 0 : ℝ) * (2*q (B 1)-2*q (B x.2))
  have cp : Continuous (p ∘ B) := continuous_iff_continuousAt.mpr fun b => (hp _ (hb b)).continuousAt.comp (hC k).1.continuousAt
  have cq : Continuous (q ∘ B) := continuous_iff_continuousAt.mpr fun b => (hq _ (hb b)).continuousAt.comp (hC k).1.continuousAt
  refine ⟨H, ?_, ?_, ⟨2*q (B 1)-G p q z,?_⟩, ?_⟩
  · have hp' : Continuous (fun x : ℝ × Circle => p (B x.2)) := cp.comp continuous_snd
    have hq' : Continuous (fun x : ℝ × Circle => q (B x.2)) := cq.comp continuous_snd
    have c₁ : Continuous (fun x : ℝ × Circle => (↑(min (2*x.1) 1) : ℂ)) := Complex.continuous_ofReal.comp (by fun_prop : Continuous (fun x : ℝ × Circle => min (2*x.1) 1))
    have c₂ : Continuous (fun x : ℝ × Circle => (↑(max (2*x.1-1) 0) : ℂ)) := Complex.continuous_ofReal.comp (by fun_prop : Continuous (fun x : ℝ × Circle => max (2*x.1-1) 0))
    exact (((hp'.add hq').add (c₁.mul ((hq'.sub hp').sub continuous_const))).add (c₂.mul (continuous_const.sub (continuous_const.mul hq'))))
  · intro b; simp [H,B]
  · intro b; norm_num [H,F,G]; ring
  intro t ht b e
  by_cases h : 2*t ≤ 1
  · have eq : F p q (B b)-F p q z = -(↑(2*t) : ℂ)*(G p q (B b)-G p q z) := by
      simp [H,min_eq_left h,max_eq_right (sub_nonpos.mpr h)] at e
      try push_cast at *
      linear_combination e
    have := dom b
    rw [← show B b = C k b from rfl,eq,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2*t)] at this
    nlinarith [norm_nonneg (G p q (B b)-G p q z)]
  · have h' : 1 ≤ 2*t := by linarith
    have eq : q z = q (B b) + ((2*t-1 : ℝ) : ℂ)*(q (B 1)-q (B b)) := by
      simp [H,min_eq_right h',max_eq_left (sub_nonneg.mpr h'),F,G] at e
      push_cast; linear_combination -e/2
    have hi : IsPreconnected (range (fun b => (q (B b)).re)) := isPreconnected_range (Complex.continuous_re.comp cq)
    have between : (q z).re ∈ uIcc (q (B b)).re (q (B 1)).re := by
      rw [eq]; simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]; rw [mem_uIcc]; rcases le_total (q (B b)).re (q (B 1)).re with l|l <;> [left; right] <;> constructor <;> nlinarith [ht.2,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr l),mul_nonneg (by linarith [ht.2] : 0 ≤ 1-(2*t-1)) (sub_nonneg.mpr l)]
    obtain ⟨d,hd⟩ := hi.ordConnected.uIcc_subset ⟨b,rfl⟩ ⟨1,rfl⟩ between
    have hd' : q (B d) = q z := by
      apply Complex.ext hd
      obtain ⟨r,s,hs⟩ := hline k
      rw [eq]; simp [Complex.mul_im,B,(hs _).2]
    apply hslit 1 (by simp) k d z hz
    change F p q (B d) + _ = _
    simp [F,G]; linear_combination 2*hd'
