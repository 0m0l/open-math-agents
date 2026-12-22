import OMAStatements.S_mo_114059
import Mathlib
open MeasureTheory Set Filter Topology ENNReal

namespace OMA.Aux114059

theorem varC {φ Ψ : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → |φ y - φ x| ≤ Ψ y - Ψ x) :
    eVariationOn φ (Icc a b) ≤ ENNReal.ofReal (Ψ b - Ψ a) := by
  apply iSup_le
  rintro ⟨n, ⟨v, hv, vs⟩⟩
  have hstep : ∀ i, |φ (v (i+1)) - φ (v i)| ≤ Ψ (v (i+1)) - Ψ (v i) := fun i =>
    h _ _ (vs i).1 (hv (Nat.le_succ i)) (vs (i+1)).2
  calc ∑ i ∈ Finset.range n, edist (φ (v (i+1))) (φ (v i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (Ψ (v (i+1)) - Ψ (v i)) := by
        gcongr with i hi
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hstep i)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (Ψ (v (i+1)) - Ψ (v i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => (abs_nonneg _).trans (hstep i)).symm
    _ = ENNReal.ofReal (Ψ (v n) - Ψ (v 0)) := by rw [Finset.sum_range_sub (fun i => Ψ (v i))]
    _ ≤ ENNReal.ofReal (Ψ b - Ψ a) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 := h (v n) b (vs n).1 (vs n).2 le_rfl
        have h2 := h a (v 0) le_rfl (vs 0).1 (vs 0).2
        linarith [abs_nonneg (φ b - φ (v n)), abs_nonneg (φ (v 0) - φ a)]

theorem absle {H : ℝ → ℝ} {s : Set ℝ} (hs : eVariationOn H s ≠ ⊤) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : |H x - H y| ≤ (eVariationOn H s).toReal := by
  have := eVariationOn.edist_le H hx hy
  rw [edist_dist, Real.dist_eq] at this
  exact (ENNReal.ofReal_le_iff_le_toReal hs).1 this

theorem vadd {H : ℝ → ℝ} {a b x y z : ℝ} (hv : eVariationOn H (Icc a b) ≠ ⊤) (hax : a ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hzb : z ≤ b) :
    (eVariationOn H (Icc x z)).toReal =
      (eVariationOn H (Icc x y)).toReal + (eVariationOn H (Icc y z)).toReal := by
  have e := eVariationOn.Icc_add_Icc H (s := univ) hxy hyz (mem_univ y)
  simp only [univ_inter] at e
  have f1 : eVariationOn H (Icc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (eVariationOn.mono H (Icc_subset_Icc hax (hyz.trans hzb)))
  have f2 : eVariationOn H (Icc y z) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (eVariationOn.mono H (Icc_subset_Icc (hax.trans hxy) hzb))
  rw [← e, ENNReal.toReal_add f1 f2]

theorem vfin {H : ℝ → ℝ} {a b x z : ℝ} (hv : eVariationOn H (Icc a b) ≠ ⊤) (hax : a ≤ x)
    (hzb : z ≤ b) : eVariationOn H (Icc x z) ≠ ⊤ :=
  ne_top_of_le_ne_top hv (eVariationOn.mono H (Icc_subset_Icc hax hzb))

theorem varL1 {u H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hu : AntitoneOn u (Icc a b))
    (hu0 : ∀ x ∈ Icc a b, 0 ≤ u x) (hH0 : ∀ x ∈ Icc a b, 0 ≤ H x)
    (hv : eVariationOn H (Icc a b) ≠ ⊤) :
    eVariationOn (fun x => u x * H x) (Icc a b) ≤
      ENNReal.ofReal (u a * (eVariationOn H (Icc a b)).toReal + H b * (u a - u b)) := by
  set V : ℝ → ℝ := fun x => (eVariationOn H (Icc x b)).toReal with hV
  have hVb : V b = 0 := by
    simp [hV, eVariationOn.subsingleton H (Set.subsingleton_Icc_of_ge (le_refl b))]
  have key := varC (φ := fun x => u x * H x) (Ψ := fun x => -(u x * (H b + V x))) (a := a) (b := b)
    (by
      intro x y hax hxy hyb
      have hxs : x ∈ Icc a b := ⟨hax, hxy.trans hyb⟩
      have hys : y ∈ Icc a b := ⟨hax.trans hxy, hyb⟩
      have esplit : V x = (eVariationOn H (Icc x y)).toReal + V y :=
        vadd hv hax hxy hyb le_rfl
      have e1 : |H y - H x| ≤ (eVariationOn H (Icc x y)).toReal :=
        absle (vfin hv hax hyb) ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩
      have e2 : |H x - H b| ≤ V x := absle (vfin hv hax le_rfl) ⟨le_rfl, hxy.trans hyb⟩
        ⟨hxy.trans hyb, le_rfl⟩
      have uxy : u y ≤ u x := hu hxs hys hxy
      have uy0 := hu0 y hys
      have Hx0 := hH0 x hxs
      have hVy : 0 ≤ V y := ENNReal.toReal_nonneg
      obtain ⟨l1, l2⟩ := abs_le.mp e1
      obtain ⟨l3, l4⟩ := abs_le.mp e2
      have hd : 0 ≤ u x - u y := by linarith
      have q1 : u y * (H y - H x) ≤ u y * (eVariationOn H (Icc x y)).toReal :=
        mul_le_mul_of_nonneg_left l2 uy0
      have q2 : -(u y * (eVariationOn H (Icc x y)).toReal) ≤ u y * (H y - H x) := by
        have := mul_le_mul_of_nonneg_left l1 uy0; linarith
      have q3 : (u x - u y) * H x ≤ (u x - u y) * (H b + V x) :=
        mul_le_mul_of_nonneg_left (by linarith) hd
      have q4 : 0 ≤ (u x - u y) * H x := mul_nonneg hd Hx0
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith)
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [hVb]
  have : V a = (eVariationOn H (Icc a b)).toReal := rfl
  rw [this]; nlinarith


theorem varSum {G1 G2 : ℝ → ℝ} {a b : ℝ} (h1 : eVariationOn G1 (Icc a b) ≠ ⊤)
    (h2 : eVariationOn G2 (Icc a b) ≠ ⊤) :
    eVariationOn (fun x => G1 x + G2 x) (Icc a b) ≤
      ENNReal.ofReal ((eVariationOn G1 (Icc a b)).toReal + (eVariationOn G2 (Icc a b)).toReal) := by
  have key := varC (φ := fun x => G1 x + G2 x)
    (Ψ := fun x => (eVariationOn G1 (Icc a x)).toReal + (eVariationOn G2 (Icc a x)).toReal)
    (a := a) (b := b) (by
      intro x y hax hxy hyb
      have s1 := vadd h1 le_rfl hax hxy hyb
      have s2 := vadd h2 le_rfl hax hxy hyb
      have e1 : |G1 y - G1 x| ≤ (eVariationOn G1 (Icc x y)).toReal :=
        absle (vfin h1 hax hyb) ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩
      have e2 : |G2 y - G2 x| ≤ (eVariationOn G2 (Icc x y)).toReal :=
        absle (vfin h2 hax hyb) ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩
      have : |G1 y + G2 y - (G1 x + G2 x)| ≤ |G1 y - G1 x| + |G2 y - G2 x| := by
        rw [show G1 y + G2 y - (G1 x + G2 x) = (G1 y - G1 x) + (G2 y - G2 x) by ring]
        exact abs_add_le _ _
      linarith)
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  simp [eVariationOn.subsingleton G1 (Set.subsingleton_Icc_of_ge (le_refl a)),
    eVariationOn.subsingleton G2 (Set.subsingleton_Icc_of_ge (le_refl a))]

theorem window {u H : ℝ → ℝ} {p q z I m Vw : ℝ} (hpq : p < q) (hsub : Icc p q ⊆ Icc 0 1)
    (hm : 0 < m) (hum : ∀ y ∈ Icc p q, m ≤ u y) (hH0 : ∀ y ∈ Icc p q, 0 ≤ H y)
    (hz : ∀ y ∈ Icc p q, H z ≤ H y + Vw)
    (hI : ∫⁻ y in Icc 0 1, ENNReal.ofReal (u y * H y) ≤ ENNReal.ofReal I) (hI0 : 0 ≤ I) :
    H z ≤ Vw + I / ((q - p) * m) := by
  have hpos : 0 < (q - p) * m := mul_pos (by linarith) hm
  have hdiv : 0 ≤ I / ((q - p) * m) := div_nonneg hI0 hpos.le
  by_cases ht : H z - Vw ≤ 0
  · linarith
  replace ht := not_le.mp ht
  have hle : ENNReal.ofReal (m * (H z - Vw)) * volume (Icc p q) ≤ ENNReal.ofReal I := by
    rw [← setLIntegral_const]
    calc ∫⁻ _ in Icc p q, ENNReal.ofReal (m * (H z - Vw))
        ≤ ∫⁻ y in Icc p q, ENNReal.ofReal (u y * H y) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro y hy
          apply ENNReal.ofReal_le_ofReal
          have := hz y hy
          exact mul_le_mul (hum y hy) (by linarith) ht.le (by linarith [hum y hy])
      _ ≤ ∫⁻ y in Icc 0 1, ENNReal.ofReal (u y * H y) := lintegral_mono_set hsub
      _ ≤ _ := hI
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff hI0] at hle
  have : H z - Vw ≤ I / ((q - p) * m) := by
    rw [le_div_iff₀ hpos]; nlinarith
  linarith

theorem LY {u H : ℝ → ℝ} {c δ I θ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hcδ : c + δ ≤ 1 - 2 * δ)
    (hu : AntitoneOn u (Icc 0 1)) (hu0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ u x) (hm : 0 < u (1 - δ))
    (hθ1 : u 0 ≤ θ) (hθ2 : 2 * u c - u 1 ≤ θ) (hH0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x)
    (hv : eVariationOn H (Icc 0 1) ≠ ⊤)
    (hI : ∫⁻ y in Icc 0 1, ENNReal.ofReal (u y * H y) ≤ ENNReal.ofReal I) (hI0 : 0 ≤ I) :
    eVariationOn (fun x => u x * H x) (Icc 0 1) ≤
      ENNReal.ofReal (θ * (eVariationOn H (Icc 0 1)).toReal +
        (u 0 - u 1) * (I / (δ * u (1 - δ)))) := by
  have hc1 : c ≤ 1 := by linarith
  have split := eVariationOn.Icc_add_Icc (fun x => u x * H x) (s := univ) hc hc1 (mem_univ c)
  simp only [univ_inter] at split
  have L1a := varL1 (u := u) (H := H) hc (hu.mono (Icc_subset_Icc le_rfl hc1))
    (fun x hx => hu0 x ⟨hx.1, hx.2.trans hc1⟩) (fun x hx => hH0 x ⟨hx.1, hx.2.trans hc1⟩)
    (vfin hv le_rfl hc1)
  have L1b := varL1 (u := u) (H := H) hc1 (hu.mono (Icc_subset_Icc hc le_rfl))
    (fun x hx => hu0 x ⟨hc.trans hx.1, hx.2⟩) (fun x hx => hH0 x ⟨hc.trans hx.1, hx.2⟩)
    (vfin hv hc le_rfl)
  set J := I / (δ * u (1 - δ)) with hJ
  set A := (eVariationOn H (Icc c (c + δ))).toReal
  set B := (eVariationOn H (Icc (1 - 2 * δ) 1)).toReal
  set M := (eVariationOn H (Icc (c + δ) (1 - 2 * δ))).toReal
  set V0c := (eVariationOn H (Icc 0 c)).toReal
  have hmem : ∀ y, 0 ≤ y → y ≤ 1 → y ∈ Icc (0:ℝ) 1 := fun y h1 h2 => ⟨h1, h2⟩
  have uc_le : u c ≤ u 0 := hu (hmem 0 le_rfl zero_le_one) (hmem c hc hc1) hc
  have u1_le : u 1 ≤ u c := hu (hmem c hc hc1) (hmem 1 zero_le_one le_rfl) hc1
  have u10 : 0 ≤ u 1 := hu0 1 (hmem 1 zero_le_one le_rfl)
  have W1 : H c ≤ A + I / (((c + δ) - c) * u (1 - δ)) := by
    apply window (u := u) (H := H) (by linarith) (Icc_subset_Icc hc (by linarith)) hm
    · intro y hy; exact hu (hmem y (hc.trans hy.1) (by linarith [hy.2]))
        (hmem (1 - δ) (by linarith) (by linarith)) (by linarith [hy.2])
    · intro y hy; exact hH0 y (hmem y (hc.trans hy.1) (by linarith [hy.2]))
    · intro y hy
      have := absle (vfin hv hc (by linarith : c + δ ≤ 1)) (left_mem_Icc.2 (by linarith : c ≤ c + δ)) hy
      have := (abs_le.mp this).2; linarith
    · exact hI
    · exact hI0
  have W2 : H 1 ≤ B + I / (((1 - δ) - (1 - 2 * δ)) * u (1 - δ)) := by
    apply window (u := u) (H := H) (by linarith) (Icc_subset_Icc (by linarith) (by linarith)) hm
    · intro y hy; exact hu (hmem y (by linarith [hy.1]) (by linarith [hy.2]))
        (hmem (1 - δ) (by linarith) (by linarith)) hy.2
    · intro y hy; exact hH0 y (hmem y (by linarith [hy.1]) (by linarith [hy.2]))
    · intro y hy
      have := absle (vfin hv (by linarith : 0 ≤ 1 - 2 * δ) le_rfl)
        (⟨by linarith, le_rfl⟩ : (1:ℝ) ∈ Icc (1 - 2 * δ) 1) (⟨hy.1, by linarith [hy.2]⟩)
      have := (abs_le.mp this).2; linarith
    · exact hI
    · exact hI0
  rw [show (c + δ) - c = δ by ring] at W1
  rw [show (1 - δ) - (1 - 2 * δ) = δ by ring] at W2
  have d1 : (eVariationOn H (Icc 0 1)).toReal = V0c + (eVariationOn H (Icc c 1)).toReal :=
    vadd hv le_rfl hc hc1 le_rfl
  have d2 : (eVariationOn H (Icc c 1)).toReal = A + (eVariationOn H (Icc (c + δ) 1)).toReal :=
    vadd hv hc (by linarith) (by linarith) le_rfl
  have d3 : (eVariationOn H (Icc (c + δ) 1)).toReal = M + B :=
    vadd hv (by linarith) hcδ (by linarith) le_rfl
  have nA : 0 ≤ A := ENNReal.toReal_nonneg
  have nB : 0 ≤ B := ENNReal.toReal_nonneg
  have nM : 0 ≤ M := ENNReal.toReal_nonneg
  have n0 : 0 ≤ V0c := ENNReal.toReal_nonneg
  have Hc0 := hH0 c (hmem c hc hc1)
  have H10 := hH0 1 (hmem 1 zero_le_one le_rfl)
  have x0 : 0 ≤ u 0 * V0c + H c * (u 0 - u c) :=
    add_nonneg (mul_nonneg (by linarith) n0) (mul_nonneg Hc0 (by linarith))
  have y0 : 0 ≤ u c * (eVariationOn H (Icc c 1)).toReal + H 1 * (u c - u 1) :=
    add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (mul_nonneg H10 (by linarith))
  rw [← split]
  refine (add_le_add L1a L1b).trans ?_
  rw [← ENNReal.ofReal_add x0 y0]
  apply ENNReal.ofReal_le_ofReal
  rw [d1, d2, d3]
  have q1 : H c * (u 0 - u c) ≤ (A + J) * (u 0 - u c) := mul_le_mul_of_nonneg_right W1 (by linarith)
  have q2 : H 1 * (u c - u 1) ≤ (B + J) * (u c - u 1) := mul_le_mul_of_nonneg_right W2 (by linarith)
  have r1 : u 0 * V0c ≤ θ * V0c := mul_le_mul_of_nonneg_right hθ1 n0
  have r2 : u 0 * A ≤ θ * A := mul_le_mul_of_nonneg_right hθ1 nA
  have r3 : u c * M ≤ θ * M := mul_le_mul_of_nonneg_right (by linarith) nM
  have r4 : (2 * u c - u 1) * B ≤ θ * B := mul_le_mul_of_nonneg_right hθ2 nB
  nlinarith

end OMA.Aux114059

namespace OMA.Aux114059

structure Hyp (f : ℝ → ℝ) (d : ℝ) : Prop where
  maps : MapsTo f (Icc 0 1) (Icc 0 1)
  mono : StrictMonoOn f (Icc 0 (1/2))
  f0 : f 0 = 0
  fh : f (1/2) = 1
  sym : ∀ x ∈ Icc (0:ℝ) 1, f x = f (1 - x)
  der : HasDerivWithinAt f d (Icc 0 1) 0
  d1 : 1 < d
  conv : ConvexOn ℝ (Icc 0 (1/2)) f
  cont : ContinuousOn f (Icc 0 1)

noncomputable def clamp (y : ℝ) : ℝ := max 0 (min 1 y)

theorem clamp_mem (y : ℝ) : clamp y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : clamp y = y := by
  unfold clamp; rw [min_eq_right hy.2, max_eq_right hy.1]

theorem clamp_lip (x y : ℝ) : |clamp y - clamp x| ≤ |y - x| := by
  unfold clamp
  simp only [min_def, max_def]
  rcases le_total 0 (y - x) with hh | hh
  · rw [abs_of_nonneg hh]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [abs_of_nonpos hh]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

noncomputable def phi (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn f (Icc (0:ℝ) (1/2)) (clamp y)

variable {f : ℝ → ℝ} {d : ℝ}

theorem surj (h : Hyp f d) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) (1/2), f x = y := by
  have := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    (h.cont.mono (Icc_subset_Icc le_rfl (by norm_num)))
  rw [h.f0, h.fh] at this
  exact this hy

theorem phi_mem (h : Hyp f d) (y : ℝ) : phi f y ∈ Icc (0:ℝ) (1/2) :=
  Function.invFunOn_mem (surj h (clamp_mem y))

theorem f_phi (h : Hyp f d) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : f (phi f y) = y := by
  have := Function.invFunOn_eq (surj h (clamp_mem y))
  unfold phi; rw [this, clamp_eq hy]

theorem half_sub : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)

theorem phi_f (h : Hyp f d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : phi f (f x) = x := by
  have hfx : f x ∈ Icc (0:ℝ) 1 := h.maps (half_sub hx)
  exact h.mono.injOn (phi_mem h _) hx (f_phi h hfx)

theorem phi_clamp (y : ℝ) : phi f (clamp y) = phi f y := by
  unfold phi; rw [clamp_eq (clamp_mem y)]

theorem f_slope (h : Hyp f d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1/2) :
    d * (y - x) ≤ f y - f x := by
  have hder : HasDerivWithinAt f d (Ioi 0) 0 :=
    h.der.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1))
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have key : ∀ z, 0 < z → z ≤ 1/2 → d ≤ slope f 0 z := fun z hz hz2 =>
    h.conv.le_slope_of_hasDerivWithinAt_Ioi m0 ⟨hz.le, hz2⟩ hz hder
  rcases eq_or_lt_of_le hx with rfl | hx'
  · have := key y hxy hy
    rw [slope_def_field] at this
    rw [le_div_iff₀ (by linarith)] at this; linarith
  · have h1 := key x hx' (by linarith)
    have h2 := h.conv.slope_mono_adjacent m0 ⟨by linarith, hy⟩ hx' hxy
    rw [slope_def_field] at h1
    have h3 : d ≤ (f y - f x) / (y - x) := by
      have : (f x - f 0) / (x - 0) = (f x - f 0) / (x - 0) := rfl
      linarith
    rw [le_div_iff₀ (by linarith)] at h3; linarith

theorem phi_mono (h : Hyp f d) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : phi f x ≤ phi f y := by
  by_contra hc
  push Not at hc
  have := h.mono (phi_mem h y) (phi_mem h x) hc
  rw [f_phi h hx, f_phi h hy] at this; linarith

theorem phi_smono (h : Hyp f d) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x < y) : phi f x < phi f y := by
  rcases eq_or_lt_of_le (phi_mono h hx hy hxy.le) with e | e
  · have := congrArg f e
    rw [f_phi h hx, f_phi h hy] at this; linarith
  · exact e

theorem phi_lip (h : Hyp f d) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) : d * (phi f y - phi f x) ≤ y - x := by
  rcases eq_or_lt_of_le (phi_mono h hx hy hxy) with e | e
  · rw [e]; linarith
  · have := f_slope h (phi_mem h x).1 e (phi_mem h y).2
    rw [f_phi h hx, f_phi h hy] at this; exact this

theorem phi_lip_all (h : Hyp f d) (x y : ℝ) : d * |phi f y - phi f x| ≤ |y - x| := by
  rw [← phi_clamp (f := f) y, ← phi_clamp (f := f) x]
  refine le_trans ?_ (clamp_lip x y)
  rcases le_total (clamp x) (clamp y) with hh | hh
  · rw [abs_of_nonneg (sub_nonneg.2 (phi_mono h (clamp_mem x) (clamp_mem y) hh)),
      abs_of_nonneg (sub_nonneg.2 hh)]
    exact phi_lip h (clamp_mem x) (clamp_mem y) hh
  · rw [abs_sub_comm, abs_sub_comm (clamp y),
      abs_of_nonneg (sub_nonneg.2 (phi_mono h (clamp_mem y) (clamp_mem x) hh)),
      abs_of_nonneg (sub_nonneg.2 hh)]
    exact phi_lip h (clamp_mem y) (clamp_mem x) hh

theorem phi_cont (h : Hyp f d) : Continuous (phi f) := by
  have hd : 0 < d := by linarith [h.d1]
  apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1/d)) _).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have := phi_lip_all h y x
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]; linarith

theorem phi0 (h : Hyp f d) : phi f 0 = 0 := by
  have := phi_f h (⟨le_rfl, by norm_num⟩ : (0:ℝ) ∈ Icc (0:ℝ) (1/2)); rwa [h.f0] at this

theorem phi1 (h : Hyp f d) : phi f 1 = 1/2 := by
  have := phi_f h (⟨by norm_num, le_rfl⟩ : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2)); rwa [h.fh] at this

theorem phi_concave (h : Hyp f d) : ConcaveOn ℝ (Icc 0 1) (phi f) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Icc (0:ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  have hw : a • phi f x + b • phi f y ∈ Icc (0:ℝ) (1/2) :=
    convex_Icc 0 (1/2) (phi_mem h x) (phi_mem h y) ha hb hab
  have hc := h.conv.2 (phi_mem h x) (phi_mem h y) ha hb hab
  rw [f_phi h hx, f_phi h hy] at hc
  have := phi_mono h (h.maps (half_sub hw)) hz hc
  rwa [phi_f h hw] at this

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

noncomputable def rd (f : ℝ → ℝ) (y : ℝ) : ℝ := derivWithin (phi f) (Ioi y) y
noncomputable def uinf (f : ℝ → ℝ) : ℝ := sInf (rd f '' Ioo 0 1)
noncomputable def uu (f : ℝ → ℝ) (d : ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 1/d else if y < 1 then rd f y else uinf f

theorem rd_has (h : Hyp f d) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (phi f) (rd f y) (Ioi y) y := by
  have hc := (phi_concave h).neg
  have hi : y ∈ interior (Icc (0:ℝ) 1) := by rw [interior_Icc]; exact hy
  have := (hc.differentiableWithinAt_Ioi_of_mem_interior hi).neg
  simp only [neg_neg] at this
  exact this.hasDerivWithinAt

theorem rd_le_slope (h : Hyp f d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    rd f y ≤ (phi f y - phi f x) / (y - x) := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp (rd_has h ⟨by linarith, hy⟩))
  rw [show Ioi y \ {y} = Ioi y from diff_singleton_eq_self (lt_irrefl y)] at ht
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hy] with z hz
  rw [slope_def_field]
  exact (phi_concave h).slope_anti_adjacent ⟨hx, by linarith⟩ ⟨by linarith [hz.1], hz.2.le⟩ hxy hz.1

theorem slope_le_rd (h : Hyp f d) {y z : ℝ} (hy : 0 < y) (hyz : y < z) (hz : z ≤ 1) :
    (phi f z - phi f y) / (z - y) ≤ rd f y := by
  have := (phi_concave h).slope_le_of_hasDerivWithinAt_Ioi ⟨hy.le, by linarith⟩ ⟨by linarith, hz⟩
    hyz (rd_has h ⟨hy, by linarith⟩)
  rwa [slope_def_field] at this

theorem slope_le_d (h : Hyp f d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (phi f y - phi f x) / (y - x) ≤ 1/d := by
  have hd : 0 < d := by linarith [h.d1]
  have := phi_lip h ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy.le
  rw [div_le_div_iff₀ (by linarith) hd]; linarith

theorem slope_pos (h : Hyp f d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    0 < (phi f y - phi f x) / (y - x) := by
  have := phi_smono h ⟨hx, by linarith⟩ ⟨by linarith, hy⟩ hxy
  apply div_pos <;> linarith

theorem rd_pos (h : Hyp f d) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : 0 < rd f y :=
  (slope_pos h hy.1.le hy.2 le_rfl).trans_le (slope_le_rd h hy.1 hy.2 le_rfl)

theorem rd_le (h : Hyp f d) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : rd f y ≤ 1/d :=
  (rd_le_slope h le_rfl hy.1 hy.2).trans (slope_le_d h le_rfl hy.1 hy.2.le)

theorem rd_anti (h : Hyp f d) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    rd f y ≤ rd f x :=
  (rd_le_slope h hx.le hxy hy).trans (slope_le_rd h hx hxy hy.le)

theorem bdd (h : Hyp f d) : BddBelow (rd f '' Ioo 0 1) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (rd_pos h hy).le⟩

theorem hne : (rd f '' Ioo (0:ℝ) 1).Nonempty := ⟨_, mem_image_of_mem _ (⟨by norm_num, by norm_num⟩ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)⟩

theorem uinf_le (h : Hyp f d) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : uinf f ≤ rd f y :=
  csInf_le (bdd h) (mem_image_of_mem _ hy)

theorem uinf_nonneg (h : Hyp f d) : 0 ≤ uinf f :=
  le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact (rd_pos h hy).le)

theorem uu_of {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : uu f d y = rd f y := by
  unfold uu; rw [if_neg (not_le.2 hy.1), if_pos hy.2]

theorem uu0 : uu f d 0 = 1/d := by unfold uu; simp
theorem uu1 : uu f d 1 = uinf f := by unfold uu; simp

theorem uu_anti (h : Hyp f d) : AntitoneOn (uu f d) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have h12 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst hx0
    rw [uu0]
    rcases eq_or_lt_of_le hy.2 with hy1 | hy1
    · subst hy1; rw [uu1]; exact (uinf_le h h12).trans (rd_le h h12)
    · rw [uu_of ⟨hlt, hy1⟩]; exact rd_le h ⟨hlt, hy1⟩
  · have hx1 : x < 1 := lt_of_lt_of_le hlt hy.2
    rw [uu_of ⟨hx0, hx1⟩]
    rcases eq_or_lt_of_le hy.2 with hy1 | hy1
    · subst hy1; rw [uu1]; exact uinf_le h ⟨hx0, hx1⟩
    · rw [uu_of ⟨hx0.trans hlt, hy1⟩]; exact rd_anti h hx0 hlt hy1

theorem uu_nonneg (h : Hyp f d) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ uu f d y := by
  have := uu_anti h hy ⟨zero_le_one, le_rfl⟩ hy.2
  rw [uu1] at this; exact (uinf_nonneg h).trans this

theorem uu_pos (h : Hyp f d) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hy1 : y < 1) : 0 < uu f d y := by
  have hm : (y + 1) / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
  have := uu_anti h hy ⟨hm.1.le, hm.2.le⟩ (by linarith)
  rw [uu_of hm] at this; exact (rd_pos h hm).trans_le this

theorem uu_has (h : Hyp f d) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (phi f) (uu f d y) (Ioi y) y := by
  rw [uu_of hy]; exact rd_has h hy

theorem uinf_lt (h : Hyp f d) : uinf f < 1 := by
  have h12 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := (uinf_le h h12).trans (rd_le h h12)
  have : 1/d < 1 := by rw [div_lt_one (by linarith [h.d1])]; exact h.d1
  linarith

theorem exists_c (h : Hyp f d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioo (0:ℝ) 1, uu f d c < uinf f + ε := by
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := rd f '' Ioo 0 1) hne
    (by unfold uinf at *; linarith : sInf (rd f '' Ioo 0 1) < uinf f + ε)
  exact ⟨c, hc, by rw [uu_of hc]; exact hlt⟩

theorem uu_meas (f : ℝ → ℝ) (d : ℝ) : Measurable (uu f d) := by
  unfold uu
  refine Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio ?_ measurable_const)
  exact measurable_derivWithin_Ioi (phi f)

theorem phi_mono' (h : Hyp f d) : MonotoneOn (phi f) (Icc 0 1) :=
  fun _ hx _ hy hxy => phi_mono h hx hy hxy

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

theorem uu_int (h : Hyp f d) : IntervalIntegrable (uu f d) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]; exact uu_anti h

theorem integral_uu (h : Hyp f d) : ∫ y in (0:ℝ)..1, uu f d y = 1/2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (phi_cont h).continuousOn (fun y hy => uu_has h hy) (uu_int h), phi1 h, phi0 h]; ring

theorem lint_uu (h : Hyp f d) : ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) = ENNReal.ofReal (1/2) := by
  rw [← integral_uu h, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · have := (uu_int h).1
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at this; exact this
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact uu_nonneg h hy

theorem CV (h : Hyp f d) (G : ℝ → ℝ≥0∞) :
    ∫⁻ x in Icc (0:ℝ) (1/2), G x = ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * G (phi f y) := by
  set s : Set ℝ := {y | DifferentiableAt ℝ (phi f) y} ∩ Ioo 0 1 with hs_def
  have hs : MeasurableSet s := (measurableSet_of_differentiableAt ℝ (phi f)).inter measurableSet_Ioo
  have hsub : s ⊆ Icc 0 1 := fun y hy => Ioo_subset_Icc_self hy.2
  have hderiv : ∀ y ∈ s, HasDerivWithinAt (phi f) (uu f d y) s y := by
    intro y hy
    have hd : DifferentiableAt ℝ (phi f) y := hy.1
    have e : uu f d y = deriv (phi f) y := by
      rw [uu_of hy.2]; unfold rd; exact hd.derivWithin (uniqueDiffWithinAt_Ioi y)
    rw [e]; exact hd.hasDerivAt.hasDerivWithinAt
  have hinj : InjOn (phi f) s := fun x hx y hy hxy => by
    rcases lt_trichotomy x y with l | l | l
    · exact absurd hxy (phi_smono h (hsub hx) (hsub hy) l).ne
    · exact l
    · exact absurd hxy (phi_smono h (hsub hy) (hsub hx) l).ne'
  have key := lintegral_image_eq_lintegral_abs_deriv_mul hs hderiv hinj
  -- s is a.e. Icc 0 1
  have hN : volume ({y | y ∈ Icc (0:ℝ) 1 ∧ ¬ DifferentiableWithinAt ℝ (phi f) (Icc 0 1) y}) = 0 := by
    have hae := ((phi_mono' h).locallyBoundedVariationOn).ae_differentiableWithinAt
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
    refine measure_mono_null ?_ hae
    intro y ⟨h1, h2⟩; simp only [mem_setOf_eq, not_forall]; exact ⟨h1, h2⟩
  have hsae : s =ᵐ[volume] Icc (0:ℝ) 1 := by
    apply ae_eq_of_subset_of_measure_ge hsub _ hs.nullMeasurableSet measure_Icc_lt_top.ne
    calc volume (Icc (0:ℝ) 1)
        ≤ volume (s ∪ ({0, 1} ∪ {y | y ∈ Icc (0:ℝ) 1 ∧ ¬ DifferentiableWithinAt ℝ (phi f) (Icc 0 1) y})) := by
          apply measure_mono
          intro y hy
          by_cases h0 : y = 0
          · right; left; simp [h0]
          by_cases h1 : y = 1
          · right; left; simp [h1]
          have hyo : y ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm h0), lt_of_le_of_ne hy.2 h1⟩
          by_cases hd : DifferentiableWithinAt ℝ (phi f) (Icc 0 1) y
          · left
            exact ⟨hd.differentiableAt (Icc_mem_nhds hyo.1 hyo.2), hyo⟩
          · right; right; exact ⟨hy, hd⟩
      _ ≤ volume s + (volume ({0, 1} : Set ℝ) + volume {y | y ∈ Icc (0:ℝ) 1 ∧ ¬ DifferentiableWithinAt ℝ (phi f) (Icc 0 1) y}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = volume s := by
          rw [hN, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume]; simp
  have himg_sub : phi f '' s ⊆ Icc (0:ℝ) (1/2) := by
    rintro _ ⟨y, _, rfl⟩; exact phi_mem h y
  have himg_meas : MeasurableSet (phi f '' s) :=
    hs.image_of_continuousOn_injOn (phi_cont h).continuousOn hinj
  have habs : ∀ G' : ℝ → ℝ≥0∞, ∫⁻ x in s, ENNReal.ofReal |uu f d x| * G' (phi f x) =
      ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * G' (phi f y) := by
    intro G'
    rw [setLIntegral_congr hsae.symm]
    apply setLIntegral_congr_fun hs
    intro y hy
    show ENNReal.ofReal |uu f d y| * G' (phi f y) = _
    rw [abs_of_nonneg (uu_nonneg h (hsub hy))]
  have himg_ae : phi f '' s =ᵐ[volume] Icc (0:ℝ) (1/2) := by
    apply ae_eq_of_subset_of_measure_ge himg_sub _ himg_meas.nullMeasurableSet measure_Icc_lt_top.ne
    have k1 := lintegral_image_eq_lintegral_abs_deriv_mul hs hderiv hinj (fun _ => 1)
    simp only [lintegral_const, mul_one, Measure.restrict_apply MeasurableSet.univ, univ_inter] at k1
    have k2 := habs (fun _ => 1)
    simp only [mul_one] at k2
    rw [one_mul] at k1
    rw [k1, k2, lint_uu h, Real.volume_Icc]; norm_num
  rw [setLIntegral_congr himg_ae.symm, key, habs G]

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

noncomputable def fh (f : ℝ → ℝ) (x : ℝ) : ℝ := f (clamp x)

noncomputable def P (f : ℝ → ℝ) (d : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  uu f d y * (g (phi f y) + g (1 - phi f y))

theorem clamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)

theorem fh_cont (h : Hyp f d) : Continuous (fh f) :=
  h.cont.comp_continuous clamp_cont clamp_mem

theorem fh_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : fh f x = f x := by unfold fh; rw [clamp_eq hx]

theorem fh_mem (h : Hyp f d) (x : ℝ) : fh f x ∈ Icc (0:ℝ) 1 := h.maps (clamp_mem x)

theorem P_meas (h : Hyp f d) {g : ℝ → ℝ} (hg : Measurable g) : Measurable (P f d g) := by
  unfold P
  exact (uu_meas f d).mul ((hg.comp (phi_cont h).measurable).add
    (hg.comp (measurable_const.sub (phi_cont h).measurable)))

theorem reflect (K : ℝ → ℝ≥0∞) :
    ∫⁻ x in Icc (1/2:ℝ) 1, K x = ∫⁻ x in Icc (0:ℝ) (1/2), K (1 - x) := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self _ (1:ℝ)]
  congr 1; ext x
  simp only [indicator, mem_Icc]
  by_cases h1 : 0 ≤ x ∧ x ≤ 1/2
  · rw [if_pos h1, if_pos ⟨by linarith [h1.2], by linarith [h1.1]⟩]
  · rw [if_neg h1, if_neg]
    intro h2; exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩

theorem duality (h : Hyp f d) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) :
    ∫⁻ x in Icc (0:ℝ) 1, ψ (fh f x) * ENNReal.ofReal (g x) =
      ∫⁻ y in Icc (0:ℝ) 1, ψ y * ENNReal.ofReal (P f d g y) := by
  have hunion : Icc (0:ℝ) 1 = Icc 0 (1/2) ∪ Ioc (1/2) 1 := (Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion, lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun x h1 h2 => by
      linarith [h1.2, h2.1]), setLIntegral_congr Ioc_ae_eq_Icc, reflect, ← hunion]
  rw [CV h, CV h]
  have hl : ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * (ψ (fh f (phi f y)) * ENNReal.ofReal (g (phi f y)))
      = ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * ψ y * ENNReal.ofReal (g (phi f y)) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro y hy
    beta_reduce
    rw [fh_eq (half_sub (phi_mem h y)), f_phi h hy, mul_assoc]
  have hr : ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * (ψ (fh f (1 - phi f y)) * ENNReal.ofReal (g (1 - phi f y)))
      = ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (uu f d y) * ψ y * ENNReal.ofReal (g (1 - phi f y)) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro y hy
    beta_reduce
    have hp := phi_mem h y
    rw [fh_eq (x := 1 - phi f y) ⟨by linarith [hp.2], by linarith [hp.1]⟩, ← h.sym _ (half_sub hp), f_phi h hy, mul_assoc]
  rw [hl, hr, ← lintegral_add_left]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro y hy
    beta_reduce
    have hp := phi_mem h y
    have a0 := hg0 _ (half_sub hp)
    have b0 := hg0 (1 - phi f y) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have u0 := uu_nonneg h hy
    unfold P
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, ← ENNReal.ofReal_add a0 b0,
      ENNReal.ofReal_mul u0]
    ring
  · exact ((ENNReal.measurable_ofReal.comp (uu_meas f d)).mul hψ).mul
      (ENNReal.measurable_ofReal.comp (hg.comp (phi_cont h).measurable))

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

theorem phi_image (h : Hyp f d) : phi f '' Icc 0 1 = Icc 0 (1/2) := by
  apply Subset.antisymm
  · rintro _ ⟨y, _, rfl⟩; exact phi_mem h y
  · intro x hx; exact ⟨f x, h.maps (half_sub hx), phi_f h hx⟩

theorem phi_image' (h : Hyp f d) : (fun y => 1 - phi f y) '' Icc 0 1 = Icc (1/2) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨y, _, rfl⟩; have := phi_mem h y; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · intro x hx
    have hx' : 1 - x ∈ Icc (0:ℝ) (1/2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨f (1 - x), h.maps (half_sub hx'), by simp only; rw [phi_f h hx']; ring⟩

theorem varH (h : Hyp f d) {g : ℝ → ℝ} (hv : eVariationOn g (Icc 0 1) ≠ ⊤) :
    eVariationOn (fun y => g (phi f y) + g (1 - phi f y)) (Icc 0 1) ≤
      ENNReal.ofReal (eVariationOn g (Icc 0 1)).toReal := by
  have e1 : eVariationOn (fun y => g (phi f y)) (Icc 0 1) = eVariationOn g (Icc 0 (1/2)) := by
    rw [← phi_image h]; exact eVariationOn.comp_eq_of_monotoneOn g (phi f) (phi_mono' h)
  have e2 : eVariationOn (fun y => g (1 - phi f y)) (Icc 0 1) = eVariationOn g (Icc (1/2) 1) := by
    rw [← phi_image' h]
    exact eVariationOn.comp_eq_of_antitoneOn g (fun y => 1 - phi f y)
      (fun x hx y hy hxy => by simp only; linarith [phi_mono h hx hy hxy])
  have hsplit := eVariationOn.Icc_add_Icc g (s := univ) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) (mem_univ _)
  simp only [univ_inter] at hsplit
  have f1 : eVariationOn g (Icc 0 (1/2)) ≠ ⊤ := vfin hv le_rfl (by norm_num)
  have f2 : eVariationOn g (Icc (1/2) 1) ≠ ⊤ := vfin hv (by norm_num) le_rfl
  refine (varSum (by rw [e1]; exact f1) (by rw [e2]; exact f2)).trans ?_
  rw [e1, e2, ← hsplit, ENNReal.toReal_add f1 f2]

theorem P_nonneg (h : Hyp f d) {g : ℝ → ℝ} (hg0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ P f d g y := by
  have hp := phi_mem h y
  exact mul_nonneg (uu_nonneg h hy) (add_nonneg (hg0 _ (half_sub hp))
    (hg0 _ ⟨by linarith [hp.2], by linarith [hp.1]⟩))

theorem P_mass (h : Hyp f d) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) :
    ∫⁻ y in Icc (0:ℝ) 1, ENNReal.ofReal (P f d g y) = ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (g x) := by
  have := duality h (ψ := fun _ => 1) measurable_const hg hg0
  simp only [one_mul] at this; exact this.symm

/-- the constants -/
structure Consts (f : ℝ → ℝ) (d : ℝ) where
  c : ℝ
  δ : ℝ
  θ : ℝ
  hδ : 0 < δ
  hc : 0 ≤ c
  hcδ : c + δ ≤ 1 - 2 * δ
  hm : 0 < uu f d (1 - δ)
  hθ1 : uu f d 0 ≤ θ
  hθ2 : 2 * uu f d c - uu f d 1 ≤ θ
  hθ : θ < 1

theorem consts_exist (h : Hyp f d) : Nonempty (Consts f d) := by
  have hl := uinf_lt h
  obtain ⟨c, hc, hcu⟩ := exists_c h (ε := (1 - uinf f) / 4) (by linarith)
  have hd1 : 1/d < 1 := by rw [div_lt_one (by linarith [h.d1])]; exact h.d1
  refine ⟨⟨c, (1 - c)/4, max (1/d) (2 * uu f d c - uu f d 1), by linarith [hc.2], hc.1.le,
    by linarith [hc.1, hc.2], ?_, ?_, le_max_right _ _, ?_⟩⟩
  · have h1 := hc.1; have h2 := hc.2
    exact uu_pos h ⟨by linarith, by linarith⟩ (by linarith)
  · rw [uu0]; exact le_max_left _ _
  · rw [uu1]; apply max_lt hd1; linarith

theorem LYstep (h : Hyp f d) (K : Consts f d) {g : ℝ → ℝ} (hg0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (hv : eVariationOn g (Icc 0 1) ≠ ⊤) {I : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (P f d g x) ≤ ENNReal.ofReal I) :
    eVariationOn (P f d g) (Icc 0 1) ≤
      ENNReal.ofReal (K.θ * (eVariationOn g (Icc 0 1)).toReal +
        (uu f d 0 - uu f d 1) * (I / (K.δ * uu f d (1 - K.δ)))) := by
  have hH := varH h hv
  have hHf : eVariationOn (fun y => g (phi f y) + g (1 - phi f y)) (Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hHle : (eVariationOn (fun y => g (phi f y) + g (1 - phi f y)) (Icc 0 1)).toReal ≤
      (eVariationOn g (Icc 0 1)).toReal := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
    rwa [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at this
  have L := LY (u := uu f d) (H := fun y => g (phi f y) + g (1 - phi f y)) K.hδ K.hc K.hcδ
    (uu_anti h) (fun x hx => uu_nonneg h hx) K.hm K.hθ1 K.hθ2
    (fun y hy => by
      have hp := phi_mem h y
      exact add_nonneg (hg0 _ (half_sub hp)) (hg0 _ ⟨by linarith [hp.2], by linarith [hp.1]⟩))
    hHf hI hI0
  refine L.trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ K.θ := (uu_nonneg h ⟨le_rfl, zero_le_one⟩).trans K.hθ1
  nlinarith

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

noncomputable def hs (f : ℝ → ℝ) (d : ℝ) (n : ℕ) : ℝ → ℝ := (P f d)^[n] (fun _ => 1)

noncomputable def Kc (K : Consts f d) : ℝ := (uu f d 0 - uu f d 1) * (1 / (K.δ * uu f d (1 - K.δ)))
noncomputable def aa (K : Consts f d) : ℝ := Kc K / (1 - K.θ)

theorem Kc_nonneg (h : Hyp f d) (K : Consts f d) : 0 ≤ Kc K := by
  unfold Kc
  have := uu_anti h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have := K.hm; have := K.hδ
  apply mul_nonneg (by linarith); positivity

theorem aa_eq (K : Consts f d) : K.θ * aa K + Kc K = aa K := by
  unfold aa
  have : 1 - K.θ ≠ 0 := by linarith [K.hθ]
  field_simp; ring

theorem aa_nonneg (h : Hyp f d) (K : Consts f d) : 0 ≤ aa K :=
  div_nonneg (Kc_nonneg h K) (by linarith [K.hθ])

def Inv (K : Consts f d) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) ∧
    eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal (aa K) ∧
    ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (g x) = 1

theorem inv_all (h : Hyp f d) (K : Consts f d) (n : ℕ) : Inv K (hs f d n) := by
  induction n with
  | zero =>
    refine ⟨measurable_const, fun _ _ => zero_le_one, ?_, ?_⟩
    · rw [hs, Function.iterate_zero_apply,
        eVariationOn.constant_on (by simp : ((fun _ : ℝ => (1:ℝ)) '' Icc 0 1).Subsingleton)]
      exact bot_le
    · simp [hs, Real.volume_Icc]
  | succ n ih =>
    obtain ⟨hm, h0, hv, hI⟩ := ih
    have e : hs f d (n+1) = P f d (hs f d n) := by
      unfold hs; rw [Function.iterate_succ_apply']
    rw [e]
    have hmass := P_mass h hm h0
    rw [hI] at hmass
    refine ⟨P_meas h hm, fun x hx => P_nonneg h h0 hx, ?_, hmass⟩
    have hvf : eVariationOn (hs f d n) (Icc 0 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
    have L := LYstep h K h0 hvf zero_le_one (by rw [hmass, ENNReal.ofReal_one])
    refine L.trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : (eVariationOn (hs f d n) (Icc 0 1)).toReal ≤ aa K := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rwa [ENNReal.toReal_ofReal (aa_nonneg h K)] at this
    have hθ0 : 0 ≤ K.θ := (uu_nonneg h ⟨le_rfl, zero_le_one⟩).trans K.hθ1
    have := aa_eq K
    unfold Kc at this
    nlinarith [mul_le_mul_of_nonneg_left hle hθ0]

theorem hs_le (h : Hyp f d) (K : Consts f d) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    hs f d n x ≤ 1 + aa K := by
  obtain ⟨hm, h0, hv, hI⟩ := inv_all h K n
  have hvf : eVariationOn (hs f d n) (Icc 0 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hle : (eVariationOn (hs f d n) (Icc 0 1)).toReal ≤ aa K := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal (aa_nonneg h K)] at this
  set V := (eVariationOn (hs f d n) (Icc 0 1)).toReal
  have hpt : ∀ y ∈ Icc (0:ℝ) 1, hs f d n x - V ≤ hs f d n y := by
    intro y hy
    have := absle hvf hx hy
    have := (abs_le.mp this).2; linarith
  have : ENNReal.ofReal (hs f d n x - V) ≤ 1 := by
    rw [← hI]
    calc ENNReal.ofReal (hs f d n x - V) = ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal (hs f d n x - V) := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun y hy => ENNReal.ofReal_le_ofReal (hpt y hy)
  rw [ENNReal.ofReal_le_one] at this
  linarith

end OMA.Aux114059

namespace OMA.Aux114059

variable {f : ℝ → ℝ} {d : ℝ}

noncomputable def mR (f : ℝ → ℝ) (d : ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (0:ℝ) 1)).withDensity (fun x => ENNReal.ofReal (hs f d n x))

theorem wd_apply {G : ℝ → ℝ≥0∞} {s : Set ℝ} (hs : MeasurableSet s) :
    ((volume.restrict (Icc (0:ℝ) 1)).withDensity G) s =
      ∫⁻ x in Icc (0:ℝ) 1, s.indicator 1 x * G x := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  congr 1; ext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem map_step (h : Hyp f d) (K : Consts f d) (n : ℕ) :
    Measure.map (fh f) (mR f d n) = mR f d (n+1) := by
  obtain ⟨hm, h0, -, -⟩ := inv_all h K n
  ext A hA
  rw [Measure.map_apply (fh_cont h).measurable hA, mR, mR, wd_apply hA,
    wd_apply ((fh_cont h).measurable hA)]
  have e : hs f d (n+1) = P f d (hs f d n) := by
    unfold hs; rw [Function.iterate_succ_apply']
  rw [e]
  have := duality h (ψ := A.indicator 1) (measurable_one.indicator hA) hm h0
  rw [← this]
  congr 1

theorem map_iter (h : Hyp f d) (K : Consts f d) (n : ℕ) :
    Measure.map (fh f)^[n] (volume.restrict (Icc (0:ℝ) 1)) = mR f d n := by
  induction n with
  | zero =>
    simp [mR, hs]
  | succ n ih =>
    rw [Function.iterate_succ', ← Measure.map_map (fh_cont h).measurable
      ((fh_cont h).measurable.iterate n), ih, map_step h K]

theorem mR_le (h : Hyp f d) (K : Consts f d) (n : ℕ) :
    mR f d n ≤ (Real.toNNReal (1 + aa K)) • volume.restrict (Icc (0:ℝ) 1) := by
  rw [Measure.le_iff]
  intro s hsm
  rw [Measure.smul_apply, mR, withDensity_apply _ hsm]
  have hae : ∀ᵐ x ∂((volume.restrict (Icc (0:ℝ) 1)).restrict s),
      ENNReal.ofReal (hs f d n x) ≤ ENNReal.ofReal (1 + aa K) := by
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_le_ofReal (hs_le h K n hx)
  refine (lintegral_mono_ae hae).trans ?_
  rw [setLIntegral_const, ENNReal.smul_def, smul_eq_mul]
  rfl

end OMA.Aux114059
namespace OMA.Aux114059

abbrev XX := unitInterval

theorem KB (T : XX → XX) (hT : Continuous T) (lam : Measure XX) [IsProbabilityMeasure lam]
    (C : NNReal) (hC : ∀ n, Measure.map T^[n] lam ≤ C • lam) :
    ∃ ν : Measure XX, IsProbabilityMeasure ν ∧ ν ≪ lam ∧ Measure.map T ν = ν := by
  set μ : ℕ → Measure XX := fun n => Measure.map T^[n] lam with hμ
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n =>
    Measure.isProbabilityMeasure_map (hT.iterate n).measurable.aemeasurable
  have hμs : ∀ n, μ (n+1) = Measure.map T (μ n) := by
    intro n
    simp only [hμ]
    rw [Measure.map_map hT.measurable (hT.iterate n).measurable, ← Function.iterate_succ']
  set ν : ℕ → Measure XX := fun N => ((N:ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Finset.range (N+1), μ n with hν
  have hνp : ∀ N, IsProbabilityMeasure (ν N) := by
    intro N
    constructor
    simp only [hν, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [show ((N + 1 : ℕ) : ℝ≥0∞) = (N:ℝ≥0∞) + 1 by push_cast; ring]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hνC : ∀ N, ν N ≤ C • lam := by
    intro N
    rw [Measure.le_iff]; intro s hs
    simp only [hν, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    calc ((N:ℝ≥0∞) + 1)⁻¹ * ∑ n ∈ Finset.range (N+1), μ n s
        ≤ ((N:ℝ≥0∞) + 1)⁻¹ * ∑ n ∈ Finset.range (N+1), (C • lam) s := by
          gcongr with n hn; exact hC n
      _ = (C • lam) s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
          rw [show ((N + 1 : ℕ) : ℝ≥0∞) = (N:ℝ≥0∞) + 1 by push_cast; ring]
          rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      _ = _ := by rw [Measure.smul_apply]
  let νP : ℕ → ProbabilityMeasure XX := fun N => ⟨ν N, hνp N⟩
  obtain ⟨ν0, hν0⟩ := exists_clusterPt_of_compactSpace (Filter.map νP atTop)
  have hcl : ∀ S : Set (ProbabilityMeasure XX), IsClosed S → (∀ᶠ N in atTop, νP N ∈ S) → ν0 ∈ S := by
    intro S hS hev
    by_contra hn
    have hfr : ∃ᶠ N in atTop, νP N ∉ S :=
      (show MapClusterPt ν0 atTop νP from hν0).frequently (p := fun y => y ∉ S)
        (hS.isOpen_compl.mem_nhds hn)
    obtain ⟨N, h1, h2⟩ := (hfr.and_eventually hev).exists
    exact h1 h2
  refine ⟨ν0, inferInstance, ?_, ?_⟩
  · have hK : ∀ K : Set XX, IsClosed K → (ν0 : Measure XX) K ≤ (C • lam) K := by
      intro K hK
      have hk : ∀ k, (ν0 : Measure XX) K ≤ ∫⁻ x, (hK.apprSeq k x : ℝ≥0∞) ∂(C • lam) := by
        intro k
        refine (HasOuterApproxClosed.measure_le_lintegral hK _ k).trans ?_
        set g := hK.apprSeq k
        have hfin : ∀ (m : Measure XX) [IsFiniteMeasure m], ∫⁻ x, (g x : ℝ≥0∞) ∂m ≠ ⊤ :=
          fun m _ => (g.lintegral_lt_top_of_nnreal m).ne
        have hS : IsClosed {P : ProbabilityMeasure XX |
            P.toFiniteMeasure.testAgainstNN g ≤ (∫⁻ x, (g x : ℝ≥0∞) ∂(C • lam)).toNNReal} :=
          isClosed_le (ProbabilityMeasure.continuous_testAgainstNN_eval g) continuous_const
        have hmem := hcl _ hS (Eventually.of_forall fun N => by
          show (∫⁻ x, (g x : ℝ≥0∞) ∂(ν N)).toNNReal ≤ _
          exact ENNReal.toNNReal_mono (hfin _) (lintegral_mono' (hνC N) le_rfl))
        have hmem' : (∫⁻ x, (g x : ℝ≥0∞) ∂(ν0 : Measure XX)).toNNReal ≤
            (∫⁻ x, (g x : ℝ≥0∞) ∂(C • lam)).toNNReal := hmem
        exact (ENNReal.toNNReal_le_toNNReal (hfin _) (hfin _)).1 hmem'
      exact ge_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (C • lam))
        (Eventually.of_forall hk)
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨F, hFs, hF, hlt⟩ := hs.exists_isClosed_sdiff_lt (μ := (ν0 : Measure XX))
      (measure_ne_top _ _) (ε := (ε : ℝ≥0∞)) (by simpa using hε.ne')
    calc (ν0 : Measure XX) s ≤ (ν0 : Measure XX) F + (ν0 : Measure XX) (s \ F) := by
          calc (ν0 : Measure XX) s ≤ (ν0 : Measure XX) (F ∪ (s \ F)) := measure_mono (by
                intro x hx; by_cases hxF : x ∈ F
                · exact Or.inl hxF
                · exact Or.inr ⟨hx, hxF⟩)
            _ ≤ _ := measure_union_le _ _
      _ ≤ 0 + ε := by
          gcongr
          · calc (ν0 : Measure XX) F ≤ (C • lam) F := hK F hF
              _ ≤ (C • lam) s := measure_mono hFs
              _ = 0 := by rw [Measure.smul_apply, hs0, smul_zero]
  · haveI := hνp
    haveI := hμp
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    rw [integral_map hT.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
    set φT : BoundedContinuousFunction XX ℝ := φ.compContinuous ⟨T, hT⟩ with hφT
    have hφTx : ∀ x, φT x = φ (T x) := fun x => rfl
    have hint : ∀ (ψ : BoundedContinuousFunction XX ℝ) (N : ℕ), ∫ x, ψ x ∂(ν N) =
        (1 / ((N:ℝ) + 1)) * ∑ n ∈ Finset.range (N+1), ∫ x, ψ x ∂(μ n) := by
      intro ψ N
      simp only [hν]
      rw [integral_smul_measure, integral_finsetSum_measure (fun n _ => ψ.integrable (μ n))]
      congr 1
      rw [ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp)]
      simp
    have hshift : ∀ n, ∫ x, φT x ∂(μ n) = ∫ x, φ x ∂(μ (n+1)) := by
      intro n
      rw [hμs, integral_map hT.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
      rfl
    have hbd : ∀ n, |∫ x, φ x ∂(μ n)| ≤ ‖φ‖ := by
      intro n
      have := norm_integral_le_of_norm_le_const (μ := μ n) (f := fun x => φ x) (C := ‖φ‖)
        (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
      simpa using this
    set Φ : ProbabilityMeasure XX → ℝ := fun P => ∫ x, φT x ∂(P : Measure XX) - ∫ x, φ x ∂(P : Measure XX)
      with hΦ
    have hΦc : Continuous Φ :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φT).sub
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)
    have hΦN : ∀ N, |Φ (νP N)| ≤ 2 * ‖φ‖ / ((N:ℝ) + 1) := by
      intro N
      show |∫ x, φT x ∂(ν N) - ∫ x, φ x ∂(ν N)| ≤ _
      rw [hint, hint]
      simp only [hshift]
      rw [← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun n => ∫ x, φ x ∂(μ n))]
      rw [abs_mul, abs_of_pos (by positivity), div_eq_mul_one_div (2 * ‖φ‖), mul_comm]
      gcongr
      have := hbd (N+1); have := hbd 0
      calc |∫ x, φ x ∂(μ (N+1)) - ∫ x, φ x ∂(μ 0)| ≤ |∫ x, φ x ∂(μ (N+1))| + |∫ x, φ x ∂(μ 0)| :=
            abs_sub _ _
        _ ≤ 2 * ‖φ‖ := by linarith
    have hzero : ∀ ε > 0, |Φ ν0| ≤ ε := by
      intro ε hε
      apply hcl {P | |Φ P| ≤ ε} (isClosed_le (continuous_abs.comp hΦc) continuous_const)
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖φ‖ / ε)
      filter_upwards [eventually_ge_atTop M] with N hN
      refine (hΦN N).trans ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hM
      have : (M:ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have : Φ ν0 = 0 := by
      by_contra hne
      have := hzero (|Φ ν0| / 2) (by positivity)
      have : 0 < |Φ ν0| := abs_pos.mpr hne
      linarith
    have e := sub_eq_zero.mp this
    exact e

end OMA.Aux114059

namespace OMA.Aux114059

theorem final (f : ℝ → ℝ) (hf : MapsTo f unitInterval unitInterval)
    (hmono : StrictMonoOn f (Icc 0 (1 / 2))) (hf0 : f 0 = 0) (hfh : f (1 / 2) = 1)
    (hsym : ∀ x ∈ unitInterval, f x = f (1 - x)) (d : ℝ) (hd : HasDerivWithinAt f d unitInterval 0)
    (hd1 : 1 < d) (hconv : ConvexOn ℝ (Icc 0 (1 / 2)) f) (hcont : ContinuousOn f unitInterval) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      (μ ≪ Measure.comap ((↑) : unitInterval → ℝ) volume) ∧
      MeasurePreserving (fun x : unitInterval => (⟨f x, hf x.property⟩ : unitInterval)) μ μ := by
  have h : Hyp f d := ⟨hf, hmono, hf0, hfh, hsym, hd, hd1, hconv, hcont⟩
  obtain ⟨K⟩ := consts_exist h
  set T : XX → XX := fun x => ⟨f x, hf x.property⟩ with hTdef
  have hTc : Continuous T :=
    Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val (fun x => x.2)) _
  have hemb : MeasurableEmbedding (Subtype.val : XX → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hsc : Function.Semiconj (Subtype.val : XX → ℝ) T (fh f) := fun x => (fh_eq x.2).symm
  have hlam : Measure.map (Subtype.val : XX → ℝ) (volume : Measure XX) = volume.restrict (Icc 0 1) :=
    map_comap_subtype_coe measurableSet_Icc volume
  have hC : ∀ n, Measure.map T^[n] (volume : Measure XX) ≤
      (Real.toNNReal (1 + aa K)) • (volume : Measure XX) := by
    intro n
    have hmap : Measure.map Subtype.val (Measure.map T^[n] (volume : Measure XX)) = mR f d n := by
      rw [Measure.map_map hemb.measurable (hTc.iterate n).measurable]
      have : (Subtype.val ∘ T^[n]) = (fh f)^[n] ∘ Subtype.val := by
        funext x; exact (hsc.iterate_right n) x
      rw [this, ← Measure.map_map ((fh_cont h).measurable.iterate n) hemb.measurable, hlam,
        map_iter h K]
    rw [Measure.le_iff]
    intro B hB
    have e1 : (Measure.map T^[n] (volume : Measure XX)) B =
        (Measure.map Subtype.val (Measure.map T^[n] (volume : Measure XX))) (Subtype.val '' B) := by
      rw [hemb.map_apply, Subtype.val_injective.preimage_image]
    have e2 : (volume : Measure XX) B =
        (Measure.map Subtype.val (volume : Measure XX)) (Subtype.val '' B) := by
      rw [hemb.map_apply, Subtype.val_injective.preimage_image]
    rw [e1, hmap, Measure.smul_apply, e2, hlam]
    have := mR_le h K n (Subtype.val '' B)
    rwa [Measure.smul_apply] at this
  obtain ⟨ν, hp, hac, hinv⟩ := KB T hTc (volume : Measure XX) _ hC
  exact ⟨ν, hp, hac, ⟨hTc.measurable, hinv⟩⟩

end OMA.Aux114059

theorem OMA.solution : type_of% @OMA.S_mo_114059.main := by
  intro f hf h1 h2 h3 h4 h5
  obtain ⟨hmono, hf0, hfh⟩ := h1
  obtain ⟨d, hd, hd1⟩ := h3
  exact OMA.Aux114059.final f hf hmono hf0 hfh h2 d hd hd1 h4.1 h5
