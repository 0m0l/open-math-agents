import OMAStatements.S_mo_80189

open OMA.S_mo_80189
open Set

namespace OMA.P_mo_80189

abbrev E := ℝ × ℝ
abbrev F := E → ℝ

noncomputable def pt (q : ℚ × ℚ) : E :=
  (Int.fract (q.1 : ℝ), Int.fract (q.2 : ℝ))

noncomputable def w (q : ℚ × ℚ) : ℝ := (1/2 : ℝ) ^ Encodable.encode q

noncomputable def L (f : F) : ℝ := ∑' q, w q * f (pt q)

lemma sw : Summable w := summable_geometric_two_encode
lemma wp (q : ℚ × ℚ) : 0 < w q := by unfold w; positivity

lemma sb (f : F) (h : Continuous f) : Summable (fun q => w q * f (pt q)) := by
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.bddAbove_image h.norm.continuousOn
  apply (sw.mul_right C).of_norm_bounded
  intro q
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (wp q)]
  apply mul_le_mul_of_nonneg_left _ (wp q).le
  apply hC
  exact ⟨pt q, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩

lemma Ladd {f g : F} (hf : Continuous f) (hg : Continuous g) :
    L (f + g) = L f + L g := by
  unfold L
  simp only [Pi.add_apply, mul_add]
  exact (sb f hf).tsum_add (sb g hg)

lemma Lsmul (c : ℝ) (f : F) (hf : Continuous f) :
    L (c • f) = c * L f := by
  unfold L
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (w _)]
  rw [tsum_mul_left]

lemma Lbound (f : F) (hf : Continuous f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    ‖L f‖ ≤ (∑' q, w q) * B := by
  unfold L
  have hs := (sw.mul_right B)
  have hle : ∀ q, ‖w q * f (pt q)‖ ≤ w q * B := by
    intro q
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (wp q)]
    exact mul_le_mul_of_nonneg_left (hB _) (wp q).le
  have hn := Summable.of_nonneg_of_le (fun q => norm_nonneg (w q * f (pt q))) hle hs
  exact (norm_tsum_le_tsum_norm hn).trans (by rw [← tsum_mul_right]; exact hn.tsum_le_tsum hle hs)

lemma mulPer {f g : F} (hf : IsSmoothPer f) (hg : IsSmoothPer g) :
    IsSmoothPer (f * g) :=
  ⟨hf.1.mul hg.1, fun x y => by simp [hf.2.1, hg.2.1],
    fun x y => by simp [hf.2.2, hg.2.2]⟩

lemma frac_eq {f : F} (hf : IsSmoothPer f) (x y : ℝ) :
    f (Int.fract x, Int.fract y) = f (x,y) := by
  have hx : Function.Periodic (fun t => f (t, Int.fract y)) 1 := fun t => hf.2.1 t _
  have hy : Function.Periodic (fun t => f (x,t)) 1 := fun t => hf.2.2 _ t
  calc
    _ = f (x, Int.fract y) := by simpa only [Int.fract, mul_one] using hx.sub_int_mul_eq (x := x) ⌊x⌋
    _ = _ := by simpa only [Int.fract, mul_one] using hy.sub_int_mul_eq (x := y) ⌊y⌋

lemma zero_of_L {f : F} (hf : IsSmoothPer f) (hz : L (f * f) = 0) : f = 0 := by
  have hs := sb (f * f) (hf.1.continuous.mul hf.1.continuous)
  have hn : ∀ q, 0 ≤ w q * (f * f) (pt q) := fun q => mul_nonneg (wp q).le (mul_self_nonneg _)
  have hq : ∀ q, f (pt q) = 0 := by
    intro q
    have hh := hs.le_tsum q (fun i _ => hn i)
    change w q * (f (pt q) * f (pt q)) ≤ L (f * f) at hh
    rw [hz] at hh
    by_contra hne
    exact (not_lt_of_ge hh) (mul_pos (wp q) (mul_self_pos.mpr hne))
  have hd : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast
  funext x
  exact hd.induction_on x (isClosed_eq hf.1.continuous continuous_const) (fun q => by
    simpa [pt, frac_eq hf] using hq q)

noncomputable def d (f : F) (x v : E) : ℝ := fderiv ℝ f x v
noncomputable def Y (f g : F) : F := fun x => d f x (0,1) * g x
noncomputable def D (f g : F) : ℝ := d f 0 (1,0) * g 0 + L (Y f g)

lemma diff {f : F} (hf : IsSmoothPer f) (x : E) : DifferentiableAt ℝ f x :=
  hf.1.differentiable (by simp) x

lemma cy {f g : F} (hf : IsSmoothPer f) (hg : IsSmoothPer g) : Continuous (Y f g) := by
  unfold Y d
  exact ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.1.continuous

lemma dadd {f g : F} (hf : IsSmoothPer f) (hg : IsSmoothPer g) (x v : E) :
    d (f+g) x v = d f x v + d g x v := by
  simp [d, fderiv_add (diff hf x) (diff hg x)]

lemma dsmul (c : ℝ) (f : F) (x v : E) :
    d (c • f) x v = c * d f x v := by
  simp [d, fderiv_const_smul_field, smul_eq_mul]

lemma dmul {f g : F} (hf : IsSmoothPer f) (hg : IsSmoothPer g) (x v : E) :
    d (f*g) x v = f x * d g x v + g x * d f x v := by
  simp [d, fderiv_mul (diff hf x) (diff hg x), smul_eq_mul]

lemma vbound {f : F} {M : ℝ} (hf : Bd 1 f M) (x : E) : ‖f x‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero] using hf 0 (by omega) x

lemma dbound {f : F} {M : ℝ} (hf : Bd 1 f M) (x v : E) (hv : ‖v‖ = 1) :
    ‖d f x v‖ ≤ M := by
  have h := hf 1 le_rfl x
  rw [norm_iteratedFDeriv_one] at h
  exact (by simpa [d, hv] using (fderiv ℝ f x).le_opNorm v : ‖d f x v‖ ≤ ‖fderiv ℝ f x‖).trans h

noncomputable def A : F := fun x => Real.sin (2 * Real.pi * x.1)
noncomputable def B : F := fun x => Real.sin (2 * Real.pi * x.2)
noncomputable def C : F := fun x => Real.cos (2 * Real.pi * x.2)
lemma aPer : IsSmoothPer A := by
  refine ⟨by unfold A; fun_prop, ?_, by intros; rfl⟩
  intro x y
  simp only [A, mul_add, mul_one, Real.sin_add_two_pi]
lemma bPer : IsSmoothPer B := by
  refine ⟨by unfold B; fun_prop, by intros; rfl, ?_⟩
  intro x y
  simp only [B, mul_add, mul_one, Real.sin_add_two_pi]
lemma cPer : IsSmoothPer C := by
  refine ⟨by unfold C; fun_prop, by intros; rfl, ?_⟩
  intro x y
  simp only [C, mul_add, mul_one, Real.cos_add_two_pi]

lemma da (x v : E) : d A x v = 2 * Real.pi * Real.cos (2 * Real.pi * x.1) * v.1 := by
  unfold d A
  rw [fderiv_sin (by fun_prop), fderiv_const_mul (by fun_prop) _, fderiv_fst]
  simp [smul_eq_mul] <;> ring
lemma db (x v : E) : d B x v = 2 * Real.pi * C x * v.2 := by
  unfold d B C
  rw [fderiv_sin (by fun_prop), fderiv_const_mul (by fun_prop) _, fderiv_snd]
  simp [smul_eq_mul] <;> ring
lemma dc (x v : E) : d C x v = -(2 * Real.pi * B x) * v.2 := by
  unfold d C B
  rw [fderiv_cos (by fun_prop), fderiv_const_mul (by fun_prop) _, fderiv_snd]
  simp [smul_eq_mul] <;> ring

lemma kill {f g : F} (hf : IsSmoothPer f) (hg : IsSmoothPer g)
    (v : E) (h : ∀ x, g x = 0 → d g x v ≠ 0) (he : f*g = 0) : f = 0 := by
  funext x
  by_contra hx
  have hh := congrFun he x
  change f x * g x = 0 at hh
  have hg0 := (mul_eq_zero.mp hh).resolve_left hx
  have hd := dmul hf hg x v
  rw [he, hg0] at hd
  simp [d] at hd
  exact (h x hg0) (hd.resolve_left hx)

end OMA.P_mo_80189

open OMA.P_mo_80189

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_80189.main := by
  intro H
  have hbil : _ := H D
  have h := hbil (by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f f' g hf hf' hg
      have he : Y (f+f') g = Y f g + Y f' g := by
        funext x; simp [Y, dadd hf hf', add_mul]
      simp [D, dadd hf hf', he, Ladd (cy hf hg) (cy hf' hg)]; ring
    · intro c f g hf hg
      have he : Y (c • f) g = c • Y f g := by
        funext x; simp [Y, dsmul, smul_eq_mul]; ring
      simp [D, dsmul, he, Lsmul c _ (cy hf hg)]; ring
    · intro f g g' hf hg hg'
      have he : Y f (g+g') = Y f g + Y f g' := by
        funext x; simp [Y, mul_add]
      simp [D, he, Ladd (cy hf hg) (cy hf hg')]; ring
    · intro c f g hf hg
      have he : Y f (c • g) = c • Y f g := by
        funext x; simp [Y, smul_eq_mul]; ring
      simp [D, he, Lsmul c _ (cy hf hg), smul_eq_mul]; ring)
    (by
      refine ⟨1, 1 + ∑' q, w q, ?_⟩
      intro f g hf hg M N hM hN
      have hm := (norm_nonneg (f 0)).trans (vbound hM 0)
      have hn := (norm_nonneg (g 0)).trans (vbound hN 0)
      change ‖D f g‖ ≤ (1 + ∑' q, w q) * M * N
      unfold D
      have h1 := dbound hM 0 (1,0) (by norm_num [Prod.norm_def])
      have h2 := vbound hN 0
      have h3 := Lbound (Y f g) (cy hf hg) (M*N) (by
        intro x
        simp only [Y, norm_mul]
        exact mul_le_mul (dbound hM x (0,1) (by norm_num [Prod.norm_def])) (vbound hN x)
          (norm_nonneg _) hm)
      calc
        _ ≤ ‖d f 0 (1,0) * g 0‖ + ‖L (Y f g)‖ := norm_add_le _ _
        _ ≤ M*N + (∑' q, w q)*(M*N) := add_le_add (by rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hm) h3
        _ = _ := by ring)
    (by
      intro f g h hf hg hh
      have he : Y (f*g) h = Y g (h*f) + Y f (g*h) := by
        funext x; simp [Y, dmul hf hg]; ring
      simp [D, dmul hf hg, he, Ladd (cy hg (mulPer hh hf)) (cy hf (mulPer hg hh))]; ring)
  obtain ⟨Dt, Ψ, hp, _, _, _, _, hΨadd, _, _, hr⟩ := h
  let u := Dt A
  have hu : IsSmoothPer u := hp A aPer
  have hA (g : F) : D A g = 2 * Real.pi * g 0 := by
    have he : Y A g = 0 := by funext x; simp [Y, da]
    simp [D, da, he, L]
  have hB (g : F) (hg : IsSmoothPer g) : D B g = L (fun x => 2 * Real.pi * C x * g x) := by
    have he : Y B g = (fun x => 2 * Real.pi * C x * g x) := by
      funext x; simp [Y, db]
    simp [D, db, he]
  let t := u * A * C
  let b := t * A
  have ht : IsSmoothPer t := mulPer (mulPer hu aPer) cPer
  have hb : IsSmoothPer b := mulPer ht aPer
  have eq := (hr A (b * Dt B) aPer (mulPer hb (hp B bPer))).trans
    ((congrArg Ψ (show (b * Dt B) * Dt A = (b * Dt A) * Dt B by ring)).trans
      (hr B (b * Dt A) bPer (mulPer hb hu)).symm)
  rw [hA, hB _ (mulPer hb hu)] at eq
  have h0 : (b * Dt B) 0 = 0 := by simp [b, t, A]
  rw [h0, mul_zero] at eq
  have he : (fun x => 2 * Real.pi * C x * (b * Dt A) x) = (2 * Real.pi) • (t*t) := by
    funext x; simp [b,t,u,smul_eq_mul]; ring
  rw [he, Lsmul _ _ ((mulPer ht ht).1.continuous)] at eq
  have hz : L (t*t) = 0 := (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  have htz := zero_of_L ht hz
  have huA : u*A = 0 := kill (mulPer hu aPer) cPer (0,1) (by
    intro x hx; rw [dc]; simp only [mul_one, neg_ne_zero]
    have hh := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2)
    unfold C at hx
    rw [hx] at hh
    unfold B
    exact mul_ne_zero (by positivity) (by intro hh'; rw [hh'] at hh; norm_num at hh)) htz
  have huz : u = 0 := kill hu aPer (1,0) (by
    intro x hx; rw [da]; simp only [mul_one]
    have hh := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1)
    unfold A at hx
    rw [hx] at hh
    exact mul_ne_zero (by positivity) (by intro hh'; rw [hh'] at hh; norm_num at hh)) huA
  have h1 : IsSmoothPer (1:F) := ⟨contDiff_const, by simp, by simp⟩
  have hc := hr A (1:F) aPer h1
  rw [hA, show Dt A = 0 from huz] at hc
  have hlin := (show Ψ ((0:F) + 0) = Ψ 0 + Ψ 0 from by
    exact hΨadd _ _ ⟨contDiff_const, by simp, by simp⟩ ⟨contDiff_const, by simp, by simp⟩)
  simp at hlin hc
  linarith [Real.pi_pos]
