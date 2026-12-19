import OMAReductions.R_mo_108830_R1
import Mathlib

private abbrev XSet : Set (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
       (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}

private noncomputable def northVec : EuclideanSpace ℝ (Fin 3) :=
  PiLp.single 2 (2 : Fin 3) (1 : ℝ)

private theorem northVec_mem : northVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp [northVec]

private noncomputable def northPt : XSet :=
  ⟨((1 : Circle), ⟨northVec, northVec_mem⟩), by simp [northVec]⟩

private theorem circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h2 := Complex.normSq_apply (z : ℂ)
  rw [Complex.normSq_eq_norm_sq, h] at h2
  nlinarith

private theorem circle_exp_im (t : ℝ) : ((Circle.exp t : ℂ)).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem sphere_coord_sq (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 = 1 := by
  have hq : ‖q.1‖ = 1 := by simp
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) q.1
  rw [hq, one_pow, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2.symm

private theorem mem_XSet_dichotomy (p : XSet) :
    p.1.1 = 1 ∨ (p.1.2.1 0 = 0 ∧ p.1.2.1 1 = 0) := by
  set c := (p.1.1 : ℂ).re
  set s := (p.1.1 : ℂ).im
  set u := p.1.2.1 0
  set v := p.1.2.1 1
  have hcs : c ^ 2 + s ^ 2 = 1 := circle_re_sq_add_im_sq p.1.1
  have h1 : c * u - s * v = u := p.2.1
  have h2 : s * u + c * v = v := p.2.2
  have hprod : ((c - 1) ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) = 0 := by
    calc ((c - 1) ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2)
        = (c * u - s * v - u) ^ 2 + (s * u + c * v - v) ^ 2 := by ring
      _ = 0 := by rw [h1, h2]; ring
  rcases mul_eq_zero.mp hprod with hleft | hright
  · left
    apply Subtype.ext
    apply Complex.ext
    · change c = (1 : ℂ).re
      simp
      nlinarith [sq_nonneg (c - 1), sq_nonneg s]
    · change s = (1 : ℂ).im
      simp
      nlinarith [sq_nonneg (c - 1), sq_nonneg s]
  · right
    exact ⟨by nlinarith [sq_nonneg u, sq_nonneg v], by nlinarith [sq_nonneg u, sq_nonneg v]⟩

private noncomputable def sphVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.sin t • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
    Real.cos t • PiLp.single 2 (2 : Fin 3) (1 : ℝ)

private theorem sphVec_mem (t : ℝ) :
    sphVec t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (sphVec t)
  rw [Fin.sum_univ_three] at h2
  have hcoords : ‖sphVec t‖ ^ 2 = Real.sin t ^ 2 + Real.cos t ^ 2 := by
    simpa [sphVec, Real.norm_eq_abs, sq_abs] using h2
  rw [Real.sin_sq_add_cos_sq] at hcoords
  nlinarith [norm_nonneg (sphVec t)]

theorem OMA.solution : OMA.R_mo_108830_R1.H4 := by
  refine ⟨northPt, rfl, ?_, ?_, ?_⟩
  · simp [northPt, northVec]
  · simp [northPt, northVec]
  · intro d U V hU hxU hV ⟨e⟩
    let W₀ : Set XSet := {p | 0 < p.1.2.1 2 ∧ 0 < (p.1.1 : ℂ).re}
    let A₀ : Set XSet := {p | p.1.2.1 0 ≠ 0 ∨ p.1.2.1 1 ≠ 0}
    let A₁ : Set XSet := {p | 0 < (p.1.1 : ℂ).im}
    let A₂ : Set XSet := {p | (p.1.1 : ℂ).im < 0}
    have hc_im : Continuous (fun p : XSet => (p.1.1 : ℂ).im) :=
      Complex.continuous_im.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hc_re : Continuous (fun p : XSet => (p.1.1 : ℂ).re) :=
      Complex.continuous_re.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hc_coord : ∀ i : Fin 3, Continuous (fun p : XSet => p.1.2.1 i) := fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hW₀_open : IsOpen W₀ :=
      (isOpen_lt continuous_const (hc_coord 2)).inter (isOpen_lt continuous_const hc_re)
    have hA₀_open : IsOpen A₀ :=
      (isOpen_ne_fun (hc_coord 0) continuous_const).union
        (isOpen_ne_fun (hc_coord 1) continuous_const)
    have hA₁_open : IsOpen A₁ := isOpen_lt continuous_const hc_im
    have hA₂_open : IsOpen A₂ := isOpen_lt hc_im continuous_const
    have hxW₀ : northPt ∈ W₀ := by
      show 0 < northPt.1.2.1 2 ∧ 0 < (northPt.1.1 : ℂ).re
      simp [northPt, northVec]
    have hdisj10 : ∀ p : XSet, p ∈ A₁ → p ∉ A₀ := by
      intro p hp1 hp0
      have hne : p.1.1 ≠ 1 := by
        intro h1
        have : (p.1.1 : ℂ).im = 0 := by rw [h1]; simp
        exact hp1.ne' this
      rcases mem_XSet_dichotomy p with h1 | ⟨hu, hv⟩
      · exact hne h1
      · exact hp0.elim (fun h => h hu) (fun h => h hv)
    have hdisj20 : ∀ p : XSet, p ∈ A₂ → p ∉ A₀ := by
      intro p hp2 hp0
      have hne : p.1.1 ≠ 1 := by
        intro h1
        have : (p.1.1 : ℂ).im = 0 := by rw [h1]; simp
        exact hp2.ne this
      rcases mem_XSet_dichotomy p with h1 | ⟨hu, hv⟩
      · exact hne h1
      · exact hp0.elim (fun h => h hu) (fun h => h hv)
    have hcover : ∀ p : XSet, p ∈ W₀ → p ≠ northPt → p ∉ A₁ → p ∉ A₂ → p ∈ A₀ := by
      intro p hpW hpne hp1 hp2
      have him : (p.1.1 : ℂ).im = 0 := by
        change ¬ 0 < (p.1.1 : ℂ).im at hp1
        change ¬ (p.1.1 : ℂ).im < 0 at hp2
        linarith
      have hcs := circle_re_sq_add_im_sq p.1.1
      have hre_pos : 0 < (p.1.1 : ℂ).re := hpW.2
      have hre : (p.1.1 : ℂ).re = 1 := by nlinarith
      have hz1 : p.1.1 = 1 := by
        apply Subtype.ext
        apply Complex.ext <;> simp [hre, him]
      by_contra hp0
      have hu : p.1.2.1 0 = 0 := by
        by_contra h
        exact hp0 (Or.inl h)
      have hv : p.1.2.1 1 = 0 := by
        by_contra h
        exact hp0 (Or.inr h)
      have hsq := sphere_coord_sq p.1.2
      have hw_pos : 0 < p.1.2.1 2 := hpW.1
      have hw : p.1.2.1 2 = 1 := by nlinarith
      apply hpne
      apply Subtype.ext
      apply Prod.ext hz1
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [northPt, northVec, hu, hv, hw]
    let xU : U := ⟨northPt, hxU⟩
    let y₀ : EuclideanSpace ℝ (Fin d) := (e xU).1
    let WU : Set U := {u : U | u.1 ∈ W₀}
    have hWU_open : IsOpen WU := hW₀_open.preimage continuous_subtype_val
    let OV : Set V := e.symm ⁻¹' WU
    have hOV_open : IsOpen OV := hWU_open.preimage e.symm.continuous
    let O : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' OV
    have hO_open : IsOpen O := hV.isOpenMap_subtype_val OV hOV_open
    have hy₀O : y₀ ∈ O := by
      refine ⟨e xU, ?_, rfl⟩
      show (e.symm (e xU)).1 ∈ W₀
      rw [e.symm_apply_apply]
      exact hxW₀
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO_open y₀ hy₀O
    have hrV : Metric.ball y₀ r ⊆ V := by
      intro z hz
      rcases hrO hz with ⟨v, _, rfl⟩
      exact v.2
    have hrW₀ : ∀ z (hz : z ∈ Metric.ball y₀ r), (e.symm ⟨z, hrV hz⟩).1 ∈ W₀ := by
      intro z hz
      rcases hrO hz with ⟨v, hv, hveq⟩
      have hsub : (⟨z, hrV hz⟩ : V) = v := Subtype.ext hveq.symm
      rw [hsub]
      exact hv
    let B' := {z : EuclideanSpace ℝ (Fin d) | z ∈ Metric.ball y₀ r ∧ z ≠ y₀}
    let f : B' → XSet := fun z => (e.symm ⟨z.1, hrV z.2.1⟩).1
    have hf_cont : Continuous f :=
      continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun z : B' => hrV z.2.1))
    have hf_W₀ : ∀ z : B', f z ∈ W₀ := fun z => hrW₀ z.1 z.2.1
    have hf_ne : ∀ z : B', f z ≠ northPt := by
      intro z h
      have hu : e.symm ⟨z.1, hrV z.2.1⟩ = xU := Subtype.ext h
      have hv : (⟨z.1, hrV z.2.1⟩ : V) = e xU := by rw [← hu, e.apply_symm_apply]
      exact z.2.2 (congrArg Subtype.val hv)
    let g : B' → Fin 3 := fun z =>
      if 0 < ((f z).1.1 : ℂ).im then 1
      else if ((f z).1.1 : ℂ).im < 0 then 2
      else 0
    have hg_lc : IsLocallyConstant g := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro i
      fin_cases i
      · change IsOpen (g ⁻¹' {(0 : Fin 3)})
        have hfib : g ⁻¹' {(0 : Fin 3)} = f ⁻¹' A₀ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff, g]
          by_cases h1 : 0 < ((f z).1.1 : ℂ).im
          · simp [h1, show (1 : Fin 3) ≠ 0 by decide, hdisj10 (f z) h1]
          · by_cases h2 : ((f z).1.1 : ℂ).im < 0
            · simp [h1, h2, show (2 : Fin 3) ≠ 0 by decide, hdisj20 (f z) h2]
            · simp [h1, h2, hcover (f z) (hf_W₀ z) (hf_ne z) h1 h2]
        rw [hfib]
        exact hA₀_open.preimage hf_cont
      · change IsOpen (g ⁻¹' {(1 : Fin 3)})
        have hfib : g ⁻¹' {(1 : Fin 3)} = f ⁻¹' A₁ := by
          ext z
          change (g z = 1) ↔ 0 < ((f z).1.1 : ℂ).im
          dsimp only [g]
          by_cases h1 : 0 < ((f z).1.1 : ℂ).im
          · simp [h1]
          · by_cases h2 : ((f z).1.1 : ℂ).im < 0 <;>
              simp [h1, h2, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide]
        rw [hfib]
        exact hA₁_open.preimage hf_cont
      · change IsOpen (g ⁻¹' {(2 : Fin 3)})
        have hfib : g ⁻¹' {(2 : Fin 3)} = f ⁻¹' A₂ := by
          ext z
          change (g z = 2) ↔ ((f z).1.1 : ℂ).im < 0
          dsimp only [g]
          by_cases h2 : ((f z).1.1 : ℂ).im < 0
          · have h1 : ¬ 0 < ((f z).1.1 : ℂ).im := by linarith
            simp [h1, h2]
          · by_cases h1 : 0 < ((f z).1.1 : ℂ).im <;>
              simp [h1, h2, show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]
        rw [hfib]
        exact hA₂_open.preimage hf_cont
    have hg_cont : Continuous g := hg_lc.continuous
    let U' : Set U := e ⁻¹' {v : V | v.1 ∈ Metric.ball y₀ r}
    have hU'_open : IsOpen U' :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).preimage e.continuous
    let N : Set XSet := Subtype.val '' U'
    have hN_open : IsOpen N := hU.isOpenMap_subtype_val U' hU'_open
    have hxN : northPt ∈ N :=
      ⟨xU, by simp [U', y₀, Metric.mem_ball, hr], rfl⟩
    have hit : ∀ (γ : ℝ → XSet) (A : Set XSet),
        Continuous γ → γ 0 = northPt → northPt ∉ A →
        (∀ t ∈ Set.Ioo 0 Real.pi, γ t ∈ A) → ∃ z : B', f z ∈ A := by
      intro γ A hγ hγ0 hxA hγA
      have hpre : IsOpen (γ ⁻¹' N) := hN_open.preimage hγ
      have h0 : (0 : ℝ) ∈ γ ⁻¹' N := by simp [hγ0, hxN]
      obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.mp hpre 0 h0
      let θ : ℝ := min (δ / 2) (Real.pi / 2)
      have hθ_pos : 0 < θ := lt_min (half_pos hδ) (half_pos Real.pi_pos)
      have hθ_pi : θ < Real.pi :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
      have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      rcases hδN hθ_ball with ⟨u, huU', hu_eq⟩
      have hγθA : γ θ ∈ A := hγA θ ⟨hθ_pos, hθ_pi⟩
      have hne_x : γ θ ≠ northPt := fun h => hxA (h ▸ hγθA)
      have hz_ne : (e u).1 ≠ y₀ := by
        intro h
        have heq : e u = e xU := Subtype.ext h
        have hueq : u = xU := e.injective heq
        exact hne_x (hu_eq.symm.trans (congrArg Subtype.val hueq))
      refine ⟨⟨(e u).1, huU', hz_ne⟩, ?_⟩
      have hfz : f ⟨(e u).1, huU', hz_ne⟩ = γ θ := by
        change (e.symm ⟨(e u).1, _⟩).1 = γ θ
        have hveq : (⟨(e u).1, hrV huU'⟩ : V) = e u := Subtype.ext rfl
        rw [hveq, e.symm_apply_apply, hu_eq]
      rwa [hfz]
    let γ₀ : ℝ → XSet := fun t => ⟨((1 : Circle), ⟨sphVec t, sphVec_mem t⟩), by simp⟩
    have hγ₀_cont : Continuous γ₀ := by
      refine (continuous_const.prodMk (Continuous.subtype_mk ?_ _)).subtype_mk _
      unfold sphVec
      exact (Real.continuous_sin.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)
    have hγ₀_0 : γ₀ 0 = northPt := by
      apply Subtype.ext
      dsimp only [γ₀, northPt]
      refine Prod.ext rfl (Subtype.ext ?_)
      ext i
      fin_cases i <;> simp [sphVec, northVec]
    obtain ⟨z₀, hz₀A⟩ := hit γ₀ A₀ hγ₀_cont hγ₀_0
      (by simp [A₀, northPt, northVec])
      (fun t ht => Or.inl (by
        simp [γ₀, sphVec]
        exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'))
    let γ₁ : ℝ → XSet := fun t =>
      ⟨(Circle.exp t, ⟨northVec, northVec_mem⟩), by simp [northVec]⟩
    obtain ⟨z₁, hz₁A⟩ := hit γ₁ A₁
      ((Circle.exp.continuous.prodMk continuous_const).subtype_mk _)
      (by
        apply Subtype.ext
        dsimp only [γ₁, northPt]
        refine Prod.ext (Subtype.ext ?_) rfl
        simp)
      (by simp [A₁, northPt])
      (fun t ht => by
        show 0 < ((Circle.exp t : ℂ)).im
        rw [circle_exp_im]
        exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    let γ₂ : ℝ → XSet := fun t =>
      ⟨(Circle.exp (-t), ⟨northVec, northVec_mem⟩), by simp [northVec]⟩
    obtain ⟨z₂, hz₂A⟩ := hit γ₂ A₂
      (((Circle.exp.continuous.comp continuous_neg).prodMk continuous_const).subtype_mk _)
      (by
        apply Subtype.ext
        dsimp only [γ₂, northPt]
        refine Prod.ext (Subtype.ext ?_) rfl
        simp)
      (by simp [A₂, northPt])
      (fun t ht => by
        show ((Circle.exp (-t) : ℂ)).im < 0
        rw [circle_exp_im, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2])
    have hgz₀ : g z₀ = 0 := by
      have h1 : ¬ 0 < ((f z₀).1.1 : ℂ).im := fun h => hdisj10 (f z₀) h hz₀A
      have h2 : ¬ ((f z₀).1.1 : ℂ).im < 0 := fun h => hdisj20 (f z₀) h hz₀A
      simp [g, h1, h2]
    have hgz₁ : g z₁ = 1 := by
      change 0 < ((f z₁).1.1 : ℂ).im at hz₁A
      simp [g, hz₁A]
    have hgz₂ : g z₂ = 2 := by
      change ((f z₂).1.1 : ℂ).im < 0 at hz₂A
      have h1 : ¬ 0 < ((f z₂).1.1 : ℂ).im := by linarith
      simp [g, h1, hz₂A]
    have seg_eq : ∀ (a b : B'),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a.1 + t • b.1 ≠ y₀) → g a = g b := by
      intro a b hab
      have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a.1 + t • b.1 ∈ Metric.ball y₀ r := by
        intro t ht
        exact (convex_ball y₀ r) a.2.1 b.2.1 (by linarith [ht.2]) ht.1 (by ring)
      let k : Set.Icc (0 : ℝ) 1 → B' := fun t =>
        ⟨(1 - t.1) • a.1 + t.1 • b.1, hball t.1 t.2, hab t.1 t.2⟩
      have hk : Continuous k :=
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)).subtype_mk _
      have hprec : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      have h01 : g (k ⟨0, by norm_num⟩) = g (k ⟨1, by norm_num⟩) :=
        PreconnectedSpace.constant hprec (hg_cont.comp hk)
      have hk0 : k ⟨0, by norm_num⟩ = a := by ext1; simp [k]
      have hk1 : k ⟨1, by norm_num⟩ = b := by ext1; simp [k]
      rwa [hk0, hk1] at h01
    rcases d with _ | _ | d
    · exact z₀.2.2 (by ext i; exact Fin.elim0 i)
    · have hne0 : ∀ a : B', a.1 0 ≠ y₀ 0 := by
        intro a h
        apply a.2.2
        ext i
        rw [Fin.eq_zero i]
        exact h
      have hsame : ∀ a b : B',
          ((a.1 0 < y₀ 0 ∧ b.1 0 < y₀ 0) ∨ (y₀ 0 < a.1 0 ∧ y₀ 0 < b.1 0)) → g a = g b := by
        intro a b hsign
        apply seg_eq a b
        intro t ht heq
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        by_cases ht0 : t = 0
        · subst ht0
          rcases hsign with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
        · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have h1tnn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hA : 0 ≤ (1 - t) * (y₀ 0 - a.1 0) := mul_nonneg h1tnn (sub_pos.mpr ha).le
            have hB : 0 < t * (y₀ 0 - b.1 0) := mul_pos htp (sub_pos.mpr hb)
            linarith
          · have hA : 0 ≤ (1 - t) * (a.1 0 - y₀ 0) := mul_nonneg h1tnn (sub_pos.mpr ha).le
            have hB : 0 < t * (b.1 0 - y₀ 0) := mul_pos htp (sub_pos.mpr hb)
            linarith
      rcases lt_or_gt_of_ne (hne0 z₀) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hne0 z₁) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne0 z₂) with h2 | h2
      · have := hsame z₀ z₁ (Or.inl ⟨h0, h1⟩); rw [hgz₀, hgz₁] at this; exact absurd this (by decide)
      · have := hsame z₀ z₁ (Or.inl ⟨h0, h1⟩); rw [hgz₀, hgz₁] at this; exact absurd this (by decide)
      · have := hsame z₀ z₂ (Or.inl ⟨h0, h2⟩); rw [hgz₀, hgz₂] at this; exact absurd this (by decide)
      · have := hsame z₁ z₂ (Or.inr ⟨h1, h2⟩); rw [hgz₁, hgz₂] at this; exact absurd this (by decide)
      · have := hsame z₁ z₂ (Or.inl ⟨h1, h2⟩); rw [hgz₁, hgz₂] at this; exact absurd this (by decide)
      · have := hsame z₀ z₂ (Or.inr ⟨h0, h2⟩); rw [hgz₀, hgz₂] at this; exact absurd this (by decide)
      · have := hsame z₀ z₁ (Or.inr ⟨h0, h1⟩); rw [hgz₀, hgz₁] at this; exact absurd this (by decide)
      · have := hsame z₀ z₁ (Or.inr ⟨h0, h1⟩); rw [hgz₀, hgz₁] at this; exact absurd this (by decide)
    · by_cases hseg : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, (1 - t₀) • z₀.1 + t₀ • z₁.1 = y₀
      · rcases hseg with ⟨t₀, ht₀, ht₀_eq⟩
        let i₀ : Fin (d + 2) := ⟨0, by omega⟩
        let i₁ : Fin (d + 2) := ⟨1, by omega⟩
        have hi₀₁ : i₀ ≠ i₁ := by
          intro h
          exact absurd (congrArg Fin.val h) (by norm_num)
        have hrel : (1 - t₀) • (z₀.1 - y₀) + t₀ • (z₁.1 - y₀) = 0 := by
          calc (1 - t₀) • (z₀.1 - y₀) + t₀ • (z₁.1 - y₀)
              = ((1 - t₀) • z₀.1 + t₀ • z₁.1) - ((1 - t₀) • y₀ + t₀ • y₀) := by
                  simp [smul_sub, sub_add_sub_comm]
            _ = y₀ - ((1 - t₀ + t₀) • y₀) := by rw [ht₀_eq, add_smul]
            _ = 0 := by simp
        have ht₀_ne0 : t₀ ≠ 0 := by
          intro h
          subst h
          simp [sub_eq_zero, z₀.2.2] at hrel
        have ht₀_ne1 : t₀ ≠ 1 := by
          intro h
          subst h
          simp [sub_eq_zero, z₁.2.2] at hrel
        have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 ht₀_ne0.symm
        have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 ht₀_ne1
        have hrel0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v i₀) hrel
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
          smul_eq_mul] at hrel0
        have hdetour : ∀ (j : Fin (d + 2)),
            (∀ q : B', q = z₀ ∨ q = z₁ →
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                (1 - t) • q.1 + t • (y₀ + PiLp.single 2 j (r / 2)) ≠ y₀) →
            False := by
          intro j hj
          let w : EuclideanSpace ℝ (Fin (d + 2)) := PiLp.single 2 j (r / 2)
          have hw_norm : ‖w‖ = r / 2 := by
            rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
          have hm_ball : y₀ + w ∈ Metric.ball y₀ r := by
            rw [Metric.mem_ball, dist_self_add_left, hw_norm]
            exact half_lt_self hr
          have hm_ne : y₀ + w ≠ y₀ := by
            intro h
            have hw0 : w = 0 := by simpa using h
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v j) hw0
            simp [w, (half_pos hr).ne'] at this
          let m : B' := ⟨y₀ + w, hm_ball, hm_ne⟩
          have h0m : g z₀ = g m := seg_eq z₀ m (hj z₀ (Or.inl rfl))
          have h1m : g z₁ = g m := seg_eq z₁ m (hj z₁ (Or.inr rfl))
          have h01 : g z₀ = g z₁ := h0m.trans h1m.symm
          rw [hgz₀, hgz₁] at h01
          exact absurd h01 (by decide)
        by_cases hu0 : (z₀.1 - y₀) i₀ = 0
        · apply hdetour i₀
          intro q hq t ht heq
          have hq0 : (q.1 - y₀) i₀ = 0 := by
            rcases hq with rfl | rfl
            · exact hu0
            · simp only [PiLp.sub_apply] at hu0 ⊢
              nlinarith
          have hvec : (1 - t) • (q.1 - y₀) + t • PiLp.single 2 i₀ (r / 2) = 0 := by
            calc (1 - t) • (q.1 - y₀) + t • PiLp.single 2 i₀ (r / 2)
                = ((1 - t) • q.1 + t • (y₀ + PiLp.single 2 i₀ (r / 2))) -
                    ((1 - t + t) • y₀) := by
                    rw [add_smul]; simp [smul_sub, smul_add]; abel
              _ = 0 := by rw [heq]; simp
          have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v i₀) hvec
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc
          rw [hq0, PiLp.single_apply, if_pos rfl] at hc
          have ht0 : t = 0 := by nlinarith [half_pos hr]
          subst ht0
          simp [sub_eq_zero, q.2.2] at hvec
        · apply hdetour i₁
          intro q hq t ht heq
          have hq0 : (q.1 - y₀) i₀ ≠ 0 := by
            rcases hq with rfl | rfl
            · exact hu0
            · intro hv0
              simp only [PiLp.sub_apply] at hu0 hv0
              exact hu0 (by nlinarith)
          have hvec : (1 - t) • (q.1 - y₀) + t • PiLp.single 2 i₁ (r / 2) = 0 := by
            calc (1 - t) • (q.1 - y₀) + t • PiLp.single 2 i₁ (r / 2)
                = ((1 - t) • q.1 + t • (y₀ + PiLp.single 2 i₁ (r / 2))) -
                    ((1 - t + t) • y₀) := by
                    rw [add_smul]; simp [smul_sub, smul_add]; abel
              _ = 0 := by rw [heq]; simp
          have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v i₀) hvec
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc
          rw [PiLp.single_apply, if_neg hi₀₁] at hc
          have ht1 : t = 1 := by
            have h1t : 1 - t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq0
            linarith
          subst ht1
          have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 2)) => v i₁) hvec
          simp [(half_pos hr).ne'] at hc1
      · have := seg_eq z₀ z₁ (fun t ht heq => hseg ⟨t, ht, heq⟩)
        rw [hgz₀, hgz₁] at this
        exact absurd this (by decide)
