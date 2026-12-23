import OMAStatements.S_mo_87050

open OMA.S_mo_87050
open scoped ContDiff
open Set Filter Topology

namespace OMA.P_mo_87050

lemma obstruction (S : Set ℝ) (hS : IsOpen S) (h0 : 0 ∈ S)
    (x y : ℝ → ℝ) (hx : ContDiffOn ℝ ∞ x S) (hy : ContDiffOn ℝ ∞ y S)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (he : ∀ t ∈ S, x t * deriv y t - (2 * y t + x t * x t) * deriv x t = 0) :
    deriv x 0 = 0 := by
  have dx := hx.deriv_of_isOpen hS (m := ∞) (by simp)
  have dy := hy.deriv_of_isOpen hS (m := ∞) (by simp)
  have ddx := dx.deriv_of_isOpen hS (m := ∞) (by simp)
  have ddy := dy.deriv_of_isOpen hS (m := ∞) (by simp)
  have Hd (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f S) (t : ℝ) (ht : t ∈ S) :
      HasDerivAt f (deriv f t) t :=
    ((hf.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have H (t : ℝ) (ht : t ∈ S) :
      x t * deriv (deriv y) t - deriv y t * deriv x t -
        2 * x t * (deriv x t * deriv x t) -
        (2 * y t + x t * x t) * deriv (deriv x) t = 0 := by
    have a := Hd x hx t ht
    have b := Hd y hy t ht
    have c := Hd (deriv x) dx t ht
    have d := Hd (deriv y) dy t ht
    have e := (a.mul d).sub (((b.const_mul 2).add (a.mul a)).mul c)
    have ez := e.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
      (Filter.Eventually.mono (hS.mem_nhds ht : ∀ᶠ u in 𝓝 t, u ∈ S) fun u hu => (he u hu).symm)
    have eq := ez.deriv
    simp only [deriv_const, Pi.add_apply, Pi.mul_apply] at eq
    linear_combination -eq
  by_contra hne
  have hy' : deriv y 0 = 0 := by
    have h := H 0 h0
    rw [hx0, hy0] at h
    simp at h
    exact h.resolve_right hne
  have a := Hd x hx 0 h0
  have b := Hd y hy 0 h0
  have c := Hd (deriv x) dx 0 h0
  have d := Hd (deriv y) dy 0 h0
  have e := Hd (deriv (deriv x)) ddx 0 h0
  have f := Hd (deriv (deriv y)) ddy 0 h0
  have g := (((a.mul f).sub (d.mul c)).sub ((a.const_mul 2).mul (c.mul c))).sub
    (((b.const_mul 2).add (a.mul a)).mul e)
  have gz := g.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
    (Filter.Eventually.mono (hS.mem_nhds h0 : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ S) fun u hu => (H u hu).symm)
  have eq := gz.deriv
  simp [deriv_const, hx0, hy0, hy', Pi.mul_apply, Pi.add_apply] at eq
  have hc : deriv x 0 ^ 3 = 0 := by linear_combination eq / 2
  exact hne (by simpa using hc)

end OMA.P_mo_87050

open OMA.P_mo_87050

theorem OMA.solution : type_of% @OMA.S_mo_87050.main := by
  intro h
  let a : ℝ × ℝ → ℝ := fun p => -(2 * p.2 + p.1 * p.1)
  let b : ℝ × ℝ → ℝ := Prod.fst
  have ha : ContDiff ℝ ∞ a := by dsimp [a]; fun_prop
  have hb : ContDiff ℝ ∞ b := by dsimp [b]; fun_prop
  have ha0 : ∀ w : ℝ × ℝ, fderiv ℝ a (0, 0) w = -2 * w.2 := by
    intro w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := hasFDerivAt_fst
    have hg : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := hasFDerivAt_snd
    have hh := ((hg.const_mul 2).add (hf.mul hf)).neg
    change HasFDerivAt a _ (0, 0) at hh
    rw [hh.fderiv]
    simp
  have hb0 : ∀ w : ℝ × ℝ, fderiv ℝ b (0, 0) w = w.1 := by
    intro w
    simp [b, fderiv_fst]
  have hm : linMatrix a b = !![1, 0; 0, 2] := by
    simp [linMatrix, ha0, hb0]
  have hdet : (linMatrix a b).det ≠ 0 := by rw [hm, Matrix.det_fin_two_of]; norm_num
  have htr : fderiv ℝ b (0, 0) (1, 0) - fderiv ℝ a (0, 0) (0, 1) ≠ 0 := by
    rw [ha0, hb0]; norm_num
  have hhyp : HasNoPurelyImaginaryEigenvalue (linMatrix a b) := by
    intro μ hμ hzero
    rw [hm, Matrix.det_fin_two] at hμ
    norm_num at hμ
    rcases hμ with h1 | h2
    · have := congrArg Complex.re h1
      norm_num [hzero] at this
    · have := congrArg Complex.re h2
      norm_num [hzero] at this
  obtain ⟨Φ, U, V, hU, hV, hU0, hΦ, ⟨Ψ, hΨ, hUV, hVU⟩, hfol⟩ :=
    h a b ha hb (by norm_num [a]) (by norm_num [b]) hdet htr hhyp
  have HΦ (p : ℝ × ℝ) (hp : p ∈ U) := ((hΦ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have HΨ (p : ℝ × ℝ) (hp : p ∈ V) := ((hΨ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hright (q : ℝ × ℝ) (hq : q ∈ V) (w : ℝ × ℝ) :
      fderiv ℝ Φ (Ψ q) (fderiv ℝ Ψ q w) = w := by
    have hd := (HΦ (Ψ q) (hVU q hq).1).comp q (HΨ q hq)
    have hd' := hd.congr_of_eventuallyEq (f₁ := id)
      (Filter.Eventually.mono (hV.mem_nhds hq : ∀ᶠ z in 𝓝 q, z ∈ V) fun z hz => (hVU z hz).2.symm)
    have eq := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w)
      (hd'.fderiv.symm.trans (hasFDerivAt_id q).fderiv)
    exact eq
  have hleft (w : ℝ × ℝ) : fderiv ℝ Ψ (Φ (0, 0)) (fderiv ℝ Φ (0, 0) w) = w := by
    have hd := (HΨ (Φ (0, 0)) (hUV _ hU0).1).comp (0, 0) (HΦ _ hU0)
    have hd' := hd.congr_of_eventuallyEq (f₁ := id)
      (Filter.Eventually.mono (hU.mem_nhds hU0 : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), z ∈ U) fun z hz => (hUV z hz).2.symm)
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L w)
      (hd'.fderiv.symm.trans (hasFDerivAt_id (0, 0)).fderiv)
  have hΦ0 : Φ (0, 0) = (0, 0) := by
    have test (w : ℝ × ℝ) : -2 * (Φ (0, 0)).2 * w.1 + (Φ (0, 0)).1 * w.2 = 0 := by
      have e := (hfol _ hU0 (fderiv ℝ Ψ (Φ (0, 0)) w)).mp (by norm_num [a,b])
      have er := hright _ (hUV _ hU0).1 w
      rw [(hUV _ hU0).2] at er
      rw [ha0, hb0, er] at e
      exact e
    apply Prod.ext
    · simpa using test (0, 1)
    · have e := test (1, 0); norm_num at e ⊢; linarith
  have hV0 : (0, 0) ∈ V := hΦ0 ▸ (hUV _ hU0).1
  have hΨ0 : Ψ (0, 0) = (0, 0) := by simpa only [hΦ0] using (hUV _ hU0).2
  have axes (v : ℝ × ℝ) (hv : v.1 = 0 ∨ v.2 = 0) :
      (fderiv ℝ Ψ (0, 0) v).1 = 0 := by
    let l : ℝ → ℝ × ℝ := fun t => t • v
    let S := l ⁻¹' V
    have hl : ContDiff ℝ ∞ l := by dsimp [l]; fun_prop
    have hS : IsOpen S := hV.preimage hl.continuous
    have hl0 : l 0 = (0, 0) := by ext <;> simp [l]
    have hs0 : 0 ∈ S := by change l 0 ∈ V; rwa [hl0]
    let c := Ψ ∘ l
    have hc : ContDiffOn ℝ ∞ c S := hΨ.comp hl.contDiffOn (fun _ hz => hz)
    have hc0 : c 0 = (0, 0) := by change Ψ (l 0) = (0,0); rwa [hl0]
    have Hd (t : ℝ) (ht : t ∈ S) :
        HasDerivAt c (fderiv ℝ Ψ (l t) v) t :=
      (HΨ (l t) ht).comp_hasDerivAt t (by simpa [l] using (hasDerivAt_id' t).smul_const v)
    have Hx (t : ℝ) (ht : t ∈ S) :
        deriv (fun s => (c s).1) t = (fderiv ℝ Ψ (l t) v).1 := by
      exact (hasFDerivAt_fst.comp_hasDerivAt t (Hd t ht)).deriv
    have Hy (t : ℝ) (ht : t ∈ S) :
        deriv (fun s => (c s).2) t = (fderiv ℝ Ψ (l t) v).2 := by
      exact (hasFDerivAt_snd.comp_hasDerivAt t (Hd t ht)).deriv
    have he (t : ℝ) (ht : t ∈ S) :
        (c t).1 * deriv (fun s => (c s).2) t -
        (2 * (c t).2 + (c t).1 * (c t).1) * deriv (fun s => (c s).1) t = 0 := by
      rw [Hx t ht, Hy t ht]
      have e := (hfol (Ψ (l t)) (hVU (l t) ht).1 (fderiv ℝ Ψ (l t) v)).mpr
      rw [ha0, hb0, (hVU (l t) ht).2,
        hright (l t) ht] at e
      have ez : -2 * (l t).2 * v.1 + (l t).1 * v.2 = 0 := by
        rcases hv with h | h <;> simp [l,h]
      specialize e ez
      change a (c t) * (fderiv ℝ Ψ (l t) v).1 + b (c t) * (fderiv ℝ Ψ (l t) v).2 = 0 at e
      dsimp [a,b] at e
      linear_combination e
    have z := obstruction S hS hs0 _ _ hc.fst hc.snd
      (by rw [hc0]) (by rw [hc0]) he
    rw [Hx 0 hs0] at z
    rwa [hl0] at z
  have e1 := axes (1, 0) (Or.inr rfl)
  have e2 := axes (0, 1) (Or.inl rfl)
  have all (w : ℝ × ℝ) : (fderiv ℝ Ψ (0, 0) w).1 = 0 := by
    have eq : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    calc
      (fderiv ℝ Ψ (0, 0) w).1 = (fderiv ℝ Ψ (0, 0) (w.1 • ((1,0) : ℝ × ℝ) + w.2 • ((0,1) : ℝ × ℝ))).1 := congrArg (fun z => (fderiv ℝ Ψ (0,0) z).1) eq
      _ = 0 := by
        rw [map_add, map_smul, map_smul]
        change w.1 * (fderiv ℝ Ψ (0,0) (1,0)).1 + w.2 * (fderiv ℝ Ψ (0,0) (0,1)).1 = 0
        simp [e1,e2]
  rw [hΦ0] at hleft
  have zz := congrArg Prod.fst (hleft (1, 0))
  rw [all] at zz
  norm_num at zz
