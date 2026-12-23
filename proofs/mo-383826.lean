import OMAStatements.S_mo_383826
import Mathlib

namespace OMA.Aux383826
open OMA.S_mo_383826
open scoped ContDiff

noncomputable def Cf (p : Fin 2 → ℝ) : ℝ := p 0 * p 1 * (p 0 + p 1)

noncomputable def Xc (c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![Cf p, c]

theorem Cf_contDiff : ContDiff ℝ ∞ Cf := by
  unfold Cf; fun_prop

theorem Xc_contDiff (c : ℝ) : ContDiff ℝ ∞ (Xc c) := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · simpa [Xc] using Cf_contDiff
  · simpa [Xc] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin 2 → ℝ => c))

theorem fderiv_Cf (p v : Fin 2 → ℝ) : fderiv ℝ Cf p v =
    (2 * p 0 * p 1 + p 1 ^ 2) * v 0 + (p 0 ^ 2 + 2 * p 0 * p 1) * v 1 := by
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0) (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1) (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 1 p
  have h := (h0.mul h1).mul (h0.add h1)
  have h' : HasFDerivAt (fun q : Fin 2 → ℝ => q 0 * q 1 * (q 0 + q 1)) _ p := h
  have e : Cf = fun q : Fin 2 → ℝ => q 0 * q 1 * (q 0 + q 1) := rfl
  rw [e, h'.fderiv]
  simp
  ring

theorem fderiv_Xc (c : ℝ) (p v : Fin 2 → ℝ) :
    fderiv ℝ (Xc c) p v 0 = (2 * p 0 * p 1 + p 1 ^ 2) * v 0 + (p 0 ^ 2 + 2 * p 0 * p 1) * v 1 ∧
    fderiv ℝ (Xc c) p v 1 = 0 := by
  have hd : DifferentiableAt ℝ (Xc c) p :=
    ((Xc_contDiff c).differentiable (by simp)).differentiableAt
  constructor
  · have := fderiv_apply hd 0
    have e : (fun x => Xc c x 0) = Cf := by funext x; simp [Xc]
    rw [e] at this
    have h2 : fderiv ℝ (Xc c) p v 0 = fderiv ℝ Cf p v := by
      rw [this]; rfl
    rw [h2, fderiv_Cf]
  · have := fderiv_apply hd 1
    have e : (fun x => Xc c x 1) = fun _ => c := by funext x; simp [Xc]
    have hz : fderiv ℝ (fun _ : Fin 2 → ℝ => c) p = 0 := by simp
    rw [e, hz] at this
    have h2 : fderiv ℝ (Xc c) p v 1 = (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) v := by
      rw [this]; rfl
    rw [h2]; rfl

end OMA.Aux383826

namespace OMA.Aux383826
open OMA.S_mo_383826
open scoped ContDiff

noncomputable def D (p v : Fin 2 → ℝ) : ℝ :=
  (2 * p 0 * p 1 + p 1 ^ 2) * v 0 + (p 0 ^ 2 + 2 * p 0 * p 1) * v 1

theorem limit_zero (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ s : ℝ, s ≠ 0 → f s = 0) : f 0 = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : (fun n : ℕ => f (1 / ((n : ℝ) + 1))) = fun _ => 0 := by
    funext n; apply h; positivity
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem alg (a b : Fin 2 → ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a 1 * b 1 = 0)
    (h2 : a 0 * b 0 = 0) (h3 : (a 0 + a 1) * (b 0 + b 1) = 0) : False := by
  have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ha
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  have hb' : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hb
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2
  rcases mul_eq_zero.1 h2 with h | h <;> rcases mul_eq_zero.1 h1 with h' | h'
  · rcases ha' with x | x <;> contradiction
  · have x1 : a 1 ≠ 0 := by rcases ha' with x | x <;> [exact absurd h x; exact x]
    have x2 : b 0 ≠ 0 := by rcases hb' with x | x <;> [exact x; exact absurd h' x]
    rw [h, h', zero_add, add_zero] at h3
    exact mul_ne_zero x1 x2 h3
  · have x1 : a 0 ≠ 0 := by rcases ha' with x | x <;> [exact x; exact absurd h' x]
    have x2 : b 1 ≠ 0 := by rcases hb' with x | x <;> [exact absurd h x; exact x]
    rw [h, h', zero_add, add_zero] at h3
    exact mul_ne_zero x1 x2 h3
  · rcases hb' with x | x <;> contradiction

theorem line_lemma (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hc : ∀ a, Continuous (V a))
    (w : Fin 2 → ℝ) (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
    (hF : ∀ a b : Fin 2 → ℝ, F a b = (w 1 * a 0 - w 0 * a 1) * (w 1 * b 0 - w 0 * b 1))
    (h : ∀ s : ℝ, s ≠ 0 → F (V 0 (s • w)) (V 1 (s • w)) = 0) :
    F (V 0 0) (V 1 0) = 0 := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hcont : Continuous (fun s : ℝ => F (V 0 (s • w)) (V 1 (s • w))) := by
    simp only [hF]
    fun_prop
  have := limit_zero _ hcont h
  simpa using this

theorem lines (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hc : ∀ a, Continuous (V a))
    (hne : ∀ a, V a 0 ≠ 0) (key : ∀ p, Cf p = 0 → D p (V 0 p) * D p (V 1 p) = 0) : False := by
  have gen : ∀ (w : Fin 2 → ℝ) (κ : ℝ), κ ≠ 0 → (∀ s : ℝ, Cf (s • w) = 0) →
      (∀ s : ℝ, ∀ v, D (s • w) v = κ * s ^ 2 * (w 1 * v 0 - w 0 * v 1)) →
      (w 1 * V 0 0 0 - w 0 * V 0 0 1) * (w 1 * V 1 0 0 - w 0 * V 1 0 1) = 0 := by
    intro w κ hκ hw hD
    have := line_lemma V hc w (fun a b => (w 1 * a 0 - w 0 * a 1) * (w 1 * b 0 - w 0 * b 1))
      (fun a b => rfl) (by
        intro s hs
        have k := key (s • w) (hw s)
        rw [hD, hD] at k
        have hs2 : (κ ^ 2 * s ^ 2) * (s ^ 2) ≠ 0 := by positivity
        have k2 : (κ ^ 2 * s ^ 2 * s ^ 2) * ((w 1 * V 0 (s • w) 0 - w 0 * V 0 (s • w) 1) *
            (w 1 * V 1 (s • w) 0 - w 0 * V 1 (s • w) 1)) = 0 := by linear_combination k
        exact (mul_eq_zero.1 k2).resolve_left hs2)
    simpa using this
  have l1 := gen ![1, 0] (-1) (by norm_num) (by intro s; simp [Cf]) (by intro s v; simp [D])
  have l2 := gen ![0, 1] 1 (by norm_num) (by intro s; simp [Cf]) (by intro s v; simp [D])
  have l3 := gen ![1, -1] 1 (by norm_num) (by intro s; simp [Cf]) (by intro s v; simp [D]; ring)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l1 l2 l3
  apply alg (V 0 0) (V 1 0) (hne 0) (hne 1)
  · linear_combination l1
  · linear_combination l2
  · linear_combination l3

end OMA.Aux383826

namespace OMA.Aux383826
open OMA.S_mo_383826
open scoped ContDiff

theorem inner_expand (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p a b : Fin 2 → ℝ) :
    riemannianInner g p a b = g p 0 0 * a 0 * b 0 + g p 0 1 * a 0 * b 1 +
      g p 1 0 * a 1 * b 0 + g p 1 1 * a 1 * b 1 := by
  unfold riemannianInner
  simp only [Fin.sum_univ_two]
  ring

theorem cov_of_zero (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (X : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (p v : Fin 2 → ℝ) (hX : ∀ j, X p j = 0) (k : Fin 2) :
    covDeriv g X p v k = fderiv ℝ X p v k := by
  unfold covDeriv
  simp [hX]

theorem christoffel_one (p : Fin 2 → ℝ) (k i j : Fin 2) :
    christoffel (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p k i j = 0 := by
  unfold christoffel
  simp

theorem cov_one (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p v : Fin 2 → ℝ) (k : Fin 2) :
    covDeriv (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) X p v k = fderiv ℝ X p v k := by
  unfold covDeriv
  simp [christoffel_one]

theorem frame_ne (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hV : IsGlobalOrthonormalFrame g V) (a : Fin 2) :
    V a 0 ≠ 0 := by
  intro h
  have := hV.2 0 a a
  rw [h, inner_expand] at this
  simp at this

theorem key1 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (hg : IsSmoothRiemannianMetric g)
    (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hV : IsGlobalOrthonormalFrame g V)
    (hM : MapsFrameToSasakianOrth g (Xc 0) V) (p : Fin 2 → ℝ) (hp : Cf p = 0) :
    D p (V 0 p) * D p (V 1 p) = 0 := by
  have h := hM p 0 1 (by decide)
  have horth := hV.2 p 0 1
  rw [if_neg (by decide)] at horth
  unfold sasakianInnerDX at h
  rw [horth, zero_add, inner_expand] at h
  have hX : ∀ j, Xc 0 p j = 0 := by
    intro j; fin_cases j <;> simp [Xc, hp]
  have c0 : ∀ v, covDeriv g (Xc 0) p v 0 = D p v := fun v => by
    rw [cov_of_zero g _ p v hX, (fderiv_Xc 0 p v).1]; rfl
  have c1 : ∀ v, covDeriv g (Xc 0) p v 1 = 0 := fun v => by
    rw [cov_of_zero g _ p v hX, (fderiv_Xc 0 p v).2]
  rw [c0, c0, c1, c1] at h
  have hpos : 0 < g p 0 0 := by
    have := hg.2.2 p (Pi.single 0 1) (by
      intro h0; have := congrFun h0 0; simp at this)
    rw [inner_expand] at this
    simpa using this
  have : g p 0 0 * (D p (V 0 p) * D p (V 1 p)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left hpos.ne'

theorem key2 (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hV : IsGlobalOrthonormalFrame (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) V)
    (hM : MapsFrameToSasakianOrth (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Xc 1) V)
    (p : Fin 2 → ℝ) : D p (V 0 p) * D p (V 1 p) = 0 := by
  have h := hM p 0 1 (by decide)
  have horth := hV.2 p 0 1
  rw [if_neg (by decide)] at horth
  unfold sasakianInnerDX at h
  rw [horth, zero_add, inner_expand] at h
  have c0 : ∀ v, covDeriv (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Xc 1) p v 0 = D p v := fun v => by
    rw [cov_one, (fderiv_Xc 1 p v).1]; rfl
  have c1 : ∀ v, covDeriv (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Xc 1) p v 1 = 0 := fun v => by
    rw [cov_one, (fderiv_Xc 1 p v).2]
  rw [c0, c0, c1, c1] at h
  simp only [Matrix.one_apply_eq, mul_zero, zero_mul, add_zero, one_mul] at h
  linear_combination h

end OMA.Aux383826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383826.main) := by
  intro h
  rcases h with h1 | h2
  · obtain ⟨g, hg, V, hV, hM⟩ := h1 (OMA.Aux383826.Xc 0) (OMA.Aux383826.Xc_contDiff 0)
    exact OMA.Aux383826.lines V (fun a => (hV.1 a).continuous) (OMA.Aux383826.frame_ne g V hV)
      (OMA.Aux383826.key1 g hg V hV hM)
  · obtain ⟨V, hV, hM⟩ := h2 (OMA.Aux383826.Xc 1) (OMA.Aux383826.Xc_contDiff 1) (fun p hp => by
      have := congrFun hp 1
      simp [OMA.Aux383826.Xc] at this)
    exact OMA.Aux383826.lines V (fun a => (hV.1 a).continuous) (OMA.Aux383826.frame_ne _ V hV)
      (fun p _ => OMA.Aux383826.key2 V hV hM p)
