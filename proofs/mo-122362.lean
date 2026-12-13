import OMAStatements.S_mo_122362

open OMA.S_mo_122362 Filter Topology

namespace OMA.Mo122362

variable {n : ℕ}

lemma ratios (a v : V n) (ha : ∃ i, a i ≠ 0) : Parallel a v ↔ ∃ c : ℝ, v = c • a := by
  obtain ⟨j,hj⟩ := ha
  constructor
  · intro hp
    refine ⟨v j / a j, ?_⟩
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    exact (eq_div_iff hj).mpr (hp i j)
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma quotients (a v : V n) (ha : ∀ i, a i ≠ 0) :
    Parallel a v ↔ ∀ i j, v i / a i = v j / a j :=
  ⟨fun h i j => (div_eq_div_iff (ha i) (ha j)).mpr (h i j),
    fun h i j => (div_eq_div_iff (ha i) (ha j)).mp (h i j)⟩

lemma primitive {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, b s) (b t) t :=
  intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
    (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt

lemma formula (Y : Type) (a : V n → V n) (φ : ℝ → Y → V n) (hc : Family a φ)
    (f u : V n → ℝ) (g : Y → ℝ) (hf : Continuous f) (hu : Differentiable ℝ u) :
    Cauchy a φ f u g ↔ ∀ t y, u (φ t y) = g y + ∫ s in (0 : ℝ)..t, f (φ s y) := by
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => u (φ s y))
      (fderiv ℝ u (φ t y) (a (φ t y))) t :=
    (hu (φ t y)).hasFDerivAt.comp_hasDerivAt t (hc.2 t y)
  have hcont (y : Y) : Continuous (fun s => f (φ s y)) :=
    hf.comp (show Continuous (fun s => φ s y) from
      continuous_iff_continuousAt.mpr fun t => (hc.2 t y).continuousAt)
  constructor
  · rintro ⟨he, hg⟩ t y
    have hd' (s : ℝ) : HasDerivAt (fun r => u (φ r y)) (f (φ s y)) s := by
      rw [← he]
      exact hd s y
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd' s) ((hcont y).intervalIntegrable 0 t)
    rw [hi, hg]
    ring
  · intro h
    refine ⟨?_, fun y => by simpa using h 0 y⟩
    intro x
    obtain ⟨t,y,rfl⟩ := hc.1 x
    have he := (primitive (hcont y) t).const_add (g y)
    exact (hd t y).unique (he.congr_of_eventuallyEq (Eventually.of_forall fun s => h s y))

lemma first_integrals (Y : Type) (a : V n → V n) (φ : ℝ → Y → V n) (hc : Family a φ)
    (u : V n → ℝ) (hu : Differentiable ℝ u) :
    (∀ x, fderiv ℝ u x (a x) = 0) ↔ ∃ g : Y → ℝ, ∀ t y, u (φ t y) = g y := by
  have he (g : Y → ℝ) := formula Y a φ hc (fun _ => 0) u g continuous_const hu
  constructor
  · intro h
    refine ⟨fun y => u (φ 0 y), ?_⟩
    simpa using (he (fun y => u (φ 0 y))).mp ⟨h, fun _ => rfl⟩
  · rintro ⟨g, hg⟩
    exact ((he g).mpr (by simpa using hg)).1

lemma initial_data (m : ℕ) (a : V n → V n) (φ : ℝ → V m → V n) (label : V n → V m)
    (hc : Family a φ) (hl : Differentiable ℝ label) (ht : ∀ t y, label (φ t y) = y)
    (g : V m → ℝ) (hg : Differentiable ℝ g) :
    ∃! u : V n → ℝ, Differentiable ℝ u ∧ Cauchy a φ (fun _ => 0) u g := by
  refine ⟨g ∘ label, ⟨hg.comp hl, ?_⟩, ?_⟩
  · apply (formula _ _ _ hc _ _ _ continuous_const (hg.comp hl)).mpr
    intro t y
    simp [ht]
  · rintro u ⟨hu, he⟩
    have hf := (formula _ _ _ hc _ _ _ continuous_const hu).mp he
    funext x
    obtain ⟨t, y, rfl⟩ := hc.1 x
    simpa [ht] using hf t y

lemma arc (u f : V n → ℝ) (a : V n → V n) (γ : ℝ → V n) (l r : ℝ)
    (hu : ∀ t ∈ Set.uIcc l r, DifferentiableAt ℝ u (γ t))
    (hg : ∀ t ∈ Set.uIcc l r, HasDerivAt γ (a (γ t)) t)
    (he : ∀ t ∈ Set.uIcc l r, fderiv ℝ u (γ t) (a (γ t)) = f (γ t))
    (hi : IntervalIntegrable (fun t => f (γ t)) MeasureTheory.volume l r) :
    u (γ r) = u (γ l) + ∫ t in l..r, f (γ t) := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc l r) : HasDerivAt (fun t => u (γ t)) (f (γ t)) t := by
    rw [← he t ht]
    exact (hu t ht).hasFDerivAt.comp_hasDerivAt t (hg t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

lemma free_data (u : ℝ → ℝ → ℝ) :
    (∀ t y, HasDerivAt (fun s => u s y) 0 t) ↔ ∃ g : ℝ → ℝ, ∀ t y, u t y = g y := by
  constructor
  · intro h
    refine ⟨u 0, fun t y => ?_⟩
    exact is_const_of_deriv_eq_zero (fun s => (h s y).differentiableAt)
      (fun s => (h s y).deriv) t 0
  · rintro ⟨g,hg⟩ t y
    exact (hasDerivAt_const t (g y)).congr_of_eventuallyEq (Eventually.of_forall fun s => hg s y)

lemma affine_jet (y z p : ℝ) : ∃! ab : ℝ × ℝ, ab.1*y + ab.2 = z ∧
    HasDerivAt (fun s => ab.1*s + ab.2) p y := by
  have hd (a b : ℝ) : HasDerivAt (fun s => a*s + b) a y := by
    simpa using ((hasDerivAt_id' y).const_mul a).add_const b
  refine ⟨(p,z-p*y), ⟨by dsimp; ring, hd _ _⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨h₁,h₂⟩
  have h := (hd a b).unique h₂
  dsimp at h₁
  exact Prod.ext h (by dsimp; rw [← h]; linarith)

lemma nonlinear_data : ¬ ∃ a b : ℝ, ∀ y : ℝ, y^2 = a*y + b := by
  rintro ⟨a,b,h⟩
  linarith [h 0, h 1, h (-1)]

lemma companion (u : V n → ℝ) (F : V n × ℝ → ℝ) (x : V n) (p : D n)
    (L : (V n × ℝ) →L[ℝ] ℝ) (hu : HasFDerivAt u p x) (hF : HasFDerivAt F L (x,u x))
    (hz : L (0,1) ≠ 0) (he : ∀ᶠ y in 𝓝 x, F (y,u y) = 0) (a : V n) (b : ℝ) :
    L (a,b) = 0 ↔ p a = b := by
  have hG := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hu
  have hc := hF.comp x hG
  have hconst : HasFDerivAt (fun y => F (y, u y)) (0 : V n →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
  have ht : L (a,p a) = 0 := by
    exact DFunLike.congr_fun (hc.unique hconst) a
  have hpair : (a,b) = (a,p a) + (b-p a) • ((0,1) : V n × ℝ) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, smul_eq_mul, ht, zero_add, mul_eq_zero]
  exact ⟨fun h => (sub_eq_zero.mp (h.resolve_right hz)).symm,
    fun h => Or.inl (sub_eq_zero.mpr h.symm)⟩

lemma charpit (u : V n → ℝ) (p : V n → D n) (F : V n × ℝ × D n → ℝ)
    (x : V n) (H : V n →L[ℝ] D n) (L : (V n × ℝ × D n) →L[ℝ] ℝ)
    (A : D n) (B : ℝ) (C : V n) (hu : HasFDerivAt u (p x) x) (hp : HasFDerivAt p H x)
    (hs : ∀ v w, H v w = H w v) (hF : HasFDerivAt F L (x,u x,p x))
    (hl : Components L A B C) (he : ∀ᶠ y in 𝓝 x, F (y,u y,p y) = 0)
    (γ : ℝ → V n) (t : ℝ) (ht : γ t = x) (hg : HasDerivAt γ C t) :
    HasDerivAt (u ∘ γ) (p x C) t ∧ HasDerivAt (p ∘ γ) (-A - B • p x) t := by
  have hG := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hu.prodMk hp)
  have hc := hF.comp x hG
  have hconst : HasFDerivAt (fun y => F (y, u y, p y)) (0 : V n →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
  have hj : H C = -A - B • p x := by
    ext v
    have hv : L (v, p x v, H v) = 0 := DFunLike.congr_fun (hc.unique hconst) v
    rw [hl, hs v C] at hv
    simp only [sub_apply, neg_apply,
      smul_apply, smul_eq_mul]
    linarith
  refine ⟨hu.comp_hasDerivAt_of_eq t hg ht.symm, ?_⟩
  rw [← hj]
  exact hp.comp_hasDerivAt_of_eq t hg ht.symm

lemma propagate (B e : ℝ → ℝ) (hb : Continuous B)
    (he : ∀ t, HasDerivAt e (-B t * e t) t) (h₀ : e 0 = 0) (t : ℝ) : e t = 0 := by
  let w : ℝ → ℝ := fun s => Real.exp (∫ x in (0 : ℝ)..s, B x)
  have hw (s : ℝ) : HasDerivAt w (w s * B s) s := (primitive hb s).exp
  have h (s : ℝ) : HasDerivAt (w * e) 0 s := by
    have hh := (hw s).mul (he s)
    rwa [show w s * B s * e s + w s * (-B s * e s) = 0 by ring] at hh
  have hv := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  rw [Pi.mul_apply, Pi.mul_apply, h₀, mul_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Real.exp_ne_zero _)

lemma compatibility (P A η : ℝ → D n) (B ζ : ℝ → ℝ) (C ξ W : ℝ → V n)
    (hb : Continuous B) (hp : ∀ t, HasDerivAt P (-A t - B t • P t) t)
    (hx : ∀ t, HasDerivAt ξ (W t) t) (hz : ∀ t, HasDerivAt ζ (η t (C t) + P t (W t)) t)
    (hf : ∀ t, A t (ξ t) + B t * ζ t + η t (C t) = 0)
    (h₀ : ζ 0 = P 0 (ξ 0)) (t : ℝ) : ζ t = P t (ξ t) := by
  let e := fun s => ζ s - P s (ξ s)
  have hd (s : ℝ) : HasDerivAt e (-B s * e s) s := by
    have h := (hz s).sub ((hp s).clm_apply (hx s))
    have he : η s (C s) + P s (W s) -
        ((-A s - B s • P s) (ξ s) + P s (W s)) = -B s * e s := by
      simp only [e, sub_apply, neg_apply,
        smul_apply, smul_eq_mul]
      linarith [hf s]
    rw [he] at h
    exact h
  exact sub_eq_zero.mp (propagate B e hb hd (sub_eq_zero.mpr h₀) t)

lemma projection (F : V n × ℝ × D n → ℝ) (X : V n → V n) (Z u : V n → ℝ)
    (y : V n) (T : V n →L[ℝ] V n) (Q p : D n) (hX : HasFDerivAt X T y)
    (ht : Function.Surjective T) (hZ : HasFDerivAt Z Q y) (hQ : ∀ v, Q v = p (T v))
    (he : ∀ᶠ w in 𝓝 y, u (X w) = Z w) (hu : DifferentiableAt ℝ u (X y))
    (hf : F (X y,Z y,p) = 0) : F (X y,u (X y),fderiv ℝ u (X y)) = 0 := by
  have hz : HasFDerivAt (u ∘ X) Q y := hZ.congr_of_eventuallyEq he
  have hD := (hu.hasFDerivAt.comp y hX).unique hz
  have hp : fderiv ℝ u (X y) = p := by
    ext v
    obtain ⟨w, rfl⟩ := ht v
    exact (DFunLike.congr_fun hD w).trans (hQ w)
  rw [he.self_of_nhds, hp]
  exact hf

end OMA.Mo122362

open OMA.Mo122362

theorem OMA.solution : type_of% @OMA.S_mo_122362.main := by
  intro n
  exact ⟨ratios, quotients, fun _ _ t _ _ hg ht => hg.scomp t ht,
    arc, free_data, affine_jet, nonlinear_data, formula, first_integrals,
    initial_data, companion, charpit, compatibility, projection⟩
