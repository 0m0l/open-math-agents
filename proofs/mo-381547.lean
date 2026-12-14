import OMAStatements.S_mo_381547

namespace OMA.S_mo_381547

open scoped ENNReal

noncomputable section

variable {F B : Type*} [MetricSpace F] [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [NormedSpace ℝ B] in
private theorem dist_square (x y : Total F B) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have hp : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [WithLp.prod_dist_eq_add (by rw [hp]; norm_num), hp, ← Real.sqrt_eq_rpow]
  norm_cast
  exact Real.sq_sqrt (by positivity)

private def boundedDifference (x y : Total F B) : Prop :=
  ∃ K : ℝ, ∀ z : Total F B, dist x z ^ 2 - dist y z ^ 2 ≤ K

private theorem boundedDifference_iff (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (x y : Total F B) : boundedDifference x y ↔ x.snd = y.snd := by
  constructor
  · rintro ⟨K, hK⟩
    by_contra hne
    let b := y.snd - x.snd
    have hb : 0 < ‖b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hne he.symm))
    let t : ℝ := (|K| + 1) / ‖b‖ ^ 2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have htprod : t * ‖b‖ ^ 2 = |K| + 1 := by
      dsimp [t]
      exact div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')
    let z : Total F B := WithLp.toLp 2 (y.fst, y.snd + t • b)
    have hx : dist x.snd z.snd = (t + 1) * ‖b‖ := by
      change dist x.snd (y.snd + t • b) = _
      rw [dist_eq_norm, show x.snd - (y.snd + t • b) = (-(t + 1)) • b by dsimp [b]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    have hy : dist y.snd z.snd = t * ‖b‖ := by
      change dist y.snd (y.snd + t • b) = _
      rw [dist_eq_norm, show y.snd - (y.snd + t • b) = (-t) • b by module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
    have hk := hK z
    rw [dist_square, dist_square, hx, hy] at hk
    change dist x.fst y.fst ^ 2 + ((t + 1) * ‖b‖) ^ 2 -
      (dist y.fst y.fst ^ 2 + (t * ‖b‖) ^ 2) ≤ K at hk
    rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hk
    nlinarith [le_abs_self K, sq_nonneg (dist x.fst y.fst), sq_nonneg ‖b‖]
  · intro h
    refine ⟨M ^ 2, fun z => ?_⟩
    rw [dist_square, dist_square, h]
    have hz := hM x.fst z.fst
    have hsq := pow_le_pow_left₀ dist_nonneg hz 2
    linarith [sq_nonneg (dist y.fst z.fst)]

private theorem snd_eq_of_snd_eq (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (e : Total F B ≃ᵢ Total F B) {x y : Total F B} (h : x.snd = y.snd) :
    (e x).snd = (e y).snd := by
  obtain ⟨K, hK⟩ := (boundedDifference_iff M hM x y).mpr h
  apply (boundedDifference_iff M hM _ _).mp
  refine ⟨K, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := e.surjective z
  simpa only [e.dist_eq] using hK w

private def baseFun (e : Total F B ≃ᵢ Total F B) (f₀ : F) (b : B) : B :=
  (e (WithLp.toLp 2 (f₀, b))).snd

private theorem snd_eq_baseFun (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (e : Total F B ≃ᵢ Total F B) (f₀ : F) (x : Total F B) :
    (e x).snd = baseFun e f₀ x.snd :=
  snd_eq_of_snd_eq M hM e (show x.snd = (WithLp.toLp 2 (f₀, x.snd)).snd from rfl)

private theorem baseFun_inverse (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (e : Total F B ≃ᵢ Total F B) (f₀ : F) (b : B) :
    baseFun e.symm f₀ (baseFun e f₀ b) = b := by
  let x : Total F B := WithLp.toLp 2 (f₀, b)
  have h := snd_eq_baseFun M hM e.symm f₀ (e x)
  rw [e.symm_apply_apply] at h
  exact h.symm

omit [NormedSpace ℝ B] in
private theorem baseFun_nonexpanding (e : Total F B ≃ᵢ Total F B) (f₀ : F) (b c : B) :
    dist (baseFun e f₀ b) (baseFun e f₀ c) ≤ dist b c := by
  let x : Total F B := WithLp.toLp 2 (f₀, b)
  let y : Total F B := WithLp.toLp 2 (f₀, c)
  have h := e.dist_eq x y
  have hsq := congrArg (fun r : ℝ => r ^ 2) h
  simp only [dist_square] at hsq
  change dist (e x).fst (e y).fst ^ 2 + dist (baseFun e f₀ b) (baseFun e f₀ c) ^ 2 =
      dist f₀ f₀ ^ 2 + dist b c ^ 2 at hsq
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hsq
  nlinarith [dist_nonneg (x := baseFun e f₀ b) (y := baseFun e f₀ c),
    dist_nonneg (x := b) (y := c), sq_nonneg (dist (e x).fst (e y).fst)]

private theorem baseFun_isometry (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (e : Total F B ≃ᵢ Total F B) (f₀ : F) : Isometry (baseFun e f₀) := by
  apply Isometry.of_dist_eq
  intro b c
  apply le_antisymm (baseFun_nonexpanding e f₀ b c)
  have h := baseFun_nonexpanding e.symm f₀ (baseFun e f₀ b) (baseFun e f₀ c)
  simpa only [baseFun_inverse M hM e f₀] using h

private theorem fst_dist (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M)
    (e : Total F B ≃ᵢ Total F B) (f₀ : F) (x y : Total F B) :
    dist (e x).fst (e y).fst = dist x.fst y.fst := by
  have h := congrArg (fun r : ℝ => r ^ 2) (e.dist_eq x y)
  simp only [dist_square, snd_eq_baseFun M hM e f₀,
    (baseFun_isometry M hM e f₀).dist_eq] at h
  nlinarith [dist_nonneg (x := (e x).fst) (y := (e y).fst),
    dist_nonneg (x := x.fst) (y := y.fst)]

private theorem decomposition (M : ℝ) (hM : ∀ u v : F, dist u v ≤ M) (f₀ : F)
    (e : Total F B ≃ᵢ Total F B) :
    ∃! p : (F ≃ᵢ F) × (B ≃ᵢ B),
      ∀ x : Total F B, e x = WithLp.toLp 2 (p.1 x.fst, p.2 x.snd) := by
  let a : F → F := fun f => (e (WithLp.toLp 2 (f, 0))).fst
  have ha : Isometry a := Isometry.of_dist_eq fun f g =>
    fst_dist M hM e f₀ (WithLp.toLp 2 (f, 0)) (WithLp.toLp 2 (g, 0))
  have ha_apply (x : Total F B) : (e x).fst = a x.fst := by
    apply eq_of_dist_eq_zero
    exact (fst_dist M hM e f₀ x (WithLp.toLp 2 (x.fst, 0))).trans (dist_self _)
  have ha_surjective : Function.Surjective a := by
    intro f
    obtain ⟨x, hx⟩ := e.surjective (WithLp.toLp 2 (f, 0))
    refine ⟨x.fst, (ha_apply x).symm.trans ?_⟩
    exact congrArg WithLp.fst hx
  let A : F ≃ᵢ F := ⟨Equiv.ofBijective a ⟨ha.injective, ha_surjective⟩, ha⟩
  let G : B ≃ᵢ B :=
    ⟨⟨baseFun e f₀, baseFun e.symm f₀, baseFun_inverse M hM e f₀,
      baseFun_inverse M hM e.symm f₀⟩, baseFun_isometry M hM e f₀⟩
  refine ⟨(A, G), fun x => ?_, ?_⟩
  · apply (WithLp.equiv 2 (F × B)).injective
    exact Prod.ext (ha_apply x) (snd_eq_baseFun M hM e f₀ x)
  · rintro ⟨A', G'⟩ h
    apply Prod.ext
    · apply DFunLike.ext
      intro f
      exact (congrArg WithLp.fst (h (WithLp.toLp 2 (f, 0)))).symm
    · apply DFunLike.ext
      intro b
      exact (congrArg WithLp.snd (h (WithLp.toLp 2 (f₀, b)))).symm

omit [NormedSpace ℝ B] in
private def pairEquiv (p : (F ≃ᵢ F) × (B ≃ᵢ B)) : Total F B ≃ᵢ Total F B where
  toEquiv := ((WithLp.equiv 2 (F × B)).trans (p.1.toEquiv.prodCongr p.2.toEquiv)).trans
    (WithLp.equiv 2 (F × B)).symm
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    let x' : Total F B := WithLp.toLp 2 (p.1 x.fst, p.2 x.snd)
    let y' : Total F B := WithLp.toLp 2 (p.1 y.fst, p.2 y.snd)
    change dist x' y' = dist x y
    have hsq : dist x' y' ^ 2 = dist x y ^ 2 := by
      rw [dist_square, dist_square]
      change dist (p.1 x.fst) (p.1 y.fst) ^ 2 + dist (p.2 x.snd) (p.2 y.snd) ^ 2 =
        dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2
      rw [p.1.dist_eq, p.2.dist_eq]
    nlinarith [dist_nonneg (x := x') (y := y'), dist_nonneg (x := x) (y := y)]

omit [NormedSpace ℝ B] in
private def pairHom : ((F ≃ᵢ F) × (B ≃ᵢ B)) →* (Total F B ≃ᵢ Total F B) where
  toFun := pairEquiv
  map_one' := by
    apply DFunLike.ext
    intro x
    rfl
  map_mul' p q := by
    apply DFunLike.ext
    intro x
    rfl


end

end OMA.S_mo_381547

open OMA.S_mo_381547

theorem OMA.solution : type_of% @OMA.S_mo_381547.main := by
  intro F B _ _ _
  rintro ⟨M, hM⟩ ⟨f₀⟩
  have hinj : Function.Injective (pairHom (F := F) (B := B)) := by
    intro p q h
    obtain ⟨r, _, hr⟩ := decomposition M hM f₀ (pairHom p)
    have hp : p = r := hr p fun x => rfl
    have hq : q = r := hr q fun x => by rw [h]; rfl
    exact hp.trans hq.symm
  have hsurj : Function.Surjective (pairHom (F := F) (B := B)) := by
    intro e
    obtain ⟨p, hp, _⟩ := decomposition M hM f₀ e
    exact ⟨p, DFunLike.ext _ _ (fun x => (hp x).symm)⟩
  exact ⟨MulEquiv.ofBijective pairHom ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

