import OMAStatements.S_mo_403357

/- Crux (Zettl's representation theorem, in its square-operator form).
For every universe u, every complex Banach space X : Type u, and every
t : X → X → X → X satisfying IsTernaryCStarProduct t, there exist a unital
complex C*-algebra A : Type u and complex linear isometries s : X →ₗᵢ[ℂ] X
and i : X →ₗᵢ[ℂ] A such that
  (∀ x : X, s (s x) = x) and
  (∀ a b c : X, s (t a b c) = t (s a) b c ∧
    s (t a b c) = t a (s b) c ∧ s (t a b c) = t a b (s c)) and
  (∀ a b c : X, i (s (t a b c)) = i a * star (i b) * i c).
The representation uses a corner of the multiplier algebra of a Hilbert C*-module.
-/

open OMA.S_mo_403357

namespace OMA.MO403357

universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private noncomputable def boundedDual (f : Y → ℂ)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℂ) x, f (r • x) = r • f x)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B * ‖x‖) : StrongDual ℂ Y :=
  ({ toFun := f, map_add' := ha, map_smul' := hs } : Y →ₗ[ℂ] ℂ).mkContinuous B hb

private theorem norm_boundedDual (f : Y → ℂ) (ha hs) (B : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ B * ‖x‖) (hB : 0 ≤ B) :
    ‖boundedDual f ha hs B hb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB hb

variable {t : X → X → X → X} (h : IsTernaryCStarProduct t)

private noncomputable def arensThird (f : StrongDual ℂ X) (a b : X) :
    StrongDual ℂ X :=
  boundedDual (fun c => f (t a b c))
    (fun c d => by rw [h.add_third, map_add])
    (fun r c => by rw [h.smul_third, map_smul])
    (‖f‖ * ‖a‖ * ‖b‖) fun c => by
      calc
        ‖f (t a b c)‖ ≤ ‖f‖ * ‖t a b c‖ := f.le_opNorm _
        _ ≤ ‖f‖ * (‖a‖ * ‖b‖ * ‖c‖) :=
          mul_le_mul_of_nonneg_left (h.norm_bound a b c) (norm_nonneg f)
        _ = _ := by ring

private theorem arensThird_apply (f : StrongDual ℂ X) (a b c : X) :
    arensThird h f a b c = f (t a b c) := rfl

private theorem norm_arensThird (f : StrongDual ℂ X) (a b : X) :
    ‖arensThird h f a b‖ ≤ ‖f‖ * ‖a‖ * ‖b‖ :=
  norm_boundedDual _ _ _ _ _ (by positivity)

private noncomputable def arensMiddle (c : Bidual X) (f : StrongDual ℂ X)
    (a : X) : StrongDual ℂ X :=
  boundedDual (fun b => star (c (arensThird h f a b)))
    (fun b d => by
      have e : arensThird h f a (b + d) = arensThird h f a b + arensThird h f a d := by
        ext z
        simp [arensThird_apply, h.add_middle]
      rw [e, map_add, star_add])
    (fun r b => by
      have e : arensThird h f a (r • b) = star r • arensThird h f a b := by
        ext z
        simp [arensThird_apply, h.smul_middle]
      rw [e, map_smul, star_smul, star_star])
    (‖c‖ * ‖f‖ * ‖a‖) fun b => by
      rw [norm_star]
      calc
        ‖c (arensThird h f a b)‖ ≤ ‖c‖ * ‖arensThird h f a b‖ := c.le_opNorm _
        _ ≤ ‖c‖ * (‖f‖ * ‖a‖ * ‖b‖) :=
          mul_le_mul_of_nonneg_left (norm_arensThird h f a b) (norm_nonneg c)
        _ = _ := by ring

private theorem arensMiddle_apply (c : Bidual X) (f : StrongDual ℂ X)
    (a b : X) : arensMiddle h c f a b = star (c (arensThird h f a b)) := rfl

private theorem norm_arensMiddle (c : Bidual X) (f : StrongDual ℂ X) (a : X) :
    ‖arensMiddle h c f a‖ ≤ ‖c‖ * ‖f‖ * ‖a‖ :=
  norm_boundedDual _ _ _ _ _ (by positivity)

private noncomputable def arensFirst (b c : Bidual X) (f : StrongDual ℂ X) :
    StrongDual ℂ X :=
  boundedDual (fun a => star (b (arensMiddle h c f a)))
    (fun a d => by
      have e : arensMiddle h c f (a + d) = arensMiddle h c f a + arensMiddle h c f d := by
        ext y
        simp only [arensMiddle_apply, ContinuousLinearMap.add_apply, ← star_add, ← map_add]
        apply congrArg star
        apply congrArg c
        ext z
        simp [arensThird_apply, h.add_first]
      rw [e, map_add, star_add])
    (fun r a => by
      have e : arensMiddle h c f (r • a) = star r • arensMiddle h c f a := by
        ext y
        simp only [arensMiddle_apply, ContinuousLinearMap.smul_apply, ← star_smul, star_star,
          ← map_smul]
        apply congrArg star
        apply congrArg c
        ext z
        simp [arensThird_apply, h.smul_first]
      rw [e, map_smul, star_smul, star_star])
    (‖b‖ * ‖c‖ * ‖f‖) fun a => by
      rw [norm_star]
      calc
        ‖b (arensMiddle h c f a)‖ ≤ ‖b‖ * ‖arensMiddle h c f a‖ := b.le_opNorm _
        _ ≤ ‖b‖ * (‖c‖ * ‖f‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left (norm_arensMiddle h c f a) (norm_nonneg b)
        _ = _ := by ring

private theorem arensFirst_apply (b c : Bidual X) (f : StrongDual ℂ X) (a : X) :
    arensFirst h b c f a = star (b (arensMiddle h c f a)) := rfl

private theorem norm_arensFirst (b c : Bidual X) (f : StrongDual ℂ X) :
    ‖arensFirst h b c f‖ ≤ ‖b‖ * ‖c‖ * ‖f‖ :=
  norm_boundedDual _ _ _ _ _ (by positivity)

private noncomputable def arens (a b c : Bidual X) : Bidual X :=
  boundedDual (fun f => a (arensFirst h b c f))
    (fun f g => by
      have e : arensFirst h b c (f + g) = arensFirst h b c f + arensFirst h b c g := by
        ext x
        simp only [arensFirst_apply, ContinuousLinearMap.add_apply, ← star_add, ← map_add]
        apply congrArg star
        apply congrArg b
        ext y
        simp only [arensMiddle_apply, ContinuousLinearMap.add_apply, ← star_add, ← map_add]
        apply congrArg star
        apply congrArg c
        ext z
        simp [arensThird_apply]
      rw [e, map_add])
    (fun r f => by
      have e : arensFirst h b c (r • f) = r • arensFirst h b c f := by
        ext x
        apply (star_injective : Function.Injective (star : ℂ → ℂ))
        simp only [arensFirst_apply, ContinuousLinearMap.smul_apply, star_smul, star_star,
          ← map_smul]
        apply congrArg b
        ext y
        simp only [arensMiddle_apply, ContinuousLinearMap.smul_apply, ← star_smul, star_star,
          ← map_smul]
        apply congrArg star
        apply congrArg c
        ext z
        simp [arensThird_apply]
      rw [e, map_smul])
    (‖a‖ * ‖b‖ * ‖c‖) fun f => by
      calc
        ‖a (arensFirst h b c f)‖ ≤ ‖a‖ * ‖arensFirst h b c f‖ := a.le_opNorm _
        _ ≤ ‖a‖ * (‖b‖ * ‖c‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_arensFirst h b c f) (norm_nonneg a)
        _ = _ := by ring

private theorem arens_apply (a b c : Bidual X) (f : StrongDual ℂ X) :
    arens h a b c f = a (arensFirst h b c f) := rfl

private theorem norm_arens (a b c : Bidual X) :
    ‖arens h a b c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  norm_boundedDual _ _ _ _ _ (by positivity)

private theorem arens_inclusion (a b c : X) :
    let j := NormedSpace.inclusionInDoubleDual ℂ X
    arens h (j a) (j b) (j c) = j (t a b c) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [arens_apply, arensFirst_apply, arensMiddle_apply, arensThird_apply,
    NormedSpace.dual_def, star_star]

private theorem arens_assoc_third (a b c d e : Bidual X) :
    arens h (arens h a b c) d e = arens h a b (arens h c d e) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [arens_apply]
  apply congrArg a
  apply ContinuousLinearMap.ext
  intro x
  simp only [arensFirst_apply]
  apply congrArg star
  apply congrArg b
  apply ContinuousLinearMap.ext
  intro y
  simp only [arensMiddle_apply, arens_apply]
  apply congrArg star
  apply congrArg c
  apply ContinuousLinearMap.ext
  intro z
  simp only [arensThird_apply, arensFirst_apply]
  apply congrArg star
  apply congrArg d
  apply ContinuousLinearMap.ext
  intro w
  simp only [arensMiddle_apply]
  apply congrArg star
  apply congrArg e
  apply ContinuousLinearMap.ext
  intro v
  simp only [arensThird_apply, h.assoc_third]


private theorem arens_isTernary
    (hm : ∀ a b c d e, arens h (arens h a b c) d e = arens h a (arens h d c b) e)
    (hc : ∀ a, ‖arens h a a a‖ = ‖a‖ ^ 3) :
    IsTernaryCStarProduct (arens h) where
  add_first a d b c := by
    ext f
    simp [arens_apply]
  smul_first r a b c := by
    ext f
    simp [arens_apply]
  add_middle a b d c := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [arens_apply, ContinuousLinearMap.add_apply, ← map_add]
    apply congrArg a
    ext x
    simp [arensFirst_apply]
  smul_middle r a b c := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [arens_apply, ContinuousLinearMap.smul_apply, ← map_smul]
    apply congrArg a
    ext x
    simp [arensFirst_apply, star_smul]
  add_third a b c d := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [arens_apply, ContinuousLinearMap.add_apply, ← map_add]
    apply congrArg a
    ext x
    simp only [arensFirst_apply, ContinuousLinearMap.add_apply, ← star_add, ← map_add]
    apply congrArg star
    apply congrArg b
    ext y
    simp [arensMiddle_apply]
  smul_third r a b c := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [arens_apply, ContinuousLinearMap.smul_apply, ← map_smul]
    apply congrArg a
    ext x
    apply (star_injective : Function.Injective (star : ℂ → ℂ))
    simp only [arensFirst_apply, ContinuousLinearMap.smul_apply, star_smul, star_star,
      ← map_smul]
    apply congrArg b
    ext y
    simp [arensMiddle_apply, star_smul]
  assoc_middle := hm
  assoc_third := arens_assoc_third h
  norm_cube := hc
  norm_bound := norm_arens h

private noncomputable def dualPullback (i : X →L[ℂ] Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X :=
  (ContinuousLinearMap.compL ℂ X Y ℂ).flip i

private theorem dualPullback_apply (i : X →L[ℂ] Y) (f : StrongDual ℂ Y) (x : X) :
    dualPullback i f x = f (i x) := rfl

private noncomputable def bidualMap (i : X →L[ℂ] Y) : Bidual X →L[ℂ] Bidual Y :=
  dualPullback (dualPullback i)

private theorem bidualMap_apply (i : X →L[ℂ] Y) (F : Bidual X) (f : StrongDual ℂ Y) :
    bidualMap i F f = F (dualPullback i f) := rfl

private theorem bidualMap_inclusion (i : X →L[ℂ] Y) (x : X) :
    bidualMap i (NormedSpace.inclusionInDoubleDual ℂ X x) =
      NormedSpace.inclusionInDoubleDual ℂ Y (i x) := by
  ext f
  rfl

private theorem dualPullback_norm_le (i : X →ₗᵢ[ℂ] Y) (f : StrongDual ℂ Y) :
    ‖dualPullback i.toContinuousLinearMap f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  rw [dualPullback_apply]
  simpa using f.le_opNorm (i x)

private theorem exists_dualPullback (i : X →ₗᵢ[ℂ] Y) (f : StrongDual ℂ X) :
    ∃ g : StrongDual ℂ Y, dualPullback i.toContinuousLinearMap g = f ∧ ‖g‖ ≤ ‖f‖ := by
  let e := i.equivRange
  let f₀ := f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨g, hgf, hgn⟩ := exists_extension_norm_eq (LinearMap.range i.toLinearMap) f₀
  refine ⟨g, ?_, ?_⟩
  · ext x
    have hh := hgf (e x)
    change g (i x) = f (e.symm (e x)) at hh
    rw [LinearIsometryEquiv.symm_apply_apply] at hh
    exact hh
  · rw [hgn]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    change ‖f (e.symm x)‖ ≤ ‖f‖ * ‖x‖
    simpa using f.le_opNorm (e.symm x)

private theorem norm_bidualMap (i : X →ₗᵢ[ℂ] Y) (F : Bidual X) :
    ‖bidualMap i.toContinuousLinearMap F‖ = ‖F‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
    intro f
    rw [bidualMap_apply]
    exact (F.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (dualPullback_norm_le i f) (norm_nonneg F))
  · apply F.opNorm_le_bound (norm_nonneg (bidualMap i.toContinuousLinearMap F))
    intro f
    obtain ⟨g, hgf, hgn⟩ := exists_dualPullback i f
    have he : F f = bidualMap i.toContinuousLinearMap F g := by rw [bidualMap_apply, hgf]
    rw [he]
    exact ((bidualMap i.toContinuousLinearMap F).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hgn (norm_nonneg _))


private theorem bidualMap_id (F : Bidual X) :
    bidualMap (ContinuousLinearMap.id ℂ X) F = F := by
  apply ContinuousLinearMap.ext
  intro f
  rw [bidualMap_apply]
  congr 1

private theorem bidualMap_involutive (i : X →L[ℂ] X) (hi : Function.Involutive i) :
    Function.Involutive (bidualMap i) := by
  intro F
  apply ContinuousLinearMap.ext
  intro f
  simp only [bidualMap_apply]
  apply congrArg F
  ext x
  simp only [dualPullback_apply]
  exact congrArg f (hi x)

private theorem arens_map {s : Y → Y → Y → Y} (hs : IsTernaryCStarProduct s)
    (i₁ i₂ i₃ j : X →L[ℂ] Y)
    (hi : ∀ a b c, j (t a b c) = s (i₁ a) (i₂ b) (i₃ c))
    (a b c : Bidual X) :
    bidualMap j (arens h a b c) = arens hs (bidualMap i₁ a) (bidualMap i₂ b) (bidualMap i₃ c) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [bidualMap_apply, arens_apply]
  apply congrArg a
  ext x
  simp only [arensFirst_apply, dualPullback_apply, bidualMap_apply]
  apply congrArg star
  apply congrArg b
  ext y
  simp only [arensMiddle_apply, dualPullback_apply, bidualMap_apply]
  apply congrArg star
  apply congrArg c
  ext z
  simp only [arensThird_apply, dualPullback_apply, hi]

private theorem cstar_norm_cube {A : Type v} [CStarAlgebra A] (a : A) :
    ‖a * star a * a‖ = ‖a‖ ^ 3 := by
  apply le_antisymm
  · calc
      ‖a * star a * a‖ ≤ ‖a * star a‖ * ‖a‖ := norm_mul_le _ _
      _ ≤ (‖a‖ * ‖star a‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖a‖ ^ 3 := by rw [norm_star]; ring
  · by_cases ha : a = 0
    · simp [ha]
    have hp := norm_pos_iff.mpr ha
    apply le_of_mul_le_mul_left _ hp
    calc
      ‖a‖ * ‖a‖ ^ 3 = (‖star a * a‖ * ‖star a * a‖) := by
        rw [CStarRing.norm_star_mul_self]
        ring
      _ = ‖(star a * a) * (star a * a)‖ := by
        simpa only [pow_two] using (IsSelfAdjoint.star_mul_self a).norm_mul_self.symm
      _ = ‖star a * (a * star a * a)‖ := by simp only [mul_assoc]
      _ ≤ ‖a‖ * ‖a * star a * a‖ := by simpa using norm_mul_le (star a) (a * star a * a)

private theorem cstar_product {A : Type v} [CStarAlgebra A] :
    IsTernaryCStarProduct (fun a b c : A => a * star b * c) where
  add_first a a' b c := by simp [add_mul]
  smul_first r a b c := by simp [smul_mul_assoc]
  add_middle a b b' c := by simp [star_add, mul_add, add_mul]
  smul_middle r a b c := by simp [star_smul, mul_smul_comm, smul_mul_assoc]
  add_third a b c c' := by simp [mul_add]
  smul_third r a b c := by simp [mul_smul_comm]
  assoc_middle a b c d e := by simp [star_mul, mul_assoc]
  assoc_third a b c d e := by simp [mul_assoc]
  norm_cube := cstar_norm_cube
  norm_bound a b c := (norm_mul_le _ _).trans
    (by gcongr; simpa only [norm_star] using norm_mul_le a (star b))

include h in
private theorem twist_product (s : X →ₗᵢ[ℂ] X) (hs : Function.Involutive s)
    (h₁ : ∀ a b c, s (t a b c) = t (s a) b c)
    (h₂ : ∀ a b c, s (t a b c) = t a (s b) c)
    (h₃ : ∀ a b c, s (t a b c) = t a b (s c)) :
    IsTernaryCStarProduct (fun a b c => s (t a b c)) where
  add_first a a' b c := by simp [h.add_first]
  smul_first r a b c := by simp [h.smul_first]
  add_middle a b b' c := by simp [h.add_middle]
  smul_middle r a b c := by simp [h.smul_middle]
  add_third a b c c' := by simp [h.add_third]
  smul_third r a b c := by simp [h.smul_third]
  assoc_middle a b c d e := by simp only [← h₁, ← h₂, hs, h.assoc_middle]
  assoc_third a b c d e := by simp only [← h₁, ← h₃, hs, h.assoc_third]
  norm_cube a := by simp [h.norm_cube]
  norm_bound a b c := by simpa using h.norm_bound a b c

private noncomputable def leftMap (a b : X) : X →L[ℂ] X :=
  ({ toFun := t a b, map_add' := h.add_third a b,
      map_smul' := fun r c => h.smul_third r a b c : X →ₗ[ℂ] X }).mkContinuous
    (‖a‖ * ‖b‖) (h.norm_bound a b)

private theorem leftMap_apply (a b c : X) : leftMap h a b c = t a b c := rfl

private theorem norm_leftMap_le (a b : X) : ‖leftMap h a b‖ ≤ ‖a‖ * ‖b‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) (h.norm_bound a b)

private theorem norm_leftMap_diag (a : X) : ‖leftMap h a a‖ = ‖a‖ * ‖a‖ := by
  apply le_antisymm (norm_leftMap_le h a a)
  by_cases ha : a = 0
  · simp [ha]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ha)
  calc
    ‖a‖ * ‖a‖ * ‖a‖ = ‖leftMap h a a a‖ := by rw [leftMap_apply, h.norm_cube]; ring
    _ ≤ ‖leftMap h a a‖ * ‖a‖ := (leftMap h a a).le_opNorm a

private structure LeftAdjoint (t : X → X → X → X) (p q : X →L[ℂ] X) : Prop where
  outer : ∀ a b c, p (t a b c) = t (p a) b c
  outer_adj : ∀ a b c, q (t a b c) = t (q a) b c
  middle : ∀ a b c, t a (p b) c = t a b (q c)
  middle_adj : ∀ a b c, t a (q b) c = t a b (p c)

private theorem LeftAdjoint.symm {p q : X →L[ℂ] X} (hp : LeftAdjoint t p q) :
    LeftAdjoint t q p :=
  ⟨hp.outer_adj, hp.outer, hp.middle_adj, hp.middle⟩

private theorem leftMap_adjoint (a b : X) : LeftAdjoint t (leftMap h a b) (leftMap h b a) where
  outer x y z := (h.assoc_third a b x y z).symm
  outer_adj x y z := (h.assoc_third b a x y z).symm
  middle x y z := (h.assoc_middle x y b a z).symm.trans (h.assoc_third x y b a z)
  middle_adj x y z := (h.assoc_middle x y a b z).symm.trans (h.assoc_third x y a b z)

include h in
private theorem LeftAdjoint.unique {p q r : X →L[ℂ] X}
    (hp : LeftAdjoint t p q) (hr : LeftAdjoint t p r) : q = r := by
  ext c
  let d := q c - r c
  have he : t d d (q c) = t d d (r c) := (hp.middle d d c).symm.trans (hr.middle d d c)
  have hz : leftMap h d d d = 0 := by
    change leftMap h d d (q c - r c) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have hnorm : ‖d‖ ^ 3 = 0 := by
    calc
      ‖d‖ ^ 3 = ‖leftMap h d d d‖ := (h.norm_cube d).symm
      _ = 0 := hz ▸ norm_zero
  apply sub_eq_zero.mp
  by_contra hd
  exact (pow_pos (norm_pos_iff.mpr hd) 3).ne' hnorm

private theorem LeftAdjoint.mul {p q p' q' : X →L[ℂ] X}
    (hp : LeftAdjoint t p q) (hp' : LeftAdjoint t p' q') :
    LeftAdjoint t (p * p') (q' * q) where
  outer a b c := by
    change p (p' (t a b c)) = t (p (p' a)) b c
    rw [hp'.outer, hp.outer]
  outer_adj a b c := by
    change q' (q (t a b c)) = t (q' (q a)) b c
    rw [hp.outer_adj, hp'.outer_adj]
  middle a b c := by
    change t a (p (p' b)) c = t a b (q' (q c))
    rw [hp.middle, hp'.middle]
  middle_adj a b c := by
    change t a (q' (q b)) c = t a b (p (p' c))
    rw [hp'.middle_adj, hp.middle_adj]

include h in
private theorem LeftAdjoint.add {p q p' q' : X →L[ℂ] X}
    (hp : LeftAdjoint t p q) (hp' : LeftAdjoint t p' q') :
    LeftAdjoint t (p + p') (q + q') where
  outer a b c := by simp [h.add_first, hp.outer, hp'.outer]
  outer_adj a b c := by simp [h.add_first, hp.outer_adj, hp'.outer_adj]
  middle a b c := by simp [h.add_middle, h.add_third, hp.middle, hp'.middle]
  middle_adj a b c := by simp [h.add_middle, h.add_third, hp.middle_adj, hp'.middle_adj]

include h in
private theorem LeftAdjoint.smul (r : ℂ) {p q : X →L[ℂ] X} (hp : LeftAdjoint t p q) :
    LeftAdjoint t (r • p) (star r • q) where
  outer a b c := by simp [h.smul_first, hp.outer]
  outer_adj a b c := by simp [h.smul_first, hp.outer_adj]
  middle a b c := by simp [h.smul_middle, h.smul_third, hp.middle]
  middle_adj a b c := by simp [h.smul_middle, h.smul_third, hp.middle_adj]

include h in
private theorem LeftAdjoint.norm_sq_le {p q : X →L[ℂ] X} (hp : LeftAdjoint t p q) :
    ‖p‖ * ‖p‖ ≤ ‖q * p‖ := by
  by_cases hz : p = 0
  · simp [hz]
  let r : ℝ := (‖p‖ * ‖q * p‖) ^ ((3 : ℝ)⁻¹)
  have hnr : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ^ (3 : ℕ) = ‖p‖ * ‖q * p‖ := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpr : ‖p‖ ≤ r := by
    apply p.opNorm_le_bound hnr
    intro x
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow, hr, ← h.norm_cube, ← hp.outer, hp.middle]
    calc
      ‖p (t x x (q (p x)))‖ ≤ ‖p‖ * ‖t x x (q (p x))‖ := p.le_opNorm _
      _ ≤ ‖p‖ * (‖x‖ * ‖x‖ * ‖q (p x)‖) :=
        mul_le_mul_of_nonneg_left (h.norm_bound _ _ _) (norm_nonneg p)
      _ ≤ ‖p‖ * (‖x‖ * ‖x‖ * (‖q * p‖ * ‖x‖)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((q * p).le_opNorm x) (by positivity)) (norm_nonneg p)
      _ = ‖p‖ * ‖q * p‖ * ‖x‖ ^ 3 := by ring
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    ‖p‖ * (‖p‖ * ‖p‖) = ‖p‖ ^ 3 := by ring
    _ ≤ r ^ 3 := by gcongr
    _ = ‖p‖ * ‖q * p‖ := hr

include h in
private theorem LeftAdjoint.norm_eq {p q : X →L[ℂ] X} (hp : LeftAdjoint t p q) :
    ‖p‖ = ‖q‖ := by
  have hn {P Q : X →L[ℂ] X} (hP : LeftAdjoint t P Q) : ‖P‖ ≤ ‖Q‖ := by
    by_cases hz : P = 0
    · simp [hz]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    exact (hP.norm_sq_le h).trans (norm_mul_le Q P)
  exact le_antisymm (hn hp) (hn hp.symm)


include h in
private theorem continuous_first (b c : X) : Continuous (fun a => t a b c) := by
  let f : X →ₗ[ℂ] X :=
    { toFun := fun a => t a b c
      map_add' := fun a d => h.add_first a d b c
      map_smul' := fun r a => h.smul_first r a b c }
  have hb (x : X) : ‖f x‖ ≤ (‖b‖ * ‖c‖) * ‖x‖ := by
    change ‖t x b c‖ ≤ _
    rw [← mul_rotate]
    exact h.norm_bound x b c
  exact (f.mkContinuous _ hb).continuous

include h in
private theorem continuous_middle (a c : X) : Continuous (fun b => t a b c) := by
  let f : X →ₛₗ[starRingEnd ℂ] X :=
    { toFun := fun b => t a b c
      map_add' := fun b d => h.add_middle a b d c
      map_smul' := fun r b => h.smul_middle r a b c }
  have hb (x : X) : ‖f x‖ ≤ (‖a‖ * ‖c‖) * ‖x‖ := by
    change ‖t a x c‖ ≤ _
    rw [mul_right_comm]
    exact h.norm_bound a x c
  exact (f.mkContinuous _ hb).continuous

private theorem LeftAdjoint.one : LeftAdjoint t (1 : X →L[ℂ] X) 1 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

include h in
private theorem LeftAdjoint.zero : LeftAdjoint t (0 : X →L[ℂ] X) 0 := by
  simpa using (LeftAdjoint.one (t := t)).smul h 0

include h in
private theorem LeftAdjoint.neg {p q : X →L[ℂ] X} (hp : LeftAdjoint t p q) :
    LeftAdjoint t (-p) (-q) := by
  simpa using hp.smul h (-1)

private def leftGraph (t : X → X → X → X) :=
  {pq : (X →L[ℂ] X) × (X →L[ℂ] X) | LeftAdjoint t pq.1 pq.2}

include h in
private theorem isClosed_leftGraph : IsClosed (leftGraph t) := by
  have h₁ (a b c : X) : IsClosed {pq : (X →L[ℂ] X) × (X →L[ℂ] X) |
      pq.1 (t a b c) = t (pq.1 a) b c} :=
    isClosed_eq (continuous_fst.clm_apply continuous_const)
      ((continuous_first h b c).comp (continuous_fst.clm_apply continuous_const))
  have h₂ (a b c : X) : IsClosed {pq : (X →L[ℂ] X) × (X →L[ℂ] X) |
      pq.2 (t a b c) = t (pq.2 a) b c} :=
    isClosed_eq (continuous_snd.clm_apply continuous_const)
      ((continuous_first h b c).comp (continuous_snd.clm_apply continuous_const))
  have h₃ (a b c : X) : IsClosed {pq : (X →L[ℂ] X) × (X →L[ℂ] X) |
      t a (pq.1 b) c = t a b (pq.2 c)} :=
    isClosed_eq ((continuous_middle h a c).comp (continuous_fst.clm_apply continuous_const))
      ((leftMap h a b).continuous.comp (continuous_snd.clm_apply continuous_const))
  have h₄ (a b c : X) : IsClosed {pq : (X →L[ℂ] X) × (X →L[ℂ] X) |
      t a (pq.2 b) c = t a b (pq.1 c)} :=
    isClosed_eq ((continuous_middle h a c).comp (continuous_snd.clm_apply continuous_const))
      ((leftMap h a b).continuous.comp (continuous_fst.clm_apply continuous_const))
  convert (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
    ((h₁ a b c).inter (h₂ a b c)).inter ((h₃ a b c).inter (h₄ a b c))) using 1
  ext pq
  simp only [leftGraph, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun hp a b c => ⟨⟨hp.outer a b c, hp.outer_adj a b c⟩,
      ⟨hp.middle a b c, hp.middle_adj a b c⟩⟩,
    fun hp => ⟨fun a b c => (hp a b c).1.1, fun a b c => (hp a b c).1.2,
      fun a b c => (hp a b c).2.1, fun a b c => (hp a b c).2.2⟩⟩

private noncomputable def leftAlg : Subalgebra ℂ (X →L[ℂ] X) where
  carrier := {p | ∃ q, LeftAdjoint t p q}
  mul_mem' := by
    rintro p p' ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q' * q, hq.mul hq'⟩
  add_mem' := by
    rintro p p' ⟨q, hq⟩ ⟨q', hq'⟩
    exact ⟨q + q', hq.add h hq'⟩
  zero_mem' := ⟨0, LeftAdjoint.zero h⟩
  one_mem' := ⟨1, LeftAdjoint.one⟩
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨star r • 1, LeftAdjoint.one.smul h r⟩

private theorem leftAlg_mem (p : leftAlg h) :
    ∃ q, LeftAdjoint t p.1 q := p.2

private noncomputable def leftStar (p : leftAlg h) : leftAlg h :=
  ⟨(leftAlg_mem h p).choose, p, (leftAlg_mem h p).choose_spec.symm⟩

private theorem leftStar_spec (p : leftAlg h) :
    LeftAdjoint t p.1 (leftStar h p).1 :=
  (leftAlg_mem h p).choose_spec

private theorem leftStar_eq (p q : leftAlg h) (hpq : LeftAdjoint t p.1 q.1) :
    leftStar h p = q :=
  Subtype.ext ((leftStar_spec h p).unique h hpq)

private noncomputable instance leftStarRing : StarRing (leftAlg h) where
  star := leftStar h
  star_involutive p := leftStar_eq h _ _ (leftStar_spec h p).symm
  star_mul p q := leftStar_eq h _ _ ((leftStar_spec h p).mul (leftStar_spec h q))
  star_add p q := leftStar_eq h _ _ ((leftStar_spec h p).add h (leftStar_spec h q))

private theorem isClosed_leftAlg [CompleteSpace X] : IsClosed (leftAlg h).carrier := by
  let pr : leftGraph t → (X →L[ℂ] X) := fun p => p.1.1
  have hpr : Isometry pr := by
    apply Isometry.of_dist_eq
    intro p q
    have hn := (p.2.add h (q.2.neg h)).norm_eq h
    change ‖p.1.1 + -q.1.1‖ = ‖p.1.2 + -q.1.2‖ at hn
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hn
    change dist p.1.1 q.1.1 = dist p.1 q.1
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm p.1.2, ← hn, max_self]
  letI : CompleteSpace (leftGraph t) := (isClosed_leftGraph h).completeSpace_coe
  have he : Set.range pr = (leftAlg h).carrier := by
    ext p
    constructor
    · rintro ⟨⟨⟨_, q⟩, hpq⟩, rfl⟩
      exact ⟨q, hpq⟩
    · rintro ⟨q, hpq⟩
      exact ⟨⟨(p, q), hpq⟩, rfl⟩
  rw [← he]
  exact hpr.isClosedEmbedding.isClosed_range

private noncomputable instance leftCStar [CompleteSpace X] : CStarAlgebra (leftAlg h) where
  toStarRing := leftStarRing h
  toCompleteSpace := (isClosed_leftAlg h).completeSpace_coe
  norm_mul_self_le p := (leftStar_spec h p).norm_sq_le h
  star_smul r p := leftStar_eq h _ _ ((leftStar_spec h p).smul h r)


include h in
private theorem reverse_product : IsTernaryCStarProduct (fun a b c => t c b a) where
  add_first _ _ _ _ := h.add_third _ _ _ _
  add_middle _ _ _ _ := h.add_middle _ _ _ _
  add_third _ _ _ _ := h.add_first _ _ _ _
  smul_first _ _ _ _ := h.smul_third _ _ _ _
  smul_middle _ _ _ _ := h.smul_middle _ _ _ _
  smul_third _ _ _ _ := h.smul_first _ _ _ _
  assoc_middle a b c d e :=
    (h.assoc_third e d c b a).symm.trans (h.assoc_middle e d c b a)
  assoc_third a b c d e := (h.assoc_third e d c b a).symm
  norm_cube := h.norm_cube
  norm_bound a b c := by simpa only [mul_assoc, mul_comm, mul_left_comm] using h.norm_bound c b a

private noncomputable def leftCoeff (a b : X) : leftAlg h :=
  ⟨leftMap h a b, ⟨leftMap h b a, leftMap_adjoint h a b⟩⟩

private theorem leftCoeff_apply (a b x : X) : (leftCoeff h a b).1 x = t a b x := rfl

private theorem leftCoeff_star (a b : X) : leftStar h (leftCoeff h a b) = leftCoeff h b a :=
  leftStar_eq h _ _ (leftMap_adjoint h a b)

include h in
private theorem norm_leftCoeff (a b : X) : ‖leftCoeff h a b‖ ≤ ‖a‖ * ‖b‖ :=
  norm_leftMap_le h a b

private theorem norm_leftCoeff_diag (a : X) : ‖leftCoeff h a a‖ = ‖a‖ ^ 2 := by
  rw [pow_two]
  exact norm_leftMap_diag h a

private theorem leftCoeff_action (p : leftAlg h) (a b : X) :
    leftCoeff h (p.1 a) b = p * leftCoeff h a b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact ((leftStar_spec h p).outer a b x).symm

private theorem leftCoeff_action₂ (p : leftAlg h) (a b : X) :
    leftCoeff h a (p.1 b) = leftCoeff h a b * leftStar h p := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact (leftStar_spec h p).middle a b x

private theorem leftCoeff_action_diag (p : leftAlg h) (a : X) :
    leftCoeff h (p.1 a) (p.1 a) = p * leftCoeff h a a * leftStar h p := by
  rw [leftCoeff_action₂, leftCoeff_action]

private theorem right_leftCoeff_commute (p : leftAlg (reverse_product h)) (a b : X) :
    Commute p.1 (leftCoeff h a b).1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact (leftStar_spec (reverse_product h) p).outer x b a

private theorem left_rightCoeff_commute (p : leftAlg h) (a b : X) :
    Commute p.1 (leftCoeff (reverse_product h) a b).1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact (leftStar_spec h p).outer x b a

private theorem left_rightCoeff_diag (a : X) :
    (leftCoeff h a a).1 a = (leftCoeff (reverse_product h) a a).1 a := rfl


section Zettl

open Filter
open scoped Topology

/- Intertwining the coordinate functions also intertwines their continuous functional calculi. -/
private theorem continuousMap_intertwine {s : Set ℝ} [CompactSpace s]
    (P : C(s, ℝ) →ₐ[ℝ] X →L[ℂ] X) (Q : C(s, ℝ) →ₐ[ℝ] Y →L[ℂ] Y)
    (hP : Continuous P) (hQ : Continuous Q) (V : X →L[ℂ] Y)
    (he : ∀ x, V (P (.restrict s (.id ℝ)) x) = Q (.restrict s (.id ℝ)) (V x))
    (f : C(s, ℝ)) (x : X) :
    V (P f x) = Q f (V x) := by
  suffices h : ∀ y, V (P f y) = Q f (V y) from h x
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro y
    change V (P (algebraMap ℝ C(s, ℝ) r) y) = Q (algebraMap ℝ C(s, ℝ) r) (V y)
    rw [AlgHom.commutes, AlgHom.commutes]
    change V ((r : ℂ) • y) = (r : ℂ) • V y
    simp
  | id => exact he
  | star_id =>
    rw [show star ((ContinuousMap.id ℝ).restrict s) = (ContinuousMap.id ℝ).restrict s by
      ext; rfl]
    exact he
  | add f g hf hg =>
    intro y
    rw [map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      map_add, hf, hg]
  | mul f g hf hg =>
    intro y
    rw [map_mul, map_mul]
    change V (P f (P g y)) = Q f (Q g (V y))
    rw [hf, hg]
  | frequently f hf =>
    intro y
    apply (isClosed_eq (V.continuous.comp (hP.clm_apply continuous_const))
      (hQ.clm_apply continuous_const)).mem_of_frequently_of_tendsto _ tendsto_id
    exact hf.mono fun g hg => hg y


private theorem leftCoeff_selfAdjoint [CompleteSpace X] (a : X) :
    IsSelfAdjoint (leftCoeff h a a) := leftCoeff_star h a a

open scoped ContinuousFunctionalCalculus in
private theorem left_right_cfc [CompleteSpace X] (a : X)
    (s : Set ℝ) [CompactSpace s] (f : C(s, ℝ))
    (hpq : spectrum ℝ (leftCoeff h a a) ⊆ s)
    (hqq : spectrum ℝ (leftCoeff (reverse_product h) a a) ⊆ s) :
    (cfcHomSuperset (leftCoeff_selfAdjoint h a) hpq f).1 a =
      (cfcHomSuperset (leftCoeff_selfAdjoint (reverse_product h) a) hqq f).1 a := by
  let p := leftCoeff h a a
  let q := leftCoeff (reverse_product h) a a
  let hp := leftCoeff_selfAdjoint h a
  let hq := leftCoeff_selfAdjoint (reverse_product h) a
  let l := cfcHomSuperset hp hpq
  let r := cfcHomSuperset hq hqq
  let P : C(s, ℝ) →ₐ[ℝ] (leftAlg (reverse_product h)) →L[ℂ] (leftAlg (reverse_product h)) :=
    { toFun := fun g => (ContinuousLinearMap.mul ℂ (leftAlg (reverse_product h))).flip (r g)
      map_one' := by
        rw [map_one]
        apply ContinuousLinearMap.ext
        intro b
        exact mul_one b
      map_zero' := by
        rw [map_zero]
        apply ContinuousLinearMap.ext
        intro b
        exact mul_zero b
      map_mul' := by
        intro g k
        apply ContinuousLinearMap.ext
        intro b
        change b * r (g * k) = b * r k * r g
        rw [mul_comm g k, map_mul, mul_assoc]
      map_add' := by
        intro g k
        apply ContinuousLinearMap.ext
        intro b
        change b * r (g + k) = b * r g + b * r k
        rw [map_add, mul_add]
      commutes' := by
        intro c
        apply ContinuousLinearMap.ext
        intro b
        change b * r (algebraMap ℝ C(s, ℝ) c) = (c : ℂ) • b
        have hr := r.commutes c
        change r (algebraMap ℝ C(s, ℝ) c) = algebraMap ℝ (leftAlg (reverse_product h)) c at hr
        rw [hr]
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        rfl }
  let Q : C(s, ℝ) →ₐ[ℝ] X →L[ℂ] X :=
    ((leftAlg h).val.restrictScalars ℝ).comp l.toAlgHom
  let V : (leftAlg (reverse_product h)) →L[ℂ] X :=
    ({ toFun := fun b => b.1 a
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (leftAlg (reverse_product h)) →ₗ[ℂ] X).mkContinuous ‖a‖ fun b =>
         (b.1.le_opNorm a).trans_eq (mul_comm _ _)
  have hP : Continuous P := ((ContinuousLinearMap.mul ℂ (leftAlg (reverse_product h))).flip.continuous).comp
    (cfcHomSuperset_continuous hq hqq)
  have hQ : Continuous Q := continuous_subtype_val.comp (cfcHomSuperset_continuous hp hpq)
  have he (b : leftAlg (reverse_product h)) : V (P (.restrict s (.id ℝ)) b) = Q (.restrict s (.id ℝ)) (V b) := by
    change (b * r (.restrict s (.id ℝ))).1 a = (l (.restrict s (.id ℝ))).1 (b.1 a)
    rw [show r (.restrict s (.id ℝ)) = q from cfcHomSuperset_id hq hqq,
      show l (.restrict s (.id ℝ)) = p from cfcHomSuperset_id hp hpq]
    change b.1 (q.1 a) = p.1 (b.1 a)
    rw [← left_rightCoeff_diag h a]
    exact DFunLike.congr_fun (right_leftCoeff_commute h b a a).eq a
  have hf := continuousMap_intertwine P Q hP hQ V he f 1
  change (1 * r f).1 a = (l f).1 (((1 : leftAlg (reverse_product h)).1) a) at hf
  rw [one_mul] at hf
  exact hf.symm


private noncomputable instance [CompleteSpace X] : PartialOrder (leftAlg h) :=
  CStarAlgebra.spectralOrder _

private noncomputable instance [CompleteSpace X] : StarOrderedRing (leftAlg h) :=
  CStarAlgebra.spectralOrderedRing _

open scoped ContinuousFunctionalCalculus in
private theorem left_right_cfc_apply [CompleteSpace X] (a : X)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (cfc f (leftCoeff h a a)).1 a =
      (cfc f (leftCoeff (reverse_product h) a a)).1 a := by
  let p := leftCoeff h a a
  let q := leftCoeff (reverse_product h) a a
  let s := spectrum ℝ p ∪ spectrum ℝ q
  letI : CompactSpace s := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact p).union (spectrum.isCompact q))
  let F : C(s, ℝ) := ⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩
  have hp : spectrum ℝ p ⊆ s := Set.subset_union_left
  have hq : spectrum ℝ q ⊆ s := Set.subset_union_right
  have e := left_right_cfc h a s F hp hq
  have hp' : cfcHomSuperset (leftCoeff_selfAdjoint h a) hp F = cfc f p := by
    rw [cfc_apply f p (leftCoeff_selfAdjoint h a) hf.continuousOn]
    rfl
  have hq' : cfcHomSuperset (leftCoeff_selfAdjoint (reverse_product h) a) hq F = cfc f q := by
    rw [cfc_apply f q (leftCoeff_selfAdjoint (reverse_product h) a) hf.continuousOn]
    rfl
  rwa [hp', hq'] at e

open scoped ContinuousFunctionalCalculus in
private theorem cfc_mul_diag_zero [CompleteSpace X] (a : X)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hq : ∀ x ∈ spectrum ℝ (leftCoeff (reverse_product h) a a), f x = 0) :
    ∀ x ∈ spectrum ℝ (leftCoeff h a a), f x * x = 0 := by
  let q := leftCoeff (reverse_product h) a a
  let p := leftCoeff h a a
  have hz : cfc f q = 0 := by
    rw [← cfc_zero q (R := ℝ)]
    apply cfc_congr
    exact hq
  have he := left_right_cfc_apply h a f hf
  change (cfc f p).1 a = (cfc f q).1 a at he
  rw [hz] at he
  change (cfc f p).1 a = 0 at he
  have hp : cfc (fun x => f x * x) p = cfc (fun _ : ℝ => 0) p := by
    rw [cfc_mul f (fun x : ℝ => x) p hf.continuousOn continuous_id.continuousOn, cfc_id' ℝ p
      (leftCoeff_selfAdjoint h a)]
    change cfc f p * p = cfc (0 : ℝ → ℝ) p
    rw [cfc_zero]
    rw [← leftCoeff_action h, he]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simpa only [leftCoeff_apply, Subalgebra.coe_zero, ContinuousLinearMap.zero_apply, zero_smul]
      using h.smul_first 0 a a x
  exact eqOn_of_cfc_eq_cfc (ha := leftCoeff_selfAdjoint h a)
    (hf := (hf.mul continuous_id).continuousOn) (hg := continuous_const.continuousOn) hp

open scoped ContinuousFunctionalCalculus in
private theorem diag_nonneg_of_reverse [CompleteSpace X] (a : X)
    (hq : 0 ≤ leftCoeff (reverse_product h) a a) : 0 ≤ leftCoeff h a a := by
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ (leftCoeff_selfAdjoint h a)]
  have he := cfc_mul_diag_zero h a (fun x => max (-x) 0)
    (continuous_neg.max continuous_const) (fun x hx => max_eq_right (neg_nonpos.mpr
      ((StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _
        (leftCoeff_selfAdjoint (reverse_product h) a)).mp hq x hx)))
  intro x hx
  by_contra! hn
  exact (mul_ne_zero ((neg_pos.mpr hn).trans_le (le_max_left _ _)).ne' hn.ne) (he x hx)

open scoped ContinuousFunctionalCalculus in
private theorem diag_nonpos_of_reverse [CompleteSpace X] (a : X)
    (hq : leftCoeff (reverse_product h) a a ≤ 0) : leftCoeff h a a ≤ 0 := by
  have hq' := (cfc_nonpos_iff (id : ℝ → ℝ) _ continuous_id.continuousOn
    (leftCoeff_selfAdjoint (reverse_product h) a)).mp
      (by rw [cfc_id ℝ _ (leftCoeff_selfAdjoint (reverse_product h) a)]; exact hq)
  rw [← cfc_id ℝ _ (leftCoeff_selfAdjoint h a),
    cfc_nonpos_iff _ _ continuous_id.continuousOn (leftCoeff_selfAdjoint h a)]
  have he := cfc_mul_diag_zero h a (fun x => max x 0)
    (continuous_id.max continuous_const) (fun x hx => max_eq_right (hq' x hx))
  intro x hx
  by_contra! hn
  exact (mul_ne_zero (hn.trans_le (le_max_left _ _)).ne' hn.ne') (he x hx)

private theorem leftCoeff_zero_first (b : X) : leftCoeff h 0 b = 0 := by
  apply Subtype.ext
  ext x
  simpa only [leftCoeff_apply, Subalgebra.coe_zero, ContinuousLinearMap.zero_apply, zero_smul] using h.smul_first 0 0 b x

private theorem leftCoeff_zero_second (a : X) : leftCoeff h a 0 = 0 := by
  apply Subtype.ext
  ext x
  simpa only [leftCoeff_apply, Subalgebra.coe_zero, ContinuousLinearMap.zero_apply, star_zero, zero_smul] using h.smul_middle 0 a 0 x

private theorem leftCoeff_add_first (a b c : X) :
    leftCoeff h (a + b) c = leftCoeff h a c + leftCoeff h b c := by
  apply Subtype.ext
  ext x
  exact h.add_first a b c x

private theorem leftCoeff_add_second (a b c : X) :
    leftCoeff h a (b + c) = leftCoeff h a b + leftCoeff h a c := by
  apply Subtype.ext
  ext x
  exact h.add_middle a b c x

private theorem leftCoeff_smul_first (z : ℂ) (a b : X) :
    leftCoeff h (z • a) b = z • leftCoeff h a b := by
  apply Subtype.ext
  ext x
  exact h.smul_first z a b x

private theorem leftCoeff_smul_second (z : ℂ) (a b : X) :
    leftCoeff h a (z • b) = star z • leftCoeff h a b := by
  apply Subtype.ext
  ext x
  exact h.smul_middle z a b x

private theorem leftCoeff_neg_first (a b : X) :
    leftCoeff h (-a) b = -leftCoeff h a b := by
  simpa using leftCoeff_smul_first h (-1) a b

private theorem leftCoeff_neg_second (a b : X) :
    leftCoeff h a (-b) = -leftCoeff h a b := by
  simpa using leftCoeff_smul_second h (-1) a b

private theorem leftCoeff_mul (a b c d : X) :
    leftCoeff h a b * leftCoeff h c d = leftCoeff h (t a b c) d :=
  (leftCoeff_action h (leftCoeff h a b) c d).symm

/- The two diagonal signs agree. Applying each to a mixed coefficient forces that coefficient to vanish. -/
private theorem right_diag_left_action (a b : X) :
    leftCoeff (reverse_product h) (t a a b) (t a a b) =
      leftCoeff (reverse_product h) b a * leftCoeff (reverse_product h) a a *
        leftCoeff (reverse_product h) a b := by
  apply Subtype.ext
  ext x
  change t x (t a a b) (t a a b) = t (t (t x b a) a a) a b
  rw [← h.assoc_middle, h.assoc_third (t x b a) a a a b]

private theorem pos_neg_action_zero [CompleteSpace X] (a b : X)
    (ha : 0 ≤ leftCoeff h a a) (hb : leftCoeff h b b ≤ 0) :
    t a a b = 0 := by
  let r := reverse_product h
  have hRa : 0 ≤ leftCoeff r a a := diag_nonneg_of_reverse r a ha
  have hp : 0 ≤ leftCoeff r (t a a b) (t a a b) := by
    rw [right_diag_left_action h,
      ← show star (leftCoeff r a b) = leftCoeff r b a from leftCoeff_star r a b]
    exact star_left_conjugate_nonneg hRa _
  have hn : leftCoeff h (t a a b) (t a a b) ≤ 0 := by
    rw [← leftCoeff_apply h, leftCoeff_action_diag,
      leftCoeff_star]
    have hh := star_right_conjugate_le_conjugate hb (leftCoeff h a a)
    simpa only [mul_zero, zero_mul, show star (leftCoeff h a a) = leftCoeff h a a from
      leftCoeff_star h a a] using hh
  have hz := le_antisymm hn (diag_nonneg_of_reverse h _ hp)
  have he := norm_leftCoeff_diag h (t a a b)
  rw [hz, norm_zero] at he
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖t a a b‖])

private theorem pos_neg_coeff_zero [CompleteSpace X] (a b : X)
    (ha : 0 ≤ leftCoeff h a a) (hb : leftCoeff h b b ≤ 0) :
    leftCoeff h a b = 0 := by
  let r := reverse_product h
  have hRa : 0 ≤ leftCoeff r a a := diag_nonneg_of_reverse r a ha
  have hRb : leftCoeff r b b ≤ 0 := diag_nonpos_of_reverse r b hb
  have hz : t b a a = 0 := pos_neg_action_zero r a b hRa hRb
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [show star (leftCoeff h a b) = leftCoeff h b a from leftCoeff_star h a b,
    leftCoeff_mul, hz, leftCoeff_zero_first]

private theorem neg_pos_coeff_zero [CompleteSpace X] (a b : X)
    (ha : leftCoeff h a a ≤ 0) (hb : 0 ≤ leftCoeff h b b) :
    leftCoeff h a b = 0 := by
  rw [← show star (leftCoeff h b a) = leftCoeff h a b from leftCoeff_star h b a,
    pos_neg_coeff_zero h b a hb ha, star_zero]

private theorem norm_le_add_of_cross_zero (a b : X)
    (hab : leftCoeff h a b = 0) (hba : leftCoeff h b a = 0)
    (hr : t b b a = 0) : ‖a‖ ≤ ‖a + b‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have hact : (leftCoeff h (a + b) (a + b)).1 a = t a a a := by
    rw [leftCoeff_add_first, leftCoeff_add_second, leftCoeff_add_second, hab, hba,
      add_zero, zero_add]
    exact (congrArg (fun p : X →L[ℂ] X => p a) (rfl :
      (leftCoeff h a a + leftCoeff h b b).1 = (leftCoeff h a a).1 + (leftCoeff h b b).1)).trans
        (by simp [leftCoeff_apply, hr])
  have e := (leftCoeff h (a + b) (a + b)).1.le_opNorm a
  change ‖(leftCoeff h (a + b) (a + b)).1 a‖ ≤ ‖leftCoeff h (a + b) (a + b)‖ * ‖a‖ at e
  rw [hact, h.norm_cube, norm_leftCoeff_diag, pow_succ _ 2] at e
  have es : ‖a‖ ^ 2 ≤ ‖a + b‖ ^ 2 := le_of_mul_le_mul_right e (norm_pos_iff.mpr ha)
  nlinarith [norm_nonneg a, norm_nonneg (a + b)]

private theorem pos_neg_diff_bound [CompleteSpace X] {a a' b b' : X}
    (ha : 0 ≤ leftCoeff h a a) (ha' : 0 ≤ leftCoeff h a' a')
    (hb : leftCoeff h b b ≤ 0) (hb' : leftCoeff h b' b' ≤ 0) :
    ‖a - a'‖ ≤ ‖(a + b) - (a' + b')‖ ∧ ‖b - b'‖ ≤ ‖(a + b) - (a' + b')‖ := by
  let r := reverse_product h
  have hRa : 0 ≤ leftCoeff r a a := diag_nonneg_of_reverse r a ha
  have hRa' : 0 ≤ leftCoeff r a' a' := diag_nonneg_of_reverse r a' ha'
  have hRb : leftCoeff r b b ≤ 0 := diag_nonpos_of_reverse r b hb
  have hRb' : leftCoeff r b' b' ≤ 0 := diag_nonpos_of_reverse r b' hb'
  have cross (a₁ a₂ b₁ b₂ : X) {t₀ : X → X → X → X} (g : IsTernaryCStarProduct t₀)
      (h11 : leftCoeff g a₁ b₁ = 0) (h12 : leftCoeff g a₁ b₂ = 0)
      (h21 : leftCoeff g a₂ b₁ = 0) (h22 : leftCoeff g a₂ b₂ = 0) :
      leftCoeff g (a₁ - a₂) (b₁ - b₂) = 0 := by
    simp only [sub_eq_add_neg, leftCoeff_add_first, leftCoeff_add_second, leftCoeff_neg_first,
      leftCoeff_neg_second, h11, h12, h21, h22, neg_zero, add_zero]
  have hl := cross a a' b b' h
    (pos_neg_coeff_zero h a b ha hb) (pos_neg_coeff_zero h a b' ha hb')
    (pos_neg_coeff_zero h a' b ha' hb) (pos_neg_coeff_zero h a' b' ha' hb')
  have hl' := cross b b' a a' h
    (neg_pos_coeff_zero h b a hb ha) (neg_pos_coeff_zero h b a' hb ha')
    (neg_pos_coeff_zero h b' a hb' ha) (neg_pos_coeff_zero h b' a' hb' ha')
  have hr := cross a a' b b' r
    (pos_neg_coeff_zero r a b hRa hRb) (pos_neg_coeff_zero r a b' hRa hRb')
    (pos_neg_coeff_zero r a' b hRa' hRb) (pos_neg_coeff_zero r a' b' hRa' hRb')
  have hr' := cross b b' a a' r
    (neg_pos_coeff_zero r b a hRb hRa) (neg_pos_coeff_zero r b a' hRb hRa')
    (neg_pos_coeff_zero r b' a hRb' hRa) (neg_pos_coeff_zero r b' a' hRb' hRa')
  have hz : t (b - b') (b - b') (a - a') = 0 := by
    simpa only [leftCoeff_apply, Subalgebra.coe_zero, ContinuousLinearMap.zero_apply, r] using
      congrArg (fun p : leftAlg r => p.1 (b - b')) hr
  have hz' : t (a - a') (a - a') (b - b') = 0 := by
    simpa only [leftCoeff_apply, Subalgebra.coe_zero, ContinuousLinearMap.zero_apply, r] using
      congrArg (fun p : leftAlg r => p.1 (a - a')) hr'
  have e : (a - a') + (b - b') = a + b - (a' + b') := by abel
  exact ⟨e ▸ norm_le_add_of_cross_zero h _ _ hl hl' hz,
    (by rw [← e, add_comm]; exact norm_le_add_of_cross_zero h _ _ hl' hl hz')⟩


open scoped ContinuousFunctionalCalculus Topology

/- Continuous cutoffs separate the signs and approximate the original vector in norm. -/
private noncomputable def splitCutoff (e : ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  max (r * x) 0 / (|x| + e)

private theorem continuous_splitCutoff {e : ℝ} (he : 0 < e) (r : ℝ) :
    Continuous (splitCutoff e r) :=
  ((continuous_const.mul continuous_id).max continuous_const).div
    (continuous_abs.add continuous_const) fun x => (add_pos_of_nonneg_of_pos (abs_nonneg x) he).ne'

private theorem cfc_diag_action [CompleteSpace X] (a : X) (f : ℝ → ℝ) (hf : Continuous f) :
    leftCoeff h ((cfc f (leftCoeff h a a)).1 a) ((cfc f (leftCoeff h a a)).1 a) =
      cfc (fun x => f x * x * f x) (leftCoeff h a a) := by
  let p := leftCoeff h a a
  have hp := leftCoeff_selfAdjoint h a
  have hs : star (cfc f p) = cfc f p := (cfc_predicate f p).star_eq
  rw [leftCoeff_action_diag]
  change cfc f p * p * star (cfc f p) = _
  rw [hs, cfc_mul (fun x : ℝ => f x * x) f p
    (hf.mul continuous_id).continuousOn hf.continuousOn,
    cfc_mul f (fun x : ℝ => x) p hf.continuousOn continuous_id.continuousOn, cfc_id' ℝ p hp]

private theorem cutoff_positive [CompleteSpace X] (a : X) {e : ℝ} (he : 0 < e) :
    0 ≤ leftCoeff h ((cfc (splitCutoff e 1) (leftCoeff h a a)).1 a)
      ((cfc (splitCutoff e 1) (leftCoeff h a a)).1 a) := by
  rw [cfc_diag_action h a _ (continuous_splitCutoff he _)]
  apply cfc_nonneg
  intro x _
  by_cases hx : 0 ≤ x
  · have hfx : 0 ≤ splitCutoff e 1 x := div_nonneg (le_max_right _ _) (by positivity)
    exact mul_nonneg (mul_nonneg hfx hx) hfx
  · simp [splitCutoff, max_eq_right (le_of_not_ge hx)]

private theorem cutoff_negative [CompleteSpace X] (a : X) {e : ℝ} (he : 0 < e) :
    leftCoeff h ((cfc (splitCutoff e (-1)) (leftCoeff h a a)).1 a)
      ((cfc (splitCutoff e (-1)) (leftCoeff h a a)).1 a) ≤ 0 := by
  rw [cfc_diag_action h a _ (continuous_splitCutoff he _)]
  apply cfc_nonpos
  intro x _
  by_cases hx : x ≤ 0
  · have hfx : 0 ≤ splitCutoff e (-1) x := div_nonneg (le_max_right _ _) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfx hx) hfx
  · simp [splitCutoff, max_eq_right (neg_nonpos.mpr (le_of_not_ge hx))]

private theorem cutoff_error_scalar {e : ℝ} (he : 0 < e) (x : ℝ) :
    ‖(1 - (splitCutoff e 1 x + splitCutoff e (-1) x)) * x *
      (1 - (splitCutoff e 1 x + splitCutoff e (-1) x))‖ ≤ e := by
  have hd : 0 < |x| + e := by positivity
  have hsum : max x 0 + max (-x) 0 = |x| := by
    rcases le_total 0 x with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
  have hcut : 1 - (splitCutoff e 1 x + splitCutoff e (-1) x) = e / (|x| + e) := by
    simp only [splitCutoff, one_mul, neg_one_mul, ← add_div, hsum]
    field_simp
    ring
  rw [hcut, norm_mul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg he.le hd.le), Real.norm_eq_abs]
  have h₁ : e / (|x| + e) ≤ 1 := (div_le_one hd).mpr (by linarith [abs_nonneg x])
  have h₂ : |x| / (|x| + e) ≤ 1 := (div_le_one hd).mpr (by linarith)
  calc
    (e / (|x| + e)) * |x| * (e / (|x| + e))
      = e * (|x| / (|x| + e)) * (e / (|x| + e)) := by ring
    _ ≤ e * 1 * 1 := by gcongr
    _ = e := by ring

private theorem cutoff_error [CompleteSpace X] (a : X) {e : ℝ} (he : 0 < e) :
    ‖a - ((cfc (splitCutoff e 1) (leftCoeff h a a)).1 a +
      (cfc (splitCutoff e (-1)) (leftCoeff h a a)).1 a)‖ ^ 2 ≤ e := by
  let p := leftCoeff h a a
  let fp := splitCutoff e 1
  let fn := splitCutoff e (-1)
  let f : ℝ → ℝ := fun x => 1 - (fp x + fn x)
  have hp : Continuous fp := continuous_splitCutoff he _
  have hn : Continuous fn := continuous_splitCutoff he _
  have hf : Continuous f := continuous_const.sub (hp.add hn)
  have heq : cfc f p = 1 - (cfc fp p + cfc fn p) := by
    rw [show f = (fun x => 1 - (fp x + fn x)) from rfl,
      cfc_sub (fun _ : ℝ => 1) (fun x => fp x + fn x) p
        continuous_const.continuousOn (hp.add hn).continuousOn,
      cfc_add (a := p) fp fn hp.continuousOn hn.continuousOn,
      cfc_const_one (R := ℝ) (a := p) (leftCoeff_selfAdjoint h a)]
  change ‖a - ((cfc fp p).1 a + (cfc fn p).1 a)‖ ^ 2 ≤ e
  have hact : (cfc f p).1 a = a - ((cfc fp p).1 a + (cfc fn p).1 a) := by
    rw [heq]
    rfl
  rw [← hact, ← norm_leftCoeff_diag h, cfc_diag_action h a f hf]
  apply norm_cfc_le he.le
  intro x _
  exact cutoff_error_scalar he x

private theorem tendsto_leftCoeff_diag (a : X) (u : ℕ → X)
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => leftCoeff h (u n) (u n)) atTop (𝓝 (leftCoeff h a a)) := by
  have he (x y : X) : leftCoeff h x x - leftCoeff h y y =
      leftCoeff h (x - y) x + leftCoeff h y (x - y) := by
    simp only [sub_eq_add_neg, leftCoeff_add_first, leftCoeff_add_second,
      leftCoeff_neg_first, leftCoeff_neg_second]
    abel
  have hb : ∀ n, dist (leftCoeff h (u n) (u n)) (leftCoeff h a a) ≤
      dist (u n) a * (‖u n‖ + ‖a‖) := by
    intro n
    rw [dist_eq_norm, dist_eq_norm, he]
    calc
      ‖leftCoeff h (u n - a) (u n) + leftCoeff h a (u n - a)‖ ≤
          ‖leftCoeff h (u n - a) (u n)‖ + ‖leftCoeff h a (u n - a)‖ := norm_add_le _ _
      _ ≤ ‖u n - a‖ * ‖u n‖ + ‖a‖ * ‖u n - a‖ :=
        add_le_add (norm_leftCoeff h _ _) (norm_leftCoeff h _ _)
      _ = _ := by ring
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  apply squeeze_zero (fun _ => dist_nonneg) hb
  have hu' : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖a‖) :=
    (tendsto_iff_dist_tendsto_zero.mpr hu).norm
  simpa only [zero_mul] using hu.mul (hu'.add tendsto_const_nhds)

private theorem pos_neg_decomp [CompleteSpace X] (a : X) :
    ∃ b c, 0 ≤ leftCoeff h b b ∧ leftCoeff h c c ≤ 0 ∧ b + c = a := by
  let p := leftCoeff h a a
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let e (n : ℕ) := δ n ^ 2
  let u (n : ℕ) : X := (cfc (splitCutoff (e n) 1) p).1 a
  let v (n : ℕ) : X := (cfc (splitCutoff (e n) (-1)) p).1 a
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have he (n : ℕ) : 0 < e n := pow_pos (hδ n) _
  have hp (n : ℕ) : 0 ≤ leftCoeff h (u n) (u n) := cutoff_positive h a (he n)
  have hn (n : ℕ) : leftCoeff h (v n) (v n) ≤ 0 := cutoff_negative h a (he n)
  have hb (n : ℕ) : dist (u n + v n) a ≤ δ n := by
    have hs : ‖a - (u n + v n)‖ ^ 2 ≤ (δ n) ^ 2 := cutoff_error h a (he n)
    rwa [dist_comm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (hδ n).le]
  have ht : Tendsto (fun n => u n + v n) atTop (𝓝 a) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hb
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hd (n m : ℕ) : dist (u n) (u m) ≤ dist (u n + v n) (u m + v m) ∧
      dist (v n) (v m) ≤ dist (u n + v n) (u m + v m) := by
    simpa only [dist_eq_norm] using pos_neg_diff_bound h (hp n) (hp m) (hn n) (hn m)
  have hc := ht.cauchySeq
  obtain ⟨b, hb'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε =>
    (Metric.cauchySeq_iff.mp hc ε hε).imp fun N hN n hn m hm => (hd n m).1.trans_lt (hN n hn m hm))
  obtain ⟨c, hc'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε =>
    (Metric.cauchySeq_iff.mp hc ε hε).imp fun N hN n hn m hm => (hd n m).2.trans_lt (hN n hn m hm))
  exact ⟨b, c, isClosed_Ici.mem_of_tendsto (tendsto_leftCoeff_diag h b u hb')
      (Eventually.of_forall hp),
    isClosed_Iic.mem_of_tendsto (tendsto_leftCoeff_diag h c v hc') (Eventually.of_forall hn),
    tendsto_nhds_unique (hb'.add hc') ht⟩

private theorem leftCoeff_diag_eq_zero (a : X) (he : leftCoeff h a a = 0) : a = 0 := by
  have hn := norm_leftCoeff_diag h a
  rw [he, norm_zero (E := leftAlg h)] at hn
  exact norm_eq_zero.mp (by nlinarith)

/- Orthogonality identifies each sign cone as a complex submodule. -/
private def annihilator (S : Set X) : Submodule ℂ X where
  carrier := {x | ∀ y ∈ S, leftCoeff h x y = 0}
  zero_mem' := fun y _ => leftCoeff_zero_first h y
  add_mem' := by
    intro x z hx hz y hy
    change leftCoeff h (x + z) y = 0
    rw [leftCoeff_add_first, hx y hy, hz y hy, add_zero]
  smul_mem' := by
    intro r x hx y hy
    change leftCoeff h (r • x) y = 0
    rw [leftCoeff_smul_first, hx y hy, smul_zero]

private abbrev positivePart [CompleteSpace X] : Submodule ℂ X :=
  annihilator h {y | leftCoeff h y y ≤ 0}

private abbrev negativePart [CompleteSpace X] : Submodule ℂ X :=
  annihilator h {y | 0 ≤ leftCoeff h y y}

private theorem mem_positivePart [CompleteSpace X] {x : X} :
    x ∈ positivePart h ↔ 0 ≤ leftCoeff h x x := by
  refine ⟨?_, fun hx y hy => pos_neg_coeff_zero h x y hx hy⟩
  intro hx
  obtain ⟨a, b, ha, hb, rfl⟩ := pos_neg_decomp h x
  have he : leftCoeff h (a + b) b = 0 := hx b hb
  rw [leftCoeff_add_first, pos_neg_coeff_zero h a b ha hb, zero_add] at he
  rwa [leftCoeff_diag_eq_zero h b he, add_zero]

private theorem mem_negativePart [CompleteSpace X] {x : X} :
    x ∈ negativePart h ↔ leftCoeff h x x ≤ 0 := by
  refine ⟨?_, fun hx y hy => neg_pos_coeff_zero h x y hx hy⟩
  intro hx
  obtain ⟨a, b, ha, hb, rfl⟩ := pos_neg_decomp h x
  have he : leftCoeff h (a + b) a = 0 := hx a ha
  rw [leftCoeff_add_first, neg_pos_coeff_zero h b a hb ha, add_zero] at he
  rwa [leftCoeff_diag_eq_zero h a he, zero_add]

private theorem exists_split [CompleteSpace X] (x : X) :
    ∃ p : X × X, p.1 ∈ positivePart h ∧ p.2 ∈ negativePart h ∧ p.1 + p.2 = x := by
  obtain ⟨a, b, ha, hb, he⟩ := pos_neg_decomp h x
  exact ⟨(a,b), (mem_positivePart h).mpr ha, (mem_negativePart h).mpr hb, he⟩

private noncomputable def splitVector [CompleteSpace X] (x : X) : X × X :=
  (exists_split h x).choose

private theorem splitVector_spec [CompleteSpace X] (x : X) :
    (splitVector h x).1 ∈ positivePart h ∧ (splitVector h x).2 ∈ negativePart h ∧
      (splitVector h x).1 + (splitVector h x).2 = x :=
  (exists_split h x).choose_spec

private theorem splitVector_add [CompleteSpace X] {a b : X}
    (ha : a ∈ positivePart h) (hb : b ∈ negativePart h) :
    splitVector h (a + b) = (a,b) := by
  obtain ⟨hp, hn, he⟩ := splitVector_spec h (a + b)
  have hle := pos_neg_diff_bound h ((mem_positivePart h).mp hp) ((mem_positivePart h).mp ha)
    ((mem_negativePart h).mp hn) ((mem_negativePart h).mp hb)
  rw [he, sub_self, norm_zero] at hle
  exact Prod.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hle.1))
    (sub_eq_zero.mp (norm_le_zero_iff.mp hle.2))

private theorem leftCoeff_diag_sub [CompleteSpace X] {a b : X}
    (ha : 0 ≤ leftCoeff h a a) (hb : leftCoeff h b b ≤ 0) :
    leftCoeff h (a - b) (a - b) = leftCoeff h (a + b) (a + b) := by
  simp only [sub_eq_add_neg, leftCoeff_add_first, leftCoeff_add_second,
    leftCoeff_neg_first, leftCoeff_neg_second, pos_neg_coeff_zero h a b ha hb,
    neg_pos_coeff_zero h b a hb ha, neg_zero, neg_neg, add_zero, zero_add]

private noncomputable def ternarySign [CompleteSpace X] : X →ₗᵢ[ℂ] X where
  toFun x := (splitVector h x).1 - (splitVector h x).2
  map_add' x y := by
    obtain ⟨hp, hn, he⟩ := splitVector_spec h x
    obtain ⟨hp', hn', he'⟩ := splitVector_spec h y
    have hsum : x + y = ((splitVector h x).1 + (splitVector h y).1) +
        ((splitVector h x).2 + (splitVector h y).2) := by
      nth_rw 1 [← he, ← he']
      abel
    rw [hsum, splitVector_add h ((positivePart h).add_mem hp hp')
      ((negativePart h).add_mem hn hn')]
    dsimp only
    abel
  map_smul' r x := by
    obtain ⟨hp, hn, he⟩ := splitVector_spec h x
    have hsum : r • x = r • (splitVector h x).1 + r • (splitVector h x).2 := by
      nth_rw 1 [← he]
      exact smul_add _ _ _
    rw [hsum, splitVector_add h ((positivePart h).smul_mem r hp)
      ((negativePart h).smul_mem r hn)]
    exact (smul_sub _ _ _).symm
  norm_map' x := by
    obtain ⟨hp, hn, he⟩ := splitVector_spec h x
    change ‖(splitVector h x).1 - (splitVector h x).2‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← norm_leftCoeff_diag h, leftCoeff_diag_sub h
      ((mem_positivePart h).mp hp) ((mem_negativePart h).mp hn), he, norm_leftCoeff_diag]

private theorem ternarySign_apply_add [CompleteSpace X] {a b : X}
    (ha : a ∈ positivePart h) (hb : b ∈ negativePart h) :
    ternarySign h (a + b) = a - b := by
  change (splitVector h (a + b)).1 - (splitVector h (a + b)).2 = _
  rw [splitVector_add h ha hb]

private theorem ternarySign_involutive [CompleteSpace X] : Function.Involutive (ternarySign h) := by
  intro x
  obtain ⟨hp, hn, he⟩ := splitVector_spec h x
  have hs : ternarySign h x = (splitVector h x).1 + -(splitVector h x).2 := sub_eq_add_neg _ _
  rw [hs, ternarySign_apply_add h hp ((negativePart h).neg_mem hn), sub_neg_eq_add, he]

private theorem ternarySign_commutes [CompleteSpace X] (p : leftAlg h) (x : X) :
    ternarySign h (p.1 x) = p.1 (ternarySign h x) := by
  obtain ⟨hp, hn, he⟩ := splitVector_spec h x
  have ha := (mem_positivePart h).mp hp
  have hb := (mem_negativePart h).mp hn
  have hp' : p.1 (splitVector h x).1 ∈ positivePart h := by
    apply (mem_positivePart h).mpr
    rw [leftCoeff_action_diag]
    exact star_right_conjugate_nonneg ha p
  have hn' : p.1 (splitVector h x).2 ∈ negativePart h := by
    apply (mem_negativePart h).mpr
    rw [leftCoeff_action_diag]
    change p * leftCoeff h (splitVector h x).2 (splitVector h x).2 * star p ≤ 0
    simpa only [mul_zero, zero_mul] using star_right_conjugate_le_conjugate hb p
  have ht : ternarySign h x = (splitVector h x).1 - (splitVector h x).2 := rfl
  nth_rw 1 [← he]
  rw [map_add, ternarySign_apply_add h hp' hn', ht, map_sub]

private theorem ternarySign_reverse [CompleteSpace X] (x : X) :
    ternarySign (reverse_product h) x = ternarySign h x := by
  let r := reverse_product h
  obtain ⟨hp, hn, he⟩ := splitVector_spec h x
  have hp' : (splitVector h x).1 ∈ positivePart r :=
    (mem_positivePart r).mpr (diag_nonneg_of_reverse r _ ((mem_positivePart h).mp hp))
  have hn' : (splitVector h x).2 ∈ negativePart r :=
    (mem_negativePart r).mpr (diag_nonpos_of_reverse r _ ((mem_negativePart h).mp hn))
  change ternarySign r x = _
  nth_rw 1 [← he]
  exact ternarySign_apply_add r hp' hn'

private theorem ternarySign_coeff [CompleteSpace X] (a b : X) :
    leftCoeff h (ternarySign h a) b = leftCoeff h a (ternarySign h b) := by
  obtain ⟨ha, ha', he⟩ := splitVector_spec h a
  obtain ⟨hb, hb', he'⟩ := splitVector_spec h b
  have hs : ternarySign h a = (splitVector h a).1 + -(splitVector h a).2 := sub_eq_add_neg _ _
  have hs' : ternarySign h b = (splitVector h b).1 + -(splitVector h b).2 := sub_eq_add_neg _ _
  calc
    leftCoeff h (ternarySign h a) b =
        leftCoeff h ((splitVector h a).1 + -(splitVector h a).2)
          ((splitVector h b).1 + (splitVector h b).2) := by rw [hs, he']
    _ = leftCoeff h ((splitVector h a).1 + (splitVector h a).2)
          ((splitVector h b).1 + -(splitVector h b).2) := by
      simp only [leftCoeff_add_first, leftCoeff_add_second, leftCoeff_neg_first, leftCoeff_neg_second,
        pos_neg_coeff_zero h _ _ ((mem_positivePart h).mp ha) ((mem_negativePart h).mp hb'),
        neg_pos_coeff_zero h _ _ ((mem_negativePart h).mp ha') ((mem_positivePart h).mp hb),
        neg_zero, add_zero, zero_add]
    _ = leftCoeff h a (ternarySign h b) := by rw [he, hs']

private theorem ternarySign_central [CompleteSpace X] (a b c : X) :
    ternarySign h (t a b c) = t (ternarySign h a) b c ∧
    ternarySign h (t a b c) = t a (ternarySign h b) c ∧
    ternarySign h (t a b c) = t a b (ternarySign h c) := by
  have he := ternarySign_commutes (reverse_product h) (leftCoeff (reverse_product h) c b) a
  change ternarySign (reverse_product h) (t a b c) = t (ternarySign (reverse_product h) a) b c at he
  rw [ternarySign_reverse h, ternarySign_reverse h] at he
  refine ⟨he, he.trans ?_, ternarySign_commutes h (leftCoeff h a b) c⟩
  exact congrArg (fun p : leftAlg h => p.1 c) (ternarySign_coeff h a b)

section HilbertModule

open scoped InnerProductSpace

variable {A E : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
  [IsScalarTower ℂ A E] [SMulCommClass A ℂ E]

/- The C*-module product is represented by a corner in the multipliers of the direct sum. -/
private theorem norm_module_smul (p : A) (x : E) : ‖p • x‖ ≤ ‖p‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [CStarModule.norm_sq_eq A, CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left]
  calc
    ‖p * (⟪x, x⟫_A * star p)‖ ≤ ‖p‖ * (‖⟪x, x⟫_A‖ * ‖star p‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖p‖ * ‖x‖) ^ 2 := by rw [norm_star, ← CStarModule.norm_sq_eq A]; ring

private theorem norm_selfAdjoint_cube (p : A) (hp : IsSelfAdjoint p) :
    ‖p ^ 3‖ = ‖p‖ ^ 3 := by
  refine le_antisymm ?_ ?_
  · rw [pow_succ p 2, pow_succ ‖p‖ 2]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (by simpa using (hp.norm_pow_two_pow 1).le) (norm_nonneg _))
  by_cases hz : p = 0
  · simp [hz]
  have h₄ := hp.norm_pow_two_pow 2
  norm_num at h₄
  rw [pow_succ p 3, pow_succ ‖p‖ 3] at h₄
  exact le_of_mul_le_mul_right (h₄.symm.trans_le (norm_mul_le (p ^ 3) p))
    (norm_pos_iff.mpr hz)

private theorem module_product :
    IsTernaryCStarProduct (fun (a b c : E) => ⟪b, c⟫_A • a) where
  add_first _ _ _ _ := smul_add _ _ _
  add_middle _ _ _ _ := by simp [CStarModule.inner_add_left, add_smul]
  add_third _ _ _ _ := by simp [add_smul]
  smul_first _ _ _ _ := smul_comm _ _ _
  smul_middle _ _ _ _ := by simp [CStarModule.inner_smul_left_complex, smul_assoc]
  smul_third _ _ _ _ := by simp [smul_assoc]
  assoc_middle a b c d e := by
    rw [CStarModule.inner_op_smul_left, CStarModule.star_inner, mul_smul]
  assoc_third a b c d e := by
    rw [CStarModule.inner_op_smul_right, mul_smul]
  norm_bound a b c := by
    calc
      ‖⟪b, c⟫_A • a‖ ≤ ‖⟪b, c⟫_A‖ * ‖a‖ := norm_module_smul _ _
      _ ≤ (‖b‖ * ‖c‖) * ‖a‖ := mul_le_mul_of_nonneg_right (CStarModule.norm_inner_le E) (norm_nonneg _)
      _ = _ := by ring
  norm_cube a := by
    let p := ⟪a, a⟫_A
    have hp : IsSelfAdjoint p := CStarModule.isSelfAdjoint_inner_self
    have he : ‖p • a‖ ^ 2 = (‖a‖ ^ 3) ^ 2 := by
      rw [CStarModule.norm_sq_eq A, CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left]
      change ‖p * (p * star p)‖ = _
      rw [hp.star_eq, ← mul_assoc, ← pow_two, ← pow_succ, norm_selfAdjoint_cube p hp]
      change ‖⟪a, a⟫_A‖ ^ 3 = _
      rw [← CStarModule.norm_sq_eq A]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp he

private theorem module_ternary_embedding [CompleteSpace E] :
    ∃ (B : Type u) (inst : CStarAlgebra B),
      letI := inst
      ∃ i : E →ₗᵢ[ℂ] B, ∀ a b c : E, i (⟪b, c⟫_A • a) = i a * star (i b) * i c := by
  let F := WithCStarModule A (A × E)
  let hF := module_product (A := A) (E := F)
  let e : F := WithCStarModule.equiv A (A × E) |>.symm (1, 0)
  let v (a : E) : F := WithCStarModule.equiv A (A × E) |>.symm (0, a)
  have he : ‖e‖ ≤ 1 := by
    rw [WithCStarModule.prod_norm]
    change √‖(1 : A) * star 1 + ⟪(0 : E), (0 : E)⟫_A‖ ≤ 1
    have hn : ‖(1 : A)‖ ≤ 1 := by
      have hs := CStarRing.norm_star_mul_self (x := (1 : A))
      simp only [star_one, one_mul] at hs
      nlinarith [norm_nonneg (1 : A)]
    simpa using Real.sqrt_le_sqrt hn
  have hv (a : E) : ‖v a‖ = ‖a‖ := by
    rw [WithCStarModule.prod_norm]
    change √‖(0 : A) * star 0 + ⟪a, a⟫_A‖ = _
    simpa only [zero_mul, zero_add] using (CStarModule.norm_eq_sqrt_norm_inner_self (A := A) a).symm
  have hvadd (a b : E) : v (a + b) = v a + v b := by
    apply (WithCStarModule.equiv A (A × E)).injective
    change ((0 : A), a + b) = (0 + 0, a + b)
    simp
  have hvsmul (r : ℂ) (a : E) : v (r • a) = r • v a := by
    apply (WithCStarModule.equiv A (A × E)).injective
    change ((0 : A), r • a) = (r • 0, r • a)
    simp
  have hmul (a b c : E) : ⟪v b, v c⟫_A • v a = v (⟪b, c⟫_A • a) := by
    have hinner : ⟪v b, v c⟫_A = ⟪b, c⟫_A := by
      rw [WithCStarModule.prod_inner]
      change (0 : A) * star 0 + ⟪b, c⟫_A = _
      simp
    rw [hinner]
    apply (WithCStarModule.equiv A (A × E)).injective
    change (⟪b, c⟫_A * (0 : A), ⟪b, c⟫_A • a) = (0, ⟪b, c⟫_A • a)
    simp
  have hee : ⟪e, e⟫_A = 1 := by
    rw [WithCStarModule.prod_inner]
    change (1 : A) * star 1 + ⟪(0 : E), (0 : E)⟫_A = _
    simp
  let i : E →ₗᵢ[ℂ] leftAlg hF :=
    { toFun := fun a => leftCoeff hF (v a) e
      map_add' := fun a b => by rw [hvadd, leftCoeff_add_first]
      map_smul' := fun r a => by rw [hvsmul, leftCoeff_smul_first]; rfl
      norm_map' := fun a => by
        apply le_antisymm
        · exact (norm_leftCoeff hF (v a) e).trans (by rw [hv]; simpa using mul_le_mul_of_nonneg_left he (norm_nonneg a))
        · have h := (leftCoeff hF (v a) e).1.le_opNorm e
          change ‖⟪e, e⟫_A • v a‖ ≤ ‖leftCoeff hF (v a) e‖ * ‖e‖ at h
          rw [hee, one_smul, hv] at h
          exact h.trans (by simpa using mul_le_mul_of_nonneg_left he (norm_nonneg (leftCoeff hF (v a) e))) }
  refine ⟨leftAlg hF, leftCStar hF, i, ?_⟩
  intro a b c
  change leftCoeff hF (v (⟪b, c⟫_A • a)) e =
    leftCoeff hF (v a) e * leftStar hF (leftCoeff hF (v b) e) * leftCoeff hF (v c) e
  rw [leftCoeff_star, leftCoeff_mul]
  change leftCoeff hF (v (⟪b, c⟫_A • a)) e =
    leftCoeff hF (⟪e, e⟫_A • v a) (v b) * leftCoeff hF (v c) e
  rw [hee, one_smul, leftCoeff_mul]
  change leftCoeff hF (v (⟪b, c⟫_A • a)) e = leftCoeff hF (⟪v b, v c⟫_A • v a) e
  rw [hmul]

end HilbertModule

section TernaryRepresentation

noncomputable local instance leftAlgModule (g : IsTernaryCStarProduct t) : Module (leftAlg g) X :=
  Module.compHom X (leftAlg g).val.toRingHom

local instance leftAlgScalarTower (g : IsTernaryCStarProduct t) :
    IsScalarTower ℂ (leftAlg g) X where
  smul_assoc _ _ _ := rfl

local instance leftAlgScalarComm (g : IsTernaryCStarProduct t) :
    SMulCommClass (leftAlg g) ℂ X where
  smul_comm p z x := p.1.map_smul z x

/- The sign operator makes the ternary form positive while preserving its diagonal norm. -/
private theorem signed_diag [CompleteSpace X] (x : X) :
    0 ≤ leftCoeff h (ternarySign h x) x ∧
      ‖leftCoeff h (ternarySign h x) x‖ = ‖x‖ ^ 2 := by
  let a := (splitVector h x).1
  let b := (splitVector h x).2
  obtain ⟨ha, hb, he⟩ := splitVector_spec h x
  have hp : 0 ≤ leftCoeff h a a := (mem_positivePart h).mp ha
  have hn : leftCoeff h b b ≤ 0 := (mem_negativePart h).mp hb
  have hab := pos_neg_coeff_zero h a b hp hn
  have hba := neg_pos_coeff_zero h b a hn hp
  let p := leftCoeff h a a
  let q := leftCoeff h b b
  have hsig : leftCoeff h (ternarySign h x) x = p - q := by
    calc
      leftCoeff h (ternarySign h x) x = leftCoeff h (a - b) (a + b) := by
        change a + b = x at he
        rw [← he, ternarySign_apply_add h ha hb]
      _ = p - q := by
        simp [p, q, sub_eq_add_neg, leftCoeff_add_first, leftCoeff_add_second,
          leftCoeff_neg_first, hab, hba]
  have hdiag : leftCoeff h x x = p + q := by
    change a + b = x at he
    rw [← he, leftCoeff_add_first, leftCoeff_add_second, leftCoeff_add_second,
      hab, hba, zero_add, add_zero]
  have hpq : p * q = 0 := by
    rw [leftCoeff_mul, pos_neg_action_zero h a b hp hn, leftCoeff_zero_first]
  have hqp : q * p = 0 := by
    have hq' := congrArg star hpq
    simpa only [star_mul, star_zero, show star p = p from leftCoeff_star h a a,
      show star q = q from leftCoeff_star h b b] using hq'
  have hs : (p - q) ^ 2 = (p + q) ^ 2 := by
    simp only [pow_two, sub_mul, mul_sub, add_mul, mul_add, hpq, hqp,
      sub_zero, zero_sub, sub_neg_eq_add, add_zero, zero_add]
  have hpn : IsSelfAdjoint (p - q) := (leftCoeff_selfAdjoint h a).sub (leftCoeff_selfAdjoint h b)
  have hpp : IsSelfAdjoint (p + q) := (leftCoeff_selfAdjoint h a).add (leftCoeff_selfAdjoint h b)
  rw [hsig]
  refine ⟨sub_nonneg.mpr (hn.trans hp), ?_⟩
  rw [← norm_leftCoeff_diag h x, hdiag]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hn1 : ‖(p - q) ^ 2‖ = ‖p - q‖ ^ 2 := by simpa using hpn.norm_pow_two_pow 1
  have hn2 : ‖(p + q) ^ 2‖ = ‖p + q‖ ^ 2 := by simpa using hpp.norm_pow_two_pow 1
  rw [← hn1, ← hn2, hs]

noncomputable local instance signedModule [CompleteSpace X] :
    CStarModule (leftAlg (reverse_product h)) X where
  inner x y := leftCoeff (reverse_product h) (ternarySign (reverse_product h) y) x
  inner_add_right := by
    intros
    rw [map_add, leftCoeff_add_first]
  inner_self_nonneg := (signed_diag (reverse_product h) _).1
  inner_self := by
    intro x
    constructor
    · intro hzero
      have he := (signed_diag (reverse_product h) x).2
      rw [hzero, norm_zero] at he
      exact norm_eq_zero.mp (by nlinarith)
    · intro hx
      rw [hx, leftCoeff_zero_second]
  inner_op_smul_right := by
    intro p x y
    change leftCoeff (reverse_product h) (ternarySign (reverse_product h) (p.1 y)) x = _
    rw [ternarySign_commutes, leftCoeff_action]
  inner_smul_right_complex := by
    intros
    rw [map_smul, leftCoeff_smul_first]
  star_inner x y := by
    rw [show star (leftCoeff (reverse_product h) (ternarySign (reverse_product h) y) x) =
      leftCoeff (reverse_product h) x (ternarySign (reverse_product h) y) from
        leftCoeff_star (reverse_product h) _ _, ← ternarySign_coeff]
  norm_eq_sqrt_norm_inner_self x := by
    rw [(signed_diag (reverse_product h) x).2, Real.sqrt_sq (norm_nonneg _)]

include h in
private theorem zettl [CompleteSpace X] :
    ∃ (A : Type u) (inst : CStarAlgebra A),
      letI := inst
      ∃ (s : X →ₗᵢ[ℂ] X) (i : X →ₗᵢ[ℂ] A),
        Function.Involutive s ∧
        (∀ a b c, s (t a b c) = t (s a) b c ∧
          s (t a b c) = t a (s b) c ∧ s (t a b c) = t a b (s c)) ∧
        (∀ a b c, i (s (t a b c)) = i a * star (i b) * i c) := by
  let r := reverse_product h
  have hex := @module_ternary_embedding (leftAlg r) X (leftCStar r)
    inferInstance inferInstance inferInstance inferInstance (leftAlgModule r)
    (signedModule h) (leftAlgScalarTower r) (leftAlgScalarComm r) inferInstance
  obtain ⟨A, inst, i, hi⟩ := hex
  letI := inst
  refine ⟨A, inst, ternarySign h, i, ternarySign_involutive h,
    ternarySign_central h, fun a b c => ?_⟩
  rw [show ternarySign h (t a b c) = t a b (ternarySign h c) from
    (ternarySign_central h a b c).2.2]
  have he := hi a b c
  change i (t a b (ternarySign (reverse_product h) c)) = _ at he
  rwa [ternarySign_reverse] at he

end TernaryRepresentation

end Zettl

section Operator

open scoped InnerProductSpace

variable {A : Type v} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def matrixCoeff (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x : H) :
    StrongDual ℂ A :=
  boundedDual (fun a => ⟪y, π a x⟫_ℂ)
    (fun a b => by simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right])
    (fun r a => by simp only [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right,
      smul_eq_mul]) (‖y‖ * ‖x‖) fun a => by
      calc
        ‖⟪y, π a x⟫_ℂ‖ ≤ ‖y‖ * ‖π a x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖π a‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((π a).le_opNorm x) (norm_nonneg y)
        _ ≤ ‖y‖ * (‖a‖ * ‖x‖) := by
          gcongr
          exact NonUnitalStarAlgHom.norm_apply_le π a
        _ = _ := by ring

private theorem matrixCoeff_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x : H) (a : A) :
    matrixCoeff π y x a = ⟪y, π a x⟫_ℂ := rfl

private theorem norm_matrixCoeff (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x : H) :
    ‖matrixCoeff π y x‖ ≤ ‖y‖ * ‖x‖ :=
  norm_boundedDual _ _ _ _ _ (mul_nonneg (norm_nonneg y) (norm_nonneg x))

private theorem matrixCoeff_add_left (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y z x : H) :
    matrixCoeff π (y + z) x = matrixCoeff π y x + matrixCoeff π z x := by
  ext a
  simp only [matrixCoeff_apply, ContinuousLinearMap.add_apply, inner_add_left]

private theorem matrixCoeff_smul_left (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (r : ℂ) (y x : H) :
    matrixCoeff π (r • y) x = star r • matrixCoeff π y x := by
  ext a
  simp only [matrixCoeff_apply, ContinuousLinearMap.smul_apply, inner_smul_left, smul_eq_mul]
  rfl

private theorem matrixCoeff_add_right (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x z : H) :
    matrixCoeff π y (x + z) = matrixCoeff π y x + matrixCoeff π y z := by
  ext a
  simp only [matrixCoeff_apply, ContinuousLinearMap.add_apply, map_add, inner_add_right]

private theorem matrixCoeff_smul_right (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (r : ℂ) (y x : H) :
    matrixCoeff π y (r • x) = r • matrixCoeff π y x := by
  ext a
  simp only [matrixCoeff_apply, ContinuousLinearMap.smul_apply, map_smul, inner_smul_right,
    smul_eq_mul]

private noncomputable def vectorFunctional
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) (x : H) : StrongDual ℂ H :=
  boundedDual (fun y => star (F (matrixCoeff π y x)))
    (fun y z => by rw [matrixCoeff_add_left, map_add, star_add])
    (fun r y => by
      rw [matrixCoeff_smul_left, map_smul, smul_eq_mul, star_mul, star_star, mul_comm]
      rfl) (‖F‖ * ‖x‖) fun y => by
      rw [norm_star]
      calc
        ‖F (matrixCoeff π y x)‖ ≤ ‖F‖ * ‖matrixCoeff π y x‖ := F.le_opNorm _
        _ ≤ ‖F‖ * (‖y‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_matrixCoeff π y x) (norm_nonneg F)
        _ = _ := by ring

private noncomputable def bidualVector
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) (x : H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (vectorFunctional π F x)

private theorem inner_bidualVector
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) (y x : H) :
    ⟪y, bidualVector π F x⟫_ℂ = F (matrixCoeff π y x) := by
  rw [← inner_conj_symm, bidualVector, InnerProductSpace.toDual_symm_apply]
  change star (star (F (matrixCoeff π y x))) = _
  exact star_star _

private theorem norm_bidualVector
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) (x : H) :
    ‖bidualVector π F x‖ ≤ ‖F‖ * ‖x‖ := by
  rw [bidualVector, LinearIsometryEquiv.norm_map]
  exact norm_boundedDual _ _ _ _ _ (mul_nonneg (norm_nonneg F) (norm_nonneg x))

private noncomputable def bidualOperator
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) : H →L[ℂ] H :=
  ({ toFun := bidualVector π F
     map_add' := fun x z => by
       apply ext_inner_left ℂ
       intro y
       rw [inner_add_right, inner_bidualVector, inner_bidualVector, inner_bidualVector,
         matrixCoeff_add_right, map_add]
     map_smul' := fun r x => by
       apply ext_inner_left ℂ
       intro y
       rw [inner_smul_right, inner_bidualVector, inner_bidualVector, matrixCoeff_smul_right,
         map_smul, smul_eq_mul]
       rfl } : H →ₗ[ℂ] H).mkContinuous ‖F‖ (norm_bidualVector π F)

private theorem inner_bidualOperator
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) (y x : H) :
    ⟪y, bidualOperator π F x⟫_ℂ = F (matrixCoeff π y x) :=
  inner_bidualVector π F y x

private theorem norm_bidualOperator_le
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (F : Bidual A) :
    ‖bidualOperator π F‖ ≤ ‖F‖ :=
  (bidualOperator π F).opNorm_le_bound (norm_nonneg F) (norm_bidualVector π F)

private theorem inner_star_left (p : H →L[ℂ] H) (y x : H) :
    ⟪star p y, x⟫_ℂ = ⟪y, p x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left p x y

private theorem inner_star_right (p : H →L[ℂ] H) (y x : H) :
    ⟪y, star p x⟫_ℂ = ⟪p y, x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right p y x

private theorem bidualOperator_arens (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (F G K : Bidual A) :
    bidualOperator π (arens cstar_product F G K) =
      bidualOperator π F * star (bidualOperator π G) * bidualOperator π K := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let z := bidualOperator π K x
  have h₃ (a b : A) :
      arensThird cstar_product (matrixCoeff π y x) a b =
        matrixCoeff π (π b (star (π a) y)) x := by
    apply ContinuousLinearMap.ext
    intro c
    rw [arensThird_apply, matrixCoeff_apply, matrixCoeff_apply]
    change ⟪y, π (a * star b * c) x⟫_ℂ = _
    rw [map_mul, map_mul, map_star]
    change ⟪y, π a (star (π b) (π c x))⟫_ℂ = _
    rw [← inner_star_left, inner_star_right]
  have h₂ (a : A) :
      arensMiddle cstar_product K (matrixCoeff π y x) a =
        matrixCoeff π z (star (π a) y) := by
    apply ContinuousLinearMap.ext
    intro b
    rw [arensMiddle_apply, h₃, ← inner_bidualOperator, matrixCoeff_apply]
    exact inner_conj_symm _ _
  have h₁ :
      arensFirst cstar_product G K (matrixCoeff π y x) =
        matrixCoeff π y (star (bidualOperator π G) z) := by
    apply ContinuousLinearMap.ext
    intro a
    rw [arensFirst_apply, h₂, ← inner_bidualOperator, matrixCoeff_apply]
    rw [show star ⟪z, bidualOperator π G (star (π a) y)⟫_ℂ =
      ⟪bidualOperator π G (star (π a) y), z⟫_ℂ from inner_conj_symm _ _]
    rw [← inner_star_right, inner_star_left]
  rw [inner_bidualOperator, arens_apply, h₁, ← inner_bidualOperator]
  rfl

end Operator

section MatrixCoefficient

open scoped InnerProductSpace ComplexOrder

variable {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private abbrev TwoByTwo (A : Type v) := CStarMatrix (Fin 2) (Fin 2) A

private def corner (i j : Fin 2) (a : A) : TwoByTwo A :=
  CStarMatrix.ofMatrix (Matrix.single i j a)

private def scalarMatrix : A →⋆ₐ[ℂ] TwoByTwo A where
  toAlgHom := Matrix.scalarAlgHom (Fin 2) ℂ
  map_star' a := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.scalar (Fin 2) (star a) i j = star (Matrix.scalar (Fin 2) a j i)
    by_cases hij : i = j
    · subst j; simp [Matrix.scalar]
    · simp [Matrix.scalar, hij, Ne.symm hij]

private theorem star_corner (i j : Fin 2) (a : A) :
    star (corner i j a) = corner j i (star a) := by
  change (Matrix.single i j a).conjTranspose = Matrix.single j i (star a)
  exact Matrix.conjTranspose_single _ _ _

private theorem corner_mul (i j k l : Fin 2) (a b : A) :
    corner i j a * corner k l b = if j = k then corner i l (a * b) else 0 := by
  change Matrix.single i j a * Matrix.single k l b =
    if j = k then Matrix.single i l (a * b) else 0
  by_cases h : j = k
  · subst k
    rw [if_pos rfl, Matrix.single_mul_single_same]
  · rw [if_neg h, Matrix.single_mul_single_of_ne (c := a) i j k h b]

private theorem scalarMatrix_corner (a b : A) (i j : Fin 2) :
    scalarMatrix a * corner i j b = corner i j (a * b) := by
  apply CStarMatrix.ext
  intro k l
  change (Matrix.scalar (Fin 2) a * Matrix.single i j b) k l = Matrix.single i j (a * b) k l
  by_cases hk : i = k <;> by_cases hl : j = l <;>
    simp [Matrix.scalar, Matrix.diagonal_mul, Matrix.single, hk, hl]

private theorem corner_diag_sum :
    corner (A := A) 0 0 1 + corner 1 1 1 = 1 := by
  apply CStarMatrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [corner, Matrix.single, Matrix.one_apply, CStarMatrix.one_apply]

private theorem gns_corner_coeff (f : StrongDual ℂ A) (g : TwoByTwo A →ₚ[ℂ] ℂ)
    (hg : g 1 = 1) (hf : ∀ a, 2 * g (corner 0 1 a) = f a) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x : H),
      matrixCoeff π y x = f ∧ ‖y‖ * ‖x‖ ≤ 1 := by
  let π := g.gnsStarAlgHom.comp (scalarMatrix (A := A))
  let e : g.PreGNS := g.toPreGNS (corner 0 0 1)
  let q : g.PreGNS := g.toPreGNS (corner 0 1 1)
  let y : g.GNS := (2 : ℂ) • (e : g.GNS)
  let x : g.GNS := q
  refine ⟨g.GNS, inferInstance, inferInstance, inferInstance, π, y, x, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    rw [matrixCoeff_apply]
    change ⟪(2 : ℂ) • (e : g.GNS), g.gnsStarAlgHom (scalarMatrix a) (q : g.GNS)⟫_ℂ = f a
    rw [inner_smul_left]
    change star (2 : ℂ) * ⟪(e : g.GNS),
      (g.gnsNonUnitalStarAlgHom (scalarMatrix a)) (q : g.GNS)⟫_ℂ = f a
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, UniformSpace.Completion.inner_coe,
      g.preGNS_inner_def]
    change star (2 : ℂ) * g (star (corner 0 0 1) * (scalarMatrix a * corner 0 1 1)) = f a
    rw [star_corner, star_one, scalarMatrix_corner, mul_one, corner_mul, if_pos rfl, one_mul]
    simpa using hf a
  · have he : ((‖e‖ ^ 2 : ℝ) : ℂ) = g (corner 0 0 1) := by
      rw [Complex.ofReal_pow, g.preGNS_norm_sq]
      change g (star (corner 0 0 1) * corner 0 0 1) = _
      rw [star_corner, star_one, corner_mul, if_pos rfl, one_mul]
    have hq : ((‖q‖ ^ 2 : ℝ) : ℂ) = g (corner 1 1 1) := by
      rw [Complex.ofReal_pow, g.preGNS_norm_sq]
      change g (star (corner 0 1 1) * corner 0 1 1) = _
      rw [star_corner, star_one, corner_mul, if_pos rfl, one_mul]
    have hsum : ‖e‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
      have hc : (((‖e‖ ^ 2 + ‖q‖ ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_add, he, hq, ← map_add, corner_diag_sum, hg]
      exact_mod_cast hc
    change ‖(2 : ℂ) • (e : g.GNS)‖ * ‖(q : g.GNS)‖ ≤ 1
    rw [norm_smul, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    norm_num
    nlinarith [sq_nonneg (‖e‖ - ‖q‖)]

private theorem norm_le_of_selfAdjoint_bounds [Nontrivial A] {x : A} (hx : IsSelfAdjoint x)
    (r : ℝ) (hl : algebraMap ℝ A (-r) ≤ x) (hu : x ≤ algebraMap ℝ A r) :
    ‖x‖ ≤ r := by
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hx with h | h
  · exact (le_algebraMap_iff_spectrum_le hx).mp hu _ h
  · have hh := (algebraMap_le_iff_le_spectrum hx).mp hl _ h
    linarith

private theorem signed_norm [Nontrivial A] {x d : A} (hx : IsSelfAdjoint x)
    (hd : star d * d = 1) (hc : star d * x * d = -x) (r : ℝ) (hr : 0 ≤ r) :
    r + ‖x‖ ≤ ‖algebraMap ℝ A r + x‖ := by
  let k := ‖algebraMap ℝ A r + x‖
  have hs : IsSelfAdjoint (algebraMap ℝ A r + x) := (IsSelfAdjoint.algebraMap A (show IsSelfAdjoint r from rfl)).add hx
  have h₁ : algebraMap ℝ A r + x ≤ algebraMap ℝ A k := hs.le_algebraMap_norm_self
  have h₂ : x ≤ algebraMap ℝ A (k - r) := by
    rw [map_sub, le_sub_iff_add_le, add_comm]
    exact h₁
  have h₃ : -x ≤ algebraMap ℝ A (k - r) := by
    have hh := star_left_conjugate_le_conjugate h₂ d
    rw [hc, (Algebra.commute_algebraMap_left (k - r) (star d)).eq.symm,
      mul_assoc, hd, mul_one] at hh
    exact hh
  have h₄ : algebraMap ℝ A (-(k - r)) ≤ x := by
    rw [map_neg, neg_le]
    exact h₃
  have hn := norm_le_of_selfAdjoint_bounds hx (k - r) h₄ h₂
  linarith


private theorem real_part_nonneg_of_contracting (f : StrongDual ℂ A)
    (h1 : f 1 = 1) (hn : ‖f‖ ≤ 1) (a : A) (ha : 0 ≤ a) :
    0 ≤ (f a).re := by
  by_cases h0 : a = 0
  · simp [h0]
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr h0
  let b : A := ‖a‖⁻¹ • a
  have hb : 0 ≤ b := smul_nonneg (inv_nonneg.mpr hpos.le) ha
  have hb1 : b ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg b hb).mp (by
    rw [show b = ‖a‖⁻¹ • a from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
  have hn1 : ‖1 - b‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg (1 - b) (sub_nonneg.mpr hb1)).mpr
      (sub_le_self _ hb)
  have hfb := (Complex.re_le_norm (f (1 - b))).trans
    ((f.le_opNorm (1 - b)).trans (mul_le_mul hn hn1 (norm_nonneg _) zero_le_one))
  rw [map_sub, h1, Complex.sub_re, Complex.one_re, one_mul] at hfb
  have hbr : 0 ≤ (f b).re := by linarith
  change 0 ≤ (f ((↑(‖a‖⁻¹) : ℂ) • a)).re at hbr
  rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hbr
  exact nonneg_of_mul_nonneg_right hbr (inv_pos.mpr hpos)

private def positive_of_contracting_hermitian (f : StrongDual ℂ A)
    (h1 : f 1 = 1) (hn : ‖f‖ ≤ 1) (hs : ∀ x, f (star x) = star (f x)) :
    A →ₚ[ℂ] ℂ where
  toLinearMap := f.toLinearMap
  monotone' := by
    intro a b hab
    apply sub_nonneg.mp
    change 0 ≤ f b - f a
    rw [← map_sub]
    have hx := sub_nonneg.mpr hab
    apply (Complex.re_nonneg_iff_nonneg _).mp
    · exact real_part_nonneg_of_contracting f h1 hn _ hx
    · exact (hs _).symm.trans (congrArg f (IsSelfAdjoint.of_nonneg hx).star_eq)


private theorem corner_add (i j : Fin 2) (a b : A) :
    corner i j (a + b) = corner i j a + corner i j b :=
  Matrix.single_add _ _ _ _

private theorem corner_smul (i j : Fin 2) (z : ℂ) (a : A) :
    corner i j (z • a) = z • corner i j a :=
  by
    apply CStarMatrix.ext
    intro k l
    by_cases hk : i = k <;> by_cases hl : j = l <;>
      simp [corner, Matrix.single, CStarMatrix.smul_apply, hk, hl]

private theorem corner_zero (i j : Fin 2) : corner (A := A) i j 0 = 0 :=
  Matrix.single_zero _ _

private abbrev Params (A : Type v) := ℂ × A × A

private def cornerForm : Params A →ₗ[ℂ] TwoByTwo A where
  toFun x := x.1 • 1 + corner 0 1 x.2.1 + corner 1 0 x.2.2
  map_add' x y := by
    change (x.1 + y.1) • (1 : TwoByTwo A) + corner 0 1 (x.2.1 + y.2.1) +
      corner 1 0 (x.2.2 + y.2.2) = _
    simp only [add_smul, corner_add]
    abel
  map_smul' z x := by
    change (z * x.1) • (1 : TwoByTwo A) + corner 0 1 (z • x.2.1) +
      corner 1 0 (z • x.2.2) = z • _
    simp only [mul_smul, corner_smul, smul_add]

private theorem cornerForm_zerozero (x : Params A) :
    cornerForm x 0 0 = x.1 • (1 : A) := by
  change (x.1 • (1 : TwoByTwo A) + corner 0 1 x.2.1 + corner 1 0 x.2.2) 0 0 = _
  simp [corner, Matrix.single, CStarMatrix.one_apply]

private theorem cornerForm_zeroone (x : Params A) : cornerForm x 0 1 = x.2.1 := by
  change (x.1 • (1 : TwoByTwo A) + corner 0 1 x.2.1 + corner 1 0 x.2.2) 0 1 = _
  simp [corner, Matrix.single, CStarMatrix.one_apply, Matrix.one_apply]

private theorem cornerForm_onezero (x : Params A) : cornerForm x 1 0 = x.2.2 := by
  change (x.1 • (1 : TwoByTwo A) + corner 0 1 x.2.1 + corner 1 0 x.2.2) 1 0 = _
  simp [corner, Matrix.single, CStarMatrix.one_apply, Matrix.one_apply]

private theorem cornerForm_inj [Nontrivial A] :
    Function.Injective (cornerForm (A := A)) := by
  intro x y e
  apply Prod.ext
  · have h := congrArg (fun M : TwoByTwo A => M 0 0) e
    rw [cornerForm_zerozero, cornerForm_zerozero] at h
    exact smul_left_injective ℂ (one_ne_zero : (1 : A) ≠ 0) h
  · exact Prod.ext
      (by simpa only [cornerForm_zeroone] using congrArg (fun M : TwoByTwo A => M 0 1) e)
      (by simpa only [cornerForm_onezero] using congrArg (fun M : TwoByTwo A => M 1 0) e)

private theorem star_cornerForm (x : Params A) :
    star (cornerForm x) = cornerForm (star x.1, star x.2.2, star x.2.1) := by
  change star (x.1 • (1 : TwoByTwo A) + corner 0 1 x.2.1 + corner 1 0 x.2.2) = _
  simp only [star_add, star_smul, star_one, star_corner]
  change _ = star x.1 • (1 : TwoByTwo A) + corner 0 1 (star x.2.2) + corner 1 0 (star x.2.1)
  abel

private noncomputable def cornerValue (f : StrongDual ℂ A) : Params A →ₗ[ℂ] ℂ where
  toFun x := x.1 + (f x.2.1 + star (f (star x.2.2))) / 2
  map_add' x y := by
    change x.1 + y.1 + (f (x.2.1 + y.2.1) + star (f (star (x.2.2 + y.2.2)))) / 2 = _
    simp only [star_add, map_add]
    ring
  map_smul' z x := by
    change z * x.1 + (f (z • x.2.1) + star (f (star (z • x.2.2)))) / 2 =
      z * (x.1 + (f x.2.1 + star (f (star x.2.2))) / 2)
    simp only [star_smul, map_smul, smul_eq_mul, star_mul, star_star, mul_comm]
    ring

private theorem star_cornerValue (f : StrongDual ℂ A) (x : Params A) :
    cornerValue f (star x.1, star x.2.2, star x.2.1) = star (cornerValue f x) := by
  change star x.1 + (f (star x.2.2) + star (f (star (star x.2.1)))) / 2 =
    star (x.1 + (f x.2.1 + star (f (star x.2.2))) / 2)
  simp only [star_star, star_add, star_div₀, star_ofNat]
  rw [add_comm (f (star x.2.2))]

private theorem offdiag_norm [Nontrivial A] (r : ℝ) (a : A) :
    |r| + ‖a‖ ≤ ‖cornerForm ((r : ℂ), a, star a)‖ := by
  let x := corner 0 1 a + corner 1 0 (star a)
  let d := corner (A := A) 0 0 1 - corner 1 1 1
  have hx : IsSelfAdjoint x := by
    change star (corner 0 1 a + corner 1 0 (star a)) = _
    simp only [star_add, star_corner, star_star]
    exact add_comm _ _
  have hdstar : star d = d := by simp [d, star_corner]
  have hd : star d * d = 1 := by
    rw [hdstar]
    simp [d, sub_mul, mul_sub, corner_mul, corner_diag_sum]
  have hc : star d * x * d = -x := by
    rw [hdstar]
    simp [d, x, sub_mul, mul_sub, add_mul, mul_add, corner_mul, sub_eq_add_neg]
  have hea : ‖a‖ ≤ ‖x‖ := by
    simpa [x, corner, Matrix.single] using (CStarMatrix.norm_entry_le_norm (M := x) (i := 0) (j := 1))
  have hform : cornerForm ((r : ℂ), a, star a) = algebraMap ℝ (TwoByTwo A) r + x := by
    change (r : ℂ) • (1 : TwoByTwo A) + corner 0 1 a + corner 1 0 (star a) = _
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (TwoByTwo A), Algebra.algebraMap_eq_smul_one]
    exact add_assoc _ _ _
  rw [hform]
  obtain hr | hr := le_total 0 r
  · rw [abs_of_nonneg hr]
    exact (add_le_add_right hea r).trans (signed_norm hx hd hc r hr)
  · rw [abs_of_nonpos hr]
    have hcn : star d * (-x) * d = -(-x) := by
      rw [mul_neg, neg_mul, hc]
    have hn := signed_norm hx.neg hd hcn (-r) (neg_nonneg.mpr hr)
    rw [norm_neg, map_neg, ← neg_add, norm_neg] at hn
    exact (add_le_add_right hea (-r)).trans hn

private theorem cornerValue_bound_selfAdjoint [Nontrivial A] (f : StrongDual ℂ A)
    (hf : ‖f‖ = 1) (x : Params A) (hx : IsSelfAdjoint (cornerForm x)) :
    ‖cornerValue f x‖ ≤ ‖cornerForm x‖ := by
  obtain ⟨z, a, b⟩ := x
  have he := cornerForm_inj ((star_cornerForm (z, a, b)).symm.trans hx.star_eq)
  have hz : star z = z := congrArg Prod.fst he
  have hb : star a = b := congrArg (fun x : Params A => x.2.2) he
  have hzr : (↑z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hz
      change -z.im = z.im at hi
      simp only [Complex.ofReal_im]
      linarith
  subst b
  have hva : cornerValue f (z, a, star a) = z + (↑(f a).re : ℂ) := by
    change z + (f a + star (f (star (star a)))) / 2 = _
    rw [star_star]
    rw [Complex.star_def, ← Complex.re_eq_add_conj]
  rw [hva]
  calc
    ‖z + (↑(f a).re : ℂ)‖ ≤ ‖z‖ + ‖(↑(f a).re : ℂ)‖ := norm_add_le _ _
    _ ≤ |z.re| + ‖a‖ := by
      have hn : ‖z‖ = |z.re| := by
        conv_lhs => rw [← hzr]
        exact Complex.norm_real _
      rw [hn, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add_right ((Complex.abs_re_le_norm _).trans (by simpa [hf] using f.le_opNorm a)) _
    _ ≤ ‖cornerForm (z, a, star a)‖ := by
      conv_rhs => rw [← hzr]
      exact offdiag_norm z.re a

private theorem cornerValue_bound [Nontrivial A] (f : StrongDual ℂ A)
    (hf : ‖f‖ = 1) (x : Params A) :
    ‖cornerValue f x‖ ≤ ‖cornerForm x‖ := by
  let z := cornerValue f x
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    simp [hz]
  let w : ℂ := (↑‖z‖ : ℂ)⁻¹ * star z
  have hw : ‖w‖ = 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_star,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hwz : w * z = (↑‖z‖ : ℂ) := by
    have h := norm_ne_zero_iff.mpr hz
    have hn : (↑‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h
    rw [show w = (↑‖z‖ : ℂ)⁻¹ * star z from rfl, mul_assoc, mul_comm (star z) z,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  let y : Params A := w • x
  let ystar : Params A := (star y.1, star y.2.2, star y.2.1)
  let b : Params A := (2 : ℂ)⁻¹ • (y + ystar)
  have hform : cornerForm b = (2 : ℂ)⁻¹ • (cornerForm y + star (cornerForm y)) := by
    rw [show b = (2 : ℂ)⁻¹ • (y + ystar) from rfl, map_smul, map_add, star_cornerForm]
  have hb : IsSelfAdjoint (cornerForm b) := by
    rw [hform]
    change star ((2 : ℂ)⁻¹ • (cornerForm y + star (cornerForm y))) = _
    simp only [star_smul, star_add, star_inv₀, star_ofNat, star_star]
    rw [add_comm (star (cornerForm y))]
  have hy : cornerValue f y = (↑‖z‖ : ℂ) := by
    rw [show y = w • x from rfl, map_smul, smul_eq_mul]
    exact hwz
  have hv : cornerValue f b = (↑‖z‖ : ℂ) := by
    rw [show b = (2 : ℂ)⁻¹ • (y + ystar) from rfl, map_smul, map_add]
    change (2 : ℂ)⁻¹ * (cornerValue f y + cornerValue f (star y.1, star y.2.2, star y.2.1)) = _
    rw [star_cornerValue, hy, Complex.star_def, Complex.conj_ofReal]
    ring
  change ‖z‖ ≤ _
  calc
    ‖z‖ = ‖cornerValue f b‖ := by rw [hv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ ‖cornerForm b‖ := cornerValue_bound_selfAdjoint f hf b hb
    _ ≤ ‖cornerForm y‖ := by
      rw [hform, norm_smul, norm_inv]
      calc
        ‖(2 : ℂ)‖⁻¹ * ‖cornerForm y + star (cornerForm y)‖ ≤
            ‖(2 : ℂ)‖⁻¹ * (‖cornerForm y‖ + ‖star (cornerForm y)‖) := by
          gcongr
          exact norm_add_le _ _
        _ = ‖cornerForm y‖ := by rw [norm_star]; norm_num; ring
    _ = ‖cornerForm x‖ := by
      rw [show y = w • x from rfl, map_smul, norm_smul, hw, one_mul]

private theorem exists_corner_state (f : StrongDual ℂ A) (hf : ‖f‖ = 1) :
    ∃ g : TwoByTwo A →ₚ[ℂ] ℂ, g 1 = 1 ∧ ∀ a, 2 * g (corner 0 1 a) = f a := by
  haveI : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hs | hs
    · have hfz : f = 0 := by
        ext a
        rw [Subsingleton.elim a 0, map_zero, map_zero]
      simp [hfz] at hf
    · exact hs
  let e := LinearEquiv.ofInjective cornerForm (cornerForm_inj (A := A))
  let S := LinearMap.range (cornerForm (A := A))
  let χ : S →L[ℂ] ℂ := ((cornerValue f).comp e.symm.toLinearMap).mkContinuous 1 (fun x => by
    rw [one_mul]
    change ‖cornerValue f (e.symm x)‖ ≤ ‖(x : TwoByTwo A)‖
    have he : cornerForm (e.symm x) = (x : TwoByTwo A) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (cornerValue_bound f hf _).trans_eq (congrArg norm he))
  have hχ : ‖χ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨ψ, hψ, hψn⟩ := exists_extension_norm_eq S χ
  have heval (x : Params A) : ψ (cornerForm x) = cornerValue f x := by
    have h := hψ (e x)
    change ψ (cornerForm x) = cornerValue f (e.symm (e x)) at h
    simpa only [e.symm_apply_apply] using h
  let F : StrongDual ℂ (TwoByTwo A) := (2 : ℂ)⁻¹ • (ψ +
    ({ toFun := fun x => star (ψ (star x))
       map_add' := fun x y => by simp
       map_smul' := fun z x => by simp [star_smul] } : TwoByTwo A →ₗ[ℂ] ℂ).mkContinuous ‖ψ‖
        (fun x => by simpa using ψ.le_opNorm (star x)))
  have hF (x : TwoByTwo A) : F x = (2 : ℂ)⁻¹ * (ψ x + star (ψ (star x))) := rfl
  have hFn : ‖F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [hF, norm_mul, norm_inv, one_mul]
    have hp (a : TwoByTwo A) : ‖ψ a‖ ≤ ‖a‖ := by
      exact (ψ.le_opNorm a).trans (by rw [hψn]; simpa using mul_le_mul_of_nonneg_right hχ (norm_nonneg a))
    calc
      ‖(2 : ℂ)‖⁻¹ * ‖ψ x + star (ψ (star x))‖ ≤ ‖(2 : ℂ)‖⁻¹ * (‖x‖ + ‖x‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (hp x) (by simpa using hp (star x)))
      _ = ‖x‖ := by norm_num; ring
  have hFs (x : TwoByTwo A) : F (star x) = star (F x) := by
    simp only [hF, star_star, star_mul, star_inv₀, star_ofNat, star_add]
    rw [add_comm (ψ (star x)), mul_comm]
  have hFeval (x : Params A) : F (cornerForm x) = cornerValue f x := by
    rw [hF, star_cornerForm, heval, heval, star_cornerValue, star_star]
    ring
  have hF1 : F 1 = 1 := by
    have he : cornerForm ((1 : ℂ), (0 : A), (0 : A)) = 1 := by
      change (1 : ℂ) • (1 : TwoByTwo A) + corner 0 1 0 + corner 1 0 0 = _
      simp [corner_zero]
    rw [← he, hFeval]
    change (1 : ℂ) + (f 0 + star (f (star 0))) / 2 = 1
    simp
  refine ⟨positive_of_contracting_hermitian F hF1 hFn hFs, hF1, fun a => ?_⟩
  change 2 * F (corner 0 1 a) = f a
  have he : cornerForm ((0 : ℂ), a, (0 : A)) = corner 0 1 a := by
    change (0 : ℂ) • (1 : TwoByTwo A) + corner 0 1 a + corner 1 0 0 = _
    simp [corner_zero]
  rw [← he, hFeval]
  change 2 * ((0 : ℂ) + (f a + star (f (star 0))) / 2) = f a
  simp <;> ring

end MatrixCoefficient

open scoped InnerProductSpace in
private theorem norming_coeff {A : Type v} [CStarAlgebra A] (f : StrongDual ℂ A)
    (hf : f ≠ 0) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (y x : H),
      matrixCoeff π y x = f ∧ ‖y‖ * ‖x‖ ≤ ‖f‖ := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let g : StrongDual ℂ A := ((‖f‖ : ℂ)⁻¹) • f
  have hp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgn : ‖g‖ = 1 := by
    change ‖((‖f‖ : ℂ)⁻¹) • f‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
      inv_mul_cancel₀ hp.ne']
  obtain ⟨φ, hφ, hc⟩ := exists_corner_state g hgn
  obtain ⟨H, hn, hi, hh, π, y, x, he, hb⟩ := gns_corner_coeff g φ hφ hc
  letI : NormedAddCommGroup H := hn
  letI : InnerProductSpace ℂ H := hi
  letI : CompleteSpace H := hh
  refine ⟨H, hn, hi, hh, π, y, (‖f‖ : ℂ) • x, ?_, ?_⟩
  · rw [matrixCoeff_smul_right, he]
    change (‖f‖ : ℂ) • (((‖f‖ : ℂ)⁻¹) • f) = f
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hp.ne'), one_smul]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    calc
      ‖y‖ * (‖f‖ * ‖x‖) = ‖f‖ * (‖y‖ * ‖x‖) := by ring
      _ ≤ ‖f‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hp.le

open scoped InnerProductSpace in
private theorem cstar_bidual_arens {A : Type v} [CStarAlgebra A] :
    IsTernaryCStarProduct (arens (cstar_product (A := A))) := by
  let P := arens (cstar_product (A := A))
  apply arens_isTernary cstar_product
  · intro F G K L M
    apply ContinuousLinearMap.ext
    intro f
    by_cases h0 : f = 0
    · simp [h0]
    obtain ⟨H, hn, hi, hc, π, y, x, hf, _⟩ := norming_coeff f h0
    letI : NormedAddCommGroup H := hn
    letI : InnerProductSpace ℂ H := hi
    letI : CompleteSpace H := hc
    have he : bidualOperator π (P (P F G K) L M) =
        bidualOperator π (P F (P L K G) M) := by
      rw [show P = arens (cstar_product (A := A)) from rfl]
      rw [bidualOperator_arens π, bidualOperator_arens π, bidualOperator_arens π,
        bidualOperator_arens π]
      simp only [star_mul, star_star, mul_assoc]
    rw [← hf, ← inner_bidualOperator, ← inner_bidualOperator, he]
  · intro F
    apply le_antisymm
    · simpa only [pow_succ, pow_zero, one_mul] using norm_arens cstar_product F F F
    · let r : ℝ := Real.rpow ‖P F F F‖ ((3 : ℝ)⁻¹)
      have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg (P F F F)) _
      have hr3 : r ^ (3 : ℕ) = ‖P F F F‖ := by
        change (‖P F F F‖ ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = ‖P F F F‖
        rw [← Real.rpow_mul_natCast (norm_nonneg (P F F F))]
        norm_num
      have hF : ‖F‖ ≤ r := by
        refine F.opNorm_le_bound hr ?_
        intro f
        by_cases h0 : f = 0
        · simp [h0]
        obtain ⟨H, hn, hi, hc, π, y, x, hf, hb⟩ := norming_coeff f h0
        letI : NormedAddCommGroup H := hn
        letI : InnerProductSpace ℂ H := hi
        letI : CompleteSpace H := hc
        have he : ‖bidualOperator π F‖ ^ 3 ≤ ‖P F F F‖ := by
          rw [← cstar_norm_cube (bidualOperator π F), ← bidualOperator_arens π]
          exact norm_bidualOperator_le _ _
        have hπ : ‖bidualOperator π F‖ ≤ r := by
          by_contra! hlt
          exact (not_lt_of_ge (hr3 ▸ he))
            (pow_lt_pow_left₀ hlt hr (by decide : (3 : ℕ) ≠ 0))
        calc
          ‖F f‖ = ‖⟪y, bidualOperator π F x⟫_ℂ‖ := by
            rw [inner_bidualOperator, hf]
          _ ≤ ‖y‖ * ‖bidualOperator π F x‖ := norm_inner_le_norm _ _
          _ ≤ ‖y‖ * (‖bidualOperator π F‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((bidualOperator π F).le_opNorm x) (norm_nonneg y)
          _ = ‖bidualOperator π F‖ * (‖y‖ * ‖x‖) := by ring
          _ ≤ r * ‖f‖ := mul_le_mul hπ hb (by positivity) hr
      calc
        ‖F‖ ^ 3 ≤ r ^ 3 := by gcongr
        _ = ‖P F F F‖ := hr3

include h in
theorem extendProduct [CompleteSpace X] :
    let j := NormedSpace.inclusionInDoubleDual ℂ X
    ∃ T : Bidual X → Bidual X → Bidual X → Bidual X,
      IsTernaryCStarProduct T ∧ ∀ a b c, T (j a) (j b) (j c) = j (t a b c) := by
  obtain ⟨A, inst, s, i, hs, hc, hi⟩ := zettl h
  letI := inst
  have h₁ a b c := (hc a b c).1
  have h₂ a b c := (hc a b c).2.1
  have h₃ a b c := (hc a b c).2.2
  let ht := twist_product h s hs h₁ h₂ h₃
  let S := bidualMap s.toContinuousLinearMap
  let I := bidualMap i.toContinuousLinearMap
  have hS : Function.Involutive S := bidualMap_involutive _ hs
  have hI : Function.Injective I := by
    intro F G he
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨g, hg, _⟩ := exists_dualPullback i f
    have he' := congrArg (fun K : Bidual A => K g) he
    change bidualMap i.toContinuousLinearMap F g =
      bidualMap i.toContinuousLinearMap G g at he'
    simpa only [bidualMap_apply, hg] using he'
  have htS (a b c : Bidual X) : S (arens h a b c) = arens ht a b c := by
    simpa only [bidualMap_id] using
      arens_map h ht (.id ℂ X) (.id ℂ X) (.id ℂ X) s.toContinuousLinearMap
        (fun _ _ _ => rfl) a b c
  have hh₁ (a b c : Bidual X) : S (arens h a b c) = arens h (S a) b c := by
    simpa only [bidualMap_id] using
      arens_map h h s.toContinuousLinearMap (.id ℂ X) (.id ℂ X) s.toContinuousLinearMap h₁ a b c
  have hh₂ (a b c : Bidual X) : S (arens h a b c) = arens h a (S b) c := by
    simpa only [bidualMap_id] using
      arens_map h h (.id ℂ X) s.toContinuousLinearMap (.id ℂ X) s.toContinuousLinearMap h₂ a b c
  have hIt (a b c : Bidual X) :
      I (arens ht a b c) = arens cstar_product (I a) (I b) (I c) :=
    arens_map ht cstar_product i.toContinuousLinearMap i.toContinuousLinearMap
      i.toContinuousLinearMap i.toContinuousLinearMap hi a b c
  have hmt (a b c d e : Bidual X) :
      arens ht (arens ht a b c) d e = arens ht a (arens ht d c b) e := by
    apply hI
    simp only [hIt, cstar_bidual_arens.assoc_middle]
  refine ⟨arens h, arens_isTernary h ?_ ?_, arens_inclusion h⟩
  · intro a b c d e
    have hm := hmt a b c d e
    apply hS.injective
    apply hS.injective
    simpa only [← htS, ← hh₁, ← hh₂] using hm
  · intro a
    have he := cstar_bidual_arens.norm_cube (I a)
    rw [← hIt, ← htS] at he
    simpa only [I, S, norm_bidualMap] using he

end OMA.MO403357

theorem OMA.solution : type_of% @OMA.S_mo_403357.main := by
  intro X _ _ _ t h
  exact OMA.MO403357.extendProduct h
