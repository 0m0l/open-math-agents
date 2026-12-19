import OMAStatements.S_mo_384664

/- Crux. For every smooth diffeomorphism φ of the sphere, every smooth real
function a on the sphere, every three smooth vector fields X, Y, Z on the
sphere, and every p on the sphere, the Lie derivative of a • φ*roundForm
along φ*X on (φ*Y, φ*Z) at p equals a(p) times the Lie derivative of
roundForm along X on (Y, Z) at φ(p), plus the derivative of a at p along
(φ*X)(p) times roundForm at φ(p) on (Y(φ(p)), Z(φ(p))). -/

open scoped Manifold ContDiff RealInnerProductSpace
open OMA.S_mo_384664

private abbrev q0 := Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere

noncomputable section

private theorem q1 (φ : q0) (p : Sphere) :
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).comp (mfderiv (𝓡 2) (𝓡 2) φ p) =
      ContinuousLinearMap.id ℝ (Tangent p) := by
  rw [← mfderiv_comp p (φ.symm.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)]
  have h : (φ.symm : Sphere → Sphere) ∘ (φ : Sphere → Sphere) = id :=
    funext φ.symm_apply_apply
  rw [h, mfderiv_id]

private theorem q2 (φ : q0) (p : Sphere) :
    (mfderiv (𝓡 2) (𝓡 2) φ p).comp (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) =
      ContinuousLinearMap.id ℝ (Tangent (φ p)) := by
  have h := q1 φ.symm (φ p)
  change (mfderiv (𝓡 2) (𝓡 2) φ (φ.symm (φ p))).comp
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)) = _ at h
  rw [φ.symm_apply_apply] at h
  exact h

private def q3 (φ : q0) : Field →ₗ[ℝ] Field where
  toFun X p := mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p))
  map_add' X Y := funext fun p =>
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).map_add (X (φ p)) (Y (φ p))
  map_smul' c X := funext fun p =>
    (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p)).map_smul c (X (φ p))

private theorem q4 (φ : q0) (X : Field) (p : Sphere) :
    mfderiv (𝓡 2) (𝓡 2) φ p (q3 φ X p) = X (φ p) :=
  DFunLike.congr_fun (q2 φ p) (X (φ p))

private theorem q5 (φ : q0) (X : Field) :
    q3 φ.symm (q3 φ X) = X := by
  funext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  change mfderiv (𝓡 2) (𝓡 2) φ (φ.symm (φ p))
    (q3 φ X (φ.symm (φ p))) = X (φ p)
  rw [φ.symm_apply_apply]
  exact q4 φ X p

private theorem q6 (φ : q0) {X : Field} (hX : SmoothField X) :
    SmoothField (q3 φ X) := by
  unfold SmoothField
  have h := ((φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hX).comp φ.contMDiff
  convert h using 1
  funext p
  change Bundle.TotalSpace.mk' Model p
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p))) =
    Bundle.TotalSpace.mk' Model (φ.symm (φ p))
      (mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p)))
  rw [φ.symm_apply_apply]

private theorem q7 (φ : q0) (X : Field) :
    q3 φ X = VectorField.mpullback (𝓡 2) (𝓡 2) φ X := by
  funext p
  change mfderiv (𝓡 2) (𝓡 2) φ.symm (φ p) (X (φ p)) =
    (mfderiv (𝓡 2) (𝓡 2) φ p).inverse (X (φ p))
  rw [ContinuousLinearMap.inverse_eq (q2 φ p) (q1 φ p)]
  rfl

private theorem q8 (φ : q0) {X Y : Field}
    (hX : SmoothField X) (hY : SmoothField Y) (p : Sphere) :
    VectorField.mlieBracket (𝓡 2) (q3 φ X) (q3 φ Y) p =
      q3 φ (VectorField.mlieBracket (𝓡 2) X Y) p := by
  simp only [q7]
  exact (VectorField.mpullback_mlieBracket
    (hX.mdifferentiable (by simp) (φ p)) (hY.mdifferentiable (by simp) (φ p))
    φ.contMDiff.contMDiffAt (by
      simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).symm

private theorem q9 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Sphere → E} (ha : ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ a)
    {X : Field} (hX : SmoothField X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, E) ∞ (fun p => mfderiv (𝓡 2) 𝓘(ℝ, E) a p (X p)) := by
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
    ((ha.contMDiff_tangentMap (by simp)).comp hX)

private theorem q10 {Y Z : Field} (hY : SmoothField Y) (hZ : SmoothField Z) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => roundForm p (Y p) (Z p)) := by
  letI : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ ((↑) : Sphere → Ambient) :=
    contMDiff_coe_sphere
  exact (contDiff_inner.contMDiff).comp
    ((q9 hcoe hY).prodMk_space (q9 hcoe hZ))

private def q11 (φ : q0) (a : Sphere → ℝ) : MetricForm :=
  fun p u v => a p * roundForm (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p u)
    (mfderiv (𝓡 2) (𝓡 2) φ p v)

private theorem q12 (φ : q0) (a : Sphere → ℝ) (Y Z : Field) :
    (fun p => q11 φ a p (q3 φ Y p) (q3 φ Z p)) =
      fun p => a p * roundForm (φ p) (Y (φ p)) (Z (φ p)) := by
  funext p
  simp only [q11, q4]

private def q13 (g : MetricForm) (X Y Z : Field) (p : Sphere) : ℝ :=
  (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => g q (Y q) (Z q)) p (X p)) -
    g p (VectorField.mlieBracket (𝓡 2) X Y p) (Z p) -
    g p (Y p) (VectorField.mlieBracket (𝓡 2) X Z p)

private theorem q14 (φ : q0) {a : Sphere → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) {X Y Z : Field}
    (hX : SmoothField X) (hY : SmoothField Y) (hZ : SmoothField Z) (p : Sphere) :
    q13 (q11 φ a) (q3 φ X) (q3 φ Y) (q3 φ Z) p =
      a p * q13 roundForm X Y Z (φ p) +
        (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (q3 φ X p)) *
          roundForm (φ p) (Y (φ p)) (Z (φ p)) := by
  let b : Sphere → ℝ := fun q => roundForm q (Y q) (Z q)
  have hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b := q10 hY hZ
  have ha' := ha.mdifferentiable (by simp) p
  have hb' := hb.mdifferentiable (by simp) (φ p)
  have hφ' := φ.mdifferentiable (by simp) p
  have hd := (ha'.hasMFDerivAt.mul (hb'.comp p hφ').hasMFDerivAt).mfderiv
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => a q * (b ∘ φ) q) p = _ at hd
  rw [mfderiv_comp p hb' hφ'] at hd
  have hprod := congrArg (fun L : Model →L[ℝ] ℝ => L (q3 φ X p)) hd
  change (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun q => a q * (b ∘ φ) q) p (q3 φ X p)) =
      a p * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) b (φ p)
        (mfderiv (𝓡 2) (𝓡 2) φ p (q3 φ X p))) +
        b (φ p) * (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (q3 φ X p)) at hprod
  rw [q4] at hprod
  unfold q13
  rw [q12, q8 φ hX hY, q8 φ hX hZ]
  change (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun q => a q * (b ∘ φ) q) p (q3 φ X p)) - _ - _ = _
  rw [hprod]
  simp only [q4, q11]
  have distribute (s d r l u v : ℝ) :
      s * l + r * d - s * u - s * v = s * (l - u - v) + d * r := by ring
  exact distribute (a p) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (q3 φ X p)) (b (φ p))
    (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) b (φ p) (X (φ p)))
    (roundForm (φ p) (VectorField.mlieBracket (𝓡 2) X Y (φ p)) (Z (φ p)))
    (roundForm (φ p) (Y (φ p)) (VectorField.mlieBracket (𝓡 2) X Z (φ p)))

private theorem q15 (φ : q0) {a : Sphere → ℝ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (ha0 : ∀ p, a p ≠ 0) (X : Field) :
    IsConformalKilling (q11 φ a) (q3 φ X) ↔ IsConformalKilling roundForm X := by
  let d : Sphere → ℝ := fun p => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) a p (q3 φ X p)
  constructor
  · rintro ⟨hPX, k, hk, hLie⟩
    have hX : SmoothField X := by
      rw [← q5 φ X]
      exact q6 φ.symm hPX
    have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d := q9 ha hPX
    refine ⟨hX, (fun q => (k - d / a) (φ.symm q)), ((hk.sub (hd.div₀ ha ha0)).comp
      φ.symm.contMDiff), ?_⟩
    intro Y Z hY hZ q
    obtain ⟨p, rfl⟩ := φ.surjective q
    have h := hLie (q3 φ Y) (q3 φ Z)
      (q6 φ hY) (q6 φ hZ) p
    change q13 (q11 φ a) (q3 φ X) (q3 φ Y) (q3 φ Z) p = _ at h
    rw [q14 φ ha hX hY hZ] at h
    simp only [q11, q4] at h
    change a p * q13 roundForm X Y Z (φ p) +
      d p * roundForm (φ p) (Y (φ p)) (Z (φ p)) = _ at h
    change q13 roundForm X Y Z (φ p) =
      (k (φ.symm (φ p)) - d (φ.symm (φ p)) / a (φ.symm (φ p))) *
        roundForm (φ p) (Y (φ p)) (Z (φ p))
    rw [φ.symm_apply_apply]
    field_simp [ha0 p]
    linear_combination h
  · rintro ⟨hX, k, hk, hLie⟩
    have hPX := q6 φ hX
    have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ d := q9 ha hPX
    refine ⟨hPX, (fun p => k (φ p) + d p / a p), (hk.comp φ.contMDiff).add
      (hd.div₀ ha ha0), ?_⟩
    intro Y Z hY hZ p
    let Y₀ := q3 φ.symm Y
    let Z₀ := q3 φ.symm Z
    have eY : q3 φ Y₀ = Y := q5 φ.symm Y
    have eZ : q3 φ Z₀ = Z := q5 φ.symm Z
    have hY₀ : SmoothField Y₀ := q6 φ.symm hY
    have hZ₀ : SmoothField Z₀ := q6 φ.symm hZ
    have h := hLie Y₀ Z₀ hY₀ hZ₀ (φ p)
    change q13 roundForm X Y₀ Z₀ (φ p) = _ at h
    change q13 (q11 φ a) (q3 φ X) Y Z p = _
    rw [← eY, ← eZ, q14 φ ha hX hY₀ hZ₀, h]
    simp only [q11, q4]
    change a p * (k (φ p) * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p))) +
      d p * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p)) =
        (k (φ p) + d p / a p) * (a p * roundForm (φ p) (Y₀ (φ p)) (Z₀ (φ p)))
    field_simp [ha0 p]

theorem OMA.solution : type_of% @OMA.S_mo_384664.main := by
  intro hu hr g
  obtain ⟨φ, f, hf, hf_pos, hform⟩ := hu g
  obtain ⟨basis, hLI, hspan⟩ := hr
  let a : Sphere → ℝ := fun p => f p ^ 2
  have heq : (fun p u v => g.inner p u v) = q11 φ a :=
    funext fun p => funext fun u => funext fun v => hform p u v
  rw [heq]
  have hck := q15 φ (hf.pow 2)
    (fun p => pow_ne_zero 2 (ne_of_gt (hf_pos p)))
  have hinv : Function.LeftInverse (q3 φ.symm) (q3 φ) := q5 φ
  refine ⟨q3 φ ∘ basis, hLI.map' _ (LinearMap.ker_eq_bot.mpr hinv.injective), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span]
  ext X
  change X ∈ Submodule.map (q3 φ) (Submodule.span ℝ (Set.range basis)) ↔
    IsConformalKilling (q11 φ a) X
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change Y ∈ (↑(Submodule.span ℝ (Set.range basis)) : Set Field) at hY
    rw [hspan] at hY
    exact (hck Y).2 hY
  · intro hX
    refine ⟨q3 φ.symm X, ?_, q5 φ.symm X⟩
    change q3 φ.symm X ∈ (↑(Submodule.span ℝ (Set.range basis)) : Set Field)
    rw [hspan]
    apply (hck _).1
    have hcancel : q3 φ (q3 φ.symm X) = X := q5 φ.symm X
    rwa [hcancel]
