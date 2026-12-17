import OMAStatements.S_mo_323537

/-!
Credit: @bigdegenenergy.

The normed-space case uses local compactness to obtain finite dimension, without
any isometry-group hypothesis. In the complementary case it suffices to find
an additive action with uniform control, a translation coordinate, and a compact
set meeting every orbit. The zero fiber of the coordinate is then a compact
slice, and the action reconstructs the space from the slice.
-/

namespace OMA.R_mo_323537_R2

/-- The normed-space case, with no assumption about the dimension. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E],
    ∃ n : ℕ, Nonempty (E ≃ᵤ EuclideanSpace ℝ (Fin n))

/-- The remaining structural question: find a uniformly continuous additive
    action with a uniformly continuous translation coordinate and compact orbit
    representatives, outside the normed-space case. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    Nonempty X →
    (¬ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nonempty (X ≃ᵢ E)) →
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (a : E × X → X) (p : X → E) (C : Set X),
      UniformContinuous a ∧ UniformContinuous p ∧ IsCompact C ∧
      (∀ x : X, a (0, x) = x) ∧
      (∀ (u v : E) (x : X), a (u, a (v, x)) = a (u + v, x)) ∧
      (∀ (v : E) (x : X), p (a (v, x)) = v + p x) ∧
      (∀ x : X, ∃ (v : E) (y : X), y ∈ C ∧ a (v, y) = x)

/-- Riesz's theorem followed by equivalence of finite-dimensional norms. -/
theorem normed_case : H1 := by
  intro E _ _ _
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  exact ⟨n, ⟨⟨e.toLinearEquiv.toEquiv, e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩⟩⟩

private theorem split_action (h1 : H1) {X E : Type} [MetricSpace X]
    [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : X) (a : E × X → X) (p : X → E) (C : Set X)
    (ha : UniformContinuous a) (hp : UniformContinuous p) (hC : IsCompact C)
    (ha0 : ∀ x : X, a (0, x) = x)
    (haa : ∀ (u v : E) (x : X), a (u, a (v, x)) = a (u + v, x))
    (hap : ∀ (v : E) (x : X), p (a (v, x)) = v + p x)
    (hcover : ∀ x : X, ∃ (v : E) (y : X), y ∈ C ∧ a (v, y) = x) :
    ∃ (n : ℕ) (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
      Nonempty (X ≃ᵤ EuclideanSpace ℝ (Fin n) × K) := by
  -- A coordinate section makes E a closed subspace of X up to homeomorphism.
  let s : E → X := fun v => a (v - p x₀, x₀)
  have hs : Continuous s :=
    ha.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hps : Function.LeftInverse p s := by
    intro v
    change p (a (v - p x₀, x₀)) = v
    rw [hap, sub_add_cancel]
  letI : LocallyCompactSpace E := (hps.isClosedEmbedding hp.continuous hs).locallyCompactSpace
  obtain ⟨n, ⟨e⟩⟩ := h1 E
  -- Move every point to the zero fiber by translating by minus its coordinate.
  let q : X → X := fun x => a (-p x, x)
  have hq : UniformContinuous q := ha.comp (hp.neg.prodMk uniformContinuous_id)
  have hpq (x : X) : p (q x) = 0 := by
    change p (a (-p x, x)) = 0
    rw [hap, neg_add_cancel]
  let S : Set X := {x | p x = 0}
  have hS : q '' C = S := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact hpq y
    · intro hx
      obtain ⟨v, y, hy, hxy⟩ := hcover x
      have hv : v + p y = 0 := (hap v y).symm.trans ((congrArg p hxy).trans hx)
      have hv' : v = -p y := by
        calc
          v = (v + p y) - p y := by rw [add_sub_cancel_right]
          _ = -p y := by rw [hv, zero_sub]
      refine ⟨y, hy, ?_⟩
      change a (-p y, y) = x
      simpa only [hv'] using hxy
  have hSc : IsCompact S := hS ▸ hC.image hq.continuous
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let b : X ≃ᵤ E × S :=
    { toFun := fun x => (p x, ⟨q x, hpq x⟩)
      invFun := fun y => a (y.1, y.2.1)
      left_inv := by
        intro x
        change a (p x, a (-p x, x)) = x
        rw [haa, add_neg_cancel, ha0]
      right_inv := by
        rintro ⟨v, y⟩
        have hy : p y.1 = 0 := y.2
        have hv : p (a (v, y.1)) = v := by rw [hap, hy, add_zero]
        apply Prod.ext
        · exact hv
        · apply Subtype.ext
          change a (-p (a (v, y.1)), a (v, y.1)) = y.1
          rw [hv, haa, neg_add_cancel, ha0]
      uniformContinuous_toFun := hp.prodMk (hq.subtype_mk hpq)
      uniformContinuous_invFun :=
        ha.comp (uniformContinuous_fst.prodMk
          (uniformContinuous_subtype_val.comp uniformContinuous_snd)) }
  exact ⟨n, S, inferInstance, inferInstance, ⟨b.trans (e.prodCongr (UniformEquiv.refl S))⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_323537.main := by
  classical
  intro h1 h2 X _ _ htrans
  by_cases hX : Nonempty X
  · by_cases hnorm : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
        Nonempty (X ≃ᵢ E)
    · obtain ⟨E, iE, iℝ, ⟨i⟩⟩ := hnorm
      letI : LocallyCompactSpace E := i.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
      obtain ⟨n, ⟨e⟩⟩ := h1 E
      let b : X ≃ᵤ E :=
        ⟨i.toEquiv, i.isometry.uniformContinuous, i.symm.isometry.uniformContinuous⟩
      exact ⟨n, PUnit, inferInstance, inferInstance,
        ⟨(b.trans e).trans (UniformEquiv.prodPUnit _).symm⟩⟩
    · obtain ⟨E, iE, iℝ, a, p, C, ha, hp, hC, ha0, haa, hap, hcover⟩ := h2 X hX hnorm htrans
      exact split_action h1 (Classical.choice hX) a p C ha hp hC ha0 haa hap hcover
  · letI : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
    refine ⟨0, X, inferInstance, inferInstance, ⟨?_⟩⟩
    exact
      { toFun := fun x => (0, x)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun y => isEmptyElim y.2
        uniformContinuous_toFun := uniformContinuous_const.prodMk uniformContinuous_id
        uniformContinuous_invFun := uniformContinuous_snd }

end OMA.R_mo_323537_R2
