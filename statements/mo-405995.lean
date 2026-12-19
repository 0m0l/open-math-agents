import Mathlib

/-!
# The inverse-limit quotient of dyadic paths

Source: https://mathoverflow.net/questions/405995/condensed-liquid-vector-spaces-and-path-integrals

This formalizes the second quotient question. At each level a piecewise linear
path is represented by its values on the level's dyadic grid, which determine
the path by affine interpolation. The transition maps are restrictions of
grid values. The comparison from sections of the sample sheaf to compatible
grid families is the restriction to these grids. Limits of sheaves are
computed on each test space.

The quotient in condensed sets is the coequalizer of projection and
translation by sampled continuous paths. Its presentation sheafifies the
presheaf of sample families modulo uniform continuity of their difference
in the time variable, with values in the sup-metric space of continuous
functions on the test compact Hausdorff space.
-/

open Set

namespace OMA.S_mo_405995

noncomputable section

def dyadicTimes : Set (↥unitInterval) :=
  {x | ∃ k m : ℕ, (x : ℝ) = m / (2 : ℝ) ^ k}

open CategoryTheory Opposite Limits

abbrev Values (n : ℕ) := Fin n → ℝ
abbrev Samples (n : ℕ) (S : CompHaus) := dyadicTimes → C(S, Values n)

def PathRelation (n : ℕ) (S : CompHaus) (u v : Samples n S) : Prop :=
  ∃ H : C(S, C(↥unitInterval, Values n)), ∀ (s : S) (t : dyadicTimes),
    H s t = u t s - v t s

def ModulusRelation (n : ℕ) (S : CompHaus) (u v : Samples n S) : Prop :=
  UniformContinuous (fun t : dyadicTimes => u t - v t)

def pullSamples {n : ℕ} {S T : CompHaus} (f : S ⟶ T)
    (u : Samples n T) : Samples n S :=
  fun t => ⟨fun s => u t (f s), (u t).continuous.comp f.hom.hom.continuous⟩

def modulusSetoid (n : ℕ) (S : CompHaus) : Setoid (Samples n S) where
  r := ModulusRelation n S
  iseqv := by
    constructor
    · intro u
      change UniformContinuous (fun t : dyadicTimes => u t - u t)
      simpa only [sub_self] using
        (uniformContinuous_const (b := (0 : C(S, Values n))) :
          UniformContinuous (fun _ : dyadicTimes => (0 : C(S, Values n))))
    · intro u v h
      change UniformContinuous (fun t : dyadicTimes => u t - v t) at h
      change UniformContinuous (fun t : dyadicTimes => v t - u t)
      simpa only [neg_sub] using h.neg
    · intro u v w h₁ h₂
      change UniformContinuous (fun t : dyadicTimes => u t - v t) at h₁
      change UniformContinuous (fun t : dyadicTimes => v t - w t) at h₂
      change UniformContinuous (fun t : dyadicTimes => u t - w t)
      simpa only [sub_add_sub_cancel] using h₁.add h₂

def modulusPresheaf (n : ℕ) : CompHaus.{0}ᵒᵖ ⥤ Type 1 where
  obj S := ULift (Quotient (modulusSetoid n S.unop))
  map f := ↾fun x => ⟨Quotient.map (pullSamples f.unop) (by
    intro u v h
    let pull := f.unop
    change UniformContinuous (fun t : dyadicTimes => u t - v t) at h
    change UniformContinuous (fun t : dyadicTimes => pullSamples pull u t - pullSamples pull v t)
    rw [Metric.uniformContinuous_iff_le] at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, hx⟩ := h ε hε
    refine ⟨δ, hδ, fun {a b} hab => (ContinuousMap.dist_le hε.le).2 fun s => ?_⟩
    have hh := ContinuousMap.dist_apply_le_dist
      (pull s) (f := u a - v a) (g := u b - v b)
    exact hh.trans (hx hab)) x.down⟩
  map_id S := by
    ext ⟨x⟩
    induction x using Quotient.inductionOn with
    | h u => rfl
  map_comp f g := by
    ext ⟨x⟩
    induction x using Quotient.inductionOn with
    | h u => rfl

def Grid (d : ℕ) :=
  {t : dyadicTimes // ∃ m : ℕ, (t.1 : ℝ) = m / (2 : ℝ) ^ d}

def gridIncl {d e : ℕ} (h : d ≤ e) (t : Grid d) : Grid e := by
  refine ⟨t.1, ?_⟩
  obtain ⟨m, hm⟩ := t.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨m * 2 ^ k, ?_⟩
  rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

def GridSystem (n : ℕ) (S : CompHaus) :=
  {g : (d : ℕ) → Grid d → C(S, Values n) //
    ∀ d e (h : d ≤ e) (t : Grid d), g e (gridIncl h t) = g d t}

def restrictToGrids (n : ℕ) (S : CompHaus) (u : Samples n S) : GridSystem n S :=
  ⟨fun _ t => u t.1, fun _ _ _ _ => rfl⟩

abbrev SampleValues (n : ℕ) := dyadicTimes → Values n
abbrev Paths (n : ℕ) := C(↥unitInterval, Values n)

def sampleSheaf (n : ℕ) : CondensedSet.{0} :=
  (TopCat.of (ULift.{1} (SampleValues n))).toCondensedSet

def actionSheaf (n : ℕ) : CondensedSet.{0} :=
  (TopCat.of (ULift.{1} (SampleValues n × Paths n))).toCondensedSet

def projection (n : ℕ) : actionSheaf n ⟶ sampleSheaf n :=
  topCatToCondensedSet.map (TopCat.ofHom
    ⟨fun x => ⟨x.down.1⟩,
      continuous_uliftUp.comp (continuous_fst.comp continuous_uliftDown)⟩)

def translation (n : ℕ) : actionSheaf n ⟶ sampleSheaf n :=
  topCatToCondensedSet.map (TopCat.ofHom
    ⟨fun x => ⟨fun t => x.down.1 t + x.down.2 t⟩, by
      apply continuous_uliftUp.comp
      apply continuous_pi
      intro t
      exact ((continuous_apply t).comp (continuous_fst.comp continuous_uliftDown)).add
        ((continuous_eval_const (t : ↥unitInterval)).comp
          (continuous_snd.comp continuous_uliftDown))⟩)

def getSamples {n : ℕ} {S : CompHaus}
    (a : (sampleSheaf n).obj.obj (op S)) : Samples n S := by
  change C(S, ULift.{1} (SampleValues n)) at a
  exact fun t => ⟨fun s => (a s).down t,
    (continuous_apply t).comp (continuous_uliftDown.comp a.continuous)⟩

def modulusQuotientMap (n : ℕ) : (sampleSheaf n).obj ⟶ modulusPresheaf n where
  app _ := ↾fun a => ⟨Quotient.mk _ (getSamples a)⟩
  naturality _ _ _ := rfl

abbrev modulusSheaf (n : ℕ) : CondensedSet.{0} :=
  (presheafToSheaf (coherentTopology CompHaus) (Type 1)).obj (modulusPresheaf n)

def quotientMap (n : ℕ) : sampleSheaf n ⟶ modulusSheaf n :=
  ⟨modulusQuotientMap n ≫ toSheafify _ _⟩

/-- Compatible grid data and the uniform-modulus presentation of their
quotient by the sampled continuous paths. -/
theorem main : ∀ n : ℕ,
    (∀ S : CompHaus.{0}, Function.Bijective
      (restrictToGrids n S ∘ getSamples (n := n) (S := S))) ∧
    (∀ (S : CompHaus.{0}) (u v : Samples n S),
      PathRelation n S u v ↔ ModulusRelation n S u v) ∧
    ∃ h : projection n ≫ quotientMap n = translation n ≫ quotientMap n,
      Nonempty (IsColimit (Cofork.ofπ (quotientMap n) h)) := by
  sorry

end

end OMA.S_mo_405995
