import Mathlib

namespace OMA.S_mo_198533

open scoped BigOperators TensorProduct

universe u v w

variable {k : Type u} {K : Type v} {L : Type w}
variable [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- A closed point in the function field description of a smooth projective curve. -/
structure Place (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] where
  valuation : AddValuation K (WithTop ℤ)
  normalized : ∀ n : ℤ, ∃ a : K, valuation a = n
  constant_order : ∀ a : k, a ≠ 0 → valuation (algebraMap k K a) = 0

def Place.order (p : Place k K) (a : K) : ℤ :=
  (p.valuation a).untopD 0

def Place.orderIdeal (p : Place k K) (n : ℤ) : Submodule k K where
  carrier := {a | (n : WithTop ℤ) ≤ p.valuation a}
  zero_mem' := by simp
  add_mem' := fun ha hb => p.valuation.map_le_add ha hb
  smul_mem' := by
    intro a b hb
    change (n : WithTop ℤ) ≤ p.valuation b at hb
    change (n : WithTop ℤ) ≤ p.valuation (a • b)
    by_cases ha : a = 0
    · simp [ha]
    · simpa [Algebra.smul_def, p.valuation.map_mul, p.constant_order a ha] using hb

/-- The function field and principal divisor properties of a smooth projective curve. -/
structure CurveField (k : Type u) (K : Type v)
    [Field k] [Field K] [Algebra k K] : Prop where
  finitely_generated : (⊤ : IntermediateField k K).FG
  transcendence_degree : Algebra.trdeg k K = 1
  finite_divisor : ∀ a : K, (Function.support (fun p : Place k K => p.order a)).Finite
  principal_degree : ∀ a : K, (∑ᶠ p : Place k K, p.order a) = 0

abbrev LocalParts (k : Type u) (K : Type v)
    [Field k] [Field K] [Algebra k K] :=
  (p : Place k K) → K ⧸ p.orderIdeal 0

def finiteParts : Submodule k (LocalParts k K) where
  carrier := {f | {p : Place k K | f p ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change {p : Place k K | f p ≠ 0}.Finite at hf
    change {p : Place k K | g p ≠ 0}.Finite at hg
    change {p : Place k K | (f + g) p ≠ 0}.Finite
    refine (hf.union hg).subset ?_
    intro p hp
    change (f + g) p ≠ 0 at hp
    change f p ≠ 0 ∨ g p ≠ 0
    by_cases h : f p = 0
    · exact Or.inr (fun h' => hp (by simp [Pi.add_apply, h, h']))
    · exact Or.inl h
  smul_mem' := by
    intro c f hf
    change {p : Place k K | f p ≠ 0}.Finite at hf
    change {p : Place k K | (c • f) p ≠ 0}.Finite
    refine hf.subset ?_
    intro p hp
    change (c • f) p ≠ 0 at hp
    exact fun h => hp (by simp [Pi.smul_apply, h])

def principalPartsMap (k : Type u) (K : Type v)
    [Field k] [Field K] [Algebra k K] : K →ₗ[k] LocalParts k K :=
  LinearMap.pi (fun p => (p.orderIdeal 0).mkQ)

noncomputable def CurveField.genus (_C : CurveField k K) : ℕ :=
  Module.finrank k (finiteParts.map (LinearMap.range (principalPartsMap k K)).mkQ)

variable [Algebra K L] [IsScalarTower k K L]

def Place.conjugate (p : Place k L) (σ : L ≃ₐ[K] L) : Place k L where
  valuation := p.valuation.comap σ.toRingHom
  normalized := by
    intro n
    obtain ⟨a, ha⟩ := p.normalized n
    exact ⟨σ.symm a, by change p.valuation (σ (σ.symm a)) = n; simpa using ha⟩
  constant_order := by
    intro a ha
    change p.valuation (σ (algebraMap k L a)) = 0
    rw [IsScalarTower.algebraMap_apply k K L, σ.commutes,
      ← IsScalarTower.algebraMap_apply k K L]
    exact p.constant_order a ha

/-- A degree two cover, with the map on closed points and its ramification indices. -/
structure DoubleCover (k : Type u) (K : Type v) (L : Type w)
    [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] where
  degree : Module.finrank K L = 2
  involution : L ≃ₐ[K] L
  nontrivial_involution : involution ≠ AlgEquiv.refl
  involutive : Function.Involutive involution
  below : Place k L → Place k K
  surjective_below : Function.Surjective below
  ramification : Place k L → ℕ
  ramification_index : ∀ p, ramification p = 1 ∧ p.conjugate involution ≠ p ∨
    ramification p = 2 ∧ p.conjugate involution = p
  valuation_pullback : ∀ p a, p.valuation (algebraMap K L a) =
    ramification p • (below p).valuation a
  fiber : ∀ p q, below p = below q ↔ q = p ∨ q = p.conjugate involution

open Matrix

/-- The matrices send a rational trivialization to local coordinates in a regular frame. -/
structure RankTwoBundle (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] where
  coordinates : Place k K → GL (Fin 2) K
  finite_changes : {p | coordinates p ≠ 1}.Finite

noncomputable def RankTwoBundle.degree (F : RankTwoBundle k K) : ℤ :=
  ∑ᶠ p : Place k K, p.order ((F.coordinates p : Matrix (Fin 2) (Fin 2) K).det)

noncomputable def RankTwoBundle.lineDegree (F : RankTwoBundle k K) (v : Fin 2 → K) : ℤ :=
  ∑ᶠ p : Place k K,
    let localCoordinates := (F.coordinates p : Matrix (Fin 2) (Fin 2) K) *ᵥ v
    (min (p.valuation (localCoordinates 0)) (p.valuation (localCoordinates 1))).untopD 0

def RankTwoBundle.Stable (F : RankTwoBundle k K) : Prop :=
  ∀ v : Fin 2 → K, v ≠ 0 → 2 * F.lineDegree v < F.degree

noncomputable def DoubleCover.orbitDivisor (π : DoubleCover k K L) (x p : Place k L) : ℤ := by
  classical
  exact (if p = x then 1 else 0) + (if p = x.conjugate π.involution then 1 else 0)

def DoubleCover.pullbackCoordinates (π : DoubleCover k K L)
    (F : RankTwoBundle k K) (p : Place k L) : Matrix (Fin 2) (Fin 2) L :=
  (F.coordinates (π.below p) : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L)

def lineSections (D : Place k L → ℤ) : Submodule k L :=
  ⨅ p : Place k L, p.orderIdeal (-D p)

def DoubleCover.bundleSections (π : DoubleCover k K L) (F : RankTwoBundle k K)
    (D : Place k L → ℤ) : Submodule k (Fin 2 → L) :=
  ⨅ p : Place k L, (Submodule.pi Set.univ (fun _ => p.orderIdeal (-D p))).comap
    ((π.pullbackCoordinates F p).mulVecLin.restrictScalars k)

noncomputable def DoubleCover.multiplication (π : DoubleCover k K L)
    (F : RankTwoBundle k K) (D : Place k L → ℤ) :
    lineSections D ⊗[k] π.bundleSections F (-D) →ₗ[k] π.bundleSections F 0 :=
  TensorProduct.lift {
    toFun := fun a => {
      toFun := fun b => ⟨(a : L) • (b : Fin 2 → L), by
        have ha := (Submodule.mem_iInf _).mp a.property
        have hb := (Submodule.mem_iInf _).mp b.property
        apply (Submodule.mem_iInf _).mpr
        intro p
        have ha' : ((-D p : ℤ) : WithTop ℤ) ≤ p.valuation a := ha p
        have hb' (j : Fin 2) : (D p : WithTop ℤ) ≤
            p.valuation ((π.pullbackCoordinates F p *ᵥ (b : Fin 2 → L)) j) := by
          have h := (Submodule.mem_pi.mp (Submodule.mem_comap.mp (hb p))) j (Set.mem_univ j)
          change ((-(-D) p : ℤ) : WithTop ℤ) ≤
            p.valuation ((π.pullbackCoordinates F p *ᵥ (b : Fin 2 → L)) j) at h
          simpa only [Pi.neg_apply, neg_neg] using h
        apply Submodule.mem_comap.mpr
        apply Submodule.mem_pi.mpr
        intro j _
        change (0 : WithTop ℤ) ≤
          p.valuation (((π.pullbackCoordinates F p).mulVecLin ((a : L) • (b : Fin 2 → L))) j)
        rw [map_smul]
        change (0 : WithTop ℤ) ≤ p.valuation
          ((a : L) * (π.pullbackCoordinates F p *ᵥ (b : Fin 2 → L)) j)
        rw [p.valuation.map_mul]
        simpa only [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] using
          add_le_add ha' (hb' j)⟩
      map_add' := by intro b c; apply Subtype.ext; exact smul_add (a : L) _ _
      map_smul' := by
        intro t b
        apply Subtype.ext
        exact smul_comm (a : L) t _ }
    map_add' := by
      intro a b
      ext c j
      exact congr_fun (add_smul (a : L) (b : L) (c : Fin 2 → L)) j
    map_smul' := by
      intro t a
      ext b j
      exact congr_fun (smul_assoc t (a : L) (b : Fin 2 → L)) j }

def DoubleCover.invariantSections (π : DoubleCover k K L) (F : RankTwoBundle k K) :
    Set (π.bundleSections F 0) :=
  {s | ∀ j : Fin 2, π.involution ((s : Fin 2 → L) j) = (s : Fin 2 → L) j}

/--
At https://mathoverflow.net/questions/198533 Z.A.Z.Z asks whether the multiplication
of sections of O(x+i(x)) and E(-x-i(x)) lands in the deck-invariant sections of E.

The opening sentence is read as a double cover of an elliptic curve Z by a curve X
of genus at least three. The curves are smooth, projective and connected over an
algebraically closed ground field, as in the usual geometric reading of that
sentence. A genus-one curve over this field admits an origin, which the map and
claim do not use. The specified involution of the cover means the degree-two
extension is separable. The fields K and L are the rational function fields of Z
and X. The closed points are all normalized discrete valuations trivial on the
ground field. Genus is the dimension of the quotient of the direct sum of local
principal parts by the diagonal rational functions.
The function-field convention follows Stacks Project, Tag 0BY1
https://stacks.math.columbia.edu/tag/0BY1

The phrase general rank two and degree -1 is interpreted on the stable locus for
the coprime rank and degree. A rational trivialization gives the local lattices of
F in the generic fiber K². Degree is the sum of the orders of the determinants of
the local coordinate maps. Stability tests the degrees of the saturated line
subbundles, computed from the minimum of the two local coordinate orders.
The coprime rank and degree convention is discussed in Tu, Semistable Bundles
over an Elliptic Curve, https://doi.org/10.1006/aima.1993.1011
The sentence defining E as the pullback of F gives its local coordinates by
scalar extension and the deck action by applying the field involution to both
coordinates. The divisor in the displayed multiplication counts a ramification
point twice when i(x) = x.

For controls over the complex numbers, on the elliptic curve y² = t³ - t I
checked that t² - 4 and t³ - 8 have respectively four and six simple zeros away
from the even pole at infinity, giving double covers of genus three and four.
For split and ramified fibers I compared the two orbit multiplicities with the
ramification indices, then checked that local orders from -4 to 4 satisfying
both twist bounds yield a regular product. These checks cover the divisor and
twist conventions.
-/
theorem main :
    ∀ [IsAlgClosed k] (Z : CurveField k K) (X : CurveField k L),
      Z.genus = 1 → 3 ≤ X.genus → ∀ (π : DoubleCover k K L)
      (F : RankTwoBundle k K), F.degree = -1 → F.Stable → ∀ x : Place k L,
      Set.range (π.multiplication F (π.orbitDivisor x)) ⊆ π.invariantSections F := by
  sorry

end OMA.S_mo_198533
