import Mathlib

/-!
# A curious switch in infinite dimensions

Source: https://mathoverflow.net/questions/338468 (Thomas Rot, CC BY-SA 4.0).

For a finite-dimensional real vector space `V` (of dimension `≥ 1`), the general linear group
`GL(V)` has nontrivial topology (so finite-dimensional vector bundles can be nontrivial), while
the space `Φ(V)` of Fredholm operators (all linear endomorphisms of `V`) is contractible.
For an infinite-dimensional separable real Hilbert space `H`, the roles switch: by Kuiper's
theorem `GL(H)` is contractible (so `BGL(H) ≃ *`), whereas the space `Φ(H)` of bounded Fredholm
operators is non-contractible and has the homotopy type of `ℤ × BGL(V_∞)` where
`GL(V_∞) = lim_{k → ∞} GL(V_k)`.

MathOverflow 338468 asks for the big-picture mathematical reason behind this switch.

## Unifying mechanism formalized in `main`

For **every** real Hilbert space `E` (finite- or infinite-dimensional), let `K(E) ⊆ B(E)` be the
closed two-sided ideal of compact operators, `Q(E) = B(E) / K(E)` the Calkin Banach algebra with
quotient map `π : B(E) → Q(E)`, `GL_c(E) = ker(π|_{GL(E)}) = {T ∈ GL(E) | T - I ∈ K(E)}` the
Fredholm group of compact perturbations of the identity, and `Q(E)ˣ₀ = π(GL(E))` the image of
`GL(E)` in `Q(E)ˣ`.

1. **Universal Calkin–Fredholm principal bundle** (valid for every real Hilbert space `E`):
   - *Atkinson's theorem*: `T : E →L[ℝ] E` is Fredholm iff `π(T)` is a unit in `Q(E)`, and
     `u ∈ Q(E)ˣ` lies in `Q(E)ˣ₀ = π(GL(E))` iff `u = π(T)` for some index-`0` Fredholm operator.
   - *Bartle–Graves homotopy equivalences*: `Φ(E) ≃ₕ Q(E)ˣ` and `Φ₀(E) ≃ₕ Q(E)ˣ₀`.
   - *Universal principal bundle*: `GL_c(E) ↪ GL(E) → Q(E)ˣ₀` is a locally trivial principal
     `GL_c(E)`-bundle.

2. **Finite-dimensional regime** (`V` finite-dimensional real Hilbert space, `dim V > 0`):
   - Every bounded operator is compact, so the Calkin algebra collapses (`Subsingleton (Q(V))`),
     `GL_c(V) = GL(V)`, every operator is Fredholm of index `0`, and `Φ(V)` is contractible.
   - Meanwhile `GL(V)` is not path-connected (hence not contractible). Thus the *base* of the
     principal bundle collapses and the fiber `GL_c(V) = GL(V)` carries all the topology.

3. **Infinite-dimensional separable regime** (`H` infinite-dimensional separable real Hilbert space):
   - *Kuiper's theorem*: `GL(H)` is contractible. Thus the *total space* of the exact same
     principal bundle `GL_c(H) ↪ GL(H) → Q(H)ˣ₀ ≃ₕ Φ₀(H)` collapses, making `GL(H)` a universal
     bundle `E(GL_c(H))`, `BGL(H)` contractible, and `Φ₀(H) ≃ₕ Q(H)ˣ₀` a classifying space
     `B(GL_c(H))`.
   - *Index splitting*: the Fredholm index `Φ(H) → ℤ` is continuous (locally constant), surjective,
     additive under composition, and gives a homotopy equivalence `Φ(H) ≃ₕ ℤ × Φ₀(H)`.
   - *Classifying-space shift*: for every `n : ℕ`, `π_{n+1}(Φ₀(H), I) ≃ π_n(GL_c(H), I)`.
   - *Palais stabilization*: for every Hilbert basis `b : HilbertBasis ℕ ℝ H` and every `n : ℕ`,
     `π_n(GL_c(H), I)` is the direct limit `lim_{k → ∞} π_n(GL(ℝ^k), I)`.
   - *Concrete nontriviality*: `π₀(GL_c(H)) ≃ ℤ/2ℤ` and `π₁(Φ₀(H), I) ≃ ℤ/2ℤ`, so neither
     `Φ₀(H)` nor `Φ(H)` is contractible.
-/

namespace OMA.S_mo_338468

open scoped Topology ContinuousMap unitInterval

universe u

/-- The general linear group `GL(E)` of invertible bounded linear operators on a real normed
space `E`, equipped with the operator-norm topology (induced from `(E →L[ℝ] E)ˣ`). -/
abbrev BoundedGL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  (E →L[ℝ] E)ˣ

/-- The closed `ℝ`-submodule of compact bounded linear operators on `E`. -/
abbrev compactSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E →L[ℝ] E) :=
  compactOperator (RingHom.id ℝ) E E

/-- The Calkin algebra `Q(E) = B(E) / K(E)` of a real Banach space `E`. -/
def Calkin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  (E →L[ℝ] E) ⧸ compactSubmodule E

section CalkinInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

instance : IsClosed (compactSubmodule E : Set (E →L[ℝ] E)) :=
  isClosed_setOfPred_isCompactOperator

noncomputable instance : NormedAddCommGroup (Calkin E) :=
  Submodule.Quotient.normedAddCommGroup (compactSubmodule E)

noncomputable instance : NormedSpace ℝ (Calkin E) :=
  Submodule.Quotient.normedSpace (compactSubmodule E) ℝ

noncomputable instance : CompleteSpace (Calkin E) :=
  Submodule.Quotient.completeSpace (compactSubmodule E)

/-- Multiplication in the Calkin algebra, induced by operator composition modulo compacts. -/
noncomputable def calkinMul (x y : Calkin E) : Calkin E :=
  Quotient.liftOn₂' x y
    (fun S T => (Submodule.Quotient.mk (p := compactSubmodule E) (S * T) : Calkin E))
    (by
      intro S₁ T₁ S₂ T₂ hS hT
      have hS' : IsCompactOperator (S₁ - S₂) := by
        have hmem : S₁ - S₂ ∈ compactSubmodule E := by
          simpa [Submodule.quotientRel_def] using hS
        exact hmem
      have hT' : IsCompactOperator (T₁ - T₂) := by
        have hmem : T₁ - T₂ ∈ compactSubmodule E := by
          simpa [Submodule.quotientRel_def] using hT
        exact hmem
      change Submodule.Quotient.mk (p := compactSubmodule E) (S₁ * T₁) =
        Submodule.Quotient.mk (p := compactSubmodule E) (S₂ * T₂)
      rw [Submodule.Quotient.eq]
      have hdecomp : S₁ * T₁ - S₂ * T₂ = (S₁ - S₂) * T₁ + S₂ * (T₁ - T₂) := by
        simp [sub_mul, mul_sub]
      rw [hdecomp]
      exact (compactSubmodule E).add_mem
        (show IsCompactOperator ((S₁ - S₂) ∘L T₁) from hS'.comp_clm T₁)
        (show IsCompactOperator (S₂ ∘L (T₁ - T₂)) from hT'.clm_comp S₂))

noncomputable instance : Ring (Calkin E) where
  mul := calkinMul
  one := Submodule.Quotient.mk (p := compactSubmodule E) (1 : E →L[ℝ] E)
  mul_assoc := fun x y z =>
    Quotient.inductionOn₃' x y z fun a b c =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (mul_assoc a b c)
  one_mul := fun x =>
    Quotient.inductionOn' x fun a =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (one_mul a)
  mul_one := fun x =>
    Quotient.inductionOn' x fun a =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (mul_one a)
  left_distrib := fun x y z =>
    Quotient.inductionOn₃' x y z fun a b c =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (left_distrib a b c)
  right_distrib := fun x y z =>
    Quotient.inductionOn₃' x y z fun a b c =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (right_distrib a b c)
  zero_mul := fun x =>
    Quotient.inductionOn' x fun a =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (zero_mul a)
  mul_zero := fun x =>
    Quotient.inductionOn' x fun a =>
      congrArg (Submodule.Quotient.mk (p := compactSubmodule E)) (mul_zero a)

noncomputable instance : NormedRing (Calkin E) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := le_of_forall_pos_le_add fun ε hε => by
    have hcont := ((Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).tendsto_iff
      Metric.nhds_basis_ball).mp (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
    simp only [Set.mem_prod, Metric.mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
    rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
    obtain ⟨a, ha_eq, ha⟩ := Submodule.Quotient.norm_mk_lt (S := compactSubmodule E) x h₁
    obtain ⟨b, hb_eq, hb⟩ := Submodule.Quotient.norm_mk_lt (S := compactSubmodule E) y h₂
    have ha' : ‖a‖ < ‖x‖ + ε₁ := ha
    have hb' : ‖b‖ < ‖y‖ + ε₂ := hb
    simp only [Real.dist_eq, abs_sub_lt_iff] at h
    have hx_le : ‖x‖ ≤ ‖a‖ := by
      rw [← ha_eq]; exact Submodule.Quotient.norm_mk_le (compactSubmodule E) a
    have hy_le : ‖y‖ ≤ ‖b‖ := by
      rw [← hb_eq]; exact Submodule.Quotient.norm_mk_le (compactSubmodule E) b
    specialize h ‖a‖ ‖b‖ ⟨by linarith [ha'], by linarith [hx_le, h₁]⟩
      ⟨by linarith [hb'], by linarith [hy_le, h₂]⟩
    have hxy : x * y = Submodule.Quotient.mk (p := compactSubmodule E) (a * b) := by
      rw [← ha_eq, ← hb_eq]; rfl
    calc
      ‖x * y‖ = ‖(Submodule.Quotient.mk (p := compactSubmodule E) (a * b) : Calkin E)‖ :=
        congrArg norm hxy
      _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le (compactSubmodule E) (a * b)
      _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
      _ ≤ ‖x‖ * ‖y‖ + ε := by linarith [h.1]

/-- The canonical quotient ring homomorphism `π : B(E) → Q(E)` into the Calkin algebra. -/
noncomputable def calkinMk (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    (E →L[ℝ] E) →+* Calkin E where
  toFun T := Submodule.Quotient.mk (p := compactSubmodule E) T
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The group of units `Q(E)ˣ` of the Calkin algebra, equipped with the unit topology. -/
abbrev CalkinUnits (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Type _ :=
  (Calkin E)ˣ

/-- The Fredholm group `GL_c(E) = {T ∈ GL(E) | T - I ∈ K(E)}` of compact perturbations of the
identity, defined as the kernel of `GL(E) → Q(E)ˣ`. -/
noncomputable def GLc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    Subgroup (BoundedGL E) :=
  (Units.map (calkinMk E).toMonoidHom).ker

/-- The image `Q(E)ˣ₀ = π(GL(E))` of `GL(E)` in `Q(E)ˣ`. -/
noncomputable def CalkinUnitsZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : Subgroup (CalkinUnits E) :=
  (Units.map (calkinMk E).toMonoidHom).range

/-- The canonical surjective homomorphism `π_GL : GL(E) →* Q(E)ˣ₀`. -/
noncomputable def calkinProjGL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : BoundedGL E →* CalkinUnitsZero E :=
  (Units.map (calkinMk E).toMonoidHom).rangeRestrict

end CalkinInstances

/-- The space `Φ(E)` of bounded Fredholm operators on `E` with the operator-norm topology. -/
abbrev Fredholm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  { T : E →L[ℝ] E // T.IsFredholm }

/-- The Fredholm index `ind(T) = dim ker(T) - dim coker(T) ∈ ℤ`. -/
noncomputable def fredholmIndex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Fredholm E) : ℤ :=
  (Module.finrank ℝ (LinearMap.ker T.1.toLinearMap) : ℤ) -
    (Module.finrank ℝ (E ⧸ LinearMap.range T.1.toLinearMap) : ℤ)

/-- The space `Φ₀(E)` of index-`0` Fredholm operators on `E`. -/
abbrev FredholmZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  { T : Fredholm E // fredholmIndex T = 0 }

/-- The identity operator as a Fredholm operator. -/
def idFredholm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Fredholm E :=
  ⟨ContinuousLinearMap.id ℝ E, by
    refine ⟨Topology.IsEmbedding.id.isStrictMap, ?_, ?_, ?_, ?_⟩
    · simp
    · change FiniteDimensional ℝ (LinearMap.ker (LinearMap.id (R := ℝ) (M := E)))
      rw [LinearMap.ker_id]
      infer_instance
    · change (LinearMap.range (LinearMap.id (R := ℝ) (M := E))).CoFG
      rw [LinearMap.range_id]
      infer_instance
    · change (LinearMap.ker (LinearMap.id (R := ℝ) (M := E))).ClosedComplemented
      rw [LinearMap.ker_id]
      exact ⟨0, fun x => Subsingleton.elim _ _⟩⟩

/-- The identity operator as an index-`0` Fredholm operator. -/
def idFredholmZero (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : FredholmZero E :=
  ⟨idFredholm E, by
    unfold fredholmIndex idFredholm
    change (Module.finrank ℝ (LinearMap.ker (LinearMap.id (R := ℝ) (M := E))) : ℤ) -
      (Module.finrank ℝ (E ⧸ LinearMap.range (LinearMap.id (R := ℝ) (M := E))) : ℤ) = 0
    rw [LinearMap.ker_id, LinearMap.range_id, finrank_bot]
    have : Subsingleton (E ⧸ (⊤ : Submodule ℝ E)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton]
    rfl⟩

/-- A locally trivial principal `G`-bundle `G → P → B` for topological groups `G` and `P`
with structure inclusion `i : G →* P` and projection `p : P → B`. -/
def IsPrincipalGroupBundle {G P B : Type*}
    [Group G] [Group P] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace B]
    (i : G →* P) (p : P → B) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ Φ : (p ⁻¹' U) ≃ₜ U × G,
      (∀ x : p ⁻¹' U, (Φ x).1.1 = p x.1) ∧
      (∀ (x : p ⁻¹' U) (g : G) (hxg : x.1 * i g ∈ p ⁻¹' U),
        Φ ⟨x.1 * i g, hxg⟩ = ((Φ x).1, (Φ x).2 * g))

/-- The map on `n`-th homotopy groups induced by a continuous basepoint-preserving map. -/
noncomputable def mapPi {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (n : ℕ) (f : C(X, Y)) (hf : f x = y) :
    π_ n X x → π_ n Y y :=
  Quotient.map
    (fun g : GenLoop (Fin n) X x =>
      (⟨f.comp g.1, fun t ht => by
        change f (g.1 t) = y
        rw [g.2 t ht, hf]⟩ : GenLoop (Fin n) Y y))
    (by
      intro g₁ g₂ ⟨H⟩
      refine ⟨{
        toFun := fun p => f (H p)
        continuous_toFun := f.continuous.comp H.continuous
        map_zero_left := fun t => by
          change f (H (0, t)) = f (g₁.1 t)
          rw [H.apply_zero]
        map_one_left := fun t => by
          change f (H (1, t)) = f (g₂.1 t)
          rw [H.apply_one]
        prop' := fun s t ht => by
          change f (H (s, t)) = f (g₁.1 t)
          rw [H.eq_fst s ht] }⟩)

section Stabilization

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coordinate projection `H →L[ℝ] ℝ^k` onto the first `k` vectors of a Hilbert basis `b`. -/
noncomputable def projFin (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    H →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin k => innerSL ℝ (b i))

/-- Coordinate inclusion `ℝ^k →L[ℝ] H` onto the first `k` vectors of a Hilbert basis `b`. -/
noncomputable def inclFin (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] H :=
  ∑ i : Fin k,
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).smulRight
      (b i)

/-- Extend `A : B(ℝ^k)` to `H` by acting as `A` on `span {b 0, ..., b (k-1)}` and as the
identity on its orthogonal complement. -/
noncomputable def embedOp (b : HilbertBasis ℕ ℝ H) (k : ℕ)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H +
    (inclFin b k).comp ((A - ContinuousLinearMap.id ℝ _).comp (projFin b k))

/-- Embed `GL(ℝ^k)` into `GL_c(H)` via a Hilbert basis `b`. -/
noncomputable def embedGL (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    BoundedGL (EuclideanSpace ℝ (Fin k)) →* GLc H where
  toFun A :=
    ⟨{ val := embedOp b k A.1
       inv := embedOp b k A⁻¹.1
       val_inv := by
         have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFin b k (inclFin b k v) = v := by
           intro v; ext i
           simp [projFin, inclFin, map_sum, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj]
         ext1 x
         change embedOp b k A.1 (embedOp b k A⁻¹.1 x) = x
         have hmul : A.1 (A⁻¹.1 (projFin b k x)) = projFin b k x :=
           congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
             f (projFin b k x)) A.mul_inv
         simp only [embedOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
           add_apply, sub_apply, id_eq, map_add, map_sub, hpi, hmul]
         abel
       inv_val := by
         have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFin b k (inclFin b k v) = v := by
           intro v; ext i
           simp [projFin, inclFin, map_sum, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj]
         ext1 x
         change embedOp b k A⁻¹.1 (embedOp b k A.1 x) = x
         have hmul : A⁻¹.1 (A.1 (projFin b k x)) = projFin b k x :=
           congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
             f (projFin b k x)) A.inv_mul
         simp only [embedOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
           add_apply, sub_apply, id_eq, map_add, map_sub, hpi, hmul]
         abel }, by
      show Units.map (calkinMk H).toMonoidHom _ = 1
      ext
      change Submodule.Quotient.mk (p := compactSubmodule H) (embedOp b k A.1) =
        Submodule.Quotient.mk (p := compactSubmodule H) 1
      rw [Submodule.Quotient.eq]
      show IsCompactOperator ((embedOp b k A.1 - 1 : H →L[ℝ] H) : H → H)
      have hsub : (embedOp b k A.1 - 1 : H →L[ℝ] H) =
          (inclFin b k).comp ((A.1 - ContinuousLinearMap.id ℝ _).comp (projFin b k)) := by
        unfold embedOp
        change (1 + (inclFin b k).comp ((A.1 - ContinuousLinearMap.id ℝ _).comp (projFin b k))) - 1 = _
        exact add_sub_cancel_left _ _
      rw [hsub]
      have hid : IsCompactOperator (_root_.id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :=
        isCompactOperator_id
      exact (hid.comp_clm ((A.1 - ContinuousLinearMap.id ℝ _).comp (projFin b k))).clm_comp
        (inclFin b k)⟩
  map_one' := by
    ext1; ext1; ext1 x
    simp [embedOp]
  map_mul' A B := by
    ext1; ext1; ext1 x
    have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFin b k (inclFin b k v) = v := by
      intro v; ext i
      simp [projFin, inclFin, map_sum, orthonormal_iff_ite.mp b.orthonormal, Fin.val_inj]
    change embedOp b k (A.1 * B.1) x = embedOp b k A.1 (embedOp b k B.1 x)
    simp only [embedOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
      add_apply, sub_apply, id_eq, map_add, map_sub, hpi]
    have hmul : (A.1 * B.1) (projFin b k x) = A.1 (B.1 (projFin b k x)) := rfl
    rw [hmul]
    abel

/-- Continuous version of `embedGL b k`. -/
noncomputable def embedGLCont (b : HilbertBasis ℕ ℝ H) (k : ℕ) :
    C(BoundedGL (EuclideanSpace ℝ (Fin k)), GLc H) where
  toFun := embedGL b k
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Units.isOpenEmbedding_val.isEmbedding.continuous_iff).mpr ?_
    change Continuous (fun A : BoundedGL (EuclideanSpace ℝ (Fin k)) => embedOp b k A.1)
    unfold embedOp
    have hval : Continuous (fun A : BoundedGL (EuclideanSpace ℝ (Fin k)) => A.1) :=
      Units.isOpenEmbedding_val.continuous
    fun_prop

/-- Coordinate projection `ℝ^m →L[ℝ] ℝ^k` for `k ≤ m`. -/
noncomputable def projFinLe {k m : ℕ} (h : k ≤ m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin k =>
      ContinuousLinearMap.proj (R := ℝ) (Fin.castLE h i)).comp
      (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Coordinate inclusion `ℝ^k →L[ℝ] ℝ^m` for `k ≤ m`. -/
noncomputable def inclFinLe {k m : ℕ} (_h : k ≤ m) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun j : Fin m =>
      if hj : j.1 < k then
        ContinuousLinearMap.proj (R := ℝ) ⟨j.1, hj⟩
      else 0).comp
      (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Stabilization operator `B(ℝ^k) → B(ℝ^m)` for `k ≤ m` extending by identity on extra coords. -/
noncomputable def stabOp {k m : ℕ} (h : k ≤ m)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ _ +
    (inclFinLe h).comp ((A - ContinuousLinearMap.id ℝ _).comp (projFinLe h))

/-- Stabilization homomorphism `GL(ℝ^k) →* GL(ℝ^m)` for `k ≤ m`. -/
noncomputable def stabGL {k m : ℕ} (h : k ≤ m) :
    BoundedGL (EuclideanSpace ℝ (Fin k)) →* BoundedGL (EuclideanSpace ℝ (Fin m)) where
  toFun A :=
    { val := stabOp h A.1
      inv := stabOp h A⁻¹.1
      val_inv := by
        have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFinLe h (inclFinLe h v) = v := by
          intro v; ext i
          simp [projFinLe, inclFinLe]
        ext1 x
        change stabOp h A.1 (stabOp h A⁻¹.1 x) = x
        have hmul : A.1 (A⁻¹.1 (projFinLe h x)) = projFinLe h x :=
          congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
            f (projFinLe h x)) A.mul_inv
        simp only [stabOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
          add_apply, sub_apply, id_eq, map_add, map_sub, hpi, hmul]
        abel
      inv_val := by
        have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFinLe h (inclFinLe h v) = v := by
          intro v; ext i
          simp [projFinLe, inclFinLe]
        ext1 x
        change stabOp h A⁻¹.1 (stabOp h A.1 x) = x
        have hmul : A⁻¹.1 (A.1 (projFinLe h x)) = projFinLe h x :=
          congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
            f (projFinLe h x)) A.inv_mul
        simp only [stabOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
          add_apply, sub_apply, id_eq, map_add, map_sub, hpi, hmul]
        abel }
  map_one' := by
    ext1; ext1 x
    simp [stabOp]
  map_mul' A B := by
    ext1; ext1 x
    have hpi : ∀ v : EuclideanSpace ℝ (Fin k), projFinLe h (inclFinLe h v) = v := by
      intro v; ext i
      simp [projFinLe, inclFinLe]
    change stabOp h (A.1 * B.1) x = stabOp h A.1 (stabOp h B.1 x)
    simp only [stabOp, ContinuousLinearMap.coe_id', ContinuousLinearMap.comp_apply,
      add_apply, sub_apply, id_eq, map_add, map_sub, hpi]
    have hmul : (A.1 * B.1) (projFinLe h x) = A.1 (B.1 (projFinLe h x)) := rfl
    rw [hmul]
    abel

/-- Continuous version of `stabGL h`. -/
noncomputable def stabGLCont {k m : ℕ} (h : k ≤ m) :
    C(BoundedGL (EuclideanSpace ℝ (Fin k)), BoundedGL (EuclideanSpace ℝ (Fin m))) where
  toFun := stabGL h
  continuous_toFun := by
    refine (Units.isOpenEmbedding_val.isEmbedding.continuous_iff).mpr ?_
    change Continuous (fun A : BoundedGL (EuclideanSpace ℝ (Fin k)) => stabOp h A.1)
    unfold stabOp
    have hval : Continuous (fun A : BoundedGL (EuclideanSpace ℝ (Fin k)) => A.1) :=
      Units.isOpenEmbedding_val.continuous
    fun_prop

end Stabilization

theorem main :
    -- 1. Universal Calkin–Fredholm principal bundle for every real Hilbert space `E`
    (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
      (∀ T : E →L[ℝ] E, T.IsFredholm ↔ IsUnit (calkinMk E T)) ∧
      (∀ u : CalkinUnits E, u ∈ CalkinUnitsZero E ↔
        ∃ T : FredholmZero E, calkinMk E T.1.1 = u.1) ∧
      Nonempty (Fredholm E ≃ₕ CalkinUnits E) ∧
      Nonempty (FredholmZero E ≃ₕ CalkinUnitsZero E) ∧
      IsPrincipalGroupBundle (GLc E).subtype (calkinProjGL E)) ∧
    -- 2. Finite-dimensional regime: base collapses (`Φ(V)` contractible), fiber `GL_c(V) = GL(V)` nontrivial
    (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
        [FiniteDimensional ℝ V],
      0 < Module.finrank ℝ V →
        Subsingleton (Calkin V) ∧
        GLc V = ⊤ ∧
        (∀ T : V →L[ℝ] V, T.IsFredholm) ∧
        (∀ T : Fredholm V, fredholmIndex T = 0) ∧
        ContractibleSpace (Fredholm V) ∧
        ¬ PathConnectedSpace (BoundedGL V) ∧
        ¬ ContractibleSpace (BoundedGL V)) ∧
    -- 3. Infinite-dimensional separable regime: total space `GL(H)` collapses (Kuiper), so the same
    --    principal bundle makes `Φ₀(H) ≃ₕ Q(H)ˣ₀` a classifying space `B(GL_c(H)) ≃ B(lim GL(ℝ^k))`
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℝ H →
        ContractibleSpace (BoundedGL H) ∧
        Continuous (fredholmIndex (E := H)) ∧
        Function.Surjective (fredholmIndex (E := H)) ∧
        (∀ S T : Fredholm H,
          (S.1.comp T.1).IsFredholm ∧
          ∀ h : (S.1.comp T.1).IsFredholm,
            fredholmIndex ⟨S.1.comp T.1, h⟩ = fredholmIndex S + fredholmIndex T) ∧
        Nonempty (Fredholm H ≃ₕ ℤ × FredholmZero H) ∧
        (∀ n : ℕ,
          Nonempty (π_ (n + 1) (FredholmZero H) (idFredholmZero H) ≃ π_ n (GLc H) 1)) ∧
        (∀ (b : HilbertBasis ℕ ℝ H) (n : ℕ),
          (∀ x : π_ n (GLc H) 1,
            ∃ (k : ℕ) (y : π_ n (BoundedGL (EuclideanSpace ℝ (Fin k))) 1),
              mapPi n (embedGLCont b k) (map_one (embedGL b k)) y = x) ∧
          (∀ (k : ℕ) (y₁ y₂ : π_ n (BoundedGL (EuclideanSpace ℝ (Fin k))) 1),
            mapPi n (embedGLCont b k) (map_one (embedGL b k)) y₁ =
              mapPi n (embedGLCont b k) (map_one (embedGL b k)) y₂ →
            ∃ (m : ℕ) (h : k ≤ m),
              mapPi n (stabGLCont h) (map_one (stabGL h)) y₁ =
                mapPi n (stabGLCont h) (map_one (stabGL h)) y₂)) ∧
        Nonempty (ZerothHomotopy (GLc H) ≃ ZMod 2) ∧
        Nonempty (FundamentalGroup (FredholmZero H) (idFredholmZero H) ≃ ZMod 2) ∧
        ¬ ContractibleSpace (FredholmZero H) ∧
        ¬ ContractibleSpace (Fredholm H)) := by
  sorry

end OMA.S_mo_338468
