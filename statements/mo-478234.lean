import Mathlib

/-!
# Galois Cohomology mod 2 of iterated Laurent series

Source https://mathoverflow.net/questions/478234
Asker GreginGre

Question 2 asks whether, in every positive degree j, the cup products of the
Kummer classes of j distinct Laurent variables form an F₂-basis of the
Galois cohomology of the union field.

The sentence defining F as the union of the F_n uses the constant-series
inclusions. We use their field direct limit. Including the initial stage
F₀ = k in the direct system gives the same union. Index i : ℕ labels X_{i+1},
the monomial of exponent one at stage i+1.
In the basis sentence of Question 2, the condition |I| = j gives the indexing
family of all j-element subsets of the positive integers. We represent them
by finsets and take cup factors in increasing order in the definition of (X_I).
The assumption that the characteristic differs from two makes μ₂ trivial
as a Galois module. The coefficient μ₂ in H^j(F, μ₂) and its tensor powers in
the cup product are identified with discrete ZMod 2 via 1 ↦ 0 and −1 ↦ 1.
We use continuous homogeneous cochains on the absolute Galois group with
its Krull topology. The Kummer character records whether an automorphism
fixes a chosen square root, and the homogeneous cup product evaluates the
successive characters on successive quotients of adjacent group entries.
The homogeneous differential sums all deletions of one group entry, with
all signs equal to one in ZMod 2. To express the range j ≥ 1 from Question 2
we write j = n+1. In that degree, cohomology is the image of the cocycles
in cochains modulo coboundaries. The basis vectors are specified by their
representatives in this quotient.

Controls. Over F₂, computed the image of inflation from (ℤ/2)^r to
(ℤ/4)^r using the inhomogeneous cochain differential for r = 1, 2, 3
and j = 1, 2. In each case the ordered coordinate cups were independent
modulo coboundaries and spanned the image. Its degree-one and degree-two
dimensions were respectively (1, 0), (2, 1), and (3, 3). This checks the
cup indexing on finite group quotients.

Not stated here: Question 1 concerns finite stages. The injectivity and
inverse-limit questions concern the proposed approach to Question 2.
-/

namespace OMA.S_mo_478234

open scoped BigOperators

universe u

noncomputable def fieldStage (k : Type u) [Field k] : ℕ → Σ K : Type u, Field K
  | 0 => ⟨k, inferInstance⟩
  | n + 1 =>
    let prev := fieldStage k n
    letI : Field prev.1 := prev.2
    ⟨LaurentSeries prev.1, inferInstance⟩

abbrev stage (k : Type u) [Field k] (n : ℕ) := (fieldStage k n).1

noncomputable instance (k : Type u) [Field k] (n : ℕ) : Field (stage k n) :=
  (fieldStage k n).2

noncomputable def constantInclusion (k : Type*) [Field k] (n : ℕ) :
    stage k n →+* stage k (n + 1) :=
  algebraMap (stage k n) (LaurentSeries (stage k n))

noncomputable def extendInclusion (k : Type*) [Field k] (i : ℕ) {n : ℕ}
    (f : stage k i →+* stage k n) : stage k i →+* stage k (n + 1) :=
  (constantInclusion k n).comp f

noncomputable def inclusion (k : Type*) [Field k] (i j : ℕ) (h : i ≤ j) :
    stage k i →+* stage k j :=
  Nat.leRecOn h (extendInclusion k i) (RingHom.id _)

instance (k : Type*) [Field k] : DirectedSystem (stage k) (inclusion k · · ·) where
  map_self i x := by
    have h : inclusion k i i le_rfl = RingHom.id (stage k i) :=
      @Nat.leRecOn_self (fun n => stage k i →+* stage k n) i
        (@extendInclusion _ _ i) (RingHom.id _)
    rw [h]
    rfl
  map_map l j i hij hjl x := by
    induction l, hjl using Nat.le_induction with
    | base =>
      have h : inclusion k j j le_rfl = RingHom.id (stage k j) :=
        @Nat.leRecOn_self (fun n => stage k j →+* stage k n) j
          (@extendInclusion _ _ j) (RingHom.id _)
      rw [h]
      rfl
    | succ l hjl ih =>
      have h₁ : inclusion k j (l + 1) (Nat.le_succ_of_le hjl) =
          (constantInclusion k l).comp (inclusion k j l hjl) :=
        @Nat.leRecOn_succ (fun n => stage k j →+* stage k n) j l hjl _
          (@extendInclusion _ _ j) (RingHom.id _)
      have h₂ : inclusion k i (l + 1) (hij.trans (Nat.le_succ_of_le hjl)) =
          (constantInclusion k l).comp (inclusion k i l (hij.trans hjl)) :=
        @Nat.leRecOn_succ (fun n => stage k i →+* stage k n) i l (hij.trans hjl) _
          (@extendInclusion _ _ i) (RingHom.id _)
      rw [h₁, h₂]
      exact congrArg (constantInclusion k l) ih

abbrev unionField (k : Type*) [Field k] := DirectLimit (stage k) (inclusion k)

noncomputable def variableInUnion (k : Type*) [Field k] (i : ℕ) : unionField k :=
  DirectLimit.Ring.of (stage k) (inclusion k) (i + 1)
    (HahnSeries.single (1 : ℤ) (1 : stage k i))

abbrev absoluteGalois (F : Type*) [Field F] := SeparableClosure F ≃ₐ[F] SeparableClosure F

section Cochains

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def invariantCochains (n : ℕ) :
    Submodule (ZMod 2) C(Fin (n + 1) → G, ZMod 2) where
  carrier := { f | ∀ (a : G) (x : Fin (n + 1) → G), f (fun i => a * x i) = f x }
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x
    change f (fun i => a * x i) + g (fun i => a * x i) = f x + g x
    rw [hf a x, hg a x]
  smul_mem' := by
    intro r f hf a x
    change r • f (fun i => a * x i) = r • f x
    rw [hf a x]

abbrev Cochain (n : ℕ) := invariantCochains G n

def face (n : ℕ) (i : Fin (n + 2)) : C((Fin (n + 2) → G), (Fin (n + 1) → G)) :=
  ⟨fun x k => x (i.succAbove k), continuous_pi fun k => continuous_apply (i.succAbove k)⟩

noncomputable def differential (n : ℕ) : Cochain G n →ₗ[ZMod 2] Cochain G (n + 1) where
  toFun f := ⟨∑ i : Fin (n + 2), f.val.comp (face G n i), by
    intro a x
    simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, face,
      ContinuousMap.coe_mk]
    exact Finset.sum_congr rfl fun i _ => f.property a (fun k => x (i.succAbove k))⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' r f := by
    apply Subtype.ext
    ext x
    simp [Finset.smul_sum]

/-- Continuous cohomology in degree n+1 with trivial mod-two coefficients. -/
noncomputable abbrev cohomology (n : ℕ) :=
  (LinearMap.ker (differential G (n + 1))).map
    (LinearMap.range (differential G n)).mkQ

end Cochains

noncomputable def kummerCharacter (F : Type*) [Field F] [NeZero (2 : F)]
    (x : F) : C(absoluteGalois F, ZMod 2) := by
  classical
  haveI : NeZero (↑(2 : ℕ) : SeparableClosure F) := ⟨by
    rw [← map_natCast (algebraMap F (SeparableClosure F)) 2]
    exact (map_ne_zero (algebraMap F (SeparableClosure F))).2 (NeZero.ne (2 : F))⟩
  let r := (IsSepClosed.exists_pow_nat_eq (algebraMap F (SeparableClosure F) x) 2).choose
  let S : Subgroup (absoluteGalois F) := MulAction.stabilizer (absoluteGalois F) r
  have hS : IsOpen (S : Set (absoluteGalois F)) := stabilizer_isOpen_of_isIntegral r
  have hc : IsClopen (S : Set (absoluteGalois F)) :=
    ⟨(⟨S, hS⟩ : OpenSubgroup (absoluteGalois F)).isClosed, hS⟩
  exact ⟨(S : Set (absoluteGalois F))ᶜ.indicator (fun _ => 1),
    hc.compl.continuous_indicator continuous_const⟩

noncomputable def symbolCochain (F : Type*) [Field F] [NeZero (2 : F)] (j : ℕ)
    (x : Fin j → F) : Cochain (absoluteGalois F) j := by
  let χ := fun i => kummerCharacter F (x i)
  refine ⟨⟨fun g => ∏ i : Fin j, χ i ((g i.castSucc)⁻¹ * g i.succ), ?_⟩, ?_⟩
  · exact continuous_finsetProd _ fun i _ =>
      (χ i).continuous.comp ((continuous_apply i.castSucc).inv.mul (continuous_apply i.succ))
  · intro a g
    change (∏ i : Fin j, χ i ((a * g i.castSucc)⁻¹ * (a * g i.succ))) =
      ∏ i : Fin j, χ i ((g i.castSucc)⁻¹ * g i.succ)
    simp [mul_assoc]

theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] [NeZero (2 : k)] (n : ℕ),
      let F := unionField k
      letI : NeZero (2 : F) :=
        ⟨by
          let f := DirectLimit.Ring.of (stage k) (inclusion k) 0
          change (2 : unionField k) ≠ 0
          rw [← map_ofNat f 2]
          exact (map_ne_zero f).2 (NeZero.ne (2 : k))⟩
      let G := absoluteGalois F
      ∃ b : Module.Basis {s : Finset ℕ // s.card = n + 1} (ZMod 2) (cohomology G n),
        ∀ I, (b I).val = (LinearMap.range (differential G n)).mkQ
          (symbolCochain F (n + 1) (fun i =>
            variableInUnion k (I.val.orderEmbOfFin I.property i))) := by
  sorry

end OMA.S_mo_478234
