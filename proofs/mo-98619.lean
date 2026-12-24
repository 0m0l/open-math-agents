import OMAStatements.S_mo_98619
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Localization.Cardinality

open Cardinal Function
open scoped nonZeroDivisors

universe u v w

namespace Luroth

noncomputable section

private abbrev RF (F : Type u) (I : Type v) [Field F] :=
  FractionRing (MvPolynomial I F)

private def indet {F : Type u} {I : Type v} [Field F] (i : I) : RF F I :=
  algebraMap (MvPolynomial I F) (RF F I) (MvPolynomial.X i)

private theorem variable_ne_zero {F : Type u} {I : Type v} [Field F] (i : I) :
    (indet i : RF F I) ≠ 0 :=
  by simpa only [indet, map_zero] using
    (IsFractionRing.injective (MvPolynomial I F) (RF F I)).ne
      (MvPolynomial.X_ne_zero (R := F) (s := i))

private theorem variable_injective {F : Type u} {I : Type v} [Field F] :
    Injective (indet (F := F) (I := I)) :=
  (IsFractionRing.injective (MvPolynomial I F) (RF F I)).comp MvPolynomial.X_injective

private def renameRF {F : Type u} {I : Type v} {J : Type w} [Field F] (e : I ↪ J) :
    RF F I →+* RF F J :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial J F) (RF F J)).comp (MvPolynomial.rename e).toRingHom)
    ((IsFractionRing.injective (MvPolynomial J F) (RF F J)).comp
      (MvPolynomial.rename_injective e e.injective))

@[simp] private theorem renameRF_algebraMap {F : Type u} {I : Type v} {J : Type w}
    [Field F] (e : I ↪ J) (p : MvPolynomial I F) :
    renameRF e (algebraMap _ (RF F I) p) = algebraMap _ (RF F J) (MvPolynomial.rename e p) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem renameRF_variable {F : Type u} {I : Type v} {J : Type w}
    [Field F] (e : I ↪ J) (i : I) :
    renameRF e (indet i : RF F I) = (indet (e i) : RF F J) := by
  simp [indet]

private theorem renameRF_comp {F : Type u} {I : Type v} {J : Type v} {K : Type v}
    [Field F] (e : I ↪ J) (d : J ↪ K) :
    (renameRF (F := F) d).comp (renameRF e) = renameRF (e.trans d) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
  intro p
  simp [MvPolynomial.rename_rename, Function.Embedding.trans, Function.comp_def]

private theorem countable_of_prime {F : Type u} [Field F]
    (h : (⊥ : Subfield F) = ⊤) : Countable F := by
  have hsurj : Surjective (fun p : ℤ × ℤ => (p.1 : F) / (p.2 : F)) := by
    intro x
    have hx : x ∈ Subfield.closure (∅ : Set F) := by
      rw [Subfield.closure_empty, h]
      trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hx
    rw [Subring.closure_empty] at ha hb
    obtain ⟨m, rfl⟩ := Subring.mem_bot.mp ha
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hb
    exact ⟨(m, n), rfl⟩
  exact Function.Surjective.countable hsurj

private theorem cardRF {F : Type u} {I : Type v} [Field F] [Countable F] [Infinite I] :
    #(RF F I) = lift.{u} #I := by
  rw [Cardinal.mk_fractionRing, MvPolynomial.cardinalMk_eq_max_lift]
  have hi : ℵ₀ ≤ lift.{u} #I := Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk I)
  have hf : lift.{v} #F ≤ ℵ₀ := by
    simpa using Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α := F))
  rw [sup_eq_right.mpr (hf.trans hi), sup_eq_left.mpr hi]

private def sumRight (I : Type v) (J : Type w) : J ↪ I ⊕ J :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def baseMap {K : Type u} {I : Type v} [Field K] : K →+* RF K I :=
  (algebraMap (MvPolynomial I K) (RF K I)).comp MvPolynomial.C

private def splitPoly {F : Type u} {I : Type v} {J : Type w} [Field F] :
    MvPolynomial (I ⊕ J) F →+* MvPolynomial I (RF F J) :=
  (MvPolynomial.map (algebraMap (MvPolynomial J F) (RF F J))).comp
    (MvPolynomial.sumAlgEquiv F I J).toRingEquiv.toRingHom

private theorem splitPoly_injective {F : Type u} {I : Type v} {J : Type w} [Field F] :
    Injective (splitPoly (F := F) (I := I) (J := J)) :=
  (MvPolynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.sumAlgEquiv F I J).injective

private def splitHom {F : Type u} {I : Type v} {J : Type w} [Field F] :
    RF F (I ⊕ J) →+* RF (RF F J) I :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial I (RF F J)) (RF (RF F J) I)).comp splitPoly)
    ((IsFractionRing.injective _ _).comp splitPoly_injective)

private theorem splitHom_poly {F : Type u} {I : Type v} {J : Type w} [Field F]
    (p : MvPolynomial (I ⊕ J) F) :
    splitHom (algebraMap _ (RF F (I ⊕ J)) p) = algebraMap _ (RF (RF F J) I) (splitPoly p) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem splitHom_inl {F : Type u} {I : Type v} {J : Type w} [Field F] (i : I) :
    splitHom (indet (Sum.inl i) : RF F (I ⊕ J)) = (indet i : RF (RF F J) I) := by
  simp [indet, splitHom_poly, splitPoly]

private theorem splitHom_old {F : Type u} {I : Type v} {J : Type w} [Field F] (a : RF F J) :
    splitHom (renameRF (sumRight I J) a) = (baseMap a : RF (RF F J) I) := by
  suffices h : splitHom.comp (renameRF (F := F) (sumRight I J)) = baseMap by
    exact DFunLike.congr_fun h a
  apply IsFractionRing.ringHom_ext (A := MvPolynomial J F)
  intro p
  simp only [RingHom.comp_apply, renameRF_algebraMap, splitHom_poly]
  have eq : (splitPoly (F := F) (I := I) (J := J)).comp
      (MvPolynomial.rename Sum.inr).toRingHom =
      MvPolynomial.C.comp (algebraMap (MvPolynomial J F) (RF F J)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [splitPoly]
    · intro j
      simp [splitPoly]
  exact congrArg (algebraMap (MvPolynomial I (RF F J)) (RF (RF F J) I))
    (DFunLike.congr_fun eq p)

private def splitRF {F : Type u} {I : Type v} {J : Type w} [Field F] :
    RF F (I ⊕ J) ≃+* RF (RF F J) I :=
  RingEquiv.ofBijective splitHom ⟨splitHom.injective, by
    intro z
    let range := (splitHom (F := F) (I := I) (J := J)).fieldRange
    change z ∈ range
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I (RF F J)) z
    have all (r : MvPolynomial I (RF F J)) : algebraMap _ (RF (RF F J) I) r ∈ range := by
      induction r using MvPolynomial.induction_on with
      | C a =>
        exact ⟨renameRF (sumRight I J) a, splitHom_old a⟩
      | add p q hp hq =>
        simpa only [map_add] using range.add_mem hp hq
      | mul_X p i hp =>
        have hi : (indet i : RF (RF F J) I) ∈ range :=
          ⟨indet (Sum.inl i), splitHom_inl i⟩
        simpa only [map_mul, indet] using range.mul_mem hp hi
    exact range.div_mem (all p) (all q)⟩
-- Invert the fresh variables in the localization where each of them is a unit.
section InvertVariables

variable {K : Type u} {I : Type v} [Field K]

private abbrev LaurentDen (K : Type u) (I : Type v) [Field K] :
    Submonoid (MvPolynomial I K) :=
  Submonoid.closure (Set.range MvPolynomial.X)

private abbrev Laurent (K : Type u) (I : Type v) [Field K] :=
  Localization (LaurentDen K I)

private def laurentX (i : I) : (Laurent K I)ˣ :=
  (IsLocalization.map_units (M := LaurentDen K I) (Laurent K I)
    ⟨MvPolynomial.X i, Submonoid.subset_closure ⟨i, rfl⟩⟩).unit

@[simp] private theorem laurentX_val (i : I) :
    (laurentX (K := K) i : Laurent K I) = algebraMap (MvPolynomial I K) _ (MvPolynomial.X i) :=
  IsUnit.unit_spec _

private def laurentBase : K →+* Laurent K I :=
  (algebraMap (MvPolynomial I K) (Laurent K I)).comp MvPolynomial.C

private def inversionValue (c : I → Kˣ) (i : I) : (Laurent K I)ˣ :=
  Units.map (laurentBase (K := K) (I := I)).toMonoidHom (c i) * (laurentX (K := K) i)⁻¹

private def inversionPoly (σ : K →+* K) (c : I → Kˣ) :
    MvPolynomial I K →+* Laurent K I :=
  MvPolynomial.eval₂Hom (laurentBase.comp σ) fun i => inversionValue c i

private def inversionLaurent (σ : K →+* K) (c : I → Kˣ) :
    Laurent K I →+* Laurent K I :=
  IsLocalization.lift (M := LaurentDen K I) (g := inversionPoly σ c) (by
    rintro ⟨p, hp⟩
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      simpa [inversionPoly] using (inversionValue c i).isUnit
    | one => simp
    | mul p q _ _ hp hq => simpa only [map_mul] using hp.mul hq)

private theorem inversionLaurent_poly (σ : K →+* K) (c : I → Kˣ)
    (p : MvPolynomial I K) :
    inversionLaurent σ c (algebraMap _ (Laurent K I) p) = inversionPoly σ c p :=
  IsLocalization.lift_eq _ _

private theorem inversionLaurent_base (σ : K →+* K) (c : I → Kˣ) (a : K) :
    inversionLaurent σ c (laurentBase a) = laurentBase (σ a) := by
  simp [laurentBase, inversionLaurent_poly, inversionPoly]

private theorem inversionLaurent_mul (σ : K →+* K) (c : I → Kˣ) (i : I) :
    inversionLaurent σ c (laurentX (K := K) i) * (laurentX (K := K) i : Laurent K I) =
      laurentBase (c i : K) := by
  have h : inversionLaurent σ c (laurentX (K := K) i) = (inversionValue c i : Laurent K I) := by
    rw [laurentX_val, inversionLaurent_poly, inversionPoly, MvPolynomial.eval₂Hom_X']
  rw [h]
  change ((↑(inversionValue c i * laurentX (K := K) i)) : Laurent K I) = _
  simp only [inversionValue, mul_assoc, inv_mul_cancel, mul_one]
  rfl

private theorem inversionLaurent_involutive (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) :
    Involutive (inversionLaurent σ c) := by
  let f := inversionLaurent σ c
  suffices eq : f.comp f = RingHom.id _ from fun z => DFunLike.congr_fun eq z
  apply IsLocalization.ringHom_ext (M := LaurentDen K I)
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (f (laurentBase a)) = laurentBase a
    rw [inversionLaurent_base, inversionLaurent_base, hσ]
  · intro i
    change f (f (algebraMap _ (Laurent K I) (MvPolynomial.X i))) = _
    rw [← laurentX_val (K := K) i]
    have he := congrArg f (inversionLaurent_mul σ c i)
    rw [map_mul, inversionLaurent_base, hc] at he
    have hu : IsUnit (f (laurentX (K := K) i)) := (laurentX (K := K) i).isUnit.map f
    exact hu.mul_right_cancel (he.trans ((mul_comm _ _).trans (inversionLaurent_mul σ c i)).symm)

private theorem laurentDen_ne_zero (m : LaurentDen K I) : (m : MvPolynomial I K) ≠ 0 := by
  rcases m with ⟨p, hp⟩
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    exact (MvPolynomial.X_ne_zero (R := K) (s := i))
  | one => exact (one_ne_zero : (1 : MvPolynomial I K) ≠ 0)
  | mul p q _ _ hp hq => exact mul_ne_zero hp hq

private def laurentToRF : Laurent K I →+* RF K I :=
  IsLocalization.lift (M := LaurentDen K I)
    (g := algebraMap (MvPolynomial I K) (RF K I))
    (fun m => IsUnit.mk0 _ (by
      simpa only [map_zero] using (IsFractionRing.injective _ (RF K I)).ne (laurentDen_ne_zero m)))

private theorem laurentToRF_poly (p : MvPolynomial I K) :
    laurentToRF (algebraMap _ (Laurent K I) p) = algebraMap _ (RF K I) p :=
  IsLocalization.lift_eq _ _

private theorem laurentToRF_injective : Injective (laurentToRF (K := K) (I := I)) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (LaurentDen K I) laurentToRF).mpr
  intro x y
  rw [laurentToRF_poly, laurentToRF_poly]
  exact ⟨fun hxy => by simpa only [laurentToRF_poly] using congrArg laurentToRF hxy,
    fun h => congrArg (algebraMap (MvPolynomial I K) (Laurent K I))
      ((IsFractionRing.injective _ (RF K I)) h)⟩

private theorem laurentAlg_injective : Injective (algebraMap (MvPolynomial I K) (Laurent K I)) := by
  intro p q h
  apply IsFractionRing.injective _ (RF K I)
  simpa only [laurentToRF_poly] using congrArg laurentToRF h

private def inversionRF (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) : RF K I →+* RF K I :=
  IsFractionRing.lift
    (g := laurentToRF.comp ((inversionLaurent σ c).comp (algebraMap (MvPolynomial I K) (Laurent K I))))
    (laurentToRF_injective.comp ((inversionLaurent_involutive σ hσ c hc).injective.comp
      laurentAlg_injective))

private theorem inversionRF_base (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) (a : K) :
    inversionRF σ hσ c hc (baseMap a) = (baseMap (σ a) : RF K I) := by
  rw [show (baseMap a : RF K I) = algebraMap (MvPolynomial I K) (RF K I) (MvPolynomial.C a) by rfl,
    inversionRF, IsFractionRing.lift_algebraMap]
  change laurentToRF (inversionLaurent σ c (laurentBase a)) = _
  rw [inversionLaurent_base]
  exact laurentToRF_poly (MvPolynomial.C (σ a))

private theorem inversionRF_mul (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) (i : I) :
    inversionRF σ hσ c hc (indet i : RF K I) * indet i = baseMap (c i : K) := by
  simp only [indet, inversionRF, IsFractionRing.lift_algebraMap]
  change laurentToRF (inversionLaurent σ c (algebraMap _ (Laurent K I) (MvPolynomial.X i))) *
    algebraMap _ (RF K I) (MvPolynomial.X i) = _
  rw [← laurentToRF_poly (MvPolynomial.X i), ← map_mul, ← laurentX_val (K := K) i,
    inversionLaurent_mul]
  exact laurentToRF_poly (MvPolynomial.C (c i : K))

private theorem inversionRF_involutive (σ : K →+* K) (hσ : Involutive σ)
    (c : I → Kˣ) (hc : ∀ i, σ (c i : K) = (c i : K)) :
    Involutive (inversionRF σ hσ c hc) := by
  let f := inversionRF σ hσ c hc
  suffices eq : f.comp f = RingHom.id _ from fun z => DFunLike.congr_fun eq z
  apply IsFractionRing.ringHom_ext (A := MvPolynomial I K)
  have extEq : (f.comp f).comp (algebraMap (MvPolynomial I K) (RF K I)) =
      (RingHom.id _).comp (algebraMap (MvPolynomial I K) (RF K I)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (f (baseMap a)) = baseMap a
      rw [inversionRF_base, inversionRF_base, hσ]
    · intro i
      change f (f (indet i)) = indet i
      have he := congrArg f (inversionRF_mul σ hσ c hc i)
      rw [map_mul, inversionRF_base, hc] at he
      have hfi : f (indet i) ≠ 0 := by
        simpa only [map_zero] using f.injective.ne (variable_ne_zero i)
      apply mul_right_cancel₀ hfi
      exact he.trans ((mul_comm _ _).trans (inversionRF_mul σ hσ c hc i)).symm
  exact DFunLike.congr_fun extEq

end InvertVariables
private structure Involution (K : Type*) [Field K] where
  hom : K →+* K
  square : Function.Involutive hom

private def Involution.fixed {K : Type*} [Field K] (σ : Involution K) : Subfield K where
  carrier := {z | σ.hom z = z}
  zero_mem' := σ.hom.map_zero
  one_mem' := σ.hom.map_one
  add_mem' := by intro a b ha hb; change σ.hom a = a at ha; change σ.hom b = b at hb
                 change σ.hom (a + b) = a + b; rw [map_add, ha, hb]
  mul_mem' := by intro a b ha hb; change σ.hom a = a at ha; change σ.hom b = b at hb
                 change σ.hom (a * b) = a * b; rw [map_mul, ha, hb]
  neg_mem' := by intro a ha; change σ.hom a = a at ha
                 change σ.hom (-a) = -a; rw [map_neg, ha]
  inv_mem' := by intro a ha; change σ.hom a = a at ha
                 change σ.hom a⁻¹ = a⁻¹; rw [map_inv₀, ha]

private theorem norm_witness {K : Type*} [Field K]
    (σ : Involution K) (s : K) (hs : σ.hom s = 1 - s) (hn : s ≠ 1 - s)
    (z : K) :
    ∃ a ∈ σ.fixed, ∃ b ∈ σ.fixed,
      a ^ 2 + a * b - (s ^ 2 - s) * b ^ 2 = z * σ.hom z := by
  let b := (z - σ.hom z) / (s - σ.hom s)
  have hb : σ.hom b = b := by
    dsimp [b]
    rw [map_div₀, map_sub, map_sub, σ.square, σ.square, ← neg_sub z (σ.hom z),
      ← neg_sub s (σ.hom s), neg_div_neg_eq]
  let a := z - s * b
  have hdiff : s - σ.hom s ≠ 0 := sub_ne_zero.mpr (hs ▸ hn)
  have he : (s - σ.hom s) * b = z - σ.hom z := by
    dsimp [b]
    rw [mul_comm, div_mul_cancel₀ _ hdiff]
  have hza : a + s * b = z := by dsimp [a]; ring
  have hzb : a + σ.hom s * b = σ.hom z := by
    dsimp [a]
    linear_combination -he
  have ha : σ.hom a = a := by
    dsimp [a]
    rw [map_sub, map_mul, hb]
    dsimp [a] at hzb
    linear_combination -hzb
  refine ⟨a, ha, b, hb, ?_⟩
  calc
    _ = (a + s * b) * (a + σ.hom s * b) := by rw [hs]; ring
    _ = _ := by rw [hza, hzb]

private theorem no_fixed_root {K : Type*} [Field K] (σ : Involution K)
    (s : K) (hs : σ.hom s = 1 - s) (hn : s ≠ 1 - s)
    {r : K} (hr : r ∈ σ.fixed) : r ^ 2 - r ≠ s ^ 2 - s := by
  intro he
  have hz : (r - s) * (r - (1 - s)) = 0 := by linear_combination he
  change σ.hom r = r at hr
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero.mp h, hs] at hr
    exact hn hr.symm
  · have hrs := sub_eq_zero.mp h
    rw [hrs, map_sub, map_one, hs] at hr
    exact hn (by linear_combination hr)

private def initialPoly {F : Type u} {X : Type v} [Field F] :
    MvPolynomial (Option X) F →+* MvPolynomial (Option X) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun
    | none => 1 - MvPolynomial.X none
    | some x => MvPolynomial.X (some x))

private theorem initialPoly_square {F : Type u} {X : Type v} [Field F] :
    Involutive (initialPoly (F := F) (X := X)) := by
  suffices eq : (initialPoly (F := F) (X := X)).comp initialPoly = RingHom.id _ from
    fun z => DFunLike.congr_fun eq z
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [initialPoly]
  · intro x
    cases x <;> simp [initialPoly]

private def initialHom {F : Type u} {X : Type v} [Field F] :
    RF F (Option X) →+* RF F (Option X) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Option X) F) (RF F (Option X))).comp initialPoly)
    ((IsFractionRing.injective _ _).comp initialPoly_square.injective)

private theorem initialHom_poly {F : Type u} {X : Type v} [Field F]
    (p : MvPolynomial (Option X) F) :
    initialHom (algebraMap _ (RF F (Option X)) p) =
      algebraMap _ (RF F (Option X)) (initialPoly p) :=
  IsFractionRing.lift_algebraMap _ _

private def initial {F : Type u} {X : Type v} [Field F] : Involution (RF F (Option X)) :=
  ⟨initialHom, by
    suffices eq : (initialHom (F := F) (X := X)).comp initialHom = RingHom.id _ from
      fun z => DFunLike.congr_fun eq z
    apply IsFractionRing.ringHom_ext (A := MvPolynomial (Option X) F)
    intro q
    simp only [RingHom.comp_apply, RingHom.id_apply, initialHom_poly]
    rw [show initialPoly (initialPoly q) = q from initialPoly_square q]⟩

private theorem initial_none {F : Type u} {X : Type v} [Field F] :
    initial.hom (indet none : RF F (Option X)) = 1 - indet none := by
  simp [initial, indet, initialHom_poly, initialPoly]

private theorem initial_some {F : Type u} {X : Type v} [Field F] (x : X) :
    (indet (some x) : RF F (Option X)) ∈ initial.fixed := by
  change initial.hom (indet (some x) : RF F (Option X)) = _
  simp [initial, indet, initialHom_poly, initialPoly]

private theorem initial_distinct {F : Type u} {X : Type v} [Field F] :
    (indet none : RF F (Option X)) ≠ 1 - indet none := by
  intro he
  have pe : (MvPolynomial.X none : MvPolynomial (Option X) F) = 1 - MvPolynomial.X none :=
    (IsFractionRing.injective _ (RF F (Option X))) (by simpa [indet] using he)
  have ev := congrArg (MvPolynomial.eval (fun _ : Option X => (0 : F))) pe
  simpa using ev

private def coeffFor {K : Type*} {I : Type*} [Field K] (σ : Involution K)
    (e : K ↪ I) (i : I) : Kˣ := by
  classical
  let z := Function.invFun e i
  exact if h : σ.hom z = z ∧ z ≠ 0 then Units.mk0 z h.2 else 1

private theorem coeffFor_fixed {K : Type*} {I : Type*} [Field K] (σ : Involution K)
    (e : K ↪ I) (i : I) :
    σ.hom (coeffFor σ e i : K) = (coeffFor σ e i : K) := by
  dsimp only [coeffFor]
  split
  · rename_i h
    exact h.1
  · simp

private theorem coeffFor_value {K : Type*} {I : Type*} [Field K] (σ : Involution K)
    (e : K ↪ I) (b : K) (hb : b ∈ σ.fixed) (hn : b ≠ 0) :
    (coeffFor σ e (e b) : K) = b := by
  change σ.hom b = b at hb
  simp [coeffFor, Function.leftInverse_invFun e.injective b, hb, hn]

private def nextStage {F : Type u} {I J : Type v} [Field F]
    (σ : Involution (RF F J)) (e : RF F J ↪ I) : Involution (RF F (I ⊕ J)) :=
  let equiv := splitRF (F := F) (I := I) (J := J)
  let f := inversionRF σ.hom σ.square (coeffFor σ e) (coeffFor_fixed σ e)
  ⟨equiv.symm.toRingHom.comp (f.comp equiv.toRingHom), by
    intro z
    change equiv.symm (f (equiv (equiv.symm (f (equiv z))))) = z
    rw [equiv.apply_symm_apply, inversionRF_involutive, equiv.symm_apply_apply]⟩

private theorem nextStage_old {F : Type u} {I J : Type v} [Field F]
    (σ : Involution (RF F J)) (e : RF F J ↪ I) (z : RF F J) :
    (nextStage σ e).hom (renameRF (sumRight I J) z) =
      renameRF (sumRight I J) (σ.hom z) := by
  apply (splitRF (F := F) (I := I) (J := J)).injective
  change splitRF (splitRF.symm (inversionRF σ.hom σ.square (coeffFor σ e) (coeffFor_fixed σ e)
    (splitRF (renameRF (sumRight I J) z)))) = splitRF (renameRF (sumRight I J) (σ.hom z))
  rw [RingEquiv.apply_symm_apply]
  change inversionRF σ.hom σ.square (coeffFor σ e) (coeffFor_fixed σ e)
    (splitHom (renameRF (sumRight I J) z)) = splitHom (renameRF (sumRight I J) (σ.hom z))
  rw [splitHom_old, splitHom_old, inversionRF_base]

private theorem nextStage_norm {F : Type u} {I J : Type v} [Field F]
    (σ : Involution (RF F J)) (e : RF F J ↪ I) (b : RF F J) (hb : b ∈ σ.fixed) :
    ∃ z, z * (nextStage σ e).hom z = renameRF (sumRight I J) b := by
  by_cases bz : b = 0
  · exact ⟨0, by simp [bz]⟩
  refine ⟨indet (Sum.inl (e b)), ?_⟩
  apply (splitRF (F := F) (I := I) (J := J)).injective
  rw [map_mul, mul_comm]
  change splitRF (splitRF.symm (inversionRF σ.hom σ.square (coeffFor σ e) (coeffFor_fixed σ e)
    (splitRF (indet (Sum.inl (e b)))))) * splitRF (indet (Sum.inl (e b))) = _
  rw [RingEquiv.apply_symm_apply]
  change inversionRF σ.hom σ.square (coeffFor σ e) (coeffFor_fixed σ e)
    (splitHom (indet (Sum.inl (e b)))) * splitHom (indet (Sum.inl (e b))) =
      splitHom (renameRF (sumRight I J) b)
  rw [splitHom_inl, inversionRF_mul, splitHom_old, coeffFor_value σ e b hb bz]
-- Each stage adds one block of variables. Every fixed element becomes a norm at the next stage.
private abbrev Level (X : Type v) : ℕ → Type v
  | 0 => Option X
  | n + 1 => X ⊕ Level X n

private def coords {X : Type v} : (n : ℕ) → Level X n → Option (ℕ × X)
  | 0, none => none
  | 0, some x => some (0, x)
  | n + 1, Sum.inl x => some (n + 1, x)
  | n + 1, Sum.inr i => coords n i

private theorem coords_bound {X : Type v} (n : ℕ) (i : Level X n) {k : ℕ} {x : X}
    (h : coords n i = some (k, x)) : k ≤ n := by
  induction n with
  | zero =>
    cases i with
    | none => simp [coords] at h
    | some y =>
      have he := congrArg Prod.fst (Option.some.inj h)
      exact le_of_eq he.symm
  | succ n ih =>
    cases i with
    | inl y =>
      have he := congrArg Prod.fst (Option.some.inj h)
      exact le_of_eq he.symm
    | inr j => exact (ih j h).step

private theorem coords_injective {X : Type v} (n : ℕ) :
    Injective (coords (X := X) n) := by
  induction n with
  | zero =>
    intro a b h
    cases a <;> cases b <;> simp_all [coords]
  | succ n ih =>
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have he := congrArg Prod.snd (Option.some.inj h)
        exact congrArg Sum.inl he
      | inr j =>
        exact (Nat.not_succ_le_self n (coords_bound n j h.symm)).elim
    | inr i =>
      cases b with
      | inl y =>
        exact (Nat.not_succ_le_self n (coords_bound n i h)).elim
      | inr j => exact congrArg Sum.inr (ih h)

private def coordEquiv (X : Type v) [Infinite X] : Option (ℕ × X) ≃ X := by
  apply Classical.choice
  apply Cardinal.eq.mp
  have hp : #(ℕ × X) = #X := by
    simp [Cardinal.mk_prod, Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk X)]
  rw [Cardinal.mk_option, hp, Cardinal.add_one_eq (Cardinal.aleph0_le_mk X)]

private def coordEmbedding (X : Type v) [Infinite X] (n : ℕ) : Level X n ↪ X :=
  (⟨coords n, coords_injective n⟩ : Level X n ↪ Option (ℕ × X)).trans
    (coordEquiv X).toEmbedding

private def inAmbient (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ) :
    RF F (Level X n) →+* RF F X :=
  renameRF (coordEmbedding X n)

private theorem inAmbient_step (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ)
    (a : RF F (Level X n)) :
    inAmbient F X (n + 1) (renameRF (sumRight X (Level X n)) a) = inAmbient F X n a := by
  have eq : (sumRight X (Level X n)).trans (coordEmbedding X (n + 1)) =
      coordEmbedding X n := by
    ext i
    rfl
  exact DFunLike.congr_fun (by simp only [inAmbient, renameRF_comp, eq] :
    (inAmbient F X (n + 1)).comp (renameRF (sumRight X (Level X n))) = inAmbient F X n) a

private def encodeStage (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] (n : ℕ) :
    RF F (Level X n) ↪ X := by
  apply Classical.choice
  apply Cardinal.lift_mk_le'.mp
  have le : #(RF F (Level X n)) ≤ lift.{u} #X :=
    (Cardinal.mk_le_of_injective (inAmbient F X n).injective).trans_eq cardRF
  simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{v}.mpr le

private def actionAt (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    (n : ℕ) → Involution (RF F (Level X n))
  | 0 => initial
  | n + 1 => nextStage (actionAt F X n) (encodeStage F X n)

private def special (X : Type v) : (n : ℕ) → Level X n
  | 0 => none
  | n + 1 => Sum.inr (special X n)

private def sAt (F : Type u) (X : Type v) [Field F] (n : ℕ) : RF F (Level X n) :=
  indet (special X n)

private theorem incl_sAt (F : Type u) (X : Type v) [Field F] (n : ℕ) :
    renameRF (sumRight X (Level X n)) (sAt F X n) = sAt F X (n + 1) := by
  simp [sAt, special, sumRight]

private theorem image_sAt (F : Type u) (X : Type v) [Field F] [Infinite X] (n : ℕ) :
    inAmbient F X n (sAt F X n) = inAmbient F X 0 (sAt F X 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← incl_sAt, inAmbient_step, ih]

private theorem sAt_flip (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] (n : ℕ) :
    (actionAt F X n).hom (sAt F X n) = 1 - sAt F X n := by
  induction n with
  | zero => exact initial_none
  | succ n ih =>
    rw [← incl_sAt]
    change (nextStage (actionAt F X n) (encodeStage F X n)).hom
      (renameRF (sumRight X (Level X n)) (sAt F X n)) = _
    rw [nextStage_old, ih, map_sub, map_one]

private theorem sAt_distinct (F : Type u) (X : Type v) [Field F] (n : ℕ) :
    sAt F X n ≠ 1 - sAt F X n := by
  induction n with
  | zero => exact initial_distinct
  | succ n ih =>
    intro h
    apply ih
    apply (renameRF (F := F) (sumRight X (Level X n))).injective
    simpa only [map_sub, map_one, incl_sAt] using h

private def fixedImage (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (n : ℕ) : Subfield (RF F X) :=
  (actionAt F X n).fixed.map (inAmbient F X n)

private theorem fixedImage_mono (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    Monotone (fixedImage F X) := by
  apply monotone_nat_of_le_succ
  intro n a ha
  obtain ⟨b, hb, rfl⟩ := Subfield.mem_map.mp ha
  apply Subfield.mem_map.mpr
  refine ⟨renameRF (sumRight X (Level X n)) b, ?_, inAmbient_step F X n b⟩
  change (actionAt F X n).hom b = b at hb
  change (nextStage (actionAt F X n) (encodeStage F X n)).hom _ = _
  rw [nextStage_old, hb]

private def witnessField (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    Subfield (RF F X) :=
  ⨆ n, fixedImage F X n

private theorem mem_witnessField {F : Type u} {X : Type v} [Field F] [Countable F]
    [Infinite X] {b : RF F X} :
    b ∈ witnessField F X ↔ ∃ n, b ∈ fixedImage F X n :=
  Subfield.mem_iSup_of_directed (fixedImage_mono F X).directed_le

private theorem witness_card (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    #(witnessField F X) = lift.{u} #X := by
  apply le_antisymm
  · exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq cardRF
  · let f : X → witnessField F X := fun x =>
      ⟨inAmbient F X 0 (indet (some x)),
        mem_witnessField.mpr ⟨0, Subfield.mem_map.mpr ⟨_, initial_some x, rfl⟩⟩⟩
    have inj : Injective f := fun x y h =>
      Option.some.inj (variable_injective ((inAmbient F X 0).injective (congrArg Subtype.val h)))
    apply Cardinal.lift_le.{v}.mp
    simpa only [Cardinal.lift_lift] using Cardinal.lift_mk_le_lift_mk_of_injective inj

private def parameter (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X] :
    witnessField F X :=
  ⟨inAmbient F X 0 (sAt F X 0 ^ 2 - sAt F X 0), mem_witnessField.mpr
    ⟨0, Subfield.mem_map.mpr ⟨_, by
      change (actionAt F X 0).hom (_ ^ 2 - _) = _
      rw [map_sub, map_pow, sAt_flip]
      ring, rfl⟩⟩⟩

private theorem ambient_parameter (F : Type u) (X : Type v) [Field F] [Countable F]
    [Infinite X] (n : ℕ) :
    inAmbient F X n (sAt F X n ^ 2 - sAt F X n) = ↑(parameter F X) := by
  simp only [parameter, map_pow, map_sub, image_sAt]

private theorem parameter_nonsplit (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (r : witnessField F X) : r ^ 2 - r ≠ parameter F X := by
  intro eq
  obtain ⟨n, hn⟩ := mem_witnessField.mp r.property
  obtain ⟨a, ha, ea⟩ := Subfield.mem_map.mp hn
  apply no_fixed_root (actionAt F X n) (sAt F X n) (sAt_flip F X n) (sAt_distinct F X n) ha
  apply (inAmbient F X n).injective
  rw [map_sub, map_pow, ea, ambient_parameter]
  exact congrArg Subtype.val eq

private theorem parameter_norms (F : Type u) (X : Type v) [Field F] [Countable F] [Infinite X]
    (r : witnessField F X) :
    ∃ a b : witnessField F X, a ^ 2 + a * b - parameter F X * b ^ 2 = r := by
  obtain ⟨n, hn⟩ := mem_witnessField.mp r.property
  obtain ⟨c, hc, ec⟩ := Subfield.mem_map.mp hn
  obtain ⟨z, hz⟩ := nextStage_norm (actionAt F X n) (encodeStage F X n) c hc
  obtain ⟨a, ha, b, hb, he⟩ :=
    norm_witness (actionAt F X (n + 1)) (sAt F X (n + 1))
      (sAt_flip F X (n + 1)) (sAt_distinct F X (n + 1)) z
  change z * (actionAt F X (n + 1)).hom z = renameRF (sumRight X (Level X n)) c at hz
  rw [hz] at he
  let f := inAmbient F X (n + 1)
  refine ⟨⟨f a, mem_witnessField.mpr ⟨_, Subfield.mem_map.mpr ⟨a, ha, rfl⟩⟩⟩,
    ⟨f b, mem_witnessField.mpr ⟨_, Subfield.mem_map.mpr ⟨b, hb, rfl⟩⟩⟩, ?_⟩
  apply Subtype.ext
  have he' := congrArg f he
  change f a ^ 2 + f a * f b - (parameter F X : RF F X) * f b ^ 2 = (r : RF F X)
  rw [← ambient_parameter F X (n + 1), ← ec, ← inAmbient_step F X n c]
  simpa only [f, map_add, map_sub, map_mul, map_pow] using he'
section RationalObstruction

private def ratCoeff {K : Type u} {L : Type v} [Field K] [Field L] (f : K →+* L) :
    RatFunc K →+* RatFunc L :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial L) (RatFunc L)).comp (Polynomial.mapRingHom f))
    ((IsFractionRing.injective _ _).comp (Polynomial.map_injective f f.injective))

@[simp] private theorem ratCoeff_poly {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (p : Polynomial K) :
    ratCoeff f (algebraMap _ (RatFunc K) p) = algebraMap _ (RatFunc L) (p.map f) :=
  IsFractionRing.lift_algebraMap _ _

@[simp] private theorem ratCoeff_X {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) : ratCoeff f RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X, ratCoeff_poly, Polynomial.map_X]

@[simp] private theorem ratCoeff_C {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (a : K) : ratCoeff f (RatFunc.C a) = RatFunc.C (f a) := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ratCoeff_poly, Polynomial.map_C]

private theorem ratCoeff_degree {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (z : RatFunc K) (hz : z ≠ 0) :
    (ratCoeff f z).intDegree = z.intDegree := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (Polynomial K) z
  have hp : algebraMap (Polynomial K) (RatFunc K) p ≠ 0 := fun h => hz (by simp [h])
  have hq' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := RatFunc K) hq
  have hp' : ratCoeff f (algebraMap _ (RatFunc K) p) ≠ 0 := by
    simpa only [map_zero] using (ratCoeff f).injective.ne hp
  have hq'' : ratCoeff f (algebraMap _ (RatFunc K) q) ≠ 0 := by
    simpa only [map_zero] using (ratCoeff f).injective.ne hq'
  rw [map_div₀, RatFunc.intDegree_div hp' hq'', RatFunc.intDegree_div hp hq']
  simp only [ratCoeff_poly, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_map_eq_of_injective f.injective]

private theorem ratCoeff_fix {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (σ : L →+* L) (h : ∀ a, σ (f a) = f a) (z : RatFunc K) :
    ratCoeff σ (ratCoeff f z) = ratCoeff f z := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial K) z
  have eq : σ.comp f = f := RingHom.ext h
  simp only [map_div₀, ratCoeff_poly, Polynomial.map_map, eq]

-- Over the quadratic coefficient extension, conjugate rational functions have the same degree.
private theorem no_norm_X {K : Type u} [Field K] (t : K) (ht : ∀ r : K, r ^ 2 - r ≠ t)
    (a b : RatFunc K) :
    a ^ 2 + a * b - RatFunc.C t * b ^ 2 ≠ RatFunc.X := by
  intro eq
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C t
  have dp : p.natDegree = 2 := by
    change (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C t : Polynomial K).natDegree = 2
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp
  have ip : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [dp])
    intro r hr
    apply ht r
    have h : r ^ 2 - r - t = 0 := by simpa [Polynomial.IsRoot, p] using hr
    exact sub_eq_zero.mp h
  letI : Fact (Irreducible p) := ⟨ip⟩
  let L := AdjoinRoot p
  let f : K →+* L := AdjoinRoot.of p
  let s : L := AdjoinRoot.root p
  have hs : s ^ 2 - s = f t := by
    apply sub_eq_zero.mp
    simpa [p, f, s] using AdjoinRoot.eval₂_root p
  let σ : L →+* L := AdjoinRoot.lift f (1 - s) (by
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    linear_combination hs)
  have hσf (r : K) : σ (f r) = f r := AdjoinRoot.lift_of _
  have hσs : σ s = 1 - s := AdjoinRoot.lift_root _
  let a' := ratCoeff f a
  let b' := ratCoeff f b
  let z := a' + RatFunc.C s * b'
  have hzσ : ratCoeff σ z = a' + RatFunc.C (1 - s) * b' := by
    simp only [z, map_add, map_mul, ratCoeff_C, hσs, a', b', ratCoeff_fix f σ hσf]
  have hprod : z * ratCoeff σ z = RatFunc.X := by
    rw [hzσ]
    calc
      z * (a' + RatFunc.C (1 - s) * b') =
          a' ^ 2 + a' * b' - (RatFunc.C s ^ 2 - RatFunc.C s) * b' ^ 2 := by
        simp only [z, map_sub, map_one]
        ring
      _ = RatFunc.X := by
        rw [← map_pow (RatFunc.C : L →+* RatFunc L), ← map_sub (RatFunc.C : L →+* RatFunc L), hs]
        simpa only [a', b', map_sub, map_add, map_pow, map_mul, ratCoeff_C, ratCoeff_X]
          using congrArg (ratCoeff f) eq
  have hz : z ≠ 0 := by
    intro h
    exact RatFunc.X_ne_zero (by simpa [h] using hprod.symm)
  have he := congrArg RatFunc.intDegree hprod
  have hz' : ratCoeff σ z ≠ 0 := by simpa only [map_zero] using (ratCoeff σ).injective.ne hz
  rw [RatFunc.intDegree_mul hz hz', ratCoeff_degree σ z hz,
    RatFunc.intDegree_X] at he
  omega

private abbrev Except (X : Type v) (i : X) := { j : X // j ≠ i }

private def polyAt {F : Type u} {X : Type v} [Field F] (i : X) :
    MvPolynomial X F →+* Polynomial (RF F (Except X i)) := by
  classical
  exact (Polynomial.mapRingHom (algebraMap (MvPolynomial (Except X i) F)
    (RF F (Except X i)))).comp
    ((MvPolynomial.optionEquivLeft F (Except X i)).toRingEquiv.toRingHom.comp
      (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm).toRingHom)

private theorem polyAt_inj {F : Type u} {X : Type v} [Field F] (i : X) :
    Injective (polyAt (F := F) i) := by
  classical
  exact (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    ((MvPolynomial.optionEquivLeft F (Except X i)).injective.comp
      (MvPolynomial.rename_injective _ (Equiv.optionSubtypeNe i).symm.injective))

private def atVariable {F : Type u} {X : Type v} [Field F] (i : X) :
    RF F X →+* RatFunc (RF F (Except X i)) :=
  IsFractionRing.lift
    (g := (algebraMap (Polynomial (RF F (Except X i))) (RatFunc (RF F (Except X i)))).comp (polyAt i))
    ((IsFractionRing.injective _ _).comp (polyAt_inj i))

private theorem atVariable_poly {F : Type u} {X : Type v} [Field F] (i : X)
    (p : MvPolynomial X F) :
    atVariable i (algebraMap _ (RF F X) p) =
      algebraMap _ (RatFunc (RF F (Except X i))) (polyAt i p) :=
  IsFractionRing.lift_algebraMap _ _

private theorem atVariable_X {F : Type u} {X : Type v} [Field F] (i : X) :
    atVariable i (indet i : RF F X) = RatFunc.X := by
  classical
  simp [indet, atVariable_poly, polyAt]

private theorem polyAt_rename {F : Type u} {X : Type v} {Y : Type w} [Field F]
    (i : X) (e : Y → Except X i) (p : MvPolynomial Y F) :
    polyAt i (MvPolynomial.rename (fun j => (e j).val) p) =
      Polynomial.C (algebraMap _ (RF F (Except X i)) (MvPolynomial.rename e p)) := by
  classical
  suffices eq : (polyAt (F := F) i).comp (MvPolynomial.rename (fun j => (e j).val)).toRingHom =
      (Polynomial.C.comp (algebraMap (MvPolynomial (Except X i) F) (RF F (Except X i)))).comp
        (MvPolynomial.rename e).toRingHom from DFunLike.congr_fun eq p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [polyAt]
  · intro j
    simp [polyAt, (e j).property]

-- Choose a variable outside the finite support of the quadratic parameter.
private theorem rational_cannot_saturate {F : Type u} {X : Type v} [Field F] [Infinite X]
    (t : RF F X) (hn : ∀ z : RF F X, z ^ 2 - z ≠ t)
    (hall : ∀ z : RF F X, ∃ a b : RF F X, a ^ 2 + a * b - t * b ^ 2 = z) :
    False := by
  classical
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial X F) t
  obtain ⟨S, p', q', rfl, rfl⟩ := MvPolynomial.exists_finset_rename₂ p q
  obtain ⟨i, hi⟩ := S.exists_notMem
  let e : S → Except X i := fun j => ⟨j, fun h => hi (h ▸ j.property)⟩
  let t' : RF F (Except X i) :=
    algebraMap _ _ (MvPolynomial.rename e p') / algebraMap _ _ (MvPolynomial.rename e q')
  have ht : atVariable i
      (algebraMap _ (RF F X) (MvPolynomial.rename Subtype.val p') /
        algebraMap _ (RF F X) (MvPolynomial.rename Subtype.val q')) = RatFunc.C t' := by
    rw [map_div₀, atVariable_poly, atVariable_poly]
    have hp := polyAt_rename i e p'
    have hq := polyAt_rename i e q'
    change polyAt i (MvPolynomial.rename Subtype.val p') = _ at hp
    change polyAt i (MvPolynomial.rename Subtype.val q') = _ at hq
    simp only [hp, hq, RatFunc.algebraMap_C, t', map_div₀]
  have hnt : ∀ z : RF F (Except X i), z ^ 2 - z ≠ t' := by
    intro z hz
    let inc : Except X i ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    apply hn (renameRF inc z)
    rw [← map_pow, ← map_sub, hz]
    simp [t', inc, MvPolynomial.rename_rename, Function.comp_def] <;> rfl
  obtain ⟨a, b, eq⟩ := hall (indet i)
  apply no_norm_X t' hnt (atVariable i a) (atVariable i b)
  simpa only [map_sub, map_add, map_mul, map_pow, ht, atVariable_X]
    using congrArg (atVariable i) eq

end RationalObstruction
end

end Luroth

theorem OMA.solution : type_of% @OMA.S_mo_98619.main := by
  intro F _ hp X hX
  letI : Countable F := Luroth.countable_of_prime hp
  letI : Uncountable X := hX
  refine ⟨Luroth.witnessField F X, Luroth.witness_card F X, ?_⟩
  rintro ⟨e⟩
  let t := Luroth.parameter F X
  refine Luroth.rational_cannot_saturate (e t) ?_ ?_
  · intro z hz
    obtain ⟨r, rfl⟩ := e.surjective z
    apply Luroth.parameter_nonsplit F X r
    apply e.toRingHom.injective
    change e.toRingHom (r ^ 2 - r) = e.toRingHom t
    rw [map_sub, map_pow]
    exact hz
  · intro z
    obtain ⟨r, rfl⟩ := e.surjective z
    obtain ⟨a, b, he⟩ := Luroth.parameter_norms F X r
    refine ⟨e a, e b, ?_⟩
    change e.toRingHom a ^ 2 + e.toRingHom a * e.toRingHom b -
      e.toRingHom (Luroth.parameter F X) * e.toRingHom b ^ 2 = e.toRingHom r
    simpa only [map_sub, map_add, map_mul, map_pow] using congrArg e.toRingHom he
