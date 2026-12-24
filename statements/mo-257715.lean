import Mathlib

/-!
# Non-pro-representability of the formal neighborhood of 0 in A^1 / G_m

Source: https://mathoverflow.net/questions/257715 (first comment on the question).

The comment explains why the local deformation functor of an algebraic stack need not be
pro-representable by considering the quotient A^1 / G_m at the point 0 (the comment writes
translation, while its explicit description of morphisms as multiplication by units of R describes
the scaling action of G_m on A^1 fixing 0): over an Artin local ring R, formal extensions of 0
are elements of the maximal ideal of R, with morphisms given by multiplication by units of R.

This formalizes:
1. For every local ring R, the automorphism group of 0 in this action groupoid is isomorphic to
   R^x, and over the dual numbers k[e]/(e^2) of any field k it is nontrivial (so the groupoid is
   not equivalent to a discrete/set-valued functor).
2. Over any field k admitting a nontrivial unit (i.e., k != F_2), even the set of isomorphism
   classes (pi_0) fails to be pro-representable by any directed system of k-algebras, because the
   induced map from pi_0(k[e, d]/(e^2, ed, d^2)) to pi_0(k[e]/(e^2)) x pi_0(k[d]/(d^2)) is not
   injective even though k[e, d]/(e^2, ed, d^2) is the fiber product of two copies of k[e]/(e^2)
   over k.

Here k[e]/(e^2) is represented by `TrivSqZeroExt k k` and k[e, d]/(e^2, ed, d^2) by
`TrivSqZeroExt k (k × k)`. The general question of how to define the complete local ring of an
arbitrary algebraic stack is not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_257715

/-- Formal extensions of `0` in `A^1` over a local ring `R`: elements of the maximal ideal. -/
abbrev FormalPt (R : Type*) [CommRing R] [IsLocalRing R] :=
  {x : R // x ∈ IsLocalRing.maximalIdeal R}

/-- The orbit equivalence relation of `Rˣ` acting by multiplication on `FormalPt R`. -/
def orbitSetoid (R : Type*) [CommRing R] [IsLocalRing R] : Setoid (FormalPt R) where
  r x y := ∃ u : Rˣ, (u : R) * x.1 = y.1
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨u, hu⟩ => ⟨u⁻¹, by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]⟩,
     fun ⟨u, hu⟩ ⟨v, hv⟩ => ⟨v * u, by rw [Units.val_mul, mul_assoc, hu, hv]⟩⟩

/-- Isomorphism classes (`π_0`) of formal extensions of `0` in `A^1 / G_m`. -/
abbrev OrbitQuot (R : Type*) [CommRing R] [IsLocalRing R] :=
  Quotient (orbitSetoid R)

/-- Functoriality of `OrbitQuot` along a local ring homomorphism. -/
def orbitMap {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : OrbitQuot R → OrbitQuot S :=
  Quotient.map
    (fun x => ⟨f x.1,
      (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
        ((IsLocalRing.mem_maximalIdeal _).mp x.2) (isUnit_of_map_unit f x.1 hu)⟩)
    (by
      intro x y ⟨u, hu⟩
      refine ⟨Units.map f.toMonoidHom u, ?_⟩
      change f (u : R) * f x.1 = f y.1
      rw [← map_mul, hu])

/-- The dual numbers `k[ε]/(ε²)`. -/
abbrev DualNum (k : Type*) [CommRing k] := TrivSqZeroExt k k

/-- The Artin local `k`-algebra `k[ε, δ]/(ε², εδ, δ²) ≅ k[ε]/(ε²) ×_k k[δ]/(δ²)`. -/
abbrev TriDual (k : Type*) [CommRing k] := TrivSqZeroExt k (k × k)

/-- Augmentation `k[ε]/(ε²) → k`. -/
def dualAug (k : Type*) [CommRing k] : DualNum k →ₐ[k] k :=
  TrivSqZeroExt.fstHom k k k

/-- First projection `k[ε, δ]/(ε², εδ, δ²) → k[ε]/(ε²)`. -/
def triProj1 (k : Type*) [CommRing k] : TriDual k →ₐ[k] DualNum k where
  toFun a := TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd.1
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Second projection `k[ε, δ]/(ε², εδ, δ²) → k[δ]/(δ²)`. -/
def triProj2 (k : Type*) [CommRing k] : TriDual k →ₐ[k] DualNum k where
  toFun a := TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inr a.snd.2
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' r := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem main :
    (∀ (R : Type*) [CommRing R] [IsLocalRing R],
      ∃ e : MulAction.stabilizer Rˣ (0 : R) ≃* Rˣ, ∀ u, e u = u.1) ∧
    (∀ (k : Type*) [Field k],
      IsLocalRing (DualNum k) ∧
      IsLocalRing (TriDual k) ∧
      IsArtinianRing (DualNum k) ∧
      IsArtinianRing (TriDual k) ∧
      (∃ u : (DualNum k)ˣ, u ≠ 1 ∧ (u : DualNum k) * 0 = 0) ∧
      Function.Bijective (fun a : TriDual k =>
        (⟨(triProj1 k a, triProj2 k a), by rfl⟩ :
          {p : DualNum k × DualNum k // dualAug k p.1 = dualAug k p.2}))) ∧
    (∀ (k : Type*) [Field k], (∃ a : kˣ, a ≠ 1) →
      ∀ (hL1 : IsLocalRing (DualNum k)) (hL2 : IsLocalRing (TriDual k))
        (hH1 : IsLocalHom (triProj1 k).toRingHom) (hH2 : IsLocalHom (triProj2 k).toRingHom),
      (∃ x y : OrbitQuot (TriDual k), x ≠ y ∧
        orbitMap (triProj1 k).toRingHom x = orbitMap (triProj1 k).toRingHom y ∧
        orbitMap (triProj2 k).toRingHom x = orbitMap (triProj2 k).toRingHom y) ∧
      (∀ (I : Type*) [Preorder I] [IsDirected I (· ≤ ·)]
         (A : I → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
         (t : ∀ {i j : I}, i ≤ j → A j →ₐ[k] A i),
        (∀ i (hi : i ≤ i), t hi = AlgHom.id k (A i)) →
        (∀ {i j l : I} (hij : i ≤ j) (hjl : j ≤ l), (t hij).comp (t hjl) = t (hij.trans hjl)) →
        ¬ ∃ (φD : (Σ i, A i →ₐ[k] DualNum k) → OrbitQuot (DualNum k))
            (φT : (Σ i, A i →ₐ[k] TriDual k) → OrbitQuot (TriDual k)),
          Function.Surjective φT ∧
          (∀ {i j : I} (hij : i ≤ j) (f : A i →ₐ[k] TriDual k),
            φT ⟨j, f.comp (t hij)⟩ = φT ⟨i, f⟩) ∧
          (∀ f g : Σ i, A i →ₐ[k] DualNum k, φD f = φD g →
            ∃ (l : I) (hl1 : f.1 ≤ l) (hl2 : g.1 ≤ l),
              f.2.comp (t hl1) = g.2.comp (t hl2)) ∧
          (∀ f : Σ i, A i →ₐ[k] TriDual k,
            φD ⟨f.1, (triProj1 k).comp f.2⟩ =
              orbitMap (triProj1 k).toRingHom (φT f)) ∧
          (∀ f : Σ i, A i →ₐ[k] TriDual k,
            φD ⟨f.1, (triProj2 k).comp f.2⟩ =
              orbitMap (triProj2 k).toRingHom (φT f)))) := by
  sorry

end OMA.S_mo_257715
