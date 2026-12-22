import Mathlib

/-!
# Descending the action on branched-cover representations

Source: https://mathoverflow.net/questions/482156/descending-universal-branched-cover
Credit: @kent234535

This formalizes the second question in the MathOverflow post, which asks why
the action on conjugacy classes of branched-cover representations factors
through the arithmetic fundamental group of the base in the proof of
Lawrence–Venkatesh, Lemma 7.4.

In the paper, the base curve `Y` is smooth and projective of genus at least
two and is defined over `K ⊂ ℂ`. The groups `T` and `P` are the arithmetic
étale fundamental groups of the complement of the diagonal and of the base
curve, respectively. The map `q` is induced by the second projection.
The group `A` is the absolute Galois group of `K`. The geometric fundamental
groups are the kernels of the respective maps to `A`, and `N` is the
geometric fundamental group of the punctured fiber.

The geometric inputs are the exactness of the sequence of geometric étale
fundamental groups associated with (7.5) and the preservation of the
conjugacy class of the puncture inertia subgroup under arithmetic
conjugation. The image of the inertia map `c` is this subgroup. The
branching condition requires that a representation restrict nontrivially
to it.

The theorem identifies `T ⧸ N` with `P` via `q`, shows that `N` acts
trivially on the `G`-conjugacy classes of the representations, and proves
that the action descends uniquely along `q`. The fibers of each descended
orbit map are open, so the action on the discrete set of conjugacy classes
is continuous.
-/

namespace OMA.S_mo_482156

universe u v w x y

variable {T : Type u} {P : Type v} {A : Type w} {G : Type x} {L : Type y}
variable [Group T] [Group P] [Group A] [Group G] [Group L]
variable [TopologicalSpace T] [IsTopologicalGroup T]
variable [TopologicalSpace G] [IsTopologicalGroup G]

abbrev Rep (N : Subgroup T) (c : L →* N) (G : Type x) [Group G] [TopologicalSpace G] :=
  {f : N →* G // Continuous f ∧ Function.Surjective f ∧ ∃ z, f (c z) ≠ 1}

instance conjugationAction (N : Subgroup T) (c : L →* N) : MulAction G (Rep N c G) where
  smul g f := ⟨(MulAut.conj g).toMonoidHom.comp f.1, by
    refine ⟨?_, (MulAut.conj g).surjective.comp f.2.2.1, ?_⟩
    · change Continuous (fun z => g * f.1 z * g⁻¹)
      exact (continuous_const.mul f.2.1).mul continuous_const
    · obtain ⟨z, hz⟩ := f.2.2.2
      exact ⟨z, fun h => hz ((MulAut.conj g).injective (h.trans (map_one (MulAut.conj g)).symm))⟩⟩
  one_smul f := by
    apply Subtype.ext
    ext a
    change MulAut.conj (1 : G) (f.1 a) = f.1 a
    simp
  mul_smul g h f := by
    apply Subtype.ext
    ext a
    change MulAut.conj (g * h) (f.1 a) = MulAut.conj g (MulAut.conj h (f.1 a))
    rw [map_mul]
    rfl

abbrev Classes (N : Subgroup T) (c : L →* N) (G : Type x) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] := MulAction.orbitRel.Quotient G (Rep N c G)

def geometricProjection (q : T →* P) (b : P →* A) : (b.comp q).ker →* b.ker where
  toFun t := ⟨q t, t.2⟩
  map_one' := Subtype.ext q.map_one
  map_mul' a d := Subtype.ext (q.map_mul a d)

def fiberInclusion (q : T →* P) (b : P →* A) {N : Subgroup T}
    (hN : N ≤ (b.comp q).ker) : N →* (b.comp q).ker where
  toFun n := ⟨n, hN n.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def PreservesInertia {N : Subgroup T} [N.Normal] (c : L →* N) : Prop :=
  ∀ t : T, ∃ n : N,
    c.range.map (MulAut.conjNormal t).toMonoidHom = c.range.map (MulAut.conj n).toMonoidHom

def preconjugate {N : Subgroup T} [N.Normal] {c : L →* N} (hc : PreservesInertia c)
    (t : T) (f : Rep N c G) : Rep N c G := by
  refine ⟨f.1.comp (MulAut.conjNormal t⁻¹).toMonoidHom, ?_, ?_, ?_⟩
  · apply f.2.1.comp
    apply continuous_induced_rng.mpr
    change Continuous (fun n : N => t⁻¹ * (n : T) * t⁻¹⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · exact f.2.2.1.comp (MulAut.conjNormal t⁻¹).surjective
  · obtain ⟨z, hz⟩ := f.2.2.2
    obtain ⟨n, hn⟩ := hc t⁻¹
    have hmem : (MulAut.conj n) (c z) ∈ c.range.map (MulAut.conjNormal t⁻¹).toMonoidHom := by
      rw [hn]
      exact ⟨c z, ⟨z, rfl⟩, rfl⟩
    rcases hmem with ⟨_, ⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_⟩
    change f.1 (MulAut.conjNormal t⁻¹ (c a)) ≠ 1
    change MulAut.conjNormal t⁻¹ (c a) = MulAut.conj n (c z) at ha
    rw [ha]
    change f.1 (n * c z * n⁻¹) ≠ 1
    rw [map_mul, map_mul, map_inv]
    exact fun h => hz <| (MulAut.conj (f.1 n)).injective
      (h.trans (map_one (MulAut.conj (f.1 n))).symm)

def classAction {N : Subgroup T} [N.Normal] {c : L →* N} (hc : PreservesInertia c)
    (t : T) : Classes N c G → Classes N c G :=
  Quotient.map (preconjugate hc t) (by
    rintro f g ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← ha]
    apply Subtype.ext
    ext z
    rfl)

theorem main :
    ∀ [CompactSpace T] [TopologicalSpace P] [T2Space P] [Finite G] [DiscreteTopology G]
      (q : T →* P) (b : P →* A) (hq : Continuous q) {N : Subgroup T} [N.Normal]
      (hN : N ≤ (b.comp q).ker) (hA : Function.Surjective (b.comp q))
      (hgeom : Function.Surjective (geometricProjection q b))
      (hex : (fiberInclusion q b hN).range = (geometricProjection q b).ker)
      (c : L →* N) (hc : PreservesInertia c),
    (∃ e : (T ⧸ N) ≃* P, ∀ t : T, e (QuotientGroup.mk t) = q t) ∧
    (∀ (n : N) (s : Classes N c G), classAction hc n s = s) ∧
    ∃! ρ : P →* Equiv.Perm (Classes N c G),
      (∀ (t : T) (s : Classes N c G), ρ (q t) s = classAction hc t s) ∧
      ∀ s s' : Classes N c G, IsOpen {p : P | ρ p s = s'} := by
  sorry

end OMA.S_mo_482156
