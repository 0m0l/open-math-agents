import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Finite residue fields and commuting conjugates

Adjoin the nonzero coefficients and their inverses over the prime field.
Every maximal ideal then specializes the idempotent without losing any
support. If its conjugates commute, the product of their complements
has augmentation one and descends to the prime field. Its complement
is nonzero whenever the original idempotent is nonzero.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1

open MonoidAlgebra

noncomputable section

private def aug (R G : Type) [CommRing R] [Group G] : MonoidAlgebra R G →+* R :=
  MonoidAlgebra.lift R R G (1 : G →* R)

private theorem aug_map {R S G : Type} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) (a : MonoidAlgebra R G) :
    aug S G (mapRingHom G f a) = f (aug R G a) := by
  have eq : (aug S G).comp (mapRingHom G f) = f.comp (aug R G) := by
    apply MonoidAlgebra.ringHom_ext <;> intro x <;>
      simp [aug, mapRingHom_single, lift_single]
  exact DFunLike.congr_fun eq a

private theorem pull {R S G : Type} [CommRing R] [CommRing S] [Group G]
    (f : R →+* S) (hf : Function.Injective f)
    (a : MonoidAlgebra S G) (ha : IsIdempotentElem a) (hz : aug S G a = 0)
    (hr : ∀ g, a.coeff g ∈ Set.range f) :
    ∃ b : MonoidAlgebra R G, mapRingHom G f b = a ∧ IsIdempotentElem b ∧ aug R G b = 0 := by
  have h : a ∈ Set.range (MonoidAlgebra.map (M := G) f.toAddMonoidHom) := by
    rw [MonoidAlgebra.range_map]
    exact hr
  obtain ⟨b, hb⟩ := h
  change mapRingHom G f b = a at hb
  have inj : Function.Injective (mapRingHom G f) :=
    MonoidAlgebra.map_injective f.toAddMonoidHom hf
  refine ⟨b, hb, inj ?_, hf ?_⟩
  · rw [map_mul, hb, ha.eq]
  · rw [← aug_map, hb, hz, map_zero]

private theorem zero_ne_unit (S : Type) [Field S] : (0 : S) ≠ 1 := zero_ne_one

private theorem residueFinite (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    Finite (A ⧸ m) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact Module.finite_of_finite k

/-- Specialization keeps the support, the trace equation and the augmentation. -/
theorem specialize {p : ℕ} [Fact p.Prime] {K G : Type} [Field K] [CharP K p] [Group G]
    (a : MonoidAlgebra K G) (ha : IsIdempotentElem a) (hz : aug K G a = 0)
    (ht : a.coeff 1 ^ p = a.coeff 1) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra (ZMod p) L)
      (b : MonoidAlgebra L G), IsIdempotentElem b ∧ aug L G b = 0 ∧
      b.coeff.support = a.coeff.support ∧ b.coeff 1 ^ p = b.coeff 1 := by
  classical
  let := ZMod.algebra K p
  let s : Set K := a.coeff.frange
  let t := s ∪ (fun x : K => x⁻¹) '' s
  have hs : s.Finite := Finset.finite_toSet _
  let A := Algebra.adjoin (ZMod p) t
  have : Algebra.FiniteType (ZMod p) A :=
    Algebra.FiniteType.adjoin_of_finite (hs.union (hs.image _))
  let f := A.val.toRingHom
  have inj : Function.Injective f := Subtype.val_injective
  have range : ∀ g, a.coeff g ∈ Set.range f := by
    intro g
    by_cases he : a.coeff g = 0
    · exact ⟨0, (map_zero f).trans he.symm⟩
    exact ⟨⟨_, Algebra.subset_adjoin (s := t)
      (Or.inl (Finsupp.mem_frange.mpr ⟨he, g, rfl⟩))⟩, rfl⟩
  obtain ⟨c, hc, hi, h0⟩ := pull f inj a ha hz range
  have eq (g : G) : f (c.coeff g) = a.coeff g := by
    rw [← coeff_mapRingHom, hc]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  let L := A ⧸ m
  have : Finite L := by
    exact residueFinite (ZMod p) A m
  let q : A →+* L := Ideal.Quotient.mk m
  refine ⟨L, inferInstance, inferInstance, inferInstance, mapRingHom G q c, hi.map _,
    by rw [aug_map, h0, map_zero], ?_, ?_⟩
  · ext g
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coeff_mapRingHom]
    constructor
    · intro h hn
      have hcg := inj ((eq g).trans (hn.trans (map_zero f).symm))
      exact h (by rw [hcg, map_zero])
    · intro h
      let u : A := ⟨(a.coeff g)⁻¹, Algebra.subset_adjoin (s := t)
        (Or.inr ⟨_, Finsupp.mem_frange.mpr ⟨h, g, rfl⟩, rfl⟩)⟩
      have hu : c.coeff g * u = 1 := by
        apply inj
        rw [map_mul, eq, map_one]
        exact mul_inv_cancel₀ h
      intro hn
      have := congrArg q hu
      rw [map_mul, hn, zero_mul, map_one] at this
      exact zero_ne_unit L this
  · have htc : c.coeff 1 ^ p = c.coeff 1 := by
      apply inj
      rw [map_pow, eq, ht]
    rw [coeff_mapRingHom, ← map_pow, htc]

/-- The product is characterized by absorption on both sides. -/
private theorem meet {ι R : Type} [Finite ι] [Ring R] (f : ι → R)
    (hi : ∀ i, IsIdempotentElem (f i)) (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ y : R, IsIdempotentElem y ∧ (∀ i, f i * y = y) ∧ (∀ i, y * f i = y) ∧
      (∀ z : R, (∀ i, f i * z = z) → y * z = z) ∧
      (∀ z : R, (∀ i, z * f i = z) → z * y = z) ∧
      ∀ (S : Type) [CommRing S] (φ : R →+* S), (∀ i, φ (f i) = 1) → φ y = 1 := by
  classical
  let := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ
  have h : (s : Set ι).Pairwise (Function.onFun Commute f) :=
    fun i _ j _ _ => hc i j
  let y := s.noncommProd f h
  have left (i : ι) : f i * y = y := by
    unfold y
    rw [← s.mul_noncommProd_erase (show i ∈ s from Finset.mem_univ i) f h,
      ← mul_assoc, (hi i).eq]
  have right (i : ι) : y * f i = y := by
    unfold y
    rw [← s.noncommProd_erase_mul (show i ∈ s from Finset.mem_univ i) f h,
      mul_assoc, (hi i).eq]
  have universal (z : R) (hz : ∀ i, f i * z = z) : y * z = z := by
    exact s.noncommProd_induction f h (fun a => a * z = z)
      (fun a b ha hb => by rw [mul_assoc, hb, ha]) (one_mul z) (fun i _ => hz i)
  refine ⟨y, universal y left, left, right, universal, ?_, ?_⟩
  · intro z hz
    exact s.noncommProd_induction f h (fun a => z * a = z)
      (fun a b ha hb => by rw [← mul_assoc, ha, hb]) (mul_one z) (fun i _ => hz i)
  · intro S _ φ hφ
    exact s.noncommProd_induction f h (fun a => φ a = 1)
      (fun a b ha hb => by rw [map_mul, ha, hb, one_mul]) (map_one φ) (fun i _ => hφ i)

/-- Descent for a commuting orbit, using a product of complements so
that the descended element cannot vanish through cancellation. -/
theorem descend {k L G : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] [Group G]
    (a : MonoidAlgebra L G) (ha : IsIdempotentElem a) (hz : aug L G a = 0)
    (hc : ∀ σ τ : L ≃ₐ[k] L,
      Commute (mapRingHom G σ.toRingEquiv.toRingHom a)
        (mapRingHom G τ.toRingEquiv.toRingHom a))
    (base : ∀ b : MonoidAlgebra k G, IsIdempotentElem b → aug k G b = 0 → b = 0) :
    a = 0 := by
  let T := L ≃ₐ[k] L
  let ρ (σ : T) := mapRingHom G σ.toRingEquiv.toRingHom
  have comp (σ τ : T) (x : MonoidAlgebra L G) : ρ σ (ρ τ x) = ρ (σ * τ) x := by
    apply MonoidAlgebra.ext
    ext g
    simp only [ρ, coeff_mapRingHom]
    rfl
  have ident (x : MonoidAlgebra L G) : ρ 1 x = x := by
    apply MonoidAlgebra.ext
    ext g
    simp only [ρ, coeff_mapRingHom]
    rfl
  let f (σ : T) := 1 - ρ σ a
  have action (σ τ : T) : ρ σ (f τ) = f (σ * τ) := by
    unfold f
    rw [map_sub, map_one, comp]
  have comm (σ τ : T) : Commute (f σ) (f τ) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc σ τ))
  obtain ⟨y, hy, hl, hr, ul, ur, hu⟩ := meet f (fun σ => (ha.map (ρ σ)).one_sub) comm
  have left (σ : T) : y * ρ σ y = ρ σ y := by
    apply ul
    intro τ
    have h := congrArg (ρ σ) (hl (σ⁻¹ * τ))
    rwa [map_mul, action, mul_inv_cancel_left] at h
  have right (σ : T) : ρ σ y * y = ρ σ y := by
    apply ur
    intro τ
    have h := congrArg (ρ σ) (hr (σ⁻¹ * τ))
    rwa [map_mul, action, mul_inv_cancel_left] at h
  have fix (σ : T) : ρ σ y = y := by
    have h := congrArg (ρ σ) (right σ⁻¹)
    rw [map_mul, comp, mul_inv_cancel, ident, left] at h
    exact h
  have hy1 : aug L G y = 1 := by
    apply hu
    intro σ
    simp only [f, ρ, map_sub, map_one, aug_map, hz, map_zero, sub_zero]
  have range (g : G) : (1 - y).coeff g ∈ Set.range (algebraMap k L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h : ρ σ (1 - y) = 1 - y := by rw [map_sub, map_one, fix]
    exact (coeff_mapRingHom σ.toRingEquiv.toRingHom (1 - y) g).symm.trans
      (congrArg (fun z : MonoidAlgebra L G => z.coeff g) h)
  obtain ⟨b, hb, hbi, hbz⟩ := pull (algebraMap k L) (algebraMap k L).injective
    (1 - y) hy.one_sub (by rw [map_sub, map_one, hy1, sub_self]) range
  rw [base b hbi hbz, map_zero] at hb
  have h := hl 1
  unfold f at h
  rw [ident, ← sub_eq_zero.mp hb.symm, mul_one] at h
  exact sub_eq_self.mp h

/-- The augmentation kernel over the prime field contains no nonzero idempotent. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Group.FG G],
    Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra (ZMod p) G, IsIdempotentElem b →
      (MonoidAlgebra.lift (ZMod p) (ZMod p) G (1 : G →* ZMod p) :
        MonoidAlgebra (ZMod p) G →+* ZMod p) b = 0 → b = 0

/-- Over finite extensions it suffices to prove pairwise commutation
of the conjugates, with both original coefficient constraints retained. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Finite L] [Algebra (ZMod p) L]
    (G : Type) [Group G] [Group.FG G], Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra L G, IsIdempotentElem b →
      (MonoidAlgebra.lift L L G (1 : G →* L) : MonoidAlgebra L G →+* L) b = 0 →
      3 ≤ b.coeff.support.card → b.coeff 1 ^ p = b.coeff 1 →
      ∀ σ τ : L ≃ₐ[ZMod p] L,
        Commute (mapRingHom G σ.toRingEquiv.toRingHom b)
          (mapRingHom G τ.toRingEquiv.toRingHom b)

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp K _ hchar G _ hfg htf hnu a ha hz hs ht
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, _, _, _, b, hb, hbz, supp, hbt⟩ := specialize a ha hz ht
  have hbs : 3 ≤ b.coeff.support.card := by rw [supp]; exact hs
  have zero := descend b hb hbz (h2 p L G htf hnu b hb hbz hbs hbt) (h1 p G htf hnu)
  rw [zero, coeff_zero, Finsupp.support_zero, Finset.card_empty] at hbs
  omega

end

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1
