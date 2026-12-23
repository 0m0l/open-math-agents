import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1
import Mathlib

/-!
# Comparing ternary Selmer structures by changing a local isotropic line

The ambient cohomology group consists of three-torsion one-cocycles
modulo coboundaries of three-torsion zero-cochains.
The terminal subgroup imposes the registered Tate–Shafarevich local conditions.
H1 compares its order to the ground-field and Sha terms by Kummer descent.

For H2, a finite path starts at a reference subgroup with square order after
the rational three-torsion correction. Each change uses two characters
at a finite place. They descend from a surjective two-character map
on the local ternary cohomology. On the relaxed global group the image is isotropic
for the hyperbolic form xy and nonzero. Thus it lies on exactly one axis.
Switching the imposed vanishing character changes the order by a factor
of three in one direction. An odd path at a simple zero detects nonsquareness.
This leaves the uniform arithmetic comparison with the analytic zero open.

The local comparison uses the rank-one case of the isotropic Selmer
structures in Klagsbrun, Mazur and Rubin, Theorem 3.9, DOI 10.4007/annals.2013.178.1.5.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1

/-- A subgroup of a ternary hyperbolic plane on which xy vanishes lies on a single axis. -/
theorem one_axis {A : Type*} [AddCommGroup A] (l r : A →+ ZMod 3)
    (h : ∀ x, l x * r x = 0) : l = 0 ∨ r = 0 := by
  classical
  by_cases hl : l = 0
  · exact Or.inl hl
  right
  have hx : ∃ x, l x ≠ 0 := by
    by_contra! hn
    exact hl (AddMonoidHom.ext hn)
  obtain ⟨x,hx⟩ := hx
  have hrx := (mul_eq_zero.mp (h x)).resolve_left hx
  ext y
  by_contra hy
  have hry : r y ≠ 0 := hy
  have hly := (mul_eq_zero.mp (h y)).resolve_right hry
  have hz := h (x + y)
  rw [map_add,map_add,hly,hrx,add_zero,zero_add] at hz
  exact (mul_ne_zero hx hry) hz

theorem card_index_three {A : Type*} [AddCommGroup A] (f : A →+ ZMod 3) (hf : f ≠ 0) :
    Nat.card A = 3 * Nat.card f.ker := by
  have hd : Nat.card f.range ∣ Nat.card (ZMod 3) := ⟨_,f.range.card_mul_index.symm⟩
  have h₃ : Nat.card (ZMod 3) = 3 := by simp
  rw [h₃] at hd
  have hne : Nat.card f.range ≠ 1 := by
    intro hone
    have hb := (AddSubgroup.card_eq_one.mp hone)
    exact hf (AddMonoidHom.range_eq_bot_iff.mp hb)
  have hcard : Nat.card f.range = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left hne
  simpa only [AddSubgroup.index_ker,hcard,Nat.mul_comm] using f.ker.card_mul_index.symm

/-- Changing between the two local isotropic lines changes the global count by exactly three. -/
theorem local_switch {A : Type*} [AddCommGroup A] (U : AddSubgroup A) (l r : A →+ ZMod 3)
    (hiso : ∀ u : U, l u.val * r u.val = 0)
    (hactive : ∃ u : U, l u.val ≠ 0 ∨ r u.val ≠ 0) :
    Nat.card (U ⊓ l.ker : AddSubgroup A) = 3 * Nat.card (U ⊓ r.ker : AddSubgroup A) ∨
    Nat.card (U ⊓ r.ker : AddSubgroup A) = 3 * Nat.card (U ⊓ l.ker : AddSubgroup A) := by
  let nl := l.comp U.subtype
  let nr := r.comp U.subtype
  have count (p : A →+ ZMod 3) :
      Nat.card (U ⊓ p.ker : AddSubgroup A) = Nat.card (p.comp U.subtype).ker := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨⟨x.val,x.2.1⟩,x.2.2⟩
        invFun := fun x => ⟨x.val.val,x.val.2,x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [count,count]
  have cz (p : U →+ ZMod 3) (hp : p = 0) : Nat.card p.ker = Nat.card U := by
    rw [hp,AddMonoidHom.ker_zero]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hm : ¬(nl = 0 ∧ nr = 0) := by
    rintro ⟨h1,h2⟩
    obtain ⟨u,hu|hu⟩ := hactive
    · exact hu (DFunLike.congr_fun h1 u)
    · exact hu (DFunLike.congr_fun h2 u)
  rcases one_axis nl nr hiso with ht | ht
  · left
    exact (cz nl ht).trans (card_index_three nr (fun h => hm ⟨ht,h⟩))
  · right
    exact (cz nr ht).trans (card_index_three nl (fun h => hm ⟨h,ht⟩))

/-- The parity of the three-adic valuation reverses at each single-plane switch. -/
theorem switch_parity (s : ℕ → ℕ) (m : ℕ) (hpos : 0 < s 0)
    (hs : ∀ i < m, s i = 3*s (i+1) ∨ s (i+1) = 3*s i) :
    0 < s m ∧ (s m).factorization 3 % 2 = ((s 0).factorization 3 + m) % 2 := by
  induction m with
  | zero => exact ⟨hpos,by simp⟩
  | succ m ih =>
    obtain ⟨hp,hpar⟩ := ih (fun i hi => hs i (by omega))
    have three (a : ℕ) (ha : a ≠ 0) :
        (3*a).factorization 3 = a.factorization 3 + 1 := by
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3),add_comm]
    rcases hs m (by omega) with hh|hh
    · have hp' : 0 < s (m+1) := by omega
      have he := congrArg (fun n : ℕ => n.factorization 3) hh
      change (s m).factorization 3 = (3*s (m+1)).factorization 3 at he
      rw [three _ hp'.ne'] at he
      exact ⟨hp',by omega⟩
    · rw [hh,three _ hp.ne']
      exact ⟨by omega,by omega⟩

theorem nonsquare_end (s : ℕ → ℕ) (m t a u : ℕ) (hm : Odd m)
    (hpos : 0 < s 0) (h0 : s 0 = t * u^2) (hend : s m = t * a)
    (steps : ∀ i < m, s i = 3*s (i+1) ∨ s (i+1) = 3*s i) : ¬ IsSquare a := by
  obtain ⟨hp,hpar⟩ := switch_parity s m hpos steps
  rintro ⟨v,hv⟩
  have ht : t ≠ 0 := by intro ht; simp [h0,ht] at hpos
  have hu : u ≠ 0 := by intro hu; simp [h0,hu] at hpos
  have hv' : v ≠ 0 := by intro hz; simp [hend,hv,hz] at hp
  rw [h0,hend,hv,Nat.factorization_mul ht (mul_ne_zero hv' hv'),
    Nat.factorization_mul hv' hv',Nat.factorization_mul ht (pow_ne_zero 2 hu),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul] at hpar
  obtain ⟨k,hk⟩ := hm
  omega

open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve IsDedekindDomain NumberField

/-- Exact three-descent count with the rational three-torsion correction. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    let X := E.galoisRepresentation
    let C := homogeneousCochains X
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π X 1)).toLinearMap.toAddMonoidHom
    let Z := (nsmulAddMonoidHom (α := C.cycles 1) 3).ker
    let B := ((nsmulAddMonoidHom 3).ker.map d).comap Z.subtype
    let q := QuotientAddGroup.mk' B
    let S := ((E.tateShafarevich.comap f).comap Z.subtype).map q
    let F := E.Point ⧸ Submodule.torsion ℤ E.Point
    Nat.card S = Nat.card (nsmulAddMonoidHom (α := E.Point) 3).ker *
      (Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) *
        Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

set_option maxHeartbeats 1600000 in
/-- A local comparison with a square reference at every simple zero. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    let X := E.galoisRepresentation
    let C := homogeneousCochains X
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π X 1)).toLinearMap.toAddMonoidHom
    let Z := (nsmulAddMonoidHom (α := C.cycles 1) 3).ker
    let B := ((nsmulAddMonoidHom 3).ker.map d).comap Z.subtype
    let q := QuotientAddGroup.mk' B
    let S := ((E.tateShafarevich.comap f).comap Z.subtype).map q
    ∃ (m u : ℕ) (D : ℕ → AddSubgroup (Z ⧸ B)), Odd m ∧
      0 < Nat.card (D 0) ∧
      Nat.card (D 0) = Nat.card (nsmulAddMonoidHom (α := E.Point) 3).ker * u^2 ∧
      D m = S ∧
      ∀ i < m, ∃ (v : HeightOneSpectrum (𝓞 K)) (U : AddSubgroup (Z ⧸ B))
          (l r : (Z ⧸ B) →+ ZMod 3),
        let φ := Field.absoluteGaloisGroup.map (algebraMap K (v.adicCompletion K))
        let Y := TopRep.res (φ : _ →* _) X
        let R := (ConcreteCategory.hom (cocyclesMap (X := X) (Y := Y) φ (𝟙 Y) 1)).toLinearMap.toAddMonoidHom
        let d' := (ConcreteCategory.hom ((homogeneousCochains Y).toCycles 0 1)).toLinearMap.toAddMonoidHom
        let Z' := (nsmulAddMonoidHom (α := (homogeneousCochains Y).cycles 1) 3).ker
        let B' := ((nsmulAddMonoidHom 3).ker.map d').comap Z'.subtype
        let loc (z : Z) : Z' := ⟨R z.val, by
          change (3 : ℕ) • R z.val = 0
          rw [← map_nsmul, show (3 : ℕ) • z.val = 0 from z.property,map_zero]⟩
        (∃ l' r' : (Z' ⧸ B') →+ ZMod 3, Function.Surjective (l'.prod r') ∧
          ∀ z : Z, l (q z) = l' (QuotientAddGroup.mk' B' (loc z)) ∧
            r (q z) = r' (QuotientAddGroup.mk' B' (loc z))) ∧
        D i = U ⊓ l.ker ∧ D (i+1) = U ⊓ r.ker ∧
        (∀ x : U, l x.val * r x.val = 0) ∧ (∃ x : U, l x.val ≠ 0 ∨ r x.val ≠ 0)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.H1 := by
  intro hc hpath K _ _ _ E _ L hL ho
  obtain ⟨m,u,D,hm,hpos,h0,he,hlocal⟩ := hpath K E L hL ho
  apply nonsquare_end (fun i => Nat.card (D i)) m _ _ u hm hpos h0
  · rw [he]
    exact hc K E
  · intro i hi
    obtain ⟨v,U,l,r,_,hbefore,hafter,hiso,hact⟩ := hlocal i hi
    rw [hbefore,hafter]
    exact local_switch U l r hiso hact

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1
