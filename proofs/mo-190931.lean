import OMAStatements.S_mo_190931
import Mathlib

open OMA.S_mo_190931
open scoped TensorProduct

universe u

theorem OMA.mo190931_lift {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] {K : Type*}
    [Field K] (g : A →+* K) (hg : RingHom.ker g = P) :
    ∃ i : FractionRing (A ⧸ P) →+* K,
      i.comp ((algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)) = g := by
  have hle : ∀ a ∈ P, g a = 0 := fun a ha => by rw [← hg] at ha; exact ha
  have hinj : Function.Injective (Ideal.Quotient.lift P g hle) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.lift_mk] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hg]
    exact hq
  refine ⟨IsFractionRing.lift hinj, ?_⟩
  ext a
  simp [IsFractionRing.lift_algebraMap]

theorem OMA.mo190931_kerinj {A : Type*} [CommRing A] {K L : Type*} [Field K] [Ring L]
    [Nontrivial L] (i : K →+* L) (g : A →+* K) : RingHom.ker (i.comp g) = RingHom.ker g := by
  ext a
  simp [RingHom.mem_ker, map_eq_zero_iff i i.injective]

noncomputable def OMA.mo190931_pt {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] : Point A where
  K := FractionRing (A ⧸ P)
  map := (algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp (Ideal.Quotient.mk P)

theorem OMA.mo190931_ptker {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] :
    RingHom.ker (OMA.mo190931_pt P).map = P := by
  ext a
  rw [RingHom.mem_ker]
  show algebraMap (A ⧸ P) (FractionRing (A ⧸ P)) (Ideal.Quotient.mk P a) = 0 ↔ a ∈ P
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  refine ⟨fun x y => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [← hi, ← hj, OMA.mo190931_kerinj, OMA.mo190931_kerinj]
  · intro h
    have : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime x.map
    obtain ⟨ix, hix⟩ := OMA.mo190931_lift (RingHom.ker x.map) x.map rfl
    obtain ⟨iy, hiy⟩ := OMA.mo190931_lift (RingHom.ker x.map) y.map h.symm
    exact ⟨OMA.mo190931_pt (RingHom.ker x.map), ix, iy, hix, hiy⟩
  · rintro ⟨z, i, j, hi, hj⟩
    have h1 := OMA.mo190931_kerinj i x.map
    have h2 := OMA.mo190931_kerinj j y.map
    rw [hi] at h1
    rw [hj] at h2
    rw [← h1, h2]
  · intro h
    let P := RingHom.ker x.map
    have : P.IsPrime := RingHom.ker_isPrime x.map
    obtain ⟨ix, hix⟩ := OMA.mo190931_lift P x.map rfl
    obtain ⟨iy, hiy⟩ := OMA.mo190931_lift P y.map h.symm
    let Q := FractionRing (A ⧸ P)
    let q : A →+* Q := (algebraMap (A ⧸ P) Q).comp (Ideal.Quotient.mk P)
    let _ : Algebra Q x.K := ix.toAlgebra
    let _ : Algebra Q y.K := iy.toAlgebra
    have : Nontrivial (x.K ⊗[Q] y.K) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain Q x.K y.K
        ix.injective iy.injective
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (x.K ⊗[Q] y.K)
    letI : Field ((x.K ⊗[Q] y.K) ⧸ M) := Ideal.Quotient.field M
    let i : x.K →+* (x.K ⊗[Q] y.K) ⧸ M := (Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeLeft (R := Q) (S := Q) (A := x.K) (B := y.K)).toRingHom
    let j : y.K →+* (x.K ⊗[Q] y.K) ⧸ M := (Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeRight (R := Q) (A := x.K) (B := y.K)).toRingHom
    let z : Point A := { K := (x.K ⊗[Q] y.K) ⧸ M, map := i.comp x.map }
    refine ⟨z, i, j, rfl, ?_⟩
    ext a
    have hx' : x.map a = algebraMap Q x.K (q a) := (RingHom.congr_fun hix a).symm
    have hy' : y.map a = algebraMap Q y.K (q a) := (RingHom.congr_fun hiy a).symm
    show j (y.map a) = i (x.map a)
    rw [hx', hy']
    simp only [i, j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes]
  · let f : Point A → PrimeSpectrum A := fun x => ⟨RingHom.ker x.map, RingHom.ker_isPrime _⟩
    let e0 : Quotient (kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift f (fun x y h => PrimeSpectrum.ext h)
    have hinj : Function.Injective e0 := by
      intro a b
      induction a using Quotient.ind
      induction b using Quotient.ind
      intro h
      apply Quotient.sound
      exact congrArg PrimeSpectrum.asIdeal h
    have hsurj : Function.Surjective e0 := by
      intro p
      refine ⟨Quotient.mk _ (OMA.mo190931_pt p.asIdeal), PrimeSpectrum.ext ?_⟩
      exact OMA.mo190931_ptker p.asIdeal
    exact ⟨Equiv.ofBijective e0 ⟨hinj, hsurj⟩, fun x => rfl⟩
