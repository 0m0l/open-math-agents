import OMAStatements.S_mo_424719
import Mathlib

open Polynomial OMA.S_mo_424719

namespace Quadric

variable {A : Type*} [CommRing A]

private lemma regMod (s t : A) :
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({t} : Set A)) s) ↔
      ∀ g, t ∣ s * g → t ∣ g := by
  constructor
  · intro h g hg
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply h
    rwa [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  · intro h g
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact h x

-- Exchange the two equations by lifting a relation and cancelling s.
private lemma exchange {s t : A} (hs : RegularEquation s)
    (h : ∀ g, s ∣ t * g → s ∣ g) : ∀ g, t ∣ s * g → t ∣ g := by
  rintro g ⟨k, hk⟩
  obtain ⟨l, rfl⟩ := h k ⟨g, hk.symm⟩
  refine ⟨l, sub_eq_zero.mp (hs _ ?_)⟩
  rw [mul_sub, hk, mul_left_comm, sub_self]

private lemma regNat (A : Type*) [CommRing A] [Module.Flat ℤ A]
    (q : ℕ) (hq : q.Prime) : RegularEquation (q : A) := by
  intro g hg
  have h : (q : ℤ) • g = 0 := by simpa [zsmul_eq_mul] using hg
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hq.ne_zero)

private lemma flatNat (h : ∀ q : ℕ, q.Prime → RegularEquation (q : A)) :
    Module.Flat ℤ A := by
  have hn : ∀ n : ℕ, n ≠ 0 → RegularEquation (n : A) := by
    refine induction_on_primes (by simp) (by simp [RegularEquation]) ?_
    intro p a hp ha hpa g hg
    rw [Nat.cast_mul, mul_assoc] at hg
    exact ha (right_ne_zero_of_mul hpa) g (h p hp _ hg)
  have : Module.IsTorsionFree ℤ A := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro z g hg
    rw [zsmul_eq_mul] at hg
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    apply hn z.natAbs (by simpa using hz) g
    rcases le_total 0 z with hpos | hneg
    · simpa using
        (show ((z.natAbs : ℤ) : A) * g = 0 by rw [Int.natCast_natAbs, abs_of_nonneg hpos, hg])
    · have : ((z.natAbs : ℤ) : A) * g = 0 := by
        rw [Int.natCast_natAbs, abs_of_nonpos hneg, Int.cast_neg, neg_mul, hg, neg_zero]
      simpa using this
  infer_instance

private lemma flatCut [Module.Flat ℤ A] {s : A} (hs : RegularEquation s) :
    Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s := by
  constructor
  · intro h q hq
    apply (regMod _ _).mpr
    apply exchange hs
    apply (regMod _ _).mp
    rw [map_natCast]
    exact regNat (Cut s) q hq
  · intro h
    apply flatNat
    intro q hq
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({s} : Set A))) q]
    exact (regMod _ _).mpr (exchange (regNat A q hq) ((regMod _ _).mp (h q hq)))

private lemma nodeFlat (p : ℕ) : Module.Flat ℤ (NodeChart p) := by
  refine flatNat (A := NodeChart p) ?_
  intro q hq
  let f : Plane := C (X : Line) * X - C (C (p : ℤ))
  have hq' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  have hprime : Prime (C (C (q : ℤ)) : Plane) :=
    prime_C_iff.mpr (prime_C_iff.mpr hq')
  have hnd : ¬ (C (C (q : ℤ)) : Plane) ∣ f := by
    intro hd
    have h1 := (C_dvd_iff_dvd_coeff _ _).mp hd 1
    have h2 := (C_dvd_iff_dvd_coeff _ _).mp h1 1
    apply hq'.not_isUnit
    exact isUnit_iff_dvd_one.mpr (by simpa [f, coeff_C] using h2)
  have hr : RegularEquation (C (C (q : ℤ)) : Plane) :=
    fun _ h => (mul_eq_zero.mp h).resolve_left hprime.ne_zero
  have h := (regMod (C (C (q : ℤ))) f).mpr
    (exchange hr (fun _ hd => (hprime.dvd_mul.mp hd).resolve_left hnd))
  simpa only [map_natCast] using h

private lemma regLine {s : Line} (hs : s ≠ 0) : RegularEquation s :=
  fun _ h => (mul_eq_zero.mp h).resolve_left hs

private lemma flatX : Module.Flat ℤ (Cut (X : Line)) := by
  apply flatNat
  intro q hq
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({(X : Line)} : Set Line))) q]
  apply (regMod _ _).mpr
  intro g hg
  apply (prime_X.dvd_mul.mp hg).resolve_left
  rw [X_dvd_iff, ← C_eq_natCast, coeff_C_zero]
  exact_mod_cast hq.ne_zero

private lemma bad (p : ℕ) (hp : p.Prime) :
    ¬ Module.Flat ℤ (Cut ((p : Line) * X ^ 2)) := by
  intro h
  have hprime : Prime (p : Line) := by
    rw [← C_eq_natCast, prime_C_iff, Int.prime_iff_natAbs_prime]
    simpa
  have he := (flatCut (regLine (mul_ne_zero hprime.ne_zero (pow_ne_zero 2 X_ne_zero)))).mp h p hp
  exact hprime.not_isUnit (isUnit_iff_dvd_one.mpr ((regMod _ _).mp he 1 (by simp)))

private lemma regFactor {s t : A} (h : RegularEquation (s * t)) : RegularEquation s := by
  intro g hg
  apply h
  rw [mul_comm s, mul_assoc, hg, mul_zero]

private lemma cutCongr {s t : A} (e : s = t) :
    Module.Flat ℤ (Cut s) ↔ Module.Flat ℤ (Cut t) := by
  subst t
  rfl

end Quadric

open Quadric

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_424719.main := by
  intro p hp
  have := nodeFlat p
  let π : Plane →+* NodeChart p := Ideal.Quotient.mk _
  have huv : π (C (X : Line)) * π X = p := by
    rw [← map_mul, ← sub_eq_zero]
    have h : π (C (X : Line) * X - C (C (p : ℤ))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_sub, map_natCast] using h
  have hprod : RegularEquation (π (C (X : Line)) * π X) := huv.symm ▸ regNat _ p hp
  have hu := regFactor hprod
  rw [mul_comm (π (C (X : Line))) (π X)] at hprod
  have hv := regFactor hprod
  have hline := regLine (show (p : Line) * X ^ 2 ≠ 0 from
    mul_ne_zero (by exact_mod_cast hp.ne_zero) (pow_ne_zero 2 X_ne_zero))
  have h1 (A : Type) [CommRing A] : RegularEquation (1 : A) := by simp [RegularEquation]
  have hf (A : Type) [CommRing A] : Module.Flat ℤ (Cut (1 : A)) := by
    apply flatNat
    intro q _
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({(1 : A)} : Set A))) q]
    exact (regMod _ _).mpr (by simp)
  have badChart : ¬ Module.Flat ℤ (Cut (eqOnZero p 0 1 0)) := by
    intro h
    apply bad p hp
    exact (cutCongr (s := eqOnZero p 0 1 0) (t := (p : Line) * X ^ 2)
      (by simp [eqOnZero])).mp h
  have goodChart : Module.Flat ℤ (Cut (eqOnZero p 0 0 1)) :=
    (cutCongr (s := eqOnZero p 0 0 1) (t := (X : Line)) (by simp [eqOnZero])).mpr flatX
  have goodNode : Module.Flat ℤ (Cut (eqOnTwo p 0 0 1)) :=
    (cutCongr (s := eqOnTwo p 0 0 1) (t := (1 : NodeChart p)) (by simp [eqOnTwo])).mpr
      (hf (NodeChart p))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Effective, eqOnOne, eqOnZero, eqOnTwo, zero_mul, one_mul,
      map_one, map_zero, add_zero, zero_add, map_natCast]
    exact ⟨⟨h1 _, hline, hu⟩, fun h => badChart h.2.1⟩
  · simp only [Effective, eqOnOne, eqOnZero, eqOnTwo, zero_mul, one_mul,
      map_one, map_zero, add_zero, zero_add, map_natCast]
    exact ⟨⟨hline, h1 _, hv⟩, fun h => badChart h.1⟩
  · simp only [Effective, eqOnOne, eqOnZero, eqOnTwo, zero_mul, one_mul,
      map_one, map_zero, add_zero, zero_add]
    exact ⟨⟨regLine X_ne_zero, regLine X_ne_zero, h1 _⟩, goodChart, goodChart, goodNode⟩
  · intro a b c h
    exact and_congr (flatCut h.1) (and_congr (flatCut h.2.1) (flatCut h.2.2))
