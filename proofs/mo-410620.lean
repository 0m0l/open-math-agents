import OMAStatements.S_mo_410620
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_410620

namespace RootLift

variable {A : Type} [CommRing A]

private lemma expansion (x : A) (n : ℕ) :
    ∃ b : A, (1 + x) ^ n = 1 + n * x + x ^ 2 * b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨n + b * (1 + x), ?_⟩
    rw [pow_succ, hb, Nat.cast_succ]
    ring

private lemma liftRoot {n : ℕ} (hn : IsUnit (n : A)) (u : A) (m : ℕ)
    (y : A) (hy : IsUnit y) (he : (u - y ^ n) ^ (m + 1) = 0) :
    ∃ z : A, IsUnit z ∧ z ^ n = u := by
  induction m generalizing y with
  | zero =>
    rw [pow_one, sub_eq_zero] at he
    exact ⟨y, hy, he.symm⟩
  | succ m ih =>
    let e := u - y ^ n
    obtain ⟨d, hd⟩ := (hy.pow n |>.mul hn).exists_right_inv
    have ht : IsNilpotent (e * d) :=
      (Commute.all e d).isNilpotent_mul_right ⟨m + 2, he⟩
    refine ih (y * (1 + e * d)) (hy.mul ht.isUnit_one_add) ?_
    obtain ⟨b, hb⟩ := expansion (e * d) n
    have h : u - (y * (1 + e * d)) ^ n = e ^ 2 * (-(y ^ n * d ^ 2 * b)) := by
      rw [mul_pow, hb]
      calc
        _ = (u - y ^ n) - e * (y ^ n * n * d) + e ^ 2 * (-(y ^ n * d ^ 2 * b)) := by ring
        _ = _ := by rw [hd, mul_one, show u - y ^ n = e from rfl, sub_self, zero_add]
    rw [h, mul_pow, ← pow_mul, show 2 * (m + 1) = m + 1 + 1 + m by omega,
      pow_add e (m + 1 + 1), show e ^ (m + 1 + 1) = 0 from he, zero_mul, zero_mul]

end RootLift

theorem OMA.solution : type_of% @OMA.S_mo_410620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u
    obtain ⟨h, h'⟩ := isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
    exact ⟨h, fun k hk => h' k (by omega)⟩
  · intro A _ n _ hn v hv
    obtain ⟨m, hm⟩ := hv
    apply RootLift.liftRoot hn (1 + v) m 1 isUnit_one
    rw [one_pow, add_sub_cancel_left, pow_succ, hm, zero_mul]
  · intro R _ n hn hu roots u
    obtain ⟨h, h'⟩ := isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
    obtain ⟨c, hc⟩ := roots _ h
    have hc' : IsUnit c := (isUnit_pow_iff (by omega : n ≠ 0)).mp (hc.symm ▸ h)
    have he : IsNilpotent (u.val - C c ^ n) := by
      rw [← map_pow, hc, Polynomial.isNilpotent_iff]
      intro i
      rw [coeff_sub, coeff_C]
      split
      · subst i
        simp
      · rw [sub_zero]
        exact h' i (by omega)
    obtain ⟨m, hm⟩ := he
    have hn' : IsUnit (n : Polynomial R) := by simpa using hu.map (C : R →+* Polynomial R)
    obtain ⟨z, hz, hz'⟩ := RootLift.liftRoot hn' u.val m (C c) (hc'.map C)
      (by rw [pow_succ, hm, zero_mul])
    exact ⟨hz.unit, Units.ext hz'⟩
  · intro p hp k _ _ _
    letI : Fact p.Prime := ⟨hp⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [artinSchreierPoly, derivative_X_pow, CharP.cast_eq_zero (Polynomial k) p]
    · intro f a
      have ha : (a : Polynomial k) ^ p = a := map_natCast (frobenius (Polynomial k) p) a
      rw [map_natCast, add_pow_char, ha]
      ring
    · intro f hf
      have h := natDegree_sub_le (f ^ p) f
      rw [hf, natDegree_X, natDegree_pow] at h
      have hd : 0 < f.natDegree := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at h
      have hl : f.natDegree < (f ^ p).natDegree := by
        rw [natDegree_pow]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
      have hh := natDegree_sub_eq_left_of_natDegree_lt hl
      rw [hf, natDegree_X] at hh
      omega
  · intro p P₁ P₀ _ _ f hf G _ _ hG
    obtain ⟨hi, hs⟩ := hf G hG
    have surj : Function.Surjective (pullbackConjHom (G := G) f) := by
      intro q
      induction q using Quotient.inductionOn with
      | _ ψ =>
        obtain ⟨φ, rfl⟩ := hs ψ
        exact ⟨Quotient.mk (conjSetoid P₀ G) φ, rfl⟩
    refine ⟨⟨?_, surj⟩, ?_⟩
    · intro a b
      induction a using Quotient.inductionOn with
      | _ φ =>
        induction b using Quotient.inductionOn with
        | _ ψ =>
          intro h
          have hr : conjRel P₁ G (φ.comp f) (ψ.comp f) := Quotient.exact h
          obtain ⟨g, hg⟩ := hr
          have he : ψ = (MulAut.conj g).toMonoidHom.comp φ :=
            hi (MonoidHom.ext hg)
          exact Quotient.sound ⟨g, fun x => DFunLike.congr_fun he x⟩
    · intro ht
      constructor
      intro a b
      obtain ⟨x, rfl⟩ := surj a
      obtain ⟨y, rfl⟩ := surj b
      apply congrArg (pullbackConjHom f)
      induction x using Quotient.inductionOn with
      | _ φ =>
        induction y using Quotient.inductionOn with
        | _ ψ =>
          have he : φ = ψ := by
            ext t
            rw [ht.elim t 1, map_one, map_one]
          rw [he]
