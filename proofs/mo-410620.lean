import OMAStatements.S_mo_410620
import Mathlib

namespace OMA.P_mo_410620
open Polynomial

lemma root {A : Type} [CommRing A] {n : ℕ} (hn : IsUnit (n : A)) {v : A} (hv : IsNilpotent v) :
    ∃ y : A, IsUnit y ∧ y ^ n = 1 + v := by
  obtain ⟨r, ⟨h1, h2⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero
    (P := (X ^ n - C (1 + v) : A[X])) (x := (1 : A)) (by simpa using hv.neg)
    (by simpa [derivative_X_pow] using hn)
  refine ⟨r, ?_, ?_⟩
  · have := h1.isUnit_one_sub
    simpa using this
  · simp at h2
    linear_combination h2

lemma frob {p : ℕ} (hp : p.Prime) {k : Type} [CommRing k] [CharP k p] (a : ℕ) :
    (a : k) ^ p = a := by
  have := Fact.mk hp
  have := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.pow_card (a : ZMod p))
  rw [map_pow, map_natCast] at this
  exact this

end OMA.P_mo_410620

open Polynomial OMA.P_mo_410620 in
/-- Polynomial unit criterion, Newton lifting for n-th roots, Frobenius/degree for Artin-Schreier,
and transport of conjugacy classes along the precomposition bijection. -/
theorem OMA.solution : type_of% @OMA.S_mo_410620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u
    obtain ⟨h0, h1⟩ := coeff_isUnit_isNilpotent_of_isUnit u.isUnit
    exact ⟨h0, fun k hk => h1 k (by omega)⟩
  · intro A _ n _ hn v hv
    exact root hn hv
  · intro R _ n hn1 hn hpow u
    obtain ⟨h0, h1⟩ := coeff_isUnit_isNilpotent_of_isUnit u.isUnit
    obtain ⟨c, hc⟩ := hpow _ h0
    have hcu : IsUnit c := (isUnit_pow_iff (by omega)).mp (hc ▸ h0)
    set N : R[X] := (u : R[X]) - C (u.val.coeff 0) with hNdef
    have hN : IsNilpotent N := by
      rw [Polynomial.isNilpotent_iff]
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · simp [N]
      · simpa [N, coeff_C, hi] using h1 i hi
    set d : R := ↑(h0.unit⁻¹) with hd
    have hv : IsNilpotent (C d * N) := (Commute.all _ _).isNilpotent_mul_left hN
    have hnX : IsUnit (n : R[X]) := by simpa using hn.map (C : R →+* R[X])
    obtain ⟨y, hyu, hy⟩ := root hnX hv
    refine ⟨((hcu.map (C : R →+* R[X])).unit * hyu.unit), ?_⟩
    ext1
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, IsUnit.unit_spec, mul_pow, hy]
    rw [← map_pow, hc]
    have hdc : u.val.coeff 0 * d = 1 := by simp [d]
    calc C (u.val.coeff 0) * (1 + C d * N) = C (u.val.coeff 0) + C (u.val.coeff 0 * d) * N := by
          rw [C_mul]; ring
      _ = (u : R[X]) := by rw [hdc, C_1, one_mul, hNdef]; ring
  · intro p hp k _ _ _
    have := Fact.mk hp
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_410620.artinSchreierPoly, derivative_X_pow]
    · intro f a
      rw [add_pow_char, ← map_pow, frob hp]
      ring
    · intro f h
      have hX : (f ^ p - f).natDegree = 1 := by rw [h, natDegree_X]
      rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
      · rw [eq_C_of_natDegree_eq_zero h0, ← map_pow, ← map_sub, natDegree_C] at hX
        omega
      · have hp2 := hp.two_le
        have hlt : f.natDegree < (f ^ p).natDegree := by
          rw [natDegree_pow]; nlinarith
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow] at hX
        nlinarith
  · intro p P₁ P₀ _ _ f hf G _ _ hG
    have B := hf G hG
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a b
      induction a using Quotient.inductionOn with | h ψ₁ => ?_
      induction b using Quotient.inductionOn with | h ψ₂ => ?_
      intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      have : ((MulAut.conj g).toMonoidHom.comp ψ₁).comp f = ψ₂.comp f := by
        ext x; simp [hg x]
      have h2 := B.1 this
      exact Quotient.sound ⟨g, fun x => by rw [← h2]; simp⟩
    · intro a
      induction a using Quotient.inductionOn with | h φ => ?_
      obtain ⟨ψ, hψ⟩ := B.2 φ
      exact ⟨Quotient.mk _ ψ, by rw [← hψ]; rfl⟩
    · intro hP
      constructor
      intro a b
      induction a using Quotient.inductionOn with | h φ₁ => ?_
      induction b using Quotient.inductionOn with | h φ₂ => ?_
      obtain ⟨ψ₁, h1⟩ := B.2 φ₁
      obtain ⟨ψ₂, h2⟩ := B.2 φ₂
      have : ψ₁ = ψ₂ := MonoidHom.ext fun x => by
        rw [Subsingleton.elim x 1, map_one, map_one]
      rw [← h1, ← h2, this]
