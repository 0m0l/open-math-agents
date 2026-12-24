import OMAStatements.S_mo_410620
import Mathlib

open OMA.S_mo_410620 Polynomial

theorem OMA_aux_root {A : Type} [CommRing A] {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit (n : A))
    {v : A} (hv : IsNilpotent v) : ∃ y : A, IsUnit y ∧ y ^ n = 1 + v := by
  have e1 : Polynomial.aeval (1 : A) (X ^ n - C (1 + v) : A[X]) = -v := by
    simp
  have e2 : Polynomial.aeval (1 : A) (derivative (X ^ n - C (1 + v) : A[X])) = (n : A) := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    simp
  have h1 : IsNilpotent (Polynomial.aeval (1 : A) (X ^ n - C (1 + v) : A[X])) := by
    rw [e1]
    exact hv.neg
  have h2 : IsUnit (Polynomial.aeval (1 : A) (derivative (X ^ n - C (1 + v) : A[X]))) := by
    rw [e2]
    exact hu
  obtain ⟨r, ⟨-, hr2⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero h1 h2
  have hr3 : r ^ n = 1 + v := by
    have h3 : r ^ n - (1 + v) = 0 := by simpa using hr2
    exact sub_eq_zero.mp h3
  refine ⟨r, ?_, hr3⟩
  have h4 : IsUnit (r ^ n) := by
    rw [hr3]
    exact hv.isUnit_one_add
  exact (isUnit_pow_iff (by omega : n ≠ 0)).mp h4

theorem OMA_aux_kummer {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit (n : R))
    (hpow : ∀ r : R, IsUnit r → ∃ c : R, c ^ n = r) (u : (Polynomial R)ˣ) :
    ∃ w : (Polynomial R)ˣ, w ^ n = u := by
  have hcu := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
  obtain ⟨c, hc⟩ := hpow _ hcu.1
  have hcn : IsUnit (c ^ n) := by
    rw [hc]
    exact hcu.1
  have hcunit : IsUnit c := (isUnit_pow_iff (by omega : n ≠ 0)).mp hcn
  obtain ⟨b, hb⟩ := hcu.1.exists_right_inv
  have hnil : IsNilpotent (C b * (u : R[X]) - 1) := by
    rw [Polynomial.isNilpotent_iff]
    intro i
    rw [coeff_sub, coeff_C_mul, coeff_one]
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, mul_comm, hb, sub_self]
      exact IsNilpotent.zero
    · rw [if_neg hi, sub_zero]
      exact mem_nilradical.mp
        ((nilradical R).mul_mem_left b (mem_nilradical.mpr (hcu.2 i hi)))
  have hnu : IsUnit ((n : ℕ) : R[X]) := by
    have h1 : (C (n : R) : R[X]) = ((n : ℕ) : R[X]) := map_natCast C n
    rw [← h1]
    exact hu.map C
  obtain ⟨y, hy, hyn⟩ := OMA_aux_root hn hnu hnil
  have hCc : IsUnit (C c : R[X]) := hcunit.map C
  refine ⟨hCc.unit * hy.unit, ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, mul_pow, hyn,
    ← C_pow, hc]
  have h5 : C (coeff (u : R[X]) 0) * C b = 1 := by rw [← C_mul, hb, C_1]
  calc C (coeff (u : R[X]) 0) * (1 + (C b * (u : R[X]) - 1))
      = (C (coeff (u : R[X]) 0) * C b) * (u : R[X]) := by ring
    _ = (u : R[X]) := by rw [h5, one_mul]

theorem OMA_aux_as {p : ℕ} (hp : Nat.Prime p) {k : Type} [CommRing k] [IsDomain k] [CharP k p] :
    Polynomial.derivative (artinSchreierPoly k p) = -1 ∧
      (∀ (f : Polynomial k) (a : ℕ),
        (f + Polynomial.C (a : k)) ^ p - (f + Polynomial.C (a : k)) = f ^ p - f) ∧
      (∀ f : Polynomial k, f ^ p - f ≠ Polynomial.X) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · have hp0 : ((p : ℕ) : k[X]) = 0 := CharP.cast_eq_zero k[X] p
    simp [artinSchreierPoly, derivative_X_pow, hp0]
  · intro f a
    have h0 : (a : k) ^ p = a := by
      have h := map_natCast (frobenius k p) a
      rwa [frobenius_def] at h
    have h1 : (C (a : k) : k[X]) ^ p = C (a : k) := by rw [← C_pow, h0]
    rw [add_pow_char, h1]
    ring
  · intro f hf
    have hdeg : (f ^ p - f).natDegree = 1 := by rw [hf, natDegree_X]
    have h2le := hp.two_le
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
    · have h1 : (f ^ p - f).natDegree ≤ 0 := by
        refine (natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_pow, h0]
        simp
      omega
    · have h2 : f.natDegree < (f ^ p).natDegree := by
        rw [Polynomial.natDegree_pow]
        calc f.natDegree < 2 * f.natDegree := by omega
          _ ≤ p * f.natDegree := Nat.mul_le_mul_right _ h2le
      have h3 := natDegree_sub_eq_left_of_natDegree_lt h2
      rw [Polynomial.natDegree_pow] at h3
      have h4 : 2 * 1 ≤ p * f.natDegree := Nat.mul_le_mul h2le hpos
      omega

theorem OMA_aux_five {p : ℕ} {P₁ P₀ : Type} [Group P₁] [Group P₀] {f : P₁ →* P₀}
    (hf : PrimeToPHomotopyEquiv p f) (G : Type) [Group G] [Fintype G]
    (hG : Nat.Coprime p (Fintype.card G)) :
    Function.Bijective (pullbackConjHom (G := G) f) ∧
      (Subsingleton P₀ → Subsingleton (ConjHom P₁ G)) := by
  have hb := hf G hG
  have hsurj : Function.Surjective (pullbackConjHom (G := G) f) := by
    intro q
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep q
    obtain ⟨ψ, hψ⟩ := hb.2 φ
    exact ⟨Quotient.mk (conjSetoid P₀ G) ψ, congrArg (Quotient.mk (conjSetoid P₁ G)) hψ⟩
  refine ⟨⟨?_, hsurj⟩, fun hsub => ?_⟩
  · intro q₁ q₂ h
    obtain ⟨ψ₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨ψ₂, rfl⟩ := Quotient.exists_rep q₂
    have h1 : Quotient.mk (conjSetoid P₁ G) (ψ₁.comp f) =
        Quotient.mk (conjSetoid P₁ G) (ψ₂.comp f) := h
    have h1' : conjRel P₁ G (ψ₁.comp f) (ψ₂.comp f) := Quotient.exact h1
    obtain ⟨g, hg⟩ := h1'
    have h2 : ((MulAut.conj g).toMonoidHom.comp ψ₁).comp f = ψ₂.comp f := by
      ext x
      simpa [MulAut.conj_apply] using (hg x).symm
    have h3 : (MulAut.conj g).toMonoidHom.comp ψ₁ = ψ₂ := hb.1 h2
    have h4 : conjRel P₀ G ψ₁ ψ₂ := by
      refine ⟨g, fun x => ?_⟩
      rw [← h3]
      simp [MulAut.conj_apply]
    exact Quotient.sound h4
  · have := hsub
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    obtain ⟨ψ₁, rfl⟩ := Quotient.exists_rep a'
    obtain ⟨ψ₂, rfl⟩ := Quotient.exists_rep b'
    have h5 : ψ₁ = ψ₂ := by
      ext x
      rw [Subsingleton.elim x 1, map_one, map_one]
    rw [h5]

theorem OMA.solution : type_of% @OMA.S_mo_410620.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u
    have h := Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp u.isUnit
    exact ⟨h.1, fun k hk => h.2 k (by omega)⟩
  · intro A _ n hn hu v hv
    exact OMA_aux_root hn hu hv
  · intro R _ n hn hu hpow u
    exact OMA_aux_kummer hn hu hpow u
  · intro p hp k _ _ _
    exact OMA_aux_as hp
  · intro p P₁ P₀ _ _ f hf G _ _ hG
    exact OMA_aux_five hf G hG
