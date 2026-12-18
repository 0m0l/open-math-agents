import OMAStatements.S_mo_330438

open OMA.S_mo_330438

namespace OMA.P_mo_330438

universe u

theorem br_one {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Poisson R A) (b : A) : P.bracket b 1 = 0 := by
  have h := P.leibniz b 1 1
  simp only [mul_one, one_mul] at h
  have h2 : P.bracket b 1 + P.bracket b 1 - P.bracket b 1 = 0 := by rw [← h]; ring
  simpa using h2

theorem one_br {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Poisson R A) (b : A) : P.bracket 1 b = 0 := by
  rw [P.skew, br_one, neg_zero]

theorem alg_br {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (P : Poisson R A) (r : R) (b : A) : P.bracket (algebraMap R A r) b = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, P.smul_left, one_br, smul_zero]

end OMA.P_mo_330438

theorem OMA.solution : type_of% @OMA.S_mo_330438.main := by
  intro R A _ _ _ P n x hfree I hxI hbr hmin
  have brI : ∀ a : A, (∃ r : R, a - algebraMap R A r ∈ I) → ∀ b, P.bracket a b ∈ I := by
    rintro a ⟨r, hr⟩ b
    have e : a = algebraMap R A r + (a - algebraMap R A r) := by ring
    rw [e, P.add_left, OMA.P_mo_330438.alg_br P r b, zero_add]
    exact hbr _ hr b
  have key : ∀ a : A, ∃ r : R, a - algebraMap R A r ∈ I := by
    let S : Subalgebra R A := Subalgebra.comap (Ideal.Quotient.mkₐ R I) ⊥
    have memS : ∀ a, a ∈ S ↔ ∃ r : R, a - algebraMap R A r ∈ I := by
      intro a
      simp only [S, Subalgebra.mem_comap, Algebra.mem_bot, Set.mem_range]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rw [← (Ideal.Quotient.mkₐ R I).commutes r, Ideal.Quotient.mkₐ_eq_mk] at hr
        exact Ideal.Quotient.eq.mp hr.symm
      · rintro ⟨r, h⟩
        refine ⟨r, ?_⟩
        rw [← (Ideal.Quotient.mkₐ R I).commutes r, Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq.mpr h).symm
    have hall := hfree.1 S (fun i => (memS _).2 ⟨0, by simpa using hxI i⟩)
      (fun a ha b _ => (memS _).2 ⟨0, by simpa using brI a ((memS a).1 ha) b⟩)
    exact fun a => (memS a).1 (hall a)
  obtain ⟨f, ⟨hfx, hfbr⟩, -⟩ := hfree.2 R (zeroPoisson R) (fun _ => 0)
  have hle : I ≤ RingHom.ker f := by
    apply hmin
    · intro i
      rw [RingHom.mem_ker]
      exact hfx i
    · intro a _ b
      rw [RingHom.mem_ker]
      exact hfbr a b
  have hIker : I = RingHom.ker f := by
    apply le_antisymm hle
    intro a ha
    rw [RingHom.mem_ker] at ha
    obtain ⟨r, hr⟩ := key a
    have h2 : r = 0 := by
      have h3 := hle hr
      rw [RingHom.mem_ker, map_sub, ha, AlgHom.commutes] at h3
      simpa using h3
    subst h2
    simpa using hr
  have hsurj : Function.Surjective f := fun r => ⟨algebraMap R A r, by simp⟩
  refine ⟨⟨(Ideal.quotientEquivAlgOfEq R hIker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩, fun a b => ?_⟩
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact brI a (key a) b
