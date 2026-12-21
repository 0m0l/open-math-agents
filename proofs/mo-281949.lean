import OMAStatements.S_mo_281949

open OMA.S_mo_281949
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  classical
  intro R _ _ I x _
  dsimp only
  let q : R →+* R ⧸ Ideal.span {x} := Ideal.Quotient.mk _
  let m := IsLocalRing.maximalIdeal R
  let J := Ideal.map q I
  let N := Ideal.map q m
  change ringKrullDim (Fiber J N) ≤ ringKrullDim (Fiber I m)
  let f : rees I →+* rees J :=
    ((Polynomial.mapRingHom q).comp (rees I).subtype).codRestrict (rees J) (by
      intro p n
      change (p.1.map q).coeff n ∈ J ^ n
      rw [Polynomial.coeff_map]
      have h := Ideal.mem_map_of_mem q (p.property n)
      simpa only [J, Ideal.map_pow] using h)
  have hf : Function.Surjective f := by
    intro p
    have hcoeff (n : ℕ) : ∃ r : R, r ∈ I ^ n ∧ q r = p.1.coeff n := by
      have h : p.1.coeff n ∈ Ideal.map q (I ^ n) := by
        simpa only [J, Ideal.map_pow] using p.property n
      exact (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp h
    choose g hg hgq using hcoeff
    let P : R[X] := p.1.support.sum (fun k => C (g k) * X ^ k)
    have hterm (k : ℕ) : C (g k) * X ^ k ∈ rees I := by
      intro n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : n = k
      · subst n
        simpa using hg k
      · rw [if_neg h, mul_zero]
        exact (I ^ n).zero_mem
    have hP : P ∈ rees I := by
      dsimp only [P]
      apply Subring.sum_mem
      intro k _
      exact hterm k
    have hmap : P.map q = p.1 := by
      simp only [P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, hgq]
      simpa [Polynomial.sum] using p.1.sum_C_mul_X_pow_eq
    refine ⟨⟨P, hP⟩, ?_⟩
    apply Subtype.ext
    change P.map q = p.1
    exact hmap
  let K : Ideal (rees I) := Ideal.map (constants I) m
  let L : Ideal (rees J) := Ideal.map (constants J) N
  let g : rees I →+* Fiber J N := (Ideal.Quotient.mk L).comp f
  have hle : K ≤ RingHom.ker g := by
    dsimp only [K]
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change constants I b ∈ RingHom.ker g
    rw [RingHom.mem_ker]
    change (Ideal.Quotient.mk L) (f (constants I b)) = 0
    have hfc : f (constants I b) = constants J (q b) := by
      apply Subtype.ext
      change (C b).map q = C (q b)
      simp
    rw [Ideal.Quotient.eq_zero_iff_mem, hfc]
    exact Ideal.mem_map_of_mem (constants J) (Ideal.mem_map_of_mem q hb)
  have hkill : ∀ a ∈ K, g a = 0 := by
    intro a ha
    exact RingHom.mem_ker.mp (hle ha)
  let F : Fiber I m →+* Fiber J N := Ideal.Quotient.lift K g hkill
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p', hp'⟩ := hf p
    refine ⟨Ideal.Quotient.mk K p', ?_⟩
    change (Ideal.Quotient.mk L) (f p') = (Ideal.Quotient.mk L) p
    rw [hp']
  exact ringKrullDim_le_of_surjective F hF
