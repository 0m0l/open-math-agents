import OMAStatements.S_mo_476863

/-!
The analytic input is the ordinary modular-symbol interpolation formula for
the level-256 newform of y²=x³+2x, with its functional equations. The base
curve has U₂, T₃, T₅ eigenvalues 0, 0, 4. Clearing denominators of its
nonzero real modular symbol gives a common integral vector and a common
nonzero period scale. This input allows either functional-equation sign.
The independent finite input computes what those Hecke conditions imply
for the four quadratic winding paths.
-/

namespace OMA.R_mo_476863_R1

open OMA.S_mo_476863

def H1 : Prop :=
  ∃ (v : Fin 34 → ℤ) (scale : ℂ), v ≠ 0 ∧ compatible v ∧ scale ≠ 0 ∧
    ∀ i : Fin 4, let d := factors 5 13 i
      ∃ (N : ℕ) (L : ℂ → ℂ) (eps : ℂ), 0 < N ∧
        hasAnalyticL (curve 2 d) L ∧ signLaw N L eps ∧
        L 1 * ((Real.sqrt (d:ℝ) : ℝ) : ℂ) = scale * (paths.mulVec v i : ℂ)

def H2 : Prop :=
  ∀ v : Fin 34 → ℤ, v ≠ 0 → compatible v → ∀ i : Fin 4, paths.mulVec v i ≠ 0

private theorem forcing_sign {N : ℕ} {L : ℂ → ℂ} {e : ℂ} (hN : 0 < N)
    (hc : L 1 ≠ 0) (h : signLaw N L e) : e = 1 := by
  have z : completed N L 1 ≠ 0 := by
    have a : (Real.sqrt (N:ℝ) / (2*Real.pi)) ≠ 0 := by positivity
    simpa [completed, Complex.Gamma_one] using
      mul_ne_zero (Complex.ofReal_ne_zero.mpr a) hc
  have he := h 1 (by norm_num) (by norm_num)
  norm_num at he
  apply mul_right_cancel₀ z
  simpa using he.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_476863.main := by
  intro analytic arithmetic
  obtain ⟨v,c,hv,he,hc,data⟩ := analytic
  refine ⟨2,5,13,(Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 2)).squarefree,
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).squarefree,
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)).squarefree,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · exact ⟨-2,1,by norm_num⟩
  · exact ⟨-6,1,by norm_num⟩
  · exact ⟨-5,2,by norm_num⟩
  intro i
  obtain ⟨N,L,eps,hN,hL,hε,hvalue⟩ := data i
  have hnon : L 1 ≠ 0 := by
    intro hz
    have hw := arithmetic v hv he i
    rw [hz,zero_mul] at hvalue
    exact (mul_ne_zero hc (by exact_mod_cast hw)) hvalue.symm
  have ha := hL.1 1
  have hord : meromorphicOrderAt L 1 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero ha.meromorphicAt).1
      ⟨L 1,hnon,ha.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))⟩
  refine ⟨N,L,hN,hL,hord,?_,fun e h => forcing_sign hN hnon h⟩
  rwa [← forcing_sign hN hnon hε]

end OMA.R_mo_476863_R1
