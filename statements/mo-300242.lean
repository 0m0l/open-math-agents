import Mathlib

/-!
# Non-isomorphism of the relative Frobenius X^{pf} -> X_{S^{pf}} and non-reducedness

Source: https://mathoverflow.net/questions/300242
(Question body on `S = P^n` over a finite field, comment [0] on the affine case, and
comment [4] proving that `X^{pf} -> X_{S^{pf}}` is not an isomorphism when `X != S` because
`X x_{S, F_S} S` and `X x_S S^{pf}` are non-reduced while `X^{pf}` is reduced.)

We formalize the affine coordinate-ring statement of comment [4]:
1. For a prime `p`, a Noetherian integral domain `R` of characteristic `p` whose absolute
   Frobenius `F = frobenius R p` satisfies `(J.map F).comap F = J` for all ideals `J`
   (which holds whenever `F` is faithfully flat, as in the smooth case), and any nonzero
   proper ideal `I` of `R` (corresponding to a nonempty proper closed subscheme `X` of
   `S = Spec R`):
   - `R / I.map F` (coordinate ring of `X x_{S, F_S} S`) is not reduced;
   - `PerfColim R p / I.map (toPerf R p)` (coordinate ring of `X x_S S^{pf}`, where
     `PerfColim R p = colim (R ->^{F} R ->^{F} ...)`) is not reduced;
   - `PerfColim (R / I) p` (coordinate ring of `X^{pf}`) is reduced and perfect;
   - the relative Frobenius `relFrob : PerfColim R p / I.map (toPerf R p) -> PerfColim (R / I) p`
     is not bijective, and there is no ring isomorphism between its source and target.
2. We instantiate this unconditionally for `R = MvPolynomial (Fin n) k` over any perfect field
   `k` of characteristic `p` (including every finite field), modeling `S = A^n_k` and every
   standard affine open chart `D_+(x_i)` of `P^n_k` for `n >= 1`.

What is NOT stated:
- Glued projective schemes `P^n_k` (only the affine charts `A^n_k` and general affine domains `R`),
- Liftability to mixed characteristic / Witt vectors,
- Faithful flatness of Frobenius for general smooth rings (the contraction property
  `(J.map F).comap F = J` is assumed directly in part 1, and proved unconditionally for
  `MvPolynomial (Fin n) k` in part 2).

Credit: @yhay81
-/

namespace OMA.S_mo_300242

/-- Iterated absolute Frobenius endomorphism `x ↦ x^(p^n)` on a commutative ring of char `p`. -/
def frobStep (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | n + 1 => (frobenius R p).comp (frobStep R p n)

/-- Transition maps `i ≤ j ↦ frobenius^(j - i)` for the sequential perfection colimit. -/
def frobMap (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {i j : ℕ} (_ : i ≤ j) : R →+* R :=
  frobStep R p (j - i)

/-- The iterated Frobenius maps form a directed system indexed by `ℕ`. -/
instance frobDirected (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    DirectedSystem (fun _ : ℕ => R) (fun {_ _} h => frobMap R p h) where
  map_self i x := by simp [frobMap, frobStep]
  map_map {i j k} hij hjk x := by
    have hadd : ∀ a b : ℕ, frobStep R p a (frobStep R p b x) = frobStep R p (a + b) x := by
      intro a b
      induction a with
      | zero => simp [frobStep]
      | succ n ih =>
        simp only [frobStep, RingHom.comp_apply, ih, Nat.succ_add]
    simp only [frobMap, hadd]
    congr 2; omega

/-- The direct-limit perfection `colim (R →^F R →^F ⋯)` of a char-`p` commutative ring. -/
abbrev PerfColim (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :=
  DirectLimit (fun _ : ℕ => R) (fun i j h => frobMap R p h)

/-- Canonical map `R →+* PerfColim R p` from stage `0`. -/
noncomputable def toPerf (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    R →+* PerfColim R p :=
  DirectLimit.Ring.of (fun _ : ℕ => R) (fun _ _ h => frobMap R p h) 0

/-- A proper quotient of a char-`p` commutative ring (`p` prime) again has characteristic `p`. -/
def charPQuot (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (I : Ideal R) (hI : I ≠ ⊤) : CharP (R ⧸ I) p where
  cast_eq_zero_iff x := by
    constructor
    · intro hx
      by_contra hndvd
      have hne : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hu : IsUnit (x : R) := by
        have h1 := (isUnit_iff_ne_zero.mpr hne).map (ZMod.castHom (dvd_refl p) R)
        simpa [map_natCast] using h1
      have hmem : (x : R) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_natCast])
      exact hI (Ideal.eq_top_of_isUnit_mem I hmem hu)
    · intro hdvd
      rw [← map_natCast (Ideal.Quotient.mk I) x,
        (CharP.cast_eq_zero_iff R p x).mpr hdvd, map_zero]

/-- The perfection of a proper quotient `R ⧸ I` (using `charPQuot`). -/
abbrev PerfQuot (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (I : Ideal R) (hI : I ≠ ⊤) :=
  @PerfColim (R ⧸ I) _ p _ (charPQuot R p I hI)

/-- Relative Frobenius map `PerfColim R p ⧸ I·PerfColim R p →+* PerfColim (R ⧸ I) p`,
corresponding to `X^{pf} → X ×_S S^{pf}` on coordinate rings. -/
noncomputable def relFrob (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (I : Ideal R) (hI : I ≠ ⊤) :
    PerfColim R p ⧸ I.map (toPerf R p) →+* PerfQuot R p I hI :=
  letI : CharP (R ⧸ I) p := charPQuot R p I hI
  let liftColim : PerfColim R p →+* PerfColim (R ⧸ I) p :=
    DirectLimit.Ring.lift (fun _ : ℕ => R) (fun _ _ h => frobMap R p h) (PerfColim (R ⧸ I) p)
      (fun i => (DirectLimit.Ring.of (fun _ : ℕ => R ⧸ I)
        (fun _ _ hab => frobMap (R ⧸ I) p hab) i).comp (Ideal.Quotient.mk I))
      (fun i j hij x => by
        have hcomm : ∀ n : ℕ,
            Ideal.Quotient.mk I (frobStep R p n x) =
              frobStep (R ⧸ I) p n (Ideal.Quotient.mk I x) := by
          intro n
          induction n with
          | zero => rfl
          | succ m ih =>
            simp only [frobStep, RingHom.comp_apply, frobenius_def, map_pow, ih]
        change DirectLimit.Ring.of (fun _ : ℕ => R ⧸ I) (fun _ _ hab => frobMap (R ⧸ I) p hab) j
            (Ideal.Quotient.mk I (frobStep R p (j - i) x)) =
          DirectLimit.Ring.of (fun _ : ℕ => R ⧸ I) (fun _ _ hab => frobMap (R ⧸ I) p hab) i
            (Ideal.Quotient.mk I x)
        rw [hcomm (j - i)]
        exact DirectLimit.Ring.of_f (G := fun _ : ℕ => R ⧸ I)
          (f := fun _ _ hab => frobMap (R ⧸ I) p hab) hij (Ideal.Quotient.mk I x))
  Ideal.Quotient.lift (I.map (toPerf R p)) liftColim (by
    intro y hy
    have hle : I.map (toPerf R p) ≤ RingHom.ker liftColim := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change liftColim (toPerf R p a) = 0
      dsimp only [liftColim, toPerf]
      rw [DirectLimit.Ring.lift_of]
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact hle hy)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharP R p],
        (∀ J : Ideal R, (J.map (frobenius R p)).comap (frobenius R p) = J) →
        ∀ (I : Ideal R), I ≠ ⊥ → ∀ (hI1 : I ≠ ⊤),
          ¬ IsReduced (R ⧸ I.map (frobenius R p)) ∧
          ¬ IsReduced (PerfColim R p ⧸ I.map (toPerf R p)) ∧
          IsReduced (PerfQuot R p I hI1) ∧
          PerfectRing (PerfQuot R p I hI1) p ∧
          ¬ Function.Bijective (relFrob R p I hI1) ∧
          IsEmpty ((PerfColim R p ⧸ I.map (toPerf R p)) ≃+* PerfQuot R p I hI1)) ∧
      (∀ (k : Type) [Field k] [CharP k p] [PerfectRing k p] (n : ℕ), 1 ≤ n →
        ∀ (I : Ideal (MvPolynomial (Fin n) k)), I ≠ ⊥ → ∀ (hI1 : I ≠ ⊤),
          ¬ IsReduced (MvPolynomial (Fin n) k ⧸ I.map (frobenius (MvPolynomial (Fin n) k) p)) ∧
          ¬ IsReduced (PerfColim (MvPolynomial (Fin n) k) p ⧸
              I.map (toPerf (MvPolynomial (Fin n) k) p)) ∧
          ¬ Function.Bijective (relFrob (MvPolynomial (Fin n) k) p I hI1) ∧
          IsEmpty ((PerfColim (MvPolynomial (Fin n) k) p ⧸
              I.map (toPerf (MvPolynomial (Fin n) k) p)) ≃+*
              PerfQuot (MvPolynomial (Fin n) k) p I hI1)) := by
  sorry

end OMA.S_mo_300242
