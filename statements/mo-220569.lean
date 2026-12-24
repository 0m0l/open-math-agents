import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# MathOverflow 220569: Zeros of eigenforms at a given elliptic curve

Source: https://mathoverflow.net/questions/220569
Author: Maarten Derickx (asked 2015-10-10)

For a positive integer `N` and a point `s` of the complex modular curve
`X_1(N)(ℂ) = Γ_1(N) \ ℍ*`, let `T(s, N)` be the number of normalized Hecke eigenforms in
`S_2(Γ_1(N))` that have a zero at `s` when viewed as global sections of the canonical line
bundle `Ω^1_{X_1(N)(ℂ)}`. Let `π_N : X_1(N)(ℂ) → X_1(1)(ℂ)` be the forgetful map and fix
`s_1 ∈ X_1(1)(ℂ)`. The problem asks whether

  `limsup_{N prime, s ∈ π_N⁻¹(s_1)} T(s, N)`

exists (as a finite real number) for all `s_1 ∈ X_1(1)(ℂ)`, and if not, whether one at least
has for all `s_1 ∈ X_1(1)(ℂ)`:

  `limsup_{N prime, s ∈ π_N⁻¹(s_1)} T(s, N) / dim_ℂ S_2(Γ_1(N)) = 0`.
-/

namespace OMA.S_mo_220569

/-- The modular group `SL_2(ℤ)`. -/
abbrev SL2Z : Type :=
  Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Left fractional-linear action of `SL_2(ℤ)` on the cusps `ℙ¹(ℚ) = ℚ ∪ {∞}`, represented
as `Option ℚ` with `none` denoting `∞` and `some r` denoting `r ∈ ℚ`. -/
def slCuspAction (g : SL2Z) : Option ℚ → Option ℚ
  | none =>
      if g.1 1 0 = 0 then none
      else some ((g.1 0 0 : ℚ) / (g.1 1 0 : ℚ))
  | some r =>
      if (g.1 1 0 : ℚ) * r + (g.1 1 1 : ℚ) = 0 then none
      else some (((g.1 0 0 : ℚ) * r + (g.1 0 1 : ℚ)) /
        ((g.1 1 0 : ℚ) * r + (g.1 1 1 : ℚ)))

/-- The extended upper half-plane `ℍ* = ℍ ⊔ ℙ¹(ℚ)`. -/
abbrev ExtendedUpperHalfPlane : Type :=
  UpperHalfPlane ⊕ Option ℚ

/-- Left action of `SL_2(ℤ)` on the extended upper half-plane `ℍ*`. -/
noncomputable def slExtAction (g : SL2Z) :
    ExtendedUpperHalfPlane → ExtendedUpperHalfPlane
  | Sum.inl z => Sum.inl (g • z)
  | Sum.inr c => Sum.inr (slCuspAction g c)

/-- Orbit relation of `Γ_1(N)` on the extended upper half-plane `ℍ*`. -/
def x1Rel (N : ℕ) (x y : ExtendedUpperHalfPlane) : Prop :=
  ∃ g ∈ CongruenceSubgroup.Gamma1 N, slExtAction g x = y

/-- The complex points `X_1(N)(ℂ) = Γ_1(N) \ ℍ*` of the modular curve `X_1(N)`. -/
def X1Point (N : ℕ) : Type :=
  Quot (x1Rel N)

/-- The forgetful map `π_N : X_1(N)(ℂ) → X_1(1)(ℂ)` induced by `Γ_1(N) ≤ Γ_1(1) = SL_2(ℤ)`. -/
noncomputable def forgetfulMap (N : ℕ) : X1Point N → X1Point 1 :=
  Quot.lift (fun x => Quot.mk (x1Rel 1) x)
    (fun _ _ ⟨g, _, hxy⟩ =>
      Quot.sound ⟨g, (CongruenceSubgroup.Gamma1_mem 1 g).mpr
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, hxy⟩)

/-- The space `S_2(Γ_1(N))` of weight-2 holomorphic cusp forms for `Γ_1(N)`. -/
abbrev S2Gamma1 (N : ℕ) : Type :=
  CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

/-- Predicate that `γ ∈ Γ_0(N)` represents the diamond operator `⟨d⟩` on level `N`. -/
def IsDiamondMatrix (N : ℕ) (d : ℤ) (γ : SL2Z) : Prop :=
  γ ∈ CongruenceSubgroup.Gamma0 N ∧ ((γ.1 1 1 : ℤ) : ZMod N) = (d : ZMod N)

/-- Action of the weight-2 diamond operator `⟨d⟩` on functions `ℍ → ℂ` at level `N`. -/
noncomputable def diamondFun (N d : ℕ) (f : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  @dite _ (∃ γ : SL2Z, IsDiamondMatrix N (d : ℤ) γ) (Classical.propDecidable _)
    (fun h => SlashAction.map (2 : ℤ)
      (Matrix.SpecialLinearGroup.mapGL ℝ (Classical.choose h)) f)
    (fun _ => 0)

/-- Upper-triangular transformation `z ↦ (a z + b) / d` on `ℍ` for `a, d > 0`. -/
noncomputable def upperHalfShift (a b d : ℕ) (ha : 0 < a) (hd : 0 < d)
    (z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ),
    (Complex.div_ofReal_im ((a : ℂ) * (z : ℂ) + (b : ℂ)) (d : ℝ)).symm ▸
      div_pos
        ((Complex.add_im ((a : ℂ) * (z : ℂ)) (b : ℂ)).symm ▸
          (Complex.natCast_im b).symm ▸
          (add_zero ((a : ℂ) * (z : ℂ)).im).symm ▸
          (Complex.mul_im (a : ℂ) (z : ℂ)).symm ▸
          (Complex.natCast_re a).symm ▸
          (Complex.natCast_im a).symm ▸
          (zero_mul (z : ℂ).re).symm ▸
          (add_zero ((a : ℝ) * z.im)).symm ▸
          mul_pos (Nat.cast_pos.mpr ha) z.im_pos)
        (Nat.cast_pos.mpr hd)⟩

/-- Action of the classical weight-2 Hecke operator `T_n` (`n ≥ 1`) at level `N`:
`(T_n f)(z) = ∑_{a ∣ n, gcd(a, N) = 1} (a / d) ∑_{0 ≤ b < d} (⟨a⟩ f)((a z + b) / d)`
with `d = n / a`. -/
noncomputable def heckeFun (N n : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ a ∈ Nat.divisors n,
    if h : Nat.Coprime a N ∧ 0 < a ∧ 0 < n / a then
      ((a : ℂ) / ((n / a : ℕ) : ℂ)) *
        ∑ b ∈ Finset.range (n / a),
          diamondFun N a f (upperHalfShift a b (n / a) h.2.1 h.2.2 z)
    else
      0

/-- A cusp form `f ∈ S_2(Γ_1(N))` is an eigenvector of all diamond operators `⟨d⟩`
with `gcd(d, N) = 1`. -/
def IsDiamondEigenform (N : ℕ) (f : S2Gamma1 N) : Prop :=
  ∀ (d : ℤ) (γ : SL2Z), IsDiamondMatrix N d γ →
    ∃ μ : ℂ, ∀ z : UpperHalfPlane,
      SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        (f : UpperHalfPlane → ℂ) z = μ * f z

/-- A cusp form `f ∈ S_2(Γ_1(N))` is a Hecke eigenform if `f ≠ 0` and `f` is a simultaneous
eigenvector of all diamond operators `⟨d⟩` (`gcd(d, N) = 1`) and all Hecke operators `T_n`
(`n ≥ 1`). -/
def IsEigenform (N : ℕ) (f : S2Gamma1 N) : Prop :=
  f ≠ 0 ∧
    IsDiamondEigenform N f ∧
    ∀ n : ℕ, 1 ≤ n →
      ∃ μ : ℂ, ∀ z : UpperHalfPlane,
        heckeFun N n (f : UpperHalfPlane → ℂ) z = μ * f z

/-- A normalized Hecke eigenform `f ∈ S_2(Γ_1(N))` (satisfies `a_1(f) = 1`, selecting the
unique canonical representative in each one-dimensional eigenform line). -/
def IsNormalizedEigenform (N : ℕ) (f : S2Gamma1 N) : Prop :=
  IsEigenform N f ∧
    (UpperHalfPlane.qExpansion (1 : ℝ) (f : UpperHalfPlane → ℂ)).coeff 1 = 1

/-- Membership in `± Γ_1(N) ≤ SL_2(ℤ)` (inverse image of the projective group `Γ̄_1(N)`). -/
def InProjGamma1 (N : ℕ) (g : SL2Z) : Prop :=
  g ∈ CongruenceSubgroup.Gamma1 N ∨ -g ∈ CongruenceSubgroup.Gamma1 N

/-- The elliptic stabilizer order `e_z = |Stab_{Γ̄_1(N)}(z)|` of `z ∈ ℍ` in `Γ̄_1(N)`
(equals `1` for every `z ∈ ℍ` whenever `N ≥ 4`). -/
noncomputable def ellipticPeriod (N : ℕ) (z : UpperHalfPlane) : ℕ :=
  Nat.card {g : SL2Z // InProjGamma1 N g ∧ g • z = z} / 2

/-- Extension of `f : ℍ → ℂ` by `0` outside the open upper half-plane `ℍ ⊆ ℂ`. -/
noncomputable def extendToComplex (f : UpperHalfPlane → ℂ) (w : ℂ) : ℂ :=
  if hw : 0 < w.im then f ⟨w, hw⟩ else 0

/-- Predicate that `h ≥ 1` is the cusp width of `α(∞)` for `Γ_1(N)`. -/
def IsCuspWidth (N : ℕ) (α : SL2Z) (h : ℕ) : Prop :=
  0 < h ∧
    InProjGamma1 N (α * ModularGroup.T ^ (h : ℤ) * α⁻¹) ∧
    ∀ m : ℕ, 0 < m → m < h → ¬ InProjGamma1 N (α * ModularGroup.T ^ (m : ℤ) * α⁻¹)

/-- Vanishing of the holomorphic 1-form `ω_f = f(z) dz ∈ H^0(X_1(N)(ℂ), Ω^1_{X_1(N)(ℂ)})`
at the point of `X_1(N)(ℂ)` represented by `x ∈ ℍ*`:
* at an interior point `z ∈ ℍ` of elliptic period `e_z`, `ord_z(f) ≥ e_z`
  (so `ord_{[z]}(ω_f) = (ord_z(f) - (e_z - 1)) / e_z ≥ 1`; for `N ≥ 4`, `e_z = 1` and this
  is simply `f(z) = 0`);
* at a cusp `c = α(∞) ∈ ℙ¹(ℚ)` of width `h`, in the local uniformizer
  `q_h = exp(2πi z / h)` where `ω_f = (h / (2πi)) (f |_2 α)(z) q_h⁻¹ dq_h`, the first
  Fourier coefficient `a_1` vanishes (so `ord_{[c]}(ω_f) = ord_{[c]}(f) - 1 ≥ 1`). -/
def HasDifferentialZeroAt (N : ℕ) (f : S2Gamma1 N) : ExtendedUpperHalfPlane → Prop
  | Sum.inl z =>
      ∀ k : ℕ, k < ellipticPeriod N z →
        iteratedDeriv k (extendToComplex (f : UpperHalfPlane → ℂ)) (z : ℂ) = 0
  | Sum.inr c =>
      ∀ α : SL2Z, slCuspAction α none = c →
        ∀ h : ℕ, IsCuspWidth N α h →
          Filter.Tendsto
            (fun z : UpperHalfPlane =>
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) / (h : ℂ)) *
                SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ α)
                  (f : UpperHalfPlane → ℂ) z)
            UpperHalfPlane.atImInfty (nhds 0)

/-- Vanishing of `f ∈ S_2(Γ_1(N))`, viewed as a section of `Ω^1_{X_1(N)(ℂ)}`, at
`s ∈ X_1(N)(ℂ)`. -/
def HasDifferentialZero (N : ℕ) (f : S2Gamma1 N) (s : X1Point N) : Prop :=
  ∃ x : ExtendedUpperHalfPlane, Quot.mk (x1Rel N) x = s ∧ HasDifferentialZeroAt N f x

/-- `T(s, N)`: the number of normalized Hecke eigenforms in `S_2(Γ_1(N))` that have a zero
at `s ∈ X_1(N)(ℂ)` as sections of `Ω^1_{X_1(N)(ℂ)}`. -/
noncomputable def eigenformZeroCount (N : ℕ) (s : X1Point N) : ℕ :=
  Nat.card {f : S2Gamma1 N // IsNormalizedEigenform N f ∧ HasDifferentialZero N f s}

/-- `dim_ℂ S_2(Γ_1(N))`: the complex dimension of the space of weight-2 cusp forms. -/
noncomputable def dimS2Gamma1 (N : ℕ) : ℕ :=
  Module.finrank ℂ (S2Gamma1 N)

/-- The asymptotic filter over pairs `(N, s)` with `N → ∞` prime and `s ∈ π_N⁻¹(s_1)`. -/
def primeFiberFilter (s₁ : X1Point 1) : Filter (Σ N : ℕ, X1Point N) :=
  Filter.comap Sigma.fst Filter.atTop ⊓
    Filter.principal {p : Σ N : ℕ, X1Point N |
      Nat.Prime p.1 ∧ forgetfulMap p.1 p.2 = s₁}

/-- Does `limsup_{N prime, s ∈ π_N⁻¹(s_1)} T(s, N)` exist (as a finite real number) for all
`s_1 ∈ X_1(1)(ℂ)`, or if not, does one at least have
`limsup_{N prime, s ∈ π_N⁻¹(s_1)} T(s, N) / dim_ℂ S_2(Γ_1(N)) = 0` for all
`s_1 ∈ X_1(1)(ℂ)`? -/
theorem main :
    (∀ s₁ : X1Point 1,
      ∃ L : ℝ,
        Filter.limsup
          (fun p : Σ N : ℕ, X1Point N => (eigenformZeroCount p.1 p.2 : EReal))
          (primeFiberFilter s₁) = (L : EReal)) ∨
    (∀ s₁ : X1Point 1,
      Filter.limsup
        (fun p : Σ N : ℕ, X1Point N =>
          (eigenformZeroCount p.1 p.2 : ℝ) / (dimS2Gamma1 p.1 : ℝ))
        (primeFiberFilter s₁) = 0) := by
  sorry

end OMA.S_mo_220569
