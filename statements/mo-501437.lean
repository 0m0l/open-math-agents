import Mathlib

/-!
# Calculating an Induced Map on Local Cohomology Modules

Source: https://mathoverflow.net/questions/501437

Let `R = k[x₁, x₂, x₃, y₁, y₂, y₃]` over a field `k` of characteristic zero.
Let `Δᵢⱼ = xᵢ yⱼ - xⱼ yᵢ` be the 2×2 minors of `[[x₁, x₂, x₃], [y₁, y₂, y₃]]`,
`J = ⟨Δ₁₂, Δ₂₃, Δ₁₃⟩`, and `I = ⟨x₁, y₁, Δ₂₃⟩`.
Since `J ⊆ I`, there is a canonical induced `R`-linear map `Φ : H_I³(R) → H_J³(R)`.

We formalize:
- The 3rd Čech local cohomology `H_(f₁, f₂, f₃)³(R) = R_{f₁f₂f₃} / (R_{f₁f₂} + R_{f₁f₃} + R_{f₂f₃})`
  inside `Frac(R)`.
- The canonical induced map `Φ : H_I³(R) → H_J³(R)` via the standard Čech restriction roof
  `H³(C•(x₁, y₁, Δ₂₃; R)) ←~ H³(C•(x₁, y₁, Δ₂₃, Δ₁₂, Δ₁₃; R)) → H³(C•(Δ₂₃, Δ₁₂, Δ₁₃; R))`.
- The injective hull `E_R(k)` realized concretely as the inverse polynomial module
  `InvPoly k = ⨁_{α ∈ ℕ⁶} k · e_α`.

The theorem establishes that the canonical induced map `Φ` exists uniquely, is surjective,
is not injective (sending `[1 / (x₁ y₁ Δ₂₃)] ≠ 0` to `0`), satisfies the explicit closed
formula on every `[r / (x₁^a y₁^b Δ₂₃^c)]`, sends `[1 / (x₁ y₁ Δ₂₃²)]` to the nonzero
socle generator `[1 / (Δ₂₃ Δ₁₂ Δ₁₃)]`, and under an explicit `R`-module isomorphism
`E_R(k) ≃ H_J³(R)` this element corresponds to the socle generator `e₀`.
-/

namespace OMA.S_mo_501437

/-- The polynomial ring `R = k[x₁, x₂, x₃, y₁, y₂, y₃]`, indexed by `Fin 6` as
`(x₁, x₂, x₃, y₁, y₂, y₃)`. -/
abbrev PolyR (k : Type) [Field k] := MvPolynomial (Fin 6) k

/-- The fraction field `Frac(R)`. -/
abbrev FracR (k : Type) [Field k] := FractionRing (PolyR k)

/-- The six polynomial variables `x₁, x₂, x₃, y₁, y₂, y₃`. -/
noncomputable def x₁ (k : Type) [Field k] : PolyR k := MvPolynomial.X 0
noncomputable def x₂ (k : Type) [Field k] : PolyR k := MvPolynomial.X 1
noncomputable def x₃ (k : Type) [Field k] : PolyR k := MvPolynomial.X 2
noncomputable def y₁ (k : Type) [Field k] : PolyR k := MvPolynomial.X 3
noncomputable def y₂ (k : Type) [Field k] : PolyR k := MvPolynomial.X 4
noncomputable def y₃ (k : Type) [Field k] : PolyR k := MvPolynomial.X 5

/-- The three 2×2 minors `Δ₁₂, Δ₁₃, Δ₂₃`. -/
noncomputable def Δ₁₂ (k : Type) [Field k] : PolyR k := x₁ k * y₂ k - x₂ k * y₁ k
noncomputable def Δ₁₃ (k : Type) [Field k] : PolyR k := x₁ k * y₃ k - x₃ k * y₁ k
noncomputable def Δ₂₃ (k : Type) [Field k] : PolyR k := x₂ k * y₃ k - x₃ k * y₂ k

/-- The localization `R[1/g]` realized as an `R`-submodule of `Frac(R)`. -/
noncomputable def locSub {k : Type} [Field k] (g : PolyR k) : Submodule (PolyR k) (FracR k) where
  carrier := {z : FracR k | ∃ (r : PolyR k) (m : ℕ),
    z = algebraMap (PolyR k) (FracR k) r / (algebraMap (PolyR k) (FracR k) g) ^ m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, m₁, rfl⟩ ⟨r₂, m₂, rfl⟩
    by_cases hg : algebraMap (PolyR k) (FracR k) g = 0
    · by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0
      · subst hm₁ hm₂; exact ⟨r₁ + r₂, 0, by simp⟩
      · subst hm₁; exact ⟨r₁, 0, by simp [hg, zero_pow hm₂]⟩
      · subst hm₂; exact ⟨r₂, 0, by simp [hg, zero_pow hm₁]⟩
      · exact ⟨0, 0, by simp [hg, zero_pow hm₁, zero_pow hm₂]⟩
    · refine ⟨r₁ * g ^ m₂ + r₂ * g ^ m₁, m₁ + m₂, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
          div_add_div _ _ (pow_ne_zero m₁ hg) (pow_ne_zero m₂ hg)]
      ring
  smul_mem' := by
    rintro s _ ⟨r, m, rfl⟩
    refine ⟨s * r, m, ?_⟩
    rw [Algebra.smul_def, map_mul, mul_div_assoc]

/-- The 3rd Čech local cohomology module
`H_(f₁, f₂, f₃)³(R) = R_{f₁ f₂ f₃} / (R_{f₁ f₂} + R_{f₁ f₃} + R_{f₂ f₃})`. -/
noncomputable def CechH3 {k : Type} [Field k] (f₁ f₂ f₃ : PolyR k) : Type :=
  locSub (f₁ * f₂ * f₃) ⧸
    Submodule.comap (locSub (f₁ * f₂ * f₃)).subtype
      (locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃))

noncomputable instance instAddCommGroupCechH3 {k : Type} [Field k] (f₁ f₂ f₃ : PolyR k) :
    AddCommGroup (CechH3 f₁ f₂ f₃) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance instModuleCechH3 {k : Type} [Field k] (f₁ f₂ f₃ : PolyR k) :
    Module (PolyR k) (CechH3 f₁ f₂ f₃) :=
  inferInstanceAs (Module (PolyR k) (_ ⧸ _))

/-- The Čech cohomology class `[r / (f₁^a f₂^b f₃^c)] ∈ H_(f₁, f₂, f₃)³(R)`. -/
noncomputable def cech3Class {k : Type} [Field k] (f₁ f₂ f₃ r : PolyR k) (a b c : ℕ) :
    CechH3 f₁ f₂ f₃ :=
  let m := max a (max b c)
  Submodule.Quotient.mk
    ⟨algebraMap (PolyR k) (FracR k) (r * f₁ ^ (m - a) * f₂ ^ (m - b) * f₃ ^ (m - c)) /
        (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m,
      ⟨r * f₁ ^ (m - a) * f₂ ^ (m - b) * f₃ ^ (m - c), m, rfl⟩⟩

/-- Strictly increasing pairs of indices in `Fin 5`. -/
abbrev Idx2 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Strictly increasing triples of indices in `Fin 5`. -/
abbrev Idx3 := {p : Fin 5 × Fin 5 × Fin 5 // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- Degree-2 Čech cochains `C²(f; R) ⊆ (Idx2 → Frac(R))` for a 5-tuple `f : Fin 5 → R`. -/
noncomputable def Cech5C2 {k : Type} [Field k] (f : Fin 5 → PolyR k) :
    Submodule (PolyR k) (Idx2 → FracR k) where
  carrier := {η | ∀ p : Idx2, η p ∈ locSub (f p.1.1 * f p.1.2)}
  zero_mem' := fun _ => (locSub _).zero_mem
  add_mem' h₁ h₂ p := (locSub _).add_mem (h₁ p) (h₂ p)
  smul_mem' r _ h p := (locSub _).smul_mem r (h p)

/-- Degree-3 Čech cocycles `Z³(C•(f; R)) ⊆ (Idx3 → Frac(R))`. -/
noncomputable def Cech5Z3 {k : Type} [Field k] (f : Fin 5 → PolyR k) :
    Submodule (PolyR k) (Idx3 → FracR k) where
  carrier := {α | (∀ p : Idx3, α p ∈ locSub (f p.1.1 * f p.1.2.1 * f p.1.2.2)) ∧
    ∀ (i j l m : Fin 5) (hij : i < j) (hjl : j < l) (hlm : l < m),
      α ⟨(j, l, m), hjl, hlm⟩ -
      α ⟨(i, l, m), lt_trans hij hjl, hlm⟩ +
      α ⟨(i, j, m), hij, lt_trans hjl hlm⟩ -
      α ⟨(i, j, l), hij, hjl⟩ = 0}
  zero_mem' := ⟨fun _ => (locSub _).zero_mem, by intro _ _ _ _ _ _ _; simp⟩
  add_mem' := by
    rintro α β ⟨hαm, hαc⟩ ⟨hβm, hβc⟩
    refine ⟨fun p => (locSub _).add_mem (hαm p) (hβm p), ?_⟩
    intro i j l m hij hjl hlm
    have h1 := hαc i j l m hij hjl hlm
    have h2 := hβc i j l m hij hjl hlm
    change (α ⟨(j, l, m), hjl, hlm⟩ + β ⟨(j, l, m), hjl, hlm⟩) -
        (α ⟨(i, l, m), lt_trans hij hjl, hlm⟩ + β ⟨(i, l, m), lt_trans hij hjl, hlm⟩) +
        (α ⟨(i, j, m), hij, lt_trans hjl hlm⟩ + β ⟨(i, j, m), hij, lt_trans hjl hlm⟩) -
        (α ⟨(i, j, l), hij, hjl⟩ + β ⟨(i, j, l), hij, hjl⟩) = 0
    linear_combination h1 + h2
  smul_mem' := by
    rintro r α ⟨hαm, hαc⟩
    refine ⟨fun p => (locSub _).smul_mem r (hαm p), ?_⟩
    intro i j l m hij hjl hlm
    have h1 := hαc i j l m hij hjl hlm
    change r • α ⟨(j, l, m), hjl, hlm⟩ -
        r • α ⟨(i, l, m), lt_trans hij hjl, hlm⟩ +
        r • α ⟨(i, j, m), hij, lt_trans hjl hlm⟩ -
        r • α ⟨(i, j, l), hij, hjl⟩ = 0
    simp only [Algebra.smul_def]
    linear_combination algebraMap (PolyR k) (FracR k) r * h1

/-- The Čech coboundary map `d² : C²(f; R) → Z³(f; R)` for a 5-tuple of nonzero elements. -/
noncomputable def Cech5d2 {k : Type} [Field k] (f : Fin 5 → PolyR k) (hf : ∀ i, f i ≠ 0) :
    Cech5C2 f →ₗ[PolyR k] Cech5Z3 f where
  toFun η :=
    ⟨fun p =>
        η.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ -
        η.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
        η.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩,
      ⟨fun p => by
        have hlift : ∀ {a b c : PolyR k} {z : FracR k}, c ≠ 0 →
            z ∈ locSub (a * b) → z ∈ locSub (a * b * c) := by
          rintro a b c _ hc0 ⟨r, m, rfl⟩
          have hc : algebraMap (PolyR k) (FracR k) c ≠ 0 := fun h =>
            hc0 (IsFractionRing.injective (PolyR k) (FracR k) (h.trans (map_zero _).symm))
          refine ⟨r * c ^ m, m, ?_⟩
          simp only [map_mul, map_pow, mul_pow]
          rw [mul_div_mul_right _ _ (pow_ne_zero m hc)]
        have h1 : η.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ ∈ locSub (f p.1.1 * f p.1.2.1 * f p.1.2.2) := by
          have := hlift (hf p.1.1) (η.2 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩)
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h2 : η.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ ∈
            locSub (f p.1.1 * f p.1.2.1 * f p.1.2.2) := by
          have := hlift (hf p.1.2.1) (η.2 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩)
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h3 : η.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩ ∈ locSub (f p.1.1 * f p.1.2.1 * f p.1.2.2) :=
          hlift (hf p.1.2.2) (η.2 ⟨(p.1.1, p.1.2.1), p.2.1⟩)
        exact add_mem (sub_mem h1 h2) h3,
      by
        intro i j l m hij hjl hlm
        dsimp only
        ring⟩⟩
  map_add' η₁ η₂ := by
    apply Subtype.ext; funext p
    change (η₁.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ + η₂.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩) -
        (η₁.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
          η₂.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩) +
        (η₁.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩ + η₂.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩) =
      (η₁.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ -
        η₁.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
        η₁.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩) +
      (η₂.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ -
        η₂.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
        η₂.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩)
    ring
  map_smul' r η := by
    apply Subtype.ext; funext p
    change r • η.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ -
        r • η.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
        r • η.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩ =
      r • (η.1 ⟨(p.1.2.1, p.1.2.2), p.2.2⟩ -
        η.1 ⟨(p.1.1, p.1.2.2), lt_trans p.2.1 p.2.2⟩ +
        η.1 ⟨(p.1.1, p.1.2.1), p.2.1⟩)
    simp only [smul_add, smul_sub]

/-- The combined 5-tuple of generators `S = (x₁, y₁, Δ₂₃, Δ₁₂, Δ₁₃)` of `I = ⟨x₁, y₁, Δ₂₃⟩`
containing the generators `(Δ₂₃, Δ₁₂, Δ₁₃)` of `J`. -/
noncomputable def genS (k : Type) [Field k] : Fin 5 → PolyR k :=
  ![x₁ k, y₁ k, Δ₂₃ k, Δ₁₂ k, Δ₁₃ k]

/-- The Čech coboundary map `d² : C²(S; R) → Z³(S; R)` for `S = (x₁, y₁, Δ₂₃, Δ₁₂, Δ₁₃)`. -/
noncomputable def cech5d2S (k : Type) [Field k] :
    Cech5C2 (genS k) →ₗ[PolyR k] Cech5Z3 (genS k) :=
  Cech5d2 (genS k) (by
    intro i
    fin_cases i
    · exact MvPolynomial.X_ne_zero 0
    · exact MvPolynomial.X_ne_zero 3
    · intro h
      have hev := congrArg (MvPolynomial.eval ![0, (1 : k), 0, 0, 0, 1]) h
      simp [genS, Δ₂₃, x₂, x₃, y₂, y₃] at hev
    · intro h
      have hev := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 1, 0]) h
      simp [genS, Δ₁₂, x₁, x₂, y₁, y₂] at hev
    · intro h
      have hev := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 0, 1]) h
      simp [genS, Δ₁₃, x₁, x₃, y₁, y₃] at hev)

/-- Degree-3 Čech cohomology `H³(C•(S; R))` for `S = (x₁, y₁, Δ₂₃, Δ₁₂, Δ₁₃)`. -/
noncomputable def Cech5H3S (k : Type) [Field k] : Type :=
  Cech5Z3 (genS k) ⧸ LinearMap.range (cech5d2S k)

noncomputable instance instAddCommGroupCech5H3S (k : Type) [Field k] :
    AddCommGroup (Cech5H3S k) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance instModuleCech5H3S (k : Type) [Field k] :
    Module (PolyR k) (Cech5H3S k) :=
  inferInstanceAs (Module (PolyR k) (_ ⧸ _))

/-- Canonical restriction map `H³(C•(S; R)) → H_I³(R)` onto indices `(0, 1, 2) = (x₁, y₁, Δ₂₃)`. -/
noncomputable def cechPiI (k : Type) [Field k] :
    Cech5H3S k →ₗ[PolyR k] CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) :=
  Submodule.liftQ (LinearMap.range (cech5d2S k))
    { toFun := fun α =>
        Submodule.Quotient.mk ⟨α.1 ⟨(0, 1, 2), by decide, by decide⟩,
          α.2.1 ⟨(0, 1, 2), by decide, by decide⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro _ ⟨η, rfl⟩
      rw [LinearMap.mem_ker]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change η.1 ⟨(1, 2), by decide⟩ - η.1 ⟨(0, 2), by decide⟩ + η.1 ⟨(0, 1), by decide⟩ ∈
        locSub (x₁ k * y₁ k) ⊔ locSub (x₁ k * Δ₂₃ k) ⊔ locSub (y₁ k * Δ₂₃ k)
      exact add_mem
        (sub_mem (Submodule.mem_sup_right (η.2 ⟨(1, 2), by decide⟩))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (η.2 ⟨(0, 2), by decide⟩))))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (η.2 ⟨(0, 1), by decide⟩))))

/-- Canonical restriction map `H³(C•(S; R)) → H_J³(R)` onto indices `(2, 3, 4) = (Δ₂₃, Δ₁₂, Δ₁₃)`. -/
noncomputable def cechPiJ (k : Type) [Field k] :
    Cech5H3S k →ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
  Submodule.liftQ (LinearMap.range (cech5d2S k))
    { toFun := fun α =>
        Submodule.Quotient.mk ⟨α.1 ⟨(2, 3, 4), by decide, by decide⟩,
          α.2.1 ⟨(2, 3, 4), by decide, by decide⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      rintro _ ⟨η, rfl⟩
      rw [LinearMap.mem_ker]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change η.1 ⟨(3, 4), by decide⟩ - η.1 ⟨(2, 4), by decide⟩ + η.1 ⟨(2, 3), by decide⟩ ∈
        locSub (Δ₂₃ k * Δ₁₂ k) ⊔ locSub (Δ₂₃ k * Δ₁₃ k) ⊔ locSub (Δ₁₂ k * Δ₁₃ k)
      exact add_mem
        (sub_mem (Submodule.mem_sup_right (η.2 ⟨(3, 4), by decide⟩))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (η.2 ⟨(2, 4), by decide⟩))))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (η.2 ⟨(2, 3), by decide⟩))))

/-- Binomial transition coefficients `A₁ᵢ(a, b)` and `B₁ᵢ(a, b)` for splitting
`Δ₁ᵢ^(a+b-1) = A₁ᵢ(a,b) * x₁^a + B₁ᵢ(a,b) * y₁^b`. -/
noncomputable def transA (k : Type) [Field k] (xi yi : PolyR k) (a b : ℕ) : PolyR k :=
  ∑ j ∈ Finset.Ico a (a + b),
    (((a + b - 1).choose j : ℕ) : PolyR k) *
      (x₁ k) ^ (j - a) * yi ^ j * (-xi) ^ (a + b - 1 - j) * (y₁ k) ^ (a + b - 1 - j)

noncomputable def transB (k : Type) [Field k] (xi yi : PolyR k) (a b : ℕ) : PolyR k :=
  ∑ j ∈ Finset.range a,
    (((a + b - 1).choose j : ℕ) : PolyR k) *
      (x₁ k) ^ j * yi ^ j * (-xi) ^ (a + b - 1 - j) * (y₁ k) ^ (a - 1 - j)

/-- Determinant polynomial `D_{a,b} = A₁₂ B₁₃ - B₁₂ A₁₃` governing the explicit formula for `Φ`. -/
noncomputable def transDet (k : Type) [Field k] (a b : ℕ) : PolyR k :=
  transA k (x₂ k) (y₂ k) a b * transB k (x₃ k) (y₃ k) a b -
  transB k (x₂ k) (y₂ k) a b * transA k (x₃ k) (y₃ k) a b

/-- The injective hull `E_R(k)` realized concretely as the inverse polynomial module
`⨁_{α : Fin 6 → ℕ} k · e_α`, where `X_i` shifts exponent `α i` down by `1` (or kills if `0`). -/
structure InvPoly (k : Type) [Field k] where
  val : (Fin 6 → ℕ) →₀ k

noncomputable instance instAddCommGroupInvPoly (k : Type) [Field k] :
    AddCommGroup (InvPoly k) :=
  (Equiv.mk InvPoly.val InvPoly.mk (fun _ => rfl) (fun _ => rfl)).addCommGroup

/-- The basis element `e_α ∈ E_R(k)` corresponding to `x₁^{-α₀-1} ⋯ y₃^{-α₅-1}`. -/
noncomputable def invBasis (k : Type) [Field k] (α : Fin 6 → ℕ) : InvPoly k :=
  ⟨Finsupp.single α 1⟩

/-- Action of `PolyR k` on `(Fin 6 → ℕ) →₀ k` by shifting inverse-monomial exponents. -/
noncomputable def invPolyAct {k : Type} [Field k] (p : PolyR k) (w : (Fin 6 → ℕ) →₀ k) :
    (Fin 6 → ℕ) →₀ k :=
  ∑ β ∈ p.support, ∑ α ∈ w.support,
    if ∀ i : Fin 6, β i ≤ α i then
      Finsupp.single (fun i => α i - β i) (MvPolynomial.coeff β p * w α)
    else 0

noncomputable instance instModuleInvPoly (k : Type) [Field k] :
    Module (PolyR k) (InvPoly k) where
  smul p z := ⟨invPolyAct p z.val⟩
  one_smul z := by
    classical
    apply congrArg InvPoly.mk
    ext γ
    have h1 : (1 : PolyR k) = MvPolynomial.monomial 0 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    have hsupp1 : (1 : PolyR k).support = {0} := by
      rw [h1, MvPolynomial.support_monomial, if_neg one_ne_zero]
    simp only [invPolyAct, hsupp1, Finset.sum_singleton, MvPolynomial.coeff_one, ↓reduceIte,
      one_mul, Finsupp.coe_zero, Pi.zero_apply, Nat.zero_le, forall_const, Nat.sub_zero,
      Finsupp.finsetSum_apply]
    by_cases hγ : γ ∈ z.val.support
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro α _ hne; simp [hne]
      · intro h; exact (h hγ).elim
    · have hz0 : z.val γ = 0 := by simpa [Finsupp.mem_support_iff] using hγ
      rw [hz0]
      apply Finset.sum_eq_zero
      intro α hα
      have hne : α ≠ γ := fun h => hγ (h ▸ hα)
      simp [hne]
  mul_smul p q z := by
    classical
    apply congrArg InvPoly.mk
    ext γ
    have hcoeff : ∀ (r : PolyR k) (w : (Fin 6 → ℕ) →₀ k) (δ : Fin 6 → ℕ),
        invPolyAct r w δ =
        ∑ β ∈ r.support, MvPolynomial.coeff β r * w (fun i => δ i + β i) := by
      intro r w δ
      simp only [invPolyAct, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro β _
      let α₀ : Fin 6 → ℕ := fun i => δ i + β i
      by_cases hmem : α₀ ∈ w.support
      · rw [Finset.sum_eq_single α₀]
        · have hle : ∀ i : Fin 6, β i ≤ α₀ i := fun i => Nat.le_add_left _ _
          simp [hle, α₀]
        · intro α _ hne
          split_ifs with hle
          · rw [Finsupp.single_apply, if_neg]
            intro heq; apply hne; ext i
            have hi := congrFun heq i
            have hli := hle i
            have hα₀ : α₀ i = δ i + β i := rfl
            omega
          · simp
        · intro h; exact (h hmem).elim
      · have hw0 : w α₀ = 0 := by simpa [Finsupp.mem_support_iff] using hmem
        rw [hw0, mul_zero]
        apply Finset.sum_eq_zero
        intro α hα
        split_ifs with hle
        · rw [Finsupp.single_apply, if_neg]
          intro heq; apply hmem
          have : α = α₀ := by
            ext i
            have hi := congrFun heq i
            have hli := hle i
            have hα₀ : α₀ i = δ i + β i := rfl
            omega
          exact this ▸ hα
        · simp
    change invPolyAct (p * q) z.val γ = invPolyAct p (invPolyAct q z.val) γ
    rw [hcoeff (p * q) z.val γ, hcoeff p _ γ]
    simp_rw [hcoeff q z.val]
    simp_rw [Finset.mul_sum]
    have hsupp : (p * q).support ⊆ (p.support ×ˢ q.support).image (fun xy => xy.1 + xy.2) := by
      intro δ hδ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hδ
      obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      rw [Finset.mem_image]
      refine ⟨xy, Finset.mem_product.mpr ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩, hxy⟩
    rw [Finset.sum_subset hsupp (fun δ _ hδ => by
      simp [MvPolynomial.notMem_support_iff.mp hδ])]
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun xy : (Fin 6 →₀ ℕ) × (Fin 6 →₀ ℕ) => xy.1 + xy.2)
      (t := (p.support ×ˢ q.support).image (fun xy => xy.1 + xy.2))
      (fun xy hxy => Finset.mem_image_of_mem _ hxy)]
    apply Finset.sum_congr rfl
    intro δ _
    rw [MvPolynomial.coeff_mul, Finset.sum_mul]
    have hsub1 : (Finset.HasAntidiagonal.antidiagonal δ).filter (fun xy => xy.1 ∈ p.support ∧ xy.2 ∈ q.support) ⊆
        (p.support ×ˢ q.support).filter (fun xy => xy.1 + xy.2 = δ) := by
      intro xy hxy
      rw [Finset.mem_filter] at hxy ⊢
      exact ⟨Finset.mem_product.mpr hxy.2, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy.1⟩
    have hsub2 : (p.support ×ˢ q.support).filter (fun xy => xy.1 + xy.2 = δ) ⊆
        (Finset.HasAntidiagonal.antidiagonal δ).filter (fun xy => xy.1 ∈ p.support ∧ xy.2 ∈ q.support) := by
      intro xy hxy
      rw [Finset.mem_filter] at hxy ⊢
      exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hxy.2, Finset.mem_product.mp hxy.1⟩
    rw [← Finset.sum_filter_of_ne (p := fun xy => xy.1 ∈ p.support ∧ xy.2 ∈ q.support)]
    · rw [Finset.Subset.antisymm hsub1 hsub2]
      apply Finset.sum_congr rfl
      intro xy hxy
      rw [Finset.mem_filter] at hxy
      have harg : (fun i => γ i + δ i) = (fun i => γ i + xy.1 i + xy.2 i) := by
        ext i; rw [← hxy.2]; simp [add_assoc]
      rw [harg, mul_assoc]
    · intro xy _ hne
      have h0 : MvPolynomial.coeff xy.1 p * MvPolynomial.coeff xy.2 q ≠ 0 :=
        left_ne_zero_of_mul hne
      exact ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0),
             MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0)⟩
  smul_zero p := by
    apply congrArg InvPoly.mk
    have h0 : (0 : InvPoly k).val = 0 := rfl
    change invPolyAct p (0 : InvPoly k).val = 0
    rw [h0]
    ext γ; simp [invPolyAct]
  smul_add p z₁ z₂ := by
    apply congrArg InvPoly.mk
    ext γ
    have hcoeff : ∀ (r : PolyR k) (w : (Fin 6 → ℕ) →₀ k),
        invPolyAct r w γ =
        ∑ β ∈ r.support, MvPolynomial.coeff β r * w (fun i => γ i + β i) := by
      intro r w
      simp only [invPolyAct, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro β _
      let α₀ : Fin 6 → ℕ := fun i => γ i + β i
      by_cases hmem : α₀ ∈ w.support
      · rw [Finset.sum_eq_single α₀]
        · have hle : ∀ i : Fin 6, β i ≤ α₀ i := fun i => Nat.le_add_left _ _
          simp [hle, α₀]
        · intro α _ hne
          split_ifs with hle
          · rw [Finsupp.single_apply, if_neg]
            intro heq; apply hne; ext i
            have hi := congrFun heq i; have hli := hle i
            have hα₀ : α₀ i = γ i + β i := rfl; omega
          · simp
        · intro h; exact (h hmem).elim
      · have hw0 : w α₀ = 0 := by simpa [Finsupp.mem_support_iff] using hmem
        rw [hw0, mul_zero]
        apply Finset.sum_eq_zero; intro α hα
        split_ifs with hle
        · rw [Finsupp.single_apply, if_neg]
          intro heq; apply hmem
          have : α = α₀ := by
            ext i; have hi := congrFun heq i; have hli := hle i
            have hα₀ : α₀ i = γ i + β i := rfl; omega
          exact this ▸ hα
        · simp
    change invPolyAct p (z₁.val + z₂.val) γ = invPolyAct p z₁.val γ + invPolyAct p z₂.val γ
    rw [hcoeff p (z₁.val + z₂.val), hcoeff p z₁.val, hcoeff p z₂.val, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro β _
    simp [mul_add]
  add_smul p q z := by
    apply congrArg InvPoly.mk
    ext γ
    have hcoeff : ∀ (r : PolyR k),
        invPolyAct r z.val γ =
        ∑ β ∈ r.support, MvPolynomial.coeff β r * z.val (fun i => γ i + β i) := by
      intro r
      simp only [invPolyAct, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro β _
      let α₀ : Fin 6 → ℕ := fun i => γ i + β i
      by_cases hmem : α₀ ∈ z.val.support
      · rw [Finset.sum_eq_single α₀]
        · have hle : ∀ i : Fin 6, β i ≤ α₀ i := fun i => Nat.le_add_left _ _
          simp [hle, α₀]
        · intro α _ hne
          split_ifs with hle
          · rw [Finsupp.single_apply, if_neg]
            intro heq; apply hne; ext i
            have hi := congrFun heq i; have hli := hle i
            have hα₀ : α₀ i = γ i + β i := rfl; omega
          · simp
        · intro h; exact (h hmem).elim
      · have hw0 : z.val α₀ = 0 := by simpa [Finsupp.mem_support_iff] using hmem
        rw [hw0, mul_zero]
        apply Finset.sum_eq_zero; intro α hα
        split_ifs with hle
        · rw [Finsupp.single_apply, if_neg]
          intro heq; apply hmem
          have : α = α₀ := by
            ext i; have hi := congrFun heq i; have hli := hle i
            have hα₀ : α₀ i = γ i + β i := rfl; omega
          exact this ▸ hα
        · simp
    change invPolyAct (p + q) z.val γ = invPolyAct p z.val γ + invPolyAct q z.val γ
    rw [hcoeff (p + q), hcoeff p, hcoeff q]
    have hpq : (∑ β ∈ (p + q).support, MvPolynomial.coeff β (p + q) * z.val (fun i => γ i + β i)) =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β (p + q) * z.val (fun i => γ i + β i) :=
      Finset.sum_subset MvPolynomial.support_add (fun β _ hβ => by
        simp [MvPolynomial.notMem_support_iff.mp hβ])
    have hp : (∑ β ∈ p.support, MvPolynomial.coeff β p * z.val (fun i => γ i + β i)) =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β p * z.val (fun i => γ i + β i) :=
      Finset.sum_subset Finset.subset_union_left (fun β _ hβ => by
        simp [MvPolynomial.notMem_support_iff.mp hβ])
    have hq : (∑ β ∈ q.support, MvPolynomial.coeff β q * z.val (fun i => γ i + β i)) =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β q * z.val (fun i => γ i + β i) :=
      Finset.sum_subset Finset.subset_union_right (fun β _ hβ => by
        simp [MvPolynomial.notMem_support_iff.mp hβ])
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro β _
    rw [MvPolynomial.coeff_add, add_mul]
  zero_smul z := by
    apply congrArg InvPoly.mk
    change invPolyAct 0 z.val = 0
    ext γ; simp [invPolyAct]

theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      Function.Bijective (cechPiI k) ∧
      ∃! (Φ : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) →ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
        Φ.comp (cechPiI k) = cechPiJ k ∧
        Function.Surjective Φ ∧
        ¬ Function.Injective Φ ∧
        cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1 ≠ 0 ∧
        Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1) = 0 ∧
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 ≠ 0 ∧
        Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 2) =
          cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 ∧
        (∀ (r : PolyR k) (a b c : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ c →
          Φ (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) r a b c) =
            cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) (r * transDet k a b) c (a + b - 1) (a + b - 1)) ∧
        (∃ (Ψ : InvPoly k ≃ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
          Ψ (invBasis k 0) = cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1) := by
  sorry

end OMA.S_mo_501437
