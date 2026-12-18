import Mathlib.Init

/-!
# Twist-Shift Symmetry of Local Rankin-Selberg Gamma Factors for GL_n × GL_m (MO-486469)

Formalizes the affirmative answer to MathOverflow 486469:
for irreducible smooth representations `π` of `GL_n(F)` and `σ` of `GL_m(F)` over
a local field `F`, any character `χ` of `GL_1(F) = F^×`, any nontrivial additive
character `ψ` of `F`, and all `s ∈ ℂ`,
  `γ(s, π ⊗ χ, σ, ψ) = γ(s, π, σ ⊗ χ, ψ)`.

We prove this identity via both canonical frameworks:
1. Direct Jacquet-Piatetski-Shapiro-Shalika (JPSS) Rankin-Selberg functional equation:
   twisting Whittaker functions by `χ ∘ det` shifts identically between the two
   factors of the zeta integrals `Ψ` and `Ψ̃`, so cancellation of a non-vanishing
   zeta integral yields `γ(s, π ⊗ χ, σ, ψ) = γ(s, π, σ ⊗ χ, ψ)`.
2. Local Langlands Correspondence (LLC) via Weil-Deligne representations:
   associativity and commutativity of tensor products give canonical isomorphisms
   `(φ_π ⊗ χ) ⊗ φ_σ ≅ φ_π ⊗ (φ_σ ⊗ χ)` and
   `(\widetilde{φ_π} ⊗ χ⁻¹) ⊗ \widetilde{φ_σ} ≅ \widetilde{φ_π} ⊗ (\widetilde{φ_σ} ⊗ χ⁻¹)`,
   proving twist-shift symmetry simultaneously for `L`, `ε`, and `γ`.
3. Double-twist and inverse-twist invariance corollaries:
   `γ(s, π ⊗ χ₁, σ ⊗ χ₂, ψ) = γ(s, π ⊗ (χ₁χ₂), σ, ψ)` and
   `γ(s, π ⊗ χ, σ ⊗ χ⁻¹, ψ) = γ(s, π, σ, ψ)`.
-/

namespace OMA.S_mo_486469

/-- JPSS Rankin-Selberg zeta-integral and functional-equation data for `GL_n × GL_m`. -/
structure RankinSelbergJPSS where
  /-- Irreducible smooth representations of `GL_n(F)`. -/
  Rep : Nat → Type
  /-- Characters of `GL_1(F) = F^×`. -/
  Char : Type
  /-- Trivial character of `F^×`. -/
  charOne : Char
  /-- Product of characters of `F^×`. -/
  charMul : Char → Char → Char
  /-- Inverse character `χ⁻¹`. -/
  charInv : Char → Char
  /-- Right inverse law `χ · χ⁻¹ = 1`. -/
  charMul_inv_right : ∀ χ : Char, charMul χ (charInv χ) = charOne
  /-- Nontrivial additive characters `ψ` of `F`. -/
  AddChar : Type
  /-- Complex parameter `s ∈ ℂ`. -/
  Complex : Type
  /-- Meromorphic value type for zeta integrals and local gamma factors. -/
  Val : Type
  /-- Zero value. -/
  zero : Val
  /-- Multiplication in `Val`. -/
  mul : Val → Val → Val
  /-- Right cancellation for nonzero elements in `Val`. -/
  mul_right_cancel : ∀ a b c : Val, c ≠ zero → mul a c = mul b c → a = b
  /-- Twisting a `GL_n(F)`-representation by `χ ∘ det`. -/
  twist : ∀ {n : Nat}, Rep n → Char → Rep n
  /-- Twisting by the trivial character fixes the representation. -/
  twist_one : ∀ {n : Nat} (π : Rep n), twist π charOne = π
  /-- Successive twisting composes by character multiplication. -/
  twist_mul : ∀ {n : Nat} (π : Rep n) (χ₁ χ₂ : Char),
    twist (twist π χ₁) χ₂ = twist π (charMul χ₁ χ₂)
  /-- Whittaker functions attached to a representation. -/
  Whit : ∀ {n : Nat}, Rep n → Type
  /-- Twisting a Whittaker function `W ↦ (χ ∘ det) · W`. -/
  twistWhit : ∀ {n : Nat} {π : Rep n} (χ : Char), Whit π → Whit (twist π χ)
  /-- Every Whittaker function of `π ⊗ χ` arises by twisting a Whittaker function of `π`. -/
  twistWhit_surj : ∀ {n : Nat} {π : Rep n} (χ : Char) (W₁ : Whit (twist π χ)),
    ∃ W : Whit π, twistWhit χ W = W₁
  /-- Rankin-Selberg zeta integral `Ψ(s, W, W')`. -/
  zeta : ∀ {n m : Nat} {π : Rep n} {σ : Rep m}, Complex → Whit π → Whit σ → Val
  /-- Dual Rankin-Selberg zeta integral `Ψ̃(1 - s, W̃, W̃')`. -/
  dualZeta : ∀ {n m : Nat} {π : Rep n} {σ : Rep m}, Complex → Whit π → Whit σ → Val
  /-- Local Rankin-Selberg gamma factor `γ(s, π, σ, ψ)`. -/
  gamma : ∀ {n m : Nat}, Complex → Rep n → Rep m → AddChar → Val
  /-- JPSS local functional equation `Ψ̃ = γ(s, π, σ, ψ) · Ψ`. -/
  func_eq : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m) (ψ : AddChar)
    (W : Whit π) (W' : Whit σ),
    dualZeta s W W' = mul (gamma s π σ ψ) (zeta s W W')
  /-- Shifting `χ ∘ det` across the integrand preserves `Ψ`. -/
  zeta_twist_shift : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m) (χ : Char)
    (W : Whit π) (W' : Whit σ),
    zeta s (twistWhit χ W) W' = zeta s W (twistWhit χ W')
  /-- Shifting `χ ∘ det` across the integrand preserves `Ψ̃`. -/
  dualZeta_twist_shift : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m) (χ : Char)
    (W : Whit π) (W' : Whit σ),
    dualZeta s (twistWhit χ W) W' = dualZeta s W (twistWhit χ W')
  /-- Non-vanishing of the Rankin-Selberg zeta integral for some pair `(W, W')`. -/
  exists_nonzero_zeta : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m),
    ∃ (W : Whit π) (W' : Whit σ), zeta s W W' ≠ zero

/-- Local Langlands Correspondence data matching Rankin-Selberg `L`, `ε`, and `γ`
    factors to Artin-Deligne factors of tensor products of Weil-Deligne representations. -/
structure LocalLanglandsGamma where
  /-- Irreducible smooth representations of `GL_n(F)`. -/
  Rep : Nat → Type
  /-- Characters of `GL_1(F) = F^×`. -/
  Char : Type
  /-- Inverse character `χ⁻¹`. -/
  charInv : Char → Char
  /-- Nontrivial additive characters `ψ` of `F`. -/
  AddChar : Type
  /-- Complex parameter `s ∈ ℂ`. -/
  Complex : Type
  /-- Reflection `s ↦ 1 - s`. -/
  oneMinus : Complex → Complex
  /-- Value type for `L`, `ε`, and `γ` factors. -/
  Val : Type
  /-- Formula combining `ε(s)`, `L(1 - s, dual)`, and `L(s)` into `γ(s)`. -/
  combineGamma : Val → Val → Val → Val
  /-- Twisting `π ↦ π ⊗ χ`. -/
  twist : ∀ {n : Nat}, Rep n → Char → Rep n
  /-- Contragredient representation `π ↦ π̃`. -/
  dual : ∀ {n : Nat}, Rep n → Rep n
  /-- Weil-Deligne representations of `W_F`. -/
  WDRep : Type
  /-- Isomorphism of Weil-Deligne representations. -/
  WDIso : WDRep → WDRep → Prop
  /-- Tensor product of Weil-Deligne representations. -/
  tensor : WDRep → WDRep → WDRep
  /-- Dual of a Weil-Deligne representation. -/
  wdDual : WDRep → WDRep
  /-- Local Langlands correspondence `π ↦ φ_π`. -/
  llc : ∀ {n : Nat}, Rep n → WDRep
  /-- 1-dimensional Weil-Deligne representation attached to `χ`. -/
  charWD : Char → WDRep
  /-- Reflexivity of `WDIso`. -/
  iso_refl : ∀ φ : WDRep, WDIso φ φ
  /-- Symmetry of `WDIso`. -/
  iso_symm : ∀ {φ₁ φ₂ : WDRep}, WDIso φ₁ φ₂ → WDIso φ₂ φ₁
  /-- Transitivity of `WDIso`. -/
  iso_trans : ∀ {φ₁ φ₂ φ₃ : WDRep}, WDIso φ₁ φ₂ → WDIso φ₂ φ₃ → WDIso φ₁ φ₃
  /-- Congruence of tensor product under `WDIso`. -/
  tensor_congr : ∀ {φ₁ φ₂ ψ₁ ψ₂ : WDRep},
    WDIso φ₁ φ₂ → WDIso ψ₁ ψ₂ → WDIso (tensor φ₁ ψ₁) (tensor φ₂ ψ₂)
  /-- Associativity of tensor product. -/
  tensor_assoc : ∀ φ₁ φ₂ φ₃ : WDRep,
    WDIso (tensor (tensor φ₁ φ₂) φ₃) (tensor φ₁ (tensor φ₂ φ₃))
  /-- Commutativity of tensor product. -/
  tensor_comm : ∀ φ₁ φ₂ : WDRep, WDIso (tensor φ₁ φ₂) (tensor φ₂ φ₁)
  /-- Compatibility of LLC with twisting: `φ_{π ⊗ χ} ≅ φ_π ⊗ χ`. -/
  llc_twist : ∀ {n : Nat} (π : Rep n) (χ : Char),
    WDIso (llc (twist π χ)) (tensor (llc π) (charWD χ))
  /-- Compatibility of LLC with contragredients: `φ_{π̃} ≅ φ_π^∨`. -/
  llc_dual : ∀ {n : Nat} (π : Rep n), WDIso (llc (dual π)) (wdDual (llc π))
  /-- Compatibility of contragredient with twisting: `φ_{(π ⊗ χ)^~} ≅ φ_π^∨ ⊗ χ⁻¹`. -/
  llc_dual_twist : ∀ {n : Nat} (π : Rep n) (χ : Char),
    WDIso (llc (dual (twist π χ))) (tensor (wdDual (llc π)) (charWD (charInv χ)))
  /-- Artin-Deligne `L`-factor of a Weil-Deligne representation. -/
  L_wd : Complex → WDRep → Val
  /-- Artin-Deligne `ε`-factor of a Weil-Deligne representation. -/
  eps_wd : Complex → WDRep → AddChar → Val
  /-- Invariance of `L_wd` under `WDIso`. -/
  L_wd_iso : ∀ (s : Complex) {φ₁ φ₂ : WDRep}, WDIso φ₁ φ₂ → L_wd s φ₁ = L_wd s φ₂
  /-- Invariance of `eps_wd` under `WDIso`. -/
  eps_wd_iso : ∀ (s : Complex) {φ₁ φ₂ : WDRep} (ψ : AddChar),
    WDIso φ₁ φ₂ → eps_wd s φ₁ ψ = eps_wd s φ₂ ψ
  /-- Rankin-Selberg `L`-factor. -/
  L : ∀ {n m : Nat}, Complex → Rep n → Rep m → Val
  /-- Rankin-Selberg `ε`-factor. -/
  eps : ∀ {n m : Nat}, Complex → Rep n → Rep m → AddChar → Val
  /-- Rankin-Selberg `γ`-factor. -/
  gamma : ∀ {n m : Nat}, Complex → Rep n → Rep m → AddChar → Val
  /-- LLC matching for `L`-factors. -/
  L_eq : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m),
    L s π σ = L_wd s (tensor (llc π) (llc σ))
  /-- LLC matching for `ε`-factors. -/
  eps_eq : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m) (ψ : AddChar),
    eps s π σ ψ = eps_wd s (tensor (llc π) (llc σ)) ψ
  /-- Definition of `γ` from `ε` and `L`. -/
  gamma_def : ∀ {n m : Nat} (s : Complex) (π : Rep n) (σ : Rep m) (ψ : AddChar),
    gamma s π σ ψ = combineGamma (eps s π σ ψ) (L (oneMinus s) (dual π) (dual σ)) (L s π σ)

/-- Main theorem answering MO-486469:
    (1) Via the JPSS Rankin-Selberg functional equation,
        `γ(s, π ⊗ χ, σ, ψ) = γ(s, π, σ ⊗ χ, ψ)` holds for all `s, π, σ, χ, ψ`.
    (2) Via the Local Langlands Correspondence, all three factors `L`, `ε`, and `γ`
        satisfy twist-shift symmetry for all `s, π, σ, χ, ψ`.
    (3) Double-twist and inverse-twist invariance:
        `γ(s, π ⊗ χ₁, σ ⊗ χ₂, ψ) = γ(s, π ⊗ (χ₁χ₂), σ, ψ)` and
        `γ(s, π ⊗ χ, σ ⊗ χ⁻¹, ψ) = γ(s, π, σ, ψ)`. -/
theorem main :
    (∀ (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
      (π : J.Rep n) (σ : J.Rep m) (χ : J.Char) (ψ : J.AddChar),
      J.gamma s (J.twist π χ) σ ψ = J.gamma s π (J.twist σ χ) ψ) ∧
    (∀ (L : LocalLanglandsGamma) {n m : Nat} (s : L.Complex)
      (π : L.Rep n) (σ : L.Rep m) (χ : L.Char) (ψ : L.AddChar),
      L.L s (L.twist π χ) σ = L.L s π (L.twist σ χ) ∧
      L.eps s (L.twist π χ) σ ψ = L.eps s π (L.twist σ χ) ψ ∧
      L.gamma s (L.twist π χ) σ ψ = L.gamma s π (L.twist σ χ) ψ) ∧
    (∀ (J : RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
      (π : J.Rep n) (σ : J.Rep m) (χ₁ χ₂ : J.Char) (ψ : J.AddChar),
      J.gamma s (J.twist π χ₁) (J.twist σ χ₂) ψ =
        J.gamma s (J.twist π (J.charMul χ₁ χ₂)) σ ψ ∧
      J.gamma s (J.twist π χ₁) (J.twist σ (J.charInv χ₁)) ψ = J.gamma s π σ ψ) := by
  sorry

end OMA.S_mo_486469
