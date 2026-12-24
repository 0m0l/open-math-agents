import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped Padic

namespace OMA.S_mo_198447

/-- The arithmetic group `SL(2, ℤ)`. -/
abbrev SL2Z : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The congruence subgroup `Γ₁(N) ∩ Γ₀(ℓ)` attached to the modular curve `Y₁(N, ℓ)`. -/
def Gamma10 (N l : ℕ) : Subgroup SL2Z :=
  CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 l

/-- The `ℤ_p`-algebra endomorphism of `ℤ_p[X₀, X₁]` induced by the standard left action of a
`2 × 2` integer matrix `g` on `ℤ_p^2`, preserving the degree-`k` homogeneous piece
`Sym^k(ℤ_p^2)` for every `k : ℕ`. -/
noncomputable def symAction (p : ℕ) [Fact p.Prime] (g : Matrix (Fin 2) (Fin 2) ℤ) :
    MvPolynomial (Fin 2) ℤ_[p] →ₐ[ℤ_[p]] MvPolynomial (Fin 2) ℤ_[p] :=
  MvPolynomial.aeval (fun j : Fin 2 =>
    MvPolynomial.C (g 0 j : ℤ_[p]) * MvPolynomial.X 0 +
      MvPolynomial.C (g 1 j : ℤ_[p]) * MvPolynomial.X 1)

/-- Group `1`-cocycles on a congruence subgroup `Γ ≤ SL(2, ℤ)` with values in `Sym^k(ℤ_p^2)`,
realized as the degree-`k` homogeneous submodule of `ℤ_p[X₀, X₁]`. -/
noncomputable def Cocycles (Γ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Submodule ℤ_[p] (Γ → MvPolynomial (Fin 2) ℤ_[p]) where
  carrier := {c | (∀ g : Γ, (c g).IsHomogeneous k) ∧
    ∀ g h : Γ, c (g * h) = c g + symAction p (g : SL2Z).1 (c h)}
  zero_mem' := ⟨fun _ => MvPolynomial.isHomogeneous_zero (Fin 2) ℤ_[p] k,
    fun g _ => ((zero_add _).trans (symAction p (g : SL2Z).1).map_zero).symm⟩
  add_mem' {c₁ c₂} hc₁ hc₂ := ⟨fun g => (hc₁.1 g).add (hc₂.1 g), fun g h =>
    (congrArg₂ (· + ·) (hc₁.2 g h) (hc₂.2 g h)).trans
      ((add_add_add_comm (c₁ g) (symAction p (g : SL2Z).1 (c₁ h))
        (c₂ g) (symAction p (g : SL2Z).1 (c₂ h))).trans
        (congrArg ((c₁ g + c₂ g) + ·)
          ((symAction p (g : SL2Z).1).map_add (c₁ h) (c₂ h)).symm))⟩
  smul_mem' r {c} hc :=
    ⟨fun g => (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ_[p] k).smul_mem r (hc.1 g),
      fun g h =>
        (congrArg (r • ·) (hc.2 g h)).trans
          ((smul_add r (c g) (symAction p (g : SL2Z).1 (c h))).trans
            (congrArg ((r • c g) + ·)
              (map_smul (symAction p (g : SL2Z).1) r (c h)).symm))⟩

/-- Principal `1`-cocycles (coboundaries) `g ↦ g • v - v` on `Γ` with `v ∈ Sym^k(ℤ_p^2)`. -/
noncomputable def Coboundaries (Γ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Submodule ℤ_[p] (Cocycles Γ p k) where
  carrier := {c | ∃ v : MvPolynomial (Fin 2) ℤ_[p], v.IsHomogeneous k ∧
    ∀ g : Γ, c.1 g = symAction p (g : SL2Z).1 v - v}
  zero_mem' := ⟨0, MvPolynomial.isHomogeneous_zero (Fin 2) ℤ_[p] k, fun g =>
    ((sub_zero _).trans (symAction p (g : SL2Z).1).map_zero).symm⟩
  add_mem' := fun ⟨v, hvk, hv⟩ ⟨w, hwk, hw⟩ => ⟨v + w, hvk.add hwk, fun g =>
    let f := symAction p (g : SL2Z).1
    (congrArg₂ (· + ·) (hv g) (hw g)).trans
      ((add_sub_add_comm (f v) (f w) v w).symm.trans
        (congrArg (· - (v + w)) (f.map_add v w).symm))⟩
  smul_mem' r := fun ⟨v, hvk, hv⟩ =>
    ⟨r • v, (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ_[p] k).smul_mem r hvk, fun g =>
      let f := symAction p (g : SL2Z).1
      (congrArg (r • ·) (hv g)).trans
        ((smul_sub r (f v) v).trans
          (congrArg (· - r • v) (map_smul f r v).symm))⟩

/-- First cohomology `H¹(Y(Γ), Sym^k(ℤ_p^2))` realized as `H¹(Γ, Sym^k(ℤ_p^2))`. -/
abbrev H1 (Γ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ) : Type :=
  Cocycles Γ p k ⧸ Coboundaries Γ p k

/-- The double coset `Γ₁ α Γ₂` in `M₂(ℤ)`. -/
def doubleCoset (Γ₁ Γ₂ : Subgroup SL2Z) (α : Matrix (Fin 2) (Fin 2) ℤ) :
    Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | ∃ g₁ : Γ₁, ∃ g₂ : Γ₂, M = (g₁ : SL2Z).1 * α * (g₂ : SL2Z).1}

/-- Predicate that `β : Fin m → M₂(ℤ)` is a finite left `Γ₁`-coset transversal of `Γ₁ α Γ₂`. -/
def IsLeftTransversal (Γ₁ Γ₂ : Subgroup SL2Z) (α : Matrix (Fin 2) (Fin 2) ℤ)
    {m : ℕ} (β : Fin m → Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∀ i, β i ∈ doubleCoset Γ₁ Γ₂ α) ∧
    ∀ M ∈ doubleCoset Γ₁ Γ₂ α, ∃! i, ∃ g₁ : Γ₁, M = (g₁ : SL2Z).1 * β i

/-- Shimura's double-coset operator `[Γ₁ α Γ₂] : H¹(Γ₁, Sym^k(ℤ_p^2)) → H¹(Γ₂, Sym^k(ℤ_p^2))`. -/
def IsDoubleCosetOp (Γ₁ Γ₂ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (α : Matrix (Fin 2) (Fin 2) ℤ) (T : H1 Γ₁ p k →ₗ[ℤ_[p]] H1 Γ₂ p k) : Prop :=
  ∃ (m : ℕ) (β : Fin m → Matrix (Fin 2) (Fin 2) ℤ),
    IsLeftTransversal Γ₁ Γ₂ α β ∧
      ∀ c : Cocycles Γ₁ p k, ∃ c' : Cocycles Γ₂ p k,
        T (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' ∧
          ∀ (g : Γ₂) (σ : Fin m → Fin m) (γ : Fin m → Γ₁),
            (∀ i, β i * (g : SL2Z).1 = (γ i : SL2Z).1 * β (σ i)) →
            c'.1 g = ∑ i : Fin m, symAction p (Matrix.adjugate (β i)) (c.1 (γ i))

/-- The canonical double-coset map `[Γ₁ α Γ₂]` on `H¹(·, Sym^k(ℤ_p^2))`. -/
noncomputable def doubleCosetOp (Γ₁ Γ₂ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (α : Matrix (Fin 2) (Fin 2) ℤ) : H1 Γ₁ p k →ₗ[ℤ_[p]] H1 Γ₂ p k :=
  open Classical in
  if h : ∃ T, IsDoubleCosetOp Γ₁ Γ₂ p k α T then Classical.choose h else 0

/-- The pushforward map `Pr₁ : H¹(Y₁(N, ℓ), Sym^k(ℤ_p^2)) → H¹(Y₁(N), Sym^k(ℤ_p^2))`
corresponding to `z ↦ z` on the upper half-plane. -/
noncomputable def pr1 (N l p : ℕ) [Fact p.Prime] (k : ℕ) :
    H1 (Gamma10 N l) p k →ₗ[ℤ_[p]] H1 (CongruenceSubgroup.Gamma1 N) p k :=
  doubleCosetOp (Gamma10 N l) (CongruenceSubgroup.Gamma1 N) p k 1

/-- The pushforward map `Pr₂ : H¹(Y₁(N, ℓ), Sym^k(ℤ_p^2)) → H¹(Y₁(N), Sym^k(ℤ_p^2))`
corresponding to `z ↦ ℓ z` on the upper half-plane. -/
noncomputable def pr2 (N l p : ℕ) [Fact p.Prime] (k : ℕ) :
    H1 (Gamma10 N l) p k →ₗ[ℤ_[p]] H1 (CongruenceSubgroup.Gamma1 N) p k :=
  doubleCosetOp (Gamma10 N l) (CongruenceSubgroup.Gamma1 N) p k ![![1, 0], ![0, (l : ℤ)]]

/-- The diamond operator `⟨d⟩` on `H¹(Γ, Sym^k(ℤ_p^2))` for `Γ` of level `M` divisible by `N`. -/
noncomputable def diamondEnd (N M : ℕ) (Γ : Subgroup SL2Z) (p : ℕ) [Fact p.Prime] (k : ℕ)
    (d : (ZMod N)ˣ) : Module.End ℤ_[p] (H1 Γ p k) :=
  open Classical in
  if h : ∃ σ : SL2Z, σ ∈ CongruenceSubgroup.Gamma0 M ∧ (σ.1 1 1 : ZMod N) = (d : ZMod N)
  then doubleCosetOp Γ Γ p k (Classical.choose h).1
  else 0

/-- Pairs of `ℤ_p`-linear endomorphisms of `H¹(Y₁(N, p), Sym^k(ℤ_p^2))` and
`H¹(Y₁(N), Sym^k(ℤ_p^2))`. -/
abbrev EndPair (N p : ℕ) [Fact p.Prime] (k : ℕ) : Type :=
  Module.End ℤ_[p] (H1 (Gamma10 N p) p k) ×
    Module.End ℤ_[p] (H1 (CongruenceSubgroup.Gamma1 N) p k)

/-- The Hecke operator `T_q` acting compatibly at levels `Γ₁(N) ∩ Γ₀(p)` and `Γ₁(N)`. -/
noncomputable def heckeTPair (N p : ℕ) [Fact p.Prime] (k q : ℕ) : EndPair N p k :=
  (doubleCosetOp (Gamma10 N p) (Gamma10 N p) p k ![![1, 0], ![0, (q : ℤ)]],
    doubleCosetOp (CongruenceSubgroup.Gamma1 N) (CongruenceSubgroup.Gamma1 N) p k
      ![![1, 0], ![0, (q : ℤ)]])

/-- The diamond operator `⟨d⟩` acting compatibly at levels `Γ₁(N) ∩ Γ₀(p)` and `Γ₁(N)`. -/
noncomputable def diamondPair (N p : ℕ) [Fact p.Prime] (k : ℕ) (d : (ZMod N)ˣ) :
    EndPair N p k :=
  (diamondEnd N (N * p) (Gamma10 N p) p k d,
    diamondEnd N N (CongruenceSubgroup.Gamma1 N) p k d)

/-- The prime-to-`Np` Hecke and diamond generators `{T_q : q ∤ Np} ∪ {⟨d⟩ : (d, N) = 1}`. -/
def heckeGenerators (N p : ℕ) [Fact p.Prime] (k : ℕ) : Set (EndPair N p k) :=
  {e | (∃ q : ℕ, q.Prime ∧ ¬ (q ∣ N * p) ∧ e = heckeTPair N p k q) ∨
    (∃ d : (ZMod N)ˣ, e = diamondPair N p k d)}

/-- The `ℤ_p`-subalgebra of `EndPair N p k` intertwining `Pr₁` and `Pr₂`. -/
noncomputable def intertwiningSubalgebra (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    Subalgebra ℤ_[p] (EndPair N p k) where
  carrier := {e | (pr1 N p p k).comp e.1 = e.2.comp (pr1 N p p k) ∧
    (pr2 N p p k).comp e.1 = e.2.comp (pr2 N p p k)}
  mul_mem' {a b} ha hb :=
    ⟨(LinearMap.comp_assoc b.1 a.1 _).symm.trans
      ((congrArg (·.comp b.1) ha.1).trans
        ((LinearMap.comp_assoc b.1 _ a.2).trans
          ((congrArg (a.2.comp ·) hb.1).trans (LinearMap.comp_assoc _ b.2 a.2).symm))),
      (LinearMap.comp_assoc b.1 a.1 _).symm.trans
      ((congrArg (·.comp b.1) ha.2).trans
        ((LinearMap.comp_assoc b.1 _ a.2).trans
          ((congrArg (a.2.comp ·) hb.2).trans (LinearMap.comp_assoc _ b.2 a.2).symm)))⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨(LinearMap.comp_add a.1 b.1 _).trans
      ((congrArg₂ (· + ·) ha.1 hb.1).trans (LinearMap.add_comp _ b.2 a.2).symm),
      (LinearMap.comp_add a.1 b.1 _).trans
      ((congrArg₂ (· + ·) ha.2 hb.2).trans (LinearMap.add_comp _ b.2 a.2).symm)⟩
  zero_mem' :=
    ⟨(LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm,
      (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm⟩
  algebraMap_mem' r :=
    ⟨LinearMap.ext (fun x => (pr1 N p p k).map_smul r x),
      LinearMap.ext (fun x => (pr2 N p p k).map_smul r x)⟩

/-- The commutative prime-to-`Np` `ℤ_p`-Hecke subring of `EndPair N p k` generated by `T_q`
(`q ∤ Np`) and `⟨d⟩` (`d ∈ (ℤ/Nℤ)ˣ`). -/
noncomputable def heckeSubring (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    Subring (EndPair N p k) where
  carrier := {x | x ∈ Algebra.adjoin ℤ_[p] (heckeGenerators N p k) ∧
    x ∈ intertwiningSubalgebra N p k ∧
    ∀ y : EndPair N p k, y ∈ Algebra.adjoin ℤ_[p] (heckeGenerators N p k) →
      y ∈ intertwiningSubalgebra N p k → y * x = x * y}
  mul_mem' {a b} ha hb :=
    ⟨Subalgebra.mul_mem _ ha.1 hb.1, Subalgebra.mul_mem _ ha.2.1 hb.2.1,
      fun y hya hyi => (mul_assoc y a b).symm.trans
        ((congrArg (· * b) (ha.2.2 y hya hyi)).trans
          ((mul_assoc a y b).trans
            ((congrArg (a * ·) (hb.2.2 y hya hyi)).trans (mul_assoc a b y).symm)))⟩
  one_mem' := ⟨Subalgebra.one_mem _, Subalgebra.one_mem _,
    fun y _ _ => (mul_one y).trans (one_mul y).symm⟩
  add_mem' {a b} ha hb :=
    ⟨Subalgebra.add_mem _ ha.1 hb.1, Subalgebra.add_mem _ ha.2.1 hb.2.1,
      fun y hya hyi => (mul_add y a b).trans
        ((congrArg₂ (· + ·) (ha.2.2 y hya hyi) (hb.2.2 y hya hyi)).trans
          (add_mul a b y).symm)⟩
  zero_mem' := ⟨Subalgebra.zero_mem _, Subalgebra.zero_mem _,
    fun y _ _ => (mul_zero y).trans (zero_mul y).symm⟩
  neg_mem' {a} ha := ⟨Subalgebra.neg_mem _ ha.1, Subalgebra.neg_mem _ ha.2.1,
    fun y hya hyi => (mul_neg y a).trans
      ((congrArg Neg.neg (ha.2.2 y hya hyi)).trans (neg_mul a y).symm)⟩

/-- The commutative prime-to-`Np` `ℤ_p`-Hecke algebra generated by `T_q` (`q ∤ Np`) and `⟨d⟩`
(`d ∈ (ℤ/Nℤ)ˣ`). -/
def HeckeAlgebra (N p : ℕ) [Fact p.Prime] (k : ℕ) : Type :=
  ↥(heckeSubring N p k)

/-- Commutative ring structure on `HeckeAlgebra N p k`. -/
noncomputable instance instCommRingHeckeAlgebra (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    CommRing (HeckeAlgebra N p k) :=
  { (heckeSubring N p k).toRing with
    mul_comm := fun a b => Subtype.ext (b.2.2.2 a.1 a.2.1 a.2.2.1) }

/-- Canonical ring homomorphism from `HeckeAlgebra N p k` into `EndPair N p k`. -/
noncomputable def heckeToEnd (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    HeckeAlgebra N p k →+* EndPair N p k :=
  (heckeSubring N p k).subtype

/-- Left module structure of `HeckeAlgebra N p k` on `H¹(Y₁(N, p), Sym^k(ℤ_p^2))`. -/
noncomputable instance instModuleHeckeLevelNp (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    Module (HeckeAlgebra N p k) (H1 (Gamma10 N p) p k) :=
  Module.compHom (H1 (Gamma10 N p) p k) ((RingHom.fst _ _).comp (heckeToEnd N p k))

/-- Left module structure of `HeckeAlgebra N p k` on `H¹(Y₁(N), Sym^k(ℤ_p^2))`. -/
noncomputable instance instModuleHeckeLevelN (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    Module (HeckeAlgebra N p k) (H1 (CongruenceSubgroup.Gamma1 N) p k) :=
  Module.compHom (H1 (CongruenceSubgroup.Gamma1 N) p k)
    ((RingHom.snd _ _).comp (heckeToEnd N p k))

/-- The combined pushforward `Pr₁ ⊕ Pr₂` as a morphism of `HeckeAlgebra N p k`-modules. -/
noncomputable def pr12 (N p : ℕ) [Fact p.Prime] (k : ℕ) :
    H1 (Gamma10 N p) p k →ₗ[HeckeAlgebra N p k]
      H1 (CongruenceSubgroup.Gamma1 N) p k × H1 (CongruenceSubgroup.Gamma1 N) p k where
  toFun x := (pr1 N p p k x, pr2 N p p k x)
  map_add' x y := Prod.ext ((pr1 N p p k).map_add x y) ((pr2 N p p k).map_add x y)
  map_smul' t x := Prod.ext
    (LinearMap.congr_fun t.2.2.1.1 x) (LinearMap.congr_fun t.2.2.1.2 x)

/-- A maximal ideal `𝔪` of `HeckeAlgebra N p k` is Eisenstein if its residual Hecke eigensystem
is reducible, matching `χ₁ ⊕ χ₂` at all primes `q ∤ Np` for two characters `χ₁, χ₂` unramified
outside `Np` (factored through `(ℤ/(Np)^e ℤ)ˣ` for some `e ≥ 1`). -/
def IsEisensteinMaximalIdeal (N p : ℕ) [Fact p.Prime] (k : ℕ)
    (m : Ideal (HeckeAlgebra N p k)) : Prop :=
  ∃ (F : Type) (_ : Field F) (φ : HeckeAlgebra N p k →+* F)
      (e : ℕ) (_ : 1 ≤ e) (χ₁ χ₂ : (ZMod ((N * p) ^ e))ˣ →* Fˣ),
    RingHom.ker φ = m ∧
      ∀ q : ℕ, q.Prime → ∀ hq : q.Coprime (N * p),
        (∀ t : HeckeAlgebra N p k, t.1 = heckeTPair N p k q →
          φ t = (χ₁ (ZMod.unitOfCoprime q (hq.pow_right e)) : F) +
            (χ₂ (ZMod.unitOfCoprime q (hq.pow_right e)) : F)) ∧
        (∀ (hqN : q.Coprime N) (t : HeckeAlgebra N p k),
          t.1 = diamondPair N p k (ZMod.unitOfCoprime q hqN) →
          (q : F) ^ (k + 1) * φ t =
            (χ₁ (ZMod.unitOfCoprime q (hq.pow_right e)) : F) *
              (χ₂ (ZMod.unitOfCoprime q (hq.pow_right e)) : F))

/-- The `ℓ = p` case of Ihara's lemma for symmetric power coefficients `Sym^k(ℤ_p^2)`
(MathOverflow 198447): for every `N ≥ 1`, odd prime `p ∤ N`, `k > 0`, and non-Eisenstein maximal
ideal `𝔪` of the Hecke algebra, `Pr₁ ⊕ Pr₂` is surjective after localising at `𝔪`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ (p ∣ N) →
    ∀ (k : ℕ), 0 < k →
    ∀ (m : Ideal (HeckeAlgebra N p k)) (hm : m.IsMaximal),
      ¬ IsEisensteinMaximalIdeal N p k m →
      Function.Surjective (LocalizedModule.map (@Ideal.primeCompl _ _ m hm.isPrime)
        (pr12 N p k)) := by
  sorry

end OMA.S_mo_198447
